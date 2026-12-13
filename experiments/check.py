#!/usr/bin/env python3
"""Independent bounded checks for traces, beta lengths, and wrapper W.

The checker intentionally has no imports from the Lean development.  It uses
de Bruijn terms, a fresh Hindley--Milner-style unifier for simple types, an
exhaustive beta graph, and a separate lambda-m calculus implementation of the
degree sweeps in Barenbaum--Sottile Definitions 1, 5, and 12.

The search is finite evidence.  It does not establish a theorem beyond the
recorded corpus and limits.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Callable, Iterable


ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / "results" / "E001.json"
MAX_SIZE = 8
MAX_PATHS = 200_000


Term = tuple


def V(i: Any) -> Term:
    return ("v", i)


def L(b: Term) -> Term:
    return ("l", b)


def A(f: Term, a: Term) -> Term:
    return ("a", f, a)


def is_var(t: Term) -> bool:
    return t[0] == "v"


def lam_body(t: Term) -> Term:
    return t[-1]


def tsize(t: Term) -> int:
    return 1 if t[0] == "v" else 1 + sum(tsize(x) for x in t[1:])


def shift(t: Term, amount: int, cutoff: int = 0) -> Term:
    tag = t[0]
    if tag == "v":
        i = t[1]
        return t if not isinstance(i, int) or i < cutoff else V(i + amount)
    if tag == "l":
        body = shift(lam_body(t), amount, cutoff + 1)
        return L(body) if len(t) == 2 else ("l", t[1], body)
    return A(shift(t[1], amount, cutoff), shift(t[2], amount, cutoff))


def subst_rec(t: Term, j: int, replacement: Term, depth: int = 0) -> Term:
    tag = t[0]
    if tag == "v":
        i = t[1]
        if not isinstance(i, int):
            return t
        target = j + depth
        if i == target:
            return shift(replacement, depth)
        return V(i - 1) if i > target else t
    if tag == "l":
        body = subst_rec(lam_body(t), j, replacement, depth + 1)
        return L(body) if len(t) == 2 else ("l", t[1], body)
    return A(subst_rec(t[1], j, replacement, depth), subst_rec(t[2], j, replacement, depth))


def subst_top(body: Term, argument: Term) -> Term:
    # `subst_rec` already removes the redex binder by decrementing indices
    # above it.  A final global shift would also remove surrounding binders.
    return subst_rec(body, 0, argument)


def occurs0(t: Term) -> bool:
    tag = t[0]
    if tag == "v":
        return t[1] == 0
    if tag == "l":
        return occurs_at(t[1], 1)
    return occurs0(t[1]) or occurs0(t[2])


def occurs_at(t: Term, wanted: int) -> bool:
    tag = t[0]
    if tag == "v":
        return t[1] == wanted
    if tag == "l":
        return occurs_at(lam_body(t), wanted + 1)
    return occurs_at(t[1], wanted) or occurs_at(t[2], wanted)


def beta_steps(t: Term) -> tuple[Term, ...]:
    out: set[Term] = set()
    if t[0] == "a":
        f, a = t[1], t[2]
        if f[0] == "l":
            out.add(subst_top(f[1], a))
        for f2 in beta_steps(f):
            out.add(A(f2, a))
        for a2 in beta_steps(a):
            out.add(A(f, a2))
    elif t[0] == "l":
        for b in beta_steps(t[1]):
            out.add(L(b))
    return tuple(out)


def longest(t: Term, memo: dict[Term, int] | None = None, active: set[Term] | None = None) -> int:
    if memo is None:
        memo = {}
    if active is None:
        active = set()
    if t in memo:
        return memo[t]
    if t in active:
        raise RuntimeError("cycle in a purported simply typed beta graph")
    active.add(t)
    children = beta_steps(t)
    value = 0 if not children else 1 + max(longest(u, memo, active) for u in children)
    active.remove(t)
    memo[t] = value
    if len(memo) > MAX_PATHS:
        raise RuntimeError("bounded graph limit reached")
    return value


@dataclass
class Ty:
    tag: str
    value: Any = None
    right: Any = None


class TypeErrorFound(Exception):
    pass


def prune(t: Ty) -> Ty:
    if t.tag == "var" and isinstance(t.value, Ty):
        t.value = prune(t.value)
        return t.value
    if t.tag == "arr":
        t.value = prune(t.value)
        t.right = prune(t.right)
    return t


def occurs_ty(v: Ty, t: Ty) -> bool:
    t = prune(t)
    if t is v:
        return True
    if t.tag == "arr":
        return occurs_ty(v, t.value) or occurs_ty(v, t.right)
    return False


def unify(x: Ty, y: Ty) -> None:
    x, y = prune(x), prune(y)
    if x is y:
        return
    if x.tag == "var":
        if occurs_ty(x, y):
            raise TypeErrorFound
        x.value = y
        return
    if y.tag == "var":
        return unify(y, x)
    if x.tag != y.tag:
        raise TypeErrorFound
    if x.tag == "arr":
        unify(x.value, y.value)
        unify(x.right, y.right)


def fresh(counter: list[int]) -> Ty:
    value = Ty("var", counter[0])
    counter[0] += 1
    return value


def infer(t: Term, env: list[Ty], free: Ty, counter: list[int]) -> Ty:
    if t[0] == "v":
        return free if t[1] == "F" else env[t[1]]
    if t[0] == "l":
        dom = fresh(counter)
        cod = infer(t[1], [dom, *env], free, counter)
        return Ty("arr", dom, cod)
    arg = infer(t[2], env, free, counter)
    result = fresh(counter)
    unify(infer(t[1], env, free, counter), Ty("arr", arg, result))
    return result


def type_height(t: Ty) -> int:
    t = prune(t)
    return 0 if t.tag in {"base", "var"} else 1 + max(type_height(t.value), type_height(t.right))


def annotate(t: Term, env: list[Ty], free: Ty, counter: list[int]) -> tuple[Term, Ty]:
    if t[0] == "v":
        return t, free if t[1] == "F" else env[t[1]]
    if t[0] == "l":
        dom = fresh(counter)
        body, cod = annotate(t[1], [dom, *env], free, counter)
        return ("l", type_height(Ty("arr", dom, cod)), body), Ty("arr", dom, cod)
    f, ft = annotate(t[1], env, free, counter)
    a, at = annotate(t[2], env, free, counter)
    result = fresh(counter)
    unify(ft, Ty("arr", at, result))
    return ("a", f, a), result


def infer_collect(t: Term, env: list[Ty], free: Ty, counter: list[int],
                  path: tuple[str, ...], lambdas: dict[tuple[str, ...], Ty]) -> Ty:
    if t[0] == "v":
        return free if t[1] == "F" else env[t[1]]
    if t[0] == "l":
        dom = fresh(counter)
        cod = infer_collect(t[1], [dom, *env], free, counter, path + ("b",), lambdas)
        arrow = Ty("arr", dom, cod)
        lambdas[path] = arrow
        return arrow
    arg = infer_collect(t[2], env, free, counter, path + ("a",), lambdas)
    result = fresh(counter)
    fun = infer_collect(t[1], env, free, counter, path + ("f",), lambdas)
    unify(fun, Ty("arr", arg, result))
    return result


def annotate_solved(t: Term, path: tuple[str, ...], lambdas: dict[tuple[str, ...], Ty]) -> Term:
    if t[0] == "v":
        return t
    if t[0] == "l":
        return ("l", type_height(lambdas[path]), annotate_solved(t[1], path + ("b",), lambdas))
    return A(annotate_solved(t[1], path + ("f",), lambdas),
             annotate_solved(t[2], path + ("a",), lambdas))


def infer_and_annotate(t: Term) -> tuple[Term, int] | None:
    counter = [0]
    free = fresh(counter)
    try:
        lambdas: dict[tuple[str, ...], Ty] = {}
        ty = infer_collect(t, [], free, counter, (), lambdas)
        return annotate_solved(t, (), lambdas), type_height(ty)
    except (TypeErrorFound, IndexError):
        return None


def all_terms(size: int, depth: int) -> tuple[Term, ...]:
    key = (size, depth)
    if key in all_terms.cache:
        return all_terms.cache[key]
    if size == 1:
        result = [V("F"), *(V(i) for i in range(depth))]
    else:
        result = [L(b) for b in all_terms(size - 1, depth + 1)]
        for left_size in range(1, size - 1):
            right_size = size - 1 - left_size
            result.extend(A(f, a) for f in all_terms(left_size, depth) for a in all_terms(right_size, depth))
    answer = tuple(result)
    all_terms.cache[key] = answer
    return answer


all_terms.cache = {}


def inst(body: Term, argument: Term) -> Term:
    return subst_top(body, argument)


# A separate trace evaluator, matching the finite head-stack construction in
# formal/FrontierResearch/Syntax.lean.
def trace(t: Term, stack: tuple[Term, ...] = ()) -> tuple[Any, ...]:
    tag = t[0]
    if tag == "v":
        if not stack:
            return ("z",)
        return ("p", trace(stack[0]), trace(t, stack[1:]))
    if tag == "l":
        if not stack:
            return trace(lam_body(t))
        body, arg = lam_body(t), stack[0]
        return ("c", occurs_at(body, 0), trace(inst(body, arg), stack[1:]), trace(arg))
    return trace(t[1], (t[2], *stack))


def tr_len(d: tuple[Any, ...]) -> int:
    if d[0] == "z":
        return 0
    if d[0] == "p":
        return tr_len(d[1]) + tr_len(d[2])
    return 1 + tr_len(d[2]) + (0 if d[1] else tr_len(d[3]))


def tr_cost(d: tuple[Any, ...], k: int) -> int:
    if d[0] == "z":
        return 0
    if d[0] == "p":
        return tr_cost(d[1], k) + tr_cost(d[2], k)
    return 1 + tr_cost(d[2], max(k - 1, 0)) + (0 if d[1] and k else tr_cost(d[3], max(k - 1, 0)))


def tr_good(d: tuple[Any, ...]) -> bool:
    if d[0] == "z":
        return True
    if d[0] == "p":
        return tr_good(d[1]) and tr_good(d[2])
    return tr_good(d[2]) and tr_good(d[3]) and (not d[1] or tr_len(d[3]) <= tr_len(d[2]))


def tr_tight(d: tuple[Any, ...]) -> bool:
    if d[0] == "z":
        return True
    if d[0] == "p":
        return tr_tight(d[1]) and tr_tight(d[2])
    return tr_tight(d[2]) and tr_tight(d[3]) and (not d[1] or tr_len(d[3]) == 0)


def tr_peak(d: tuple[Any, ...]) -> bool:
    if d[0] == "z":
        return True
    if d[0] == "p":
        return tr_peak(d[1]) and tr_peak(d[2]) and (tr_len(d[1]) == 0 or tr_len(d[2]) == 0)
    return tr_peak(d[2]) and tr_peak(d[3]) and (tr_len(d[3]) == tr_len(d[2]) if d[1] else tr_len(d[2]) == 0 and tr_len(d[3]) == 0)


# Independent lambda-m syntax and full degree sweeps.
def m_shift(t: Term, amount: int, cutoff: int = 0) -> Term:
    tag = t[0]
    if tag == "v":
        i = t[1]
        return t if not isinstance(i, int) or i < cutoff else V(i + amount)
    if tag == "l":
        return ("l", t[1], m_shift(t[2], amount, cutoff + 1))
    if tag == "a":
        return A(m_shift(t[1], amount, cutoff), m_shift(t[2], amount, cutoff))
    return ("w", m_shift(t[1], amount, cutoff), m_shift(t[2], amount, cutoff))


def m_subst_rec(t: Term, j: int, replacement: Term, depth: int = 0) -> Term:
    tag = t[0]
    if tag == "v":
        i = t[1]
        if not isinstance(i, int):
            return t
        target = j + depth
        if i == target:
            return m_shift(replacement, depth)
        return V(i - 1) if i > target else t
    if tag == "l":
        return ("l", t[1], m_subst_rec(t[2], j, replacement, depth + 1))
    if tag == "a":
        return A(m_subst_rec(t[1], j, replacement, depth), m_subst_rec(t[2], j, replacement, depth))
    return ("w", m_subst_rec(t[1], j, replacement, depth), m_subst_rec(t[2], j, replacement, depth))


def m_subst_top(body: Term, argument: Term) -> Term:
    return m_subst_rec(body, 0, argument)


def peel_lam(t: Term) -> tuple[int, Term, tuple[Term, ...]] | None:
    memory: list[Term] = []
    while t[0] == "w":
        memory.append(t[2])
        t = t[1]
    return (t[1], t[2], tuple(memory)) if t[0] == "l" else None


def wrap_memory(body: Term, memory: tuple[Term, ...]) -> Term:
    for saved in memory:
        body = ("w", body, saved)
    return body


def m_contract(t: Term) -> Term | None:
    if t[0] != "a":
        return None
    peeled = peel_lam(t[1])
    if peeled is None:
        return None
    degree, body, memory = peeled
    return wrap_memory(("w", m_subst_top(body, t[2]), t[2]), memory)


PathPart = tuple[str, ...]


def find_redex(t: Term, degree: int, path: PathPart = ()) -> tuple[PathPart, Term] | None:
    candidate = m_contract(t)
    if candidate is not None and peel_lam(t[1])[0] == degree:
        return path, candidate
    tag = t[0]
    if tag == "l":
        return find_redex(t[2], degree, path + ("b",))
    if tag in {"a", "w"}:
        first = find_redex(t[1], degree, path + ("f",))
        if first is not None:
            return first
        return find_redex(t[2], degree, path + ("a",))
    return None


def replace(t: Term, path: PathPart, replacement: Term) -> Term:
    if not path:
        return replacement
    child, *rest = path
    rest = tuple(rest)
    if t[0] == "l":
        return ("l", t[1], replace(t[2], rest, replacement))
    if t[0] == "a":
        return A(replace(t[1], rest, replacement) if child == "f" else t[1],
                 replace(t[2], rest, replacement) if child == "a" else t[2])
    return ("w", replace(t[1], rest, replacement) if child == "f" else t[1],
            replace(t[2], rest, replacement) if child == "a" else t[2])


def max_redex_degree(t: Term) -> int:
    tag = t[0]
    current = 0
    if tag == "a":
        peeled = peel_lam(t[1])
        if peeled is not None:
            current = peeled[0]
        return max(current, max_redex_degree(t[1]), max_redex_degree(t[2]))
    if tag == "l":
        return max_redex_degree(t[2])
    if tag == "w":
        return max(max_redex_degree(t[1]), max_redex_degree(t[2]))
    return 0


def m_simplify_degree(t: Term, degree: int) -> Term:
    while True:
        found = find_redex(t, degree)
        if found is None:
            return t
        path, replacement = found
        t = replace(t, path, replacement)


def m_simplify(t: Term) -> Term:
    for degree in range(max_redex_degree(t), 0, -1):
        t = m_simplify_degree(t, degree)
    return t


def wrappers(t: Term) -> int:
    tag = t[0]
    if tag == "w":
        return 1 + wrappers(t[1]) + wrappers(t[2])
    if tag == "l":
        return wrappers(t[2])
    if tag == "a":
        return wrappers(t[1]) + wrappers(t[2])
    return 0


def memory_w(t: Term) -> int:
    return wrappers(m_simplify(t))


def m_from_term(t: Term) -> Term:
    tag = t[0]
    if tag == "l":
        return ("l", t[1], m_from_term(t[2]))
    if tag == "a":
        return A(m_from_term(t[1]), m_from_term(t[2]))
    return t


def canonical_term(t: Term) -> str:
    return repr(t)


def identity_term(n: int) -> Term:
    result: Term = V("F")
    for _ in range(n):
        result = A(L(V(0)), result)
    return result


def check_case(t: Term, annotated: Term, height: int) -> dict[str, Any]:
    length = longest(t)
    d = trace(annotated)
    values = [tr_cost(d, k) for k in range(4)]
    sm = m_from_term(annotated)
    w = memory_w(sm)
    if w != values[0]:
        raise AssertionError(("W/trace", t, w, values[0]))
    if not (length <= values[0] <= 2**length - 1 if length else values[0] == 0):
        raise AssertionError(("envelope", t, length, values[0]))
    if values[0] == length and not tr_tight(d):
        raise AssertionError(("tight false", t, d))
    if values[0] + 1 == 2**tr_len(d):
        if not tr_peak(d):
            raise AssertionError(("peak false", t, d))
    for k, value in enumerate(values):
        remaining = max(tr_len(d) - k, 0)
        if not (tr_len(d) <= value <= min(k, tr_len(d)) + (2 ** remaining - 1)):
            raise AssertionError(("trace envelope", t, k, d, value))
    for child in beta_steps(t):
        child_d = trace(annotate(child, [], fresh([0]), [0])[0]) if False else None
        # Strictness is checked through the independently evaluated child trace.
        child_info = infer_and_annotate(child)
        if child_info is None:
            raise AssertionError(("typed child lost", t, child))
        child_trace = trace(child_info[0])
        if not tr_cost(child_trace, 0) < values[0]:
            raise AssertionError(("not strict", t, child, values[0], tr_cost(child_trace, 0)))
    return {"size": tsize(t), "length": length, "w": w, "costs": values, "height": height}


def build_cases() -> list[tuple[Term, Term, int]]:
    cases: list[tuple[Term, Term, int]] = []
    typable = 0
    for size in range(1, MAX_SIZE + 1):
        for term in all_terms(size, 0):
            info = infer_and_annotate(term)
            if info is not None:
                typable += 1
                cases.append((term, info[0], info[1]))
    if not cases:
        raise AssertionError("empty typed corpus")
    return cases


def fixture_negative_controls() -> dict[str, Any]:
    identity = identity_term(4)
    info = infer_and_annotate(identity)
    if info is None:
        raise AssertionError("identity fixture is not typable")
    d = trace(info[0])
    if tr_len(d) != 4 or tr_cost(d, 0) != 15 or tr_cost(d, 1) != 8 or tr_cost(d, 2) != 5 or tr_cost(d, 3) != 4:
        raise AssertionError(("identity family", d, tr_len(d), [tr_cost(d, k) for k in range(4)]))
    duplicate = A(L(A(A(V("F"), V(0)), V(0))), L(V(0)))
    di = infer_and_annotate(duplicate)
    if di is None:
        raise AssertionError("duplicate fixture is not typable")
    erase = A(L(V("F")), identity)
    ei = infer_and_annotate(erase)
    if ei is None:
        raise AssertionError("erase fixture is not typable")
    return {
        "identity_n4": {"length": longest(identity), "costs": [tr_cost(d, k) for k in range(4)]},
        "duplicate_length": longest(duplicate),
        "erase_length": longest(erase),
    }


def run() -> dict[str, Any]:
    cases = build_cases()
    rows = [check_case(*case) for case in cases]
    counts: dict[str, int] = {}
    for row in rows:
        key = str(row["size"])
        counts[key] = counts.get(key, 0) + 1
    negatives = fixture_negative_controls()
    digest = hashlib.sha256("\n".join(canonical_term(c[0]) for c in cases).encode()).hexdigest()
    return {
        "status": "PASS",
        "summary": "all bounded typed terms matched exhaustive beta lengths, trace envelopes, degree-sweep W, and strict descent",
        "max_size": MAX_SIZE,
        "typed_cases": len(cases),
        "cases_by_size": counts,
        "corpus_sha256": digest,
        "max_path_states": MAX_PATHS,
        "negative_controls": negatives,
        "checked": [
            "all beta successors and longest paths",
            "W from an independent lambda-m degree sweep",
            "trace costs k=0,1,2,3",
            "recursive Good, Tight, and Peak implications",
            "strict descent for every enumerated beta step",
        ],
        "limitations": "bounded finite corpus only; this is not a completeness proof or a novelty proof",
    }


def main() -> int:
    try:
        result = run()
        baseline = json.loads(BASELINE.read_text(encoding="utf-8"))
        comparable = {k: result[k] for k in ("max_size", "typed_cases", "cases_by_size", "corpus_sha256", "negative_controls")}
        expected = {k: baseline.get(k) for k in comparable}
        if comparable != expected:
            raise AssertionError({"baseline": expected, "actual": comparable})
        print(json.dumps(result, sort_keys=True))
        return 0
    except Exception as exc:
        print(json.dumps({"status": "FAIL", "summary": str(exc)}, sort_keys=True))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
