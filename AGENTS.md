# Research operating rules

The repository is the shared memory of the project. A chat, notebook, local
branch, or issue comment may contain useful context, but an important result is
not part of the project until it is recorded here.

## Before starting

Read these files in order:

1. `research/problem.md` for the exact question and notation.
2. `STATE.md` for the current frontier and active ownership.
3. `research/INDEX.md` and `research/registry.json` for existing records.
4. The relevant approach, claim, experiment, or conjecture record.

Search open issues and recent pull requests before repeating an approach. Use a
scoped issue claim for non-trivial research, review, formalization, tooling, or
documentation work. An unassigned record or a quiet branch is not free work.

## Established problem statement

Once the user approves the problem statement, `research/problem.md` is read-only
for agents unless the user explicitly authorizes a change. Record ambiguities
and proposed corrections in a GitHub Issue. Explore variants in separate
research records, clearly distinguishing them from the approved problem.

Update `STATE.md` and research records within your assigned scope as knowledge
changes. New findings do not authorize changes to the approved research target.

## Scientific method

- Take one precise question at a time. State the target, assumptions, and acceptable outcomes.
- Write an end-to-end route before substantial implementation or formalization.
- Define every object, constructor, transition, quantifier, and boundary case.
- Test the weakest statement that would answer the question. Do not replace a missing global argument with a growing list of local lemmas.
- Try targeted falsification early. Keep a direct independent predicate or checker for important witnesses and counterexamples.
- Separate conjectures, proof sketches, ordinary proofs, formal proofs, and bounded computation.
- A bounded or interrupted search is `UNKNOWN`, not `NO`.
- Record failed, repaired, and inconclusive attempts. Preserve the old argument and link the repair.
- Finish each investigation with result, evidence, confidence or status, limitations, implications, and one next question.
- If a claim changes, inspect its dependents and record which uses were rechecked. Do not silently leave an old claim at a known entry point.

## Canonical records

`research/registry.json` is the source for record metadata. `research/INDEX.md`
is generated. Stable IDs are never reused:

- `Axxx`: approach or workstream.
- `Cxxx`: exact mathematical claim.
- `Exxx`: reproducible experiment.
- `Qxxx`: open conjecture or structural hypothesis.

Each record has `id`, `title`, `status`, `path`, `owner`, `next_step`,
`depends_on`, `evidence`, and `reviews`. Evidence and review paths are
repository-relative. The checker enforces the record shape and status rules; it
does not prove mathematics. A `C` record marked `established` or `refuted` must
name both evidence and review paths.

Keep source papers in `sources/` with provenance and checksums. Keep dated
working notes in `notes/`. Keep compact, reproducible outputs in `results/`.
Never commit credentials, scratch exports, or extracted private data.

## Collaboration and integration

Exploration may be parallel. Integration is serialized and reviewed.

- Use a named branch and separate worktree for each implementation or proof attempt, branched from current `origin/main` rather than from another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, and if a speculative multi-step route is not yet ready for `main`, keep pushing to the same branch instead of stacking new branch names. If a repo already has more than 5 unmerged worker branches, integrate and retire ready branches before opening new ones.
- Give each worker a base commit, exact question, allowed paths, dependencies, limits, and required evidence.
- Use one writer per path. Shared ledgers, generated indexes, import aggregators, and workflows need an explicit integrator.
- Research workers do not publish directly to `main`. An owner-authorized integrator reviews and validates the combined tree.
- Record a visible issue claim with session, base SHA, branch, write paths, excluded paths, validation plan, and local-only work.
- Release file ownership explicitly when stopping, completing, or handing off. A timestamp, missing assignee, or queued task does not release a path.
- Preserve disagreements and competing results until evidence resolves them. Do not overwrite a worker's branch or use force updates.

Before integration, re-read the current `main`, issue comments, and branch
heads. Check the actual patch and declarations, then run the relevant checks on
the combined tree. Record exact revisions and distinguish `PASS`, `FAIL`,
`PENDING`, `SKIPPED`, and `NOT RUN`. A skipped check is not a pass.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.

## Formalization and review

Use formalization when it resolves a named semantic risk, disputed implication,
or stable critical dependency. Keep existing proof interfaces stable while an
argument is still being explored. A compiled theorem is not a complete result
until its ordinary meaning, hypotheses, imported definitions, and dependency
scope have been read back.

Independent review should check definitions, quantifiers, both directions of a
reduction, imported theorem hypotheses, and coverage or termination. A second
implementation that repeats the same optimization is not independent evidence.

## Reproducibility

Record commands, inputs, seeds, limits, tool versions, source hashes, and the
commit used. Run the repository checks after organizational changes and the
experiment commands relevant to changed files. Run `scripts/reproduce.py` from
a clean committed checkout before calling a result reproducible.

## Permanent publication standard

Apply this section to every current and future research paper, technical companion and appendix. Keep all stricter research, ownership, review and integration rules above. Scope and research claims take precedence over layout convenience.

### Manuscripts

- Use editable LaTeX as the authoritative source. Keep the public reading copy at `paper/paper.pdf` and its source at `paper/paper.tex`. Preserve existing public paths and external links. Inventory manuscripts before changing formats. Retire a duplicate only after saving its unique content and repairing its references. Keep third-party reference works separate.
- Use the standard single-column `article` class, 11 pt, A4, margins of about 30 mm, Latin Modern or Computer Modern with matching mathematics, and black text on white. Use justified paragraphs, ordinary indentation, a conventional title, author, date and abstract, numbered sections and subsections, simple page numbers and unobtrusive clickable links.
- Let LaTeX paginate. Avoid forced page counts, manual page composition, decorative rules, coloured headings, boxes, banners, repeated disclosures and elaborate headers or footers. Use consistent styling throughout.
- Use semantic theorem, lemma, proposition, corollary, definition, example, remark and proof environments. Use AMS mathematics, mathtools, microtype, booktabs, hyperref and cleveref where appropriate. Set mathematical symbols in math mode. Align derivations and inference rules. Use automatic numbering, labels, cross-references and citations. Maintain a complete bibliography with BibTeX or an equivalent such as the native `thebibliography` environment. Keep custom macros minimal.
- State the question and principal result early. Explain the main idea, prior work and scope, then give precise definitions, worked examples and self-contained proofs for an expert reader. Use clear academic English. Put technical supporting arguments and long verification details in appropriate sections, appendices or a companion. Distinguish limitations, negative results and open questions.

### Integrity and verification

- Preserve authorship, attribution, AI disclosures, the exact problem, all hypotheses, quantifiers, dependencies, proofs, counterexamples, citations and qualifications. Distinguish reconstructed and original results, ordinary proofs, machine-checked results, bounded experiments and provisional ideas. Make no unsupported priority claim. Authorship changes, outreach, submission and preprint uploads require separate authorization.
- Compare the revision with the last reviewed manuscript. Check statements against the formal declarations and assumptions. Retain links to those declarations, the pinned tools, audit and reproduction instructions. Keep formal names and implementation details together in the verification section or an appendix. Obtain independent review of readability and mathematical fidelity. Record findings and responses, including unresolved concerns. Distinguish internal AI review from external peer review.
- For each manuscript rebuild from clean source, including any local bibliography, figures and styles. Provide a standalone downloadable source archive and test it in an empty directory. For the main paper use `python3.12 scripts/build_paper.py` to rebuild and `python3.12 scripts/build_paper.py --check` to compare. If dependencies change, update the archive inputs and build instructions together.
- Resolve missing glyphs, broken citations and references, overflowing formulas and significant warnings. Render and inspect every final page, including tables, math, page transitions, appendix and bibliography. Verify link targets and repair changed numbering or page references. Run the repository checks, including clean reproduction and the existing formal audit.
- Link the current PDF, LaTeX, standalone archive and concise build instructions directly from the README. Keep earlier reviews and receipts tied to their original revisions. After authorized integration, verify the files, downloads and links on public main, compare their hashes with the tested versions and check CI. Record the exact commit, evidence and remaining limitations before releasing ownership.
