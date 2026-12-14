import FrontierResearch.Extrema

namespace FrontierResearch.Arithmetic.Bounds

/-- The shifted zero-budget cost needs only the trace invariant. -/
theorem trace_cap {d : Tr} (h : d.Good) : d.cost 0+1 ≤ 2^d.len := by
  have e := (Tr.envelope h 0).2
  have := Nat.two_pow_pos d.len
  simp [Tr.bound] at e
  omega

theorem cap {t s d} (h : Eval t s d) : d.cost 0+1 ≤ 2^d.len :=
  trace_cap h.good

theorem pow {i j : Nat} (h : i ≤ j) : 2^i ≤ 2^j :=
  Nat.pow_le_pow_right (by decide) h

theorem spacing (i j : Nat) : 2^i = 2^j ∨ 2*2^i ≤ 2^j ∨ 2*2^j ≤ 2^i := by
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · exact .inr (.inl (by rw [Nat.mul_comm,← Nat.pow_succ]; exact pow h))
  · exact .inl rfl
  · exact .inr (.inr (by rw [Nat.mul_comm,← Nat.pow_succ]; exact pow h))

/-- If neither exponent reaches m, each power is at most half of 2^m.
    Otherwise the remaining exponent is at most k. -/
theorem pow_sum (m k : Nat) {i j : Nat} (x : i ≤ m) (y : j ≤ m) (l : i+j ≤ m+k) :
    2^i+2^j ≤ 2^m+2^k := by
  by_cases a : i = m
  · exact Nat.add_le_add (pow x) (pow (by omega))
  by_cases b : j = m
  · rw [Nat.add_comm (2^i)]
    exact Nat.add_le_add (pow y) (pow (by omega))
  have u := pow (show i+1 ≤ m by omega)
  have v := pow (show j+1 ≤ m by omega)
  rw [Nat.pow_succ] at u v
  exact Nat.le_trans (by omega : 2^i+2^j ≤ 2^m) (Nat.le_add_right _ _)

/-- Two shifted prices under a common length cap and a total length budget.
    Identity chains of lengths m and k attain the bound when k ≤ m. -/
theorem sum_cap {d e : Tr} (hd : d.Good) (he : e.Good) (m k : Nat)
    (x : d.len ≤ m) (y : e.len ≤ m) (l : d.len+e.len ≤ m+k) :
    (d.cost 0+1)+(e.cost 0+1) ≤ 2^m+2^k :=
  Nat.le_trans (Nat.add_le_add (trace_cap hd) (trace_cap he)) (pow_sum m k x y l)

/-- A nontrivial neutral split or an erased cut at length m+2, with shifted price p.
    A neutral child of length zero can be dropped before applying the bound. -/
def Split (m p : Nat) (d e : Tr) : Prop :=
  (d.len+e.len = m+2 ∧ d.len ≠ 0 ∧ e.len ≠ 0 ∧ p = d.cost 0+e.cost 0+1) ∨
  (d.len+e.len = m+1 ∧ p = d.cost 0+e.cost 0+2)

private theorem tiny {d : Tr} (h : d.Good) (l : d.len ≤ 1) : d.cost 0 = d.len := by
  have := (Tr.envelope h 0).1
  have c := trace_cap h
  rcases show d.len = 0 ∨ d.len = 1 by omega with z|z <;> rw [z] at c <;> omega

/-- A split above 2^m+3 must increment a child of length m+1.
    Shorter children give at most 2^m+3 (neutral) or 2^m+2 (erased). -/
theorem split_cases {d e : Tr} {m p : Nat} (hd : d.Good) (he : e.Good) (s : Split m p d e) :
    (d.len = m+1 ∧ p = d.cost 0+2) ∨ (e.len = m+1 ∧ p = e.cost 0+2) ∨
      (d.len ≤ m ∧ e.len ≤ m ∧ p ≤ 2^m+3) := by
  unfold Split at s
  by_cases a : d.len = m+1
  · have := tiny he (by omega)
    exact .inl ⟨a,by omega⟩
  by_cases b : e.len = m+1
  · have := tiny hd (by omega)
    exact .inr (.inl ⟨b,by omega⟩)
  refine .inr (.inr ⟨by omega,by omega,?_⟩)
  rcases s with ⟨l,_,_,rfl⟩|⟨l,rfl⟩
  · have := sum_cap hd he m 2 (by omega) (by omega) (by omega)
    omega
  · have := sum_cap hd he m 1 (by omega) (by omega) (by omega)
    omega

end FrontierResearch.Arithmetic.Bounds
