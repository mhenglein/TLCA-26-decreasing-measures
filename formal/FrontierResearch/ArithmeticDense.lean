import FrontierResearch.Arithmetic

namespace FrontierResearch.Arithmetic

private theorem incs {n p} (h : Product n p) (k : Nat) : Product (n+k) (p+k) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact .inc ih

private theorem twice {n p} (h : Product n p) : Product (n+1) (2*p) := by
  rw [Nat.mul_comm]
  exact h.mul (.inc .unit)

private theorem triple {n p} (h : Product n p) : Product (n+2) (3*p) := by
  rw [Nat.mul_comm]
  exact h.mul (.inc (.inc .unit))

theorem linear {n p : Nat} (l : n < p) (h : p ≤ 2*n) : Product n p := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ p by omega)
  have f := incs (twice (incs .unit x)) (n-(x+1))
  rw [show 0+x+1+(n-(x+1)) = n by omega,show 2*(1+x)+(n-(x+1)) = p by omega] at f
  exact f

private theorem four {p : Nat} (l : 4 < p) (h : p ≤ 10) : Product 4 p := by
  by_cases a : p ≤ 8
  · exact linear l a
  rcases show p = 9 ∨ p = 10 by omega with rfl|rfl
  · exact .inc (twice (twice (twice .unit)))
  · exact twice (linear (n := 3) (p := 5) (by decide) (by decide))

private theorem five {p : Nat} (l : 5 < p) (h : p ≤ 18) : Product 5 p := by
  by_cases a : p ≤ 11
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    exact .inc (four (by omega) (by omega))
  by_cases b : p%2 = 0
  · have e := twice (four (p := p/2) (by omega) (by omega))
    rwa [show 2*(p/2) = p by omega] at e
  rcases show p = 13 ∨ p = 15 ∨ p = 17 by omega with rfl|rfl|rfl
  · exact .inc (twice (linear (n := 3) (p := 6) (by decide) (by decide)))
  · exact triple (linear (n := 3) (p := 5) (by decide) (by decide))
  · exact .inc (twice (twice (twice (twice .unit))))

private theorem six {p : Nat} (l : 6 < p) (h : p ≤ 22) : Product 6 p := by
  by_cases a : p ≤ 19
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    exact .inc (five (by omega) (by omega))
  by_cases b : p%2 = 0
  · have e := twice (five (p := p/2) (by omega) (by omega))
    rwa [show 2*(p/2) = p by omega] at e
  rw [show p = 21 by omega]
  exact triple (four (p := 7) (by decide) (by decide))

private theorem seven {p : Nat} (l : 7 < p) (h : p ≤ 42) : Product 7 p := by
  by_cases a : p ≤ 23
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    exact .inc (six (by omega) (by omega))
  by_cases b : p%2 = 0
  · have e := twice (six (p := p/2) (by omega) (by omega))
    rwa [show 2*(p/2) = p by omega] at e
  by_cases c : p ≤ 37
  · have e := Product.inc (twice (five (p := p/2) (by omega) (by omega)))
    rwa [show 2*(p/2)+1 = p by omega] at e
  rcases show p = 39 ∨ p = 41 by omega with rfl|rfl
  · exact triple (five (p := 13) (by decide) (by decide))
  · exact .inc (twice (twice (four (p := 10) (by decide) (by decide))))

/-- Inclusive lower interval endpoint in P coordinates. -/
def first (n : Nat) : Nat :=
  if n = 0 then 1 else if n < 6 then 2*n
  else (if n%2 = 0 then 23 else 43)*2^((n-6)/2)-1

private theorem first_step {n : Nat} (b : ¬n < 8) : first n = 2*first (n-2)+1 := by
  simp only [first,if_neg (show n ≠ 0 by omega),if_neg (show ¬n < 6 by omega),
    if_neg (show n-2 ≠ 0 by omega),if_neg (show ¬n-2 < 6 by omega)]
  rw [show (n-2)%2 = n%2 by omega,show (n-6)/2 = (n-2-6)/2+1 by omega,Nat.pow_succ]
  have := Nat.two_pow_pos ((n-2-6)/2)
  split <;> omega

private theorem lower (n : Nat) : 2*n ≤ first n ∧ 2^(n/2+1) ≤ first n+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n < 8
    · have z : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have s := ih (n-2) (by omega)
    have eq := first_step b
    rw [show n/2+1 = (n-2)/2+1+1 by omega,Nat.pow_succ]
    omega

private theorem increasing {n : Nat} (k : 6 ≤ n) : first n ≤ first (n+1) := by
  simp only [first,if_neg (show n ≠ 0 by omega),if_neg (show ¬n < 6 by omega),
    if_neg (show n+1 ≠ 0 by omega),if_neg (show ¬n+1 < 6 by omega)]
  by_cases h : n%2 = 0
  · rw [if_pos h,if_neg (show (n+1)%2 ≠ 0 by omega),
      show (n+1-6)/2 = (n-6)/2 by omega]; omega
  · rw [if_neg h,if_pos (show (n+1)%2 = 0 by omega),
      show (n+1-6)/2 = (n-6)/2+1 by omega,Nat.pow_succ]; omega

/-- All shifted counts from n+1 through first n can be built arithmetically. -/
theorem dense {n p} (l : n < p) (h : p ≤ first n) : Product n p := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases a : n = 0
    · subst n
      have : first 0 = 1 := rfl
      rw [show p = 1 by omega]
      exact .unit
    by_cases b : n < 6
    · simp [first,a,b] at h
      exact linear l h
    by_cases c : n = 6
    · subst n; exact six l h
    by_cases d : n = 7
    · subst n; exact seven l h
    by_cases j : p ≤ 2*n
    · exact linear l j
    have eq := first_step (n := n) (by omega)
    have mono := increasing (n := n-2) (by omega)
    rw [show n-2+1 = n-1 by omega] at mono
    by_cases even : p%2 = 0
    · have e := twice (ih (n-1) (by omega) (p := p/2) (by omega) (by omega))
      rwa [show n-1+1 = n by omega,show 2*(p/2) = p by omega] at e
    · have e := Product.inc (twice (ih (n-2) (by omega) (p := p/2) (by omega) (by omega)))
      rwa [show n-2+1+1 = n by omega,show 2*(p/2)+1 = p by omega] at e

/-- Cheap sufficient test even if n is much larger than the bit length of p. -/
theorem binary {n p : Nat} (l : n < p) (h : p.log2 ≤ n/2) : Product n p := by
  have x := (Nat.log2_lt (n := p) (by omega) (k := n/2+1)).mp (by omega)
  have := (lower n).2
  exact dense l (by omega)

end FrontierResearch.Arithmetic
