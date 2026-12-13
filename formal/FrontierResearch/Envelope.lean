import FrontierResearch.Support

namespace FrontierResearch.Tr

def Good : Tr → Prop
  | .zero => True
  | .pair a d => a.Good ∧ d.Good
  | .cut used r a => r.Good ∧ a.Good ∧ (used = true → a.len ≤ r.len)

def bound (k n : Nat) := min k n + (2 ^ (n - k) - 1)

theorem increment (k n : Nat) : bound k (n+1) = bound k n + 2^(n-k) := by
  by_cases h : n < k
  · simp [bound,Nat.min_eq_right (Nat.le_of_lt h),Nat.min_eq_right h,
      Nat.sub_eq_zero_of_le (Nat.le_of_lt h),Nat.sub_eq_zero_of_le h]
  · have h1 : k ≤ n := by omega
    have h2 : k ≤ n+1 := by omega
    have p : 1 ≤ 2^(n-k) := Nat.one_le_pow _ _ (by decide)
    simp only [bound,Nat.min_eq_left h1,Nat.min_eq_left h2,
      show n+1-k = n-k+1 by omega,Nat.pow_succ]
    omega

theorem superadd (k n m) : bound k n + bound k m ≤ bound k (n+m) := by
  induction m with
  | zero => simp [bound]
  | succ m ih =>
    change bound k n + bound k (m+1) ≤ bound k (n+m+1)
    rw [increment k m,increment k (n+m)]
    have h : 2^(m-k) ≤ 2^(n+m-k) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem advance (k n) : bound (k+1) (1+n) = 1 + bound k n := by
  unfold bound
  rw [show 1+n-(k+1)=n-k by omega]
  omega

theorem envelope {d : Tr} (h : d.Good) (k : Nat) :
    d.len ≤ d.cost k ∧ d.cost k ≤ bound k d.len := by
  induction d generalizing k with
  | zero => simp [len,cost,bound]
  | pair a d ia id =>
    have ha := ia h.1 k
    have hd := id h.2 k
    have hs := superadd k a.len d.len
    simp only [len,cost]; omega
  | cut used r a ir ia =>
    obtain ⟨hr,ha,hu⟩ := h
    cases k with
    | zero =>
      have rr := ir hr 0
      have aa := ia ha 0
      cases used with
      | false =>
        have hs := superadd 0 r.len a.len
        have h1 := increment 0 (r.len+a.len)
        have hp : 1 ≤ 2^(r.len+a.len-0) := Nat.one_le_pow _ _ (by omega)
        simp [len,cost]
        rw [show 1 + r.len + a.len = r.len+a.len+1 by omega]
        omega
      | true =>
        have hle := hu rfl
        have he : 2^a.len ≤ 2^r.len := Nat.pow_le_pow_right (by omega) hle
        have hp : 1 ≤ 2^r.len := Nat.one_le_pow _ _ (by omega)
        simp [len,cost,bound] at rr aa ⊢
        rw [show 1+r.len = r.len+1 by omega,Nat.pow_succ]
        omega
    | succ k =>
      have rr := ir hr k
      have aa := ia ha k
      cases used with
      | false =>
        have hs := superadd k r.len a.len
        simp [len,cost,Nat.add_assoc,advance]
        omega
      | true => simp [len,cost,advance]; omega

end FrontierResearch.Tr
