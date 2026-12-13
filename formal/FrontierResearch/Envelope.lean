import FrontierResearch.Support

namespace FrontierResearch

namespace Tr

def Good : Tr → Prop
  | .zero => True
  | .pair a d => a.Good ∧ d.Good
  | .cut used r a => r.Good ∧ a.Good ∧ (used = true → a.len ≤ r.len)

def bound (k n : Nat) := min k n + (2 ^ (n - k) - 1)

private theorem bound_le {k n : Nat} (h : n ≤ k) : bound k n = n := by
  simp [bound, Nat.min_eq_right h, Nat.sub_eq_zero_of_le h]

private theorem bound_ge {k n : Nat} (h : k ≤ n) :
    bound k n = k + (2 ^ (n - k) - 1) := by
  simp [bound, Nat.min_eq_left h]

private theorem pow_two_ge_succ (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

private theorem add_le_mul_add_one {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a + b ≤ a * b + 1 := by
  have ea : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have eb : b - 1 + 1 = b := Nat.sub_add_cancel hb
  rw [← ea, ← eb]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

private theorem add_pow_le_pow_add (a b : Nat) :
    a + 2 ^ b ≤ 2 ^ (a + b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show Nat.succ a + b = (a + b) + 1 by omega, Nat.pow_succ]
    have hp : 1 ≤ 2 ^ (a + b) := Nat.one_le_pow _ _ (by omega)
    omega

private theorem three_pow_sum (k p q : Nat) :
    k + 2 ^ p + 2 ^ q ≤ 2 ^ (k + p + q) + 1 := by
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add]
    have hp : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
    have hq : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by omega)
    rw [Nat.pow_add]
    exact add_le_mul_add_one hp hq
  | succ k ih =>
    rw [show Nat.succ k + p + q = (k + p + q) + 1 by omega, Nat.pow_succ]
    have hp : 1 ≤ 2 ^ (k + p + q) := Nat.one_le_pow _ _ (by omega)
    omega

private theorem len_le_bound (k n : Nat) : n ≤ bound k n := by
  by_cases h : n ≤ k
  · rw [bound_le h]
    exact Nat.le_refl _
  · have hk : k ≤ n := by omega
    rw [bound_ge hk]
    have hp := pow_two_ge_succ (n - k)
    have hn := Nat.sub_add_cancel hk
    omega

private theorem bound_pair (k n m : Nat) :
    bound k n + bound k m ≤ bound k (n + m) := by
  by_cases hn : n ≤ k
  · by_cases hm : m ≤ k
    · by_cases hnm : n + m ≤ k
      · rw [bound_le hn, bound_le hm, bound_le hnm]
        omega
      · have hknm : k ≤ n + m := by omega
        rw [bound_le hn, bound_le hm, bound_ge hknm]
        have hp := pow_two_ge_succ (n + m - k)
        have hs : 2 ^ (n + m - k) - 1 + 1 = 2 ^ (n + m - k) :=
          Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
        have hnk' : k + (n + m - k) = n + m := by omega
        omega
    · have hmk : k ≤ m := by omega
      have hsum : k ≤ n + m := by omega
      rw [bound_le hn, bound_ge hmk, bound_ge hsum]
      have hp := add_pow_le_pow_add n (m - k)
      have hn' : n + (m - k) = n + m - k := by omega
      rw [hn'] at hp
      have hm' : k + (m - k) = m := by omega
      have hs' : k + (n + m - k) = n + m := by omega
      have hc : 2 ^ (m - k) - 1 + 1 = 2 ^ (m - k) :=
        Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
      have hs : 2 ^ (n + m - k) - 1 + 1 = 2 ^ (n + m - k) :=
        Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
      omega
  · have hnk : k ≤ n := by omega
    by_cases hm : m ≤ k
    · have hsum : k ≤ n + m := by omega
      rw [bound_ge hnk, bound_le hm, bound_ge hsum]
      have hp := add_pow_le_pow_add m (n - k)
      have hm' : m + (n - k) = n + m - k := by omega
      rw [hm'] at hp
      have hn' : k + (n - k) = n := by omega
      have hs' : k + (n + m - k) = n + m := by omega
      have hc : 2 ^ (n - k) - 1 + 1 = 2 ^ (n - k) :=
        Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
      have hs : 2 ^ (n + m - k) - 1 + 1 = 2 ^ (n + m - k) :=
        Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
      omega
    · have hmk : k ≤ m := by omega
      have hsum : k ≤ n + m := by omega
      rw [bound_ge hnk, bound_ge hmk, bound_ge hsum]
      have hp := three_pow_sum k (n - k) (m - k)
      have hn' : k + (n - k) + (m - k) = n + m - k := by omega
      rw [hn'] at hp
      have hn'' : k + (n - k) = n := by omega
      have hm'' : k + (m - k) = m := by omega
      have hs' : k + (n + m - k) = n + m := by omega
      have hp' : 2 ^ (n - k) - 1 + 1 = 2 ^ (n - k) :=
        Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
      have hq' : 2 ^ (m - k) - 1 + 1 = 2 ^ (m - k) :=
        Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
      have hs : 2 ^ (n + m - k) - 1 + 1 = 2 ^ (n + m - k) :=
        Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
      omega

private theorem bound_shift (k n : Nat) :
    1 + bound k n ≤ bound (k + 1) (n + 1) := by
  cases k with
  | zero =>
    have hp : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
    simp [bound]
  | succ k =>
    by_cases h : n ≤ k + 1
    · rw [bound_le h, bound_le (by omega)]
      omega
    · have hk : k + 1 ≤ n := by omega
      rw [bound_ge hk, bound_ge (by omega)]
      have : n + 1 - (k + 2) = n - (k + 1) := by omega
      rw [this]
      omega

private theorem bound_shift_strict (k n : Nat) :
    1 + bound k n ≤ bound (k + 1) (n + 1) := bound_shift k n

private theorem bound_zero_shift (n : Nat) :
    1 + bound 0 n ≤ bound 0 (n + 1) := by
  have hp : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
  simp [bound, Nat.pow_succ]
  omega

private theorem bound_cut_false (k n m : Nat) :
    1 + bound (k - 1) n + bound (k - 1) m ≤ bound k (1 + n + m) := by
  have hp := bound_pair (k - 1) n m
  by_cases hk : k = 0
  · subst k
    have hs := bound_zero_shift (n + m)
    simp only [Nat.zero_sub] at hp
    have hs' : 1 + bound 0 (n + m) ≤ bound 0 (1 + n + m) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
    simp only [Nat.zero_sub] at hp ⊢
    omega
  · have hk' : 1 ≤ k := by omega
    have hs := bound_shift (k - 1) (n + m)
    have hs' : 1 + bound (k - 1) (n + m) ≤ bound k (1 + n + m) := by
      rw [show k - 1 + 1 = k by omega,
        show n + m + 1 = 1 + n + m by omega] at hs
      exact hs
    omega

private theorem bound_cut_used_zero {n m : Nat} (hm : m ≤ n) :
    1 + bound 0 n + bound 0 m ≤ bound 0 (1 + n) := by
  have hp : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hm
  have hn : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
  have hpow : 2 ^ (1 + n) = 2 * 2 ^ n := by
    rw [show 1 + n = n + 1 by omega, Nat.pow_succ]
    exact Nat.mul_comm _ _
  have hns : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hn
  have hms : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel
    (Nat.one_le_pow _ _ (by omega))
  have hps : 2 ^ (1 + n) - 1 + 1 = 2 ^ (1 + n) := Nat.sub_add_cancel
    (Nat.one_le_pow _ _ (by omega))
  simp [bound, Nat.pow_succ]
  omega

theorem envelope {d : Tr} (h : d.Good) (k : Nat) :
    d.len ≤ d.cost k ∧ d.cost k ≤ bound k d.len := by
  induction d generalizing k with
  | zero => simp [len, cost, bound]
  | pair a d ia id =>
    rcases h with ⟨ha, hd⟩
    have la := ia ha k
    have ld := id hd k
    constructor
    · simp only [len, cost]
      omega
    · have hu := bound_pair k a.len d.len
      simp only [len, cost]
      omega
  | cut used r a ir ia =>
    rcases h with ⟨hr, ha, hu⟩
    have rr := ir hr (k := k - 1)
    have aa := ia ha (k := k - 1)
    constructor
    · simp only [len, cost]
      cases used <;> simp <;> omega
    · cases used with
      | false =>
        have hh := bound_cut_false k r.len a.len
        simp [len, cost] at hh ⊢
        omega
      | true =>
        cases k with
        | zero =>
          have hm : a.len ≤ r.len := hu rfl
          have hh := bound_cut_used_zero hm
          have hb := rr.2
          have hc := aa.2
          simp only [Nat.zero_sub] at hb hc ⊢
          simp [len, cost] at hh ⊢
          omega
        | succ k =>
          have hh := bound_shift k r.len
          have hb : r.cost k ≤ bound k r.len := by simpa using rr.2
          have hh' : 1 + bound k r.len ≤ bound (k + 1) (1 + r.len) := by
            simpa [Nat.add_comm] using hh
          simp [len, cost] at hh' ⊢
          omega

end Tr
end FrontierResearch
