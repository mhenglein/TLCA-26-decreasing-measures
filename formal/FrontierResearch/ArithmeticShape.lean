import FrontierResearch.ArithmeticTest

namespace FrontierResearch.Arithmetic

/-- In the second quarter at length m+2, subtract 2^m and look for
    one or two bits, or divide the original P by 2^(t+1)+1. -/
inductive Shape (m p : Nat) : Prop where
  | one (i : Nat) : p = 2^m+2^i → Shape m p
  | two (i j : Nat) : p = 2^m+2^i+2^j → Shape m p
  | factor (k t q : Nat) : m = k+t → p = (2^(t+1)+1)*q → Product k q → Shape m p

theorem Shape.double {m p} (h : Shape m p) : Shape (m+1) (p*2) := by
  cases h with
  | one i e => exact .one (i+1) (by simp only [Nat.pow_succ]; omega)
  | two i j e => exact .two (i+1) (j+1) (by simp only [Nat.pow_succ]; omega)
  | factor k t q l c w =>
    exact .factor (k+1) t (q*2) (by omega) (by rw [c,Nat.mul_assoc]) (w.mul (.inc .unit))

theorem Product.upper {i j : Nat} (l : j ≤ i) : Product (i+1) (2^i+2^j) := by
  have h := (powers (i-j)).inc.mul (powers j)
  rwa [Nat.add_mul,Nat.one_mul,← Nat.pow_add,Nat.sub_add_cancel l,
    show i-j+1+j=i+1 by omega] at h

private theorem pair {m i j : Nat} (hi : i ≤ m) (hj : j ≤ i) :
    Product (m+2) (2^m+2^i+2^j) := by
  have z := (Product.upper (i := m-j) (j := i-j) (by omega)).inc.mul (powers j)
  rwa [Nat.add_mul,Nat.add_mul,Nat.one_mul,← Nat.pow_add,← Nat.pow_add,
    Nat.sub_add_cancel (show j ≤ m by omega),Nat.sub_add_cancel hj,
    show m-j+1+1=m+2-j by omega,show m+2-j+j=m+2 by omega] at z

theorem Shape.product {m p} (h : Shape m p) (size : 2 ≤ m) (hi : p ≤ 2*2^m) :
    Product (m+2) p := by
  have powLe : ∀ {i}, 2^i ≤ 2^m → i ≤ m :=
    fun {_} g => (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp g
  cases h with
  | one i e =>
    cases i with
    | zero =>
      have four : Product 3 4 := .inc (.inc (.inc .unit))
      have y := (four.mul (powers (m-2))).inc
      have eq : 4*2^(m-2) = 2^m := by
        conv => rhs; rw [← Nat.sub_add_cancel size,Nat.pow_succ,Nat.pow_succ]
        omega
      rw [show 3+(m-2)+1 = m+2 by omega,eq] at y
      exact e.symm ▸ y
    | succ i =>
      rw [Nat.pow_succ] at e
      have g := pair (i := i) (m := m) (powLe (by omega)) (Nat.le_refl _)
      rwa [show 2^m+2^i+2^i = p by omega] at g
  | two i j e =>
    have pi := Nat.two_pow_pos i
    have pj := Nat.two_pow_pos j
    have ti : i ≤ m := powLe (by omega)
    have tj : j ≤ m := powLe (by omega)
    by_cases v : j ≤ i
    · rw [e]; exact pair ti v
    have z := pair (i := j) (j := i) (m := m) tj (by omega)
    rwa [show 2^m+2^j+2^i = p by omega] at z
  | factor k t q l c w =>
    have z := (powers (t+1)).inc.mul w
    rwa [show t+1+1+k = m+2 by omega,← c] at z

theorem product_high {d t s} (e : Eval t s d) (hi : 5*2^d.len < 16*(d.cost 0+1)) :
    Product d.len (d.cost 0+1) := by
  by_cases x : 2^d.len < 2*(d.cost 0+1)
  · cases l : d.len with
    | zero =>
      have c := (Tr.envelope e.good 0).2
      simp [Tr.bound,l] at c
      rw [c]; exact .unit
    | succ k =>
      rw [l,Nat.pow_succ] at x
      obtain ⟨i,le,z⟩ := Upper.band e k l (by omega)
      rw [z]
      exact Product.upper le
  have l := (Tr.envelope e.good 0).1
  by_cases y : d.len < 3
  · rcases (show d.len = 0 ∨ d.len = 1 ∨ d.len = 2 by omega) with g|g|g <;>
      rw [g] at x l <;> omega
  by_cases z : 3*2^d.len < 8*(d.cost 0+1)
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 3 ≤ d.len by omega)
    rw [Nat.add_comm] at hm
    simp only [hm,Nat.pow_succ] at z x
    rw [hm]
    exact product_band (band e m hm (by omega) (by omega)) (by omega)
  have k : 4 ≤ d.len := by
    by_cases a : d.len = 3
    · rw [a] at l z; omega
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le k
  rw [Nat.add_comm] at hm
  simp only [hm,Nat.pow_succ] at z hi
  rw [hm]
  exact product_five (five_band e m hm (by omega) (by omega)) (by omega)

theorem Shape.small {m p} (lo : 2^m < p) (hi : p ≤ 2^m+3) : Shape m p := by
  by_cases h : p = 2^m+1
  · exact .one 0 h
  by_cases j : p = 2^m+2
  · exact .one 1 j
  exact .two 1 0 (by omega)

theorem Shape.plus {m p i c : Nat} (e : p = 2^m+2^i+c) (l : 0 < c) (u : c ≤ 2) :
    Shape m p := by
  by_cases h : c = 1
  · exact .two i 0 (by omega)
  exact .two i 1 (by omega)

/-- Adding one to an upper price, or to the midpoint. -/
theorem Shape.increment {m p d t s} (h : Eval t s d) (l : d.len = m+1)
    (e : p = d.cost 0+2) (lo : 2^m < p) : Shape m p := by
  by_cases z : d.cost 0+1 ≤ 2^m
  · exact .one 0 (by omega)
  obtain ⟨i,_,q⟩ := Upper.band h m l (by omega)
  exact .two i 0 (by omega)

-- A share of at least half gives at most two powers.
theorem Shape.half {m p d t s} (h : Eval t s d) (lo : 2^d.len ≤ 2*(d.cost 0+1))
    (v : p = 2^m+(d.cost 0+1)) : Shape m p := by
  have b := (Tr.envelope h.good 0).2
  cases l : d.len with
  | zero =>
    simp [Tr.bound,l] at b
    exact .one 0 (by omega)
  | succ k =>
    rw [l,Nat.pow_succ] at lo
    by_cases z : d.cost 0+1 = 2^k
    · exact .one k (by omega)
    obtain ⟨i,_,q⟩ := Upper.band h k l (by omega)
    exact .two k i (by omega)

end FrontierResearch.Arithmetic
