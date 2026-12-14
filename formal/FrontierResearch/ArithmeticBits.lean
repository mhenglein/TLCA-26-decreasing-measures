import FrontierResearch.ArithmeticQuarter

namespace FrontierResearch.Arithmetic

/-- Read up to three highest set-bit positions of the excess above 2^m.
    A third requires equal sums of paired exponents and no further set bit. -/
def bitsTest (m x : Nat) : Bool :=
  let j := x.log2
  let y := x-2^j
  let l := y.log2
  let z := y-2^l
  x == 2^j || y == 2^l || (z == 2^z.log2 && j+l == m+z.log2)

private theorem top {k a : Nat} (h : a < 2^k) : (2^k+a).log2 = k := by
  have := Nat.two_pow_pos k
  exact (Nat.log2_eq_iff (by omega)).mpr (by rw [Nat.pow_succ]; omega)

private theorem twoBits (m i j : Nat) : bitsTest m (2^i+2^j) = true := by
  have f (k l : Nat) (h : l < k) : bitsTest m (2^k+2^l) = true := by
    have w := Nat.pow_le_pow_right (n := 2) (by omega) h
    have := Nat.two_pow_pos l
    rw [Nat.pow_succ] at w
    simp [bitsTest,top (k := k) (a := 2^l) (by omega)]
  by_cases h : i < j
  · rw [Nat.add_comm]; exact f j i h
  by_cases g : j < i
  · exact f i j g
  rw [show 2^i+2^j = 2^(i+1) by rw [show i=j by omega,Nat.pow_succ]; omega]
  simp [bitsTest]

private theorem threeBits {m i j k : Nat} (a : i < j) (b : i < k)
    (eq : j+k = m+i) : bitsTest m (2^j+2^k+2^i) = true := by
  have f (x y : Nat) (l : i < y) (u : y < x) (e : x+y = m+i) :
      bitsTest m (2^x+2^y+2^i) = true := by
    have w := Nat.pow_le_pow_right (n := 2) (by omega) l
    have z := Nat.pow_le_pow_right (n := 2) (by omega) u
    have := Nat.two_pow_pos i
    rw [Nat.pow_succ] at w z
    rw [Nat.add_assoc]
    simp [bitsTest,top (k := x) (a := 2^y+2^i) (by omega),
      top (k := y) (a := 2^i) (by omega),e]
  by_cases h : j < k
  · rw [Nat.add_comm (2^j) (2^k)]; exact f k j a h (by omega)
  by_cases g : k < j
  · exact f j k b g eq
  rw [show 2^j+2^k = 2^(j+1) by rw [show j=k by omega,Nat.pow_succ]; omega]
  exact twoBits _ _ _

private theorem rectangle {m i j l : Nat} (a : i < j) (b : i < l)
    (e : j+l = m+i) : Shape m (2^m+(2^j+2^l+2^i)) := by
  have z : 2^m+(2^j+2^l+2^i) = (2^(j-i)+1)*(2^l+2^i) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,← Nat.pow_add,← Nat.pow_add,
      show j-i+l = m by omega,Nat.sub_add_cancel (by omega : i ≤ j)]
    omega
  refine .factor (l+1) (j-i-1) (2^l+2^i) (by omega) ?_ (Product.upper (by omega))
  rwa [show j-i-1+1 = j-i by omega]

theorem bits_sound {m x} (h : bitsTest m x = true) : Shape m (2^m+x) := by
  simp only [bitsTest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (e|e)|⟨e,f⟩
  · exact .one x.log2 (by omega)
  · have p := Nat.two_pow_pos (x-2^x.log2).log2
    exact .two x.log2 (x-2^x.log2).log2 (by omega)
  · let y := x-2^x.log2
    let z := y-2^y.log2
    change z = 2^z.log2 at e
    change x.log2+y.log2 = m+z.log2 at f
    have p := Nat.two_pow_pos z.log2
    have hy : y = x-2^x.log2 := rfl
    have hz : z = y-2^y.log2 := rfl
    have r : x < 2^(x.log2+1) := Nat.lt_log2_self
    have s : y < 2^(y.log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at r s
    have w : 2^z.log2 < 2^y.log2 := by omega
    have v : 2^z.log2 < 2^x.log2 := by omega
    have l : z.log2 < y.log2 := by
      apply Classical.byContradiction; intro k
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show y.log2 ≤ z.log2 by omega); omega
    have k : z.log2 < x.log2 := by
      apply Classical.byContradiction; intro k
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show x.log2 ≤ z.log2 by omega); omega
    have q := rectangle k l f
    have eq : 2^x.log2+2^y.log2+2^z.log2 = x := by omega
    rwa [eq] at q


private theorem high {k t q : Nat} (l : 2^(k+t) < (2^(t+1)+1)*q) :
    2^k < 3*q ∧ q ≠ 0 := by
  rw [Nat.pow_add,Nat.pow_succ,Nat.add_mul,Nat.one_mul,
      Nat.mul_right_comm (2^t) 2] at l
  have a : q ≤ 2^t*q := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  by_cases z : q = 0
  · simp [z] at l
  refine ⟨?_,z⟩
  apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
  rw [Nat.mul_assoc,Nat.mul_comm q]; omega

private theorem fromProduct {k q} (p : Product k q) (u : q ≠ 0) :
    Spectrum.test k (q-1) = true := by
  exact product_sound (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ q)])

private theorem largeFactor {k t q : Nat} (w : Product k q)
    (l : 2^(k+t) < (2^(t+1)+1)*q) (h : (2^(t+1)+1)*q ≤ 2*2^(k+t))
    (big : 3 ≤ t) : bitsTest (k+t) ((2^(t+1)+1)*q-2^(k+t)) = true := by
  obtain ⟨_,u⟩ := high l
  obtain ⟨d,⟨_,_,_,ev⟩,len,c⟩ :=
    (Spectrum.test_iff (fun _ => .base) _ _).mp (fromProduct w u)
  have cc : d.cost 0+1 = q := by omega
  have bottom : 15*2^k < 32*q := by
    rw [Nat.pow_add,Nat.pow_succ,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm (2^t) 2] at l
    have a : 8*q ≤ 2^t*q := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (n := 2) (by decide) big)
    apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm q]; omega
  have mid : 2^k ≤ 2*q := by
    by_cases f : k < 5
    · rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega with
        rfl|rfl|rfl|rfl|rfl <;> omega
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
    rw [Nat.add_comm] at e
    rw [e] at bottom ⊢
    simp only [Nat.pow_succ] at bottom ⊢
    by_cases z : q < 16*2^m
    · have := Lower.gap ev m (by omega) (by omega); omega
    omega
  cases k with
  | zero =>
    rw [Nat.pow_succ,Nat.zero_add] at h
    have := Nat.le_mul_of_pos_right (2^t*2+1) (show 0 < q by omega)
    omega
  | succ n =>
    rw [Nat.pow_succ] at mid
    by_cases z : q = 2^n
    · have e : (2^(t+1)+1)*q = 2^(n+1+t)+2^n := by
        rw [z,Nat.add_mul,Nat.one_mul,← Nat.pow_add,show t+1+n=n+1+t by omega]
      rw [e,Nat.add_sub_cancel_left]
      simp [bitsTest]
    obtain ⟨i,o,y⟩ := Upper.band ev n len (by omega)
    have e : (2^(t+1)+1)*q = 2^(n+1+t)+(2^(t+1+i)+2^n+2^i) := by
      rw [show q=2^n+2^i by omega,Nat.add_mul,Nat.one_mul,Nat.mul_add,← Nat.pow_add,
          ← Nat.pow_add,show t+1+n=n+1+t by omega]
      omega
    rw [e] at h ⊢
    rw [Nat.add_sub_cancel_left]
    have b : i < n := by
      by_cases a : i = n
      · rw [a,show t+1+n=n+1+t by omega] at h
        have := Nat.two_pow_pos n; omega
      omega
    exact threeBits (by omega) b (by omega)


private def factorTest (m p t : Nat) : Bool :=
  let c := 2^(t+1)+1
  let q := p/c
  decide (t ≤ m) && (p == c*q) && (quick (m-t) (q-1) == some true)

private theorem factor_sound {m p t : Nat} (h : factorTest m p t = true)
    (lo : 2^m < p) : Shape m p := by
  simp only [factorTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨le,eq⟩,ans⟩ := h
  let q := p/(2^(t+1)+1)
  have l := Nat.sub_add_cancel le
  obtain ⟨b,u⟩ := high (k := m-t) (t := t) (q := q) (by rw [l,← eq]; exact lo)
  have r := (product_iff (m-t) (q-1) (by omega)).mp (quick_sound ans)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at r
  exact .factor (m-t) t q l.symm eq r

private theorem factor_complete {k t q : Nat} (h : Product k q)
    (lo : 2^(k+t) < (2^(t+1)+1)*q) :
    factorTest (k+t) ((2^(t+1)+1)*q) t = true := by
  obtain ⟨b,u⟩ := high lo
  have y := fromProduct h u
  have z : quick k (q-1) = some true := by
    cases g : quick k (q-1) with
    | some v => rw [← quick_sound g,y]
    | none =>
      obtain ⟨s,_,_,c⟩ := residual g
      rw [show k = k-4+4 by omega] at b
      simp only [Nat.pow_succ] at b
      omega
  simp [factorTest,Nat.mul_div_cancel_left q (Nat.succ_pos _),z]

/-- At most three leading bits of the excess and three fixed divisors of P.
    The quotient tests use only the two bands and the upper half. -/
def quarterTest (m w : Nat) : Bool :=
  bitsTest m (w+1-2^m) || factorTest m (w+1) 0 ||
    factorTest m (w+1) 1 || factorTest m (w+1) 2

theorem quarter_test (m w : Nat) (size : 2 ≤ m) (lo : 2^m < w+1) (hi : w+1 ≤ 2*2^m) :
    quarterTest m w = Spectrum.test (m+2) w := by
  apply Bool.eq_iff_iff.mpr
  simp only [quarterTest,Bool.or_eq_true,quarter_iff m w size lo hi]
  constructor
  · rintro (((h|h)|h)|h)
    · have z := bits_sound h
      rwa [Nat.add_sub_of_le (by omega : 2^m ≤ w+1)] at z
    all_goals exact factor_sound h lo
  · intro h
    cases h with
    | one i e =>
      left; left; left
      rw [e,Nat.add_sub_cancel_left]; simp [bitsTest]
    | two i j e =>
      left; left; left
      rw [e,Nat.add_assoc,Nat.add_sub_cancel_left]; exact twoBits _ _ _
    | factor k t q l e a =>
      rw [l,e] at lo hi ⊢
      by_cases b : 3 ≤ t
      · exact .inl (.inl (.inl (largeFactor a lo hi b)))
      have z := factor_complete a lo
      rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl|rfl|rfl
      · exact .inl (.inl (.inr z))
      · exact .inl (.inr z)
      · exact .inr z

end FrontierResearch.Arithmetic
