import FrontierResearch.ArithmeticSeven
import FrontierResearch.ArithmeticAffine

namespace FrontierResearch.Arithmetic

private theorem cap {t s d} (h : Eval t s d) : d.cost 0+1 ≤ 2^d.len := by
  have e := (Tr.envelope h.good 0).2
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at e; omega

private theorem pow {i j : Nat} (h : i ≤ j) : 2^i ≤ 2^j :=
  Nat.pow_le_pow_right (by omega) h

private theorem gap {t s d} (h : Eval t s d) (u : 2*(d.cost 0+1) < 2^d.len) :
    32*(d.cost 0+1) ≤ 15*2^d.len := by
  by_cases a : d.len < 5
  · rcases show d.len = 0 ∨ d.len = 1 ∨ d.len = 2 ∨ d.len = 3 ∨ d.len = 4 by omega
      with z|z|z|z|z <;> rw [z] at u ⊢ <;> omega
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show 5 ≤ d.len by omega)
  rw [Nat.add_comm] at e
  simp only [e,Nat.pow_succ] at u ⊢
  have := Lower.gap h _ e (by omega); omega

private theorem spacing (i j : Nat) : 2^i = 2^j ∨ 2*2^i ≤ 2^j ∨ 2*2^j ≤ 2^i := by
  by_cases a : i < j
  · have b := pow a; rw [Nat.pow_succ] at b; omega
  by_cases b : j < i
  · have g := pow b; rw [Nat.pow_succ] at g; omega
  rw [show i = j by omega]; exact .inl rfl

private theorem nearOne {a t s} (ha : Eval t s a) (size : 7 ≤ a.len)
    (lo : 63*2^a.len < 64*(3*(a.cost 0+1))) (hi : 3*(a.cost 0+1) < 2^a.len) :
    256*(a.cost 0+1) = 85*2^a.len := by
  obtain ⟨m,l⟩ := Nat.exists_eq_add_of_le (show 4 ≤ a.len by omega)
  rw [Nat.add_comm] at l
  simp only [l,Nat.pow_succ] at lo hi ⊢
  obtain ⟨i,e⟩ := five_band ha m l (by omega) (by omega)
  have x := spacing (i+2) m
  have y := spacing (i+4) m
  simp only [Nat.pow_succ] at x y; omega

private theorem nearTwo {a t s} (ha : Eval t s a) (size : 6 ≤ a.len)
    (lo : 63*2^a.len < 32*(5*(a.cost 0+1))) (hi : 5*(a.cost 0+1) < 2*2^a.len) :
    128*(a.cost 0+1) = 51*2^a.len := by
  obtain ⟨m,l⟩ := Nat.exists_eq_add_of_le (show 3 ≤ a.len by omega)
  rw [Nat.add_comm] at l
  simp only [l,Nat.pow_succ] at lo hi ⊢
  obtain ⟨i,e⟩ := band ha m l (by omega) (by omega)
  have x := spacing (i+2) m
  have y := spacing (i+4) m
  simp only [Nat.pow_succ] at x y; omega

private theorem steps {d t s} (h : Eval t s d) :
    16*(d.cost 0+1) ≤ 9*2^d.len ∨ 8*(d.cost 0+1) = 5*2^d.len ∨
    4*(d.cost 0+1) = 3*2^d.len ∨ d.cost 0+1 = 2^d.len := by
  by_cases l : 16*(d.cost 0+1) ≤ 9*2^d.len
  · exact .inl l
  have := cap h
  cases e : d.len with
  | zero => rw [e] at this; omega
  | succ k =>
    rw [e] at l this
    rw [Nat.pow_succ] at l this ⊢
    obtain ⟨i,_,p⟩ := Upper.band h k e (by omega)
    have x := spacing i k
    have y := spacing (i+1) k
    have z := spacing (i+2) k
    simp only [Nat.pow_succ] at y z; omega

private theorem nearThree {b u s r a} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (l : r.len = a.len+3) (size : 5 ≤ a.len)
    (lo : 63*2^a.len < 16*(r.cost 0+a.cost 0+2))
    (hi : r.cost 0+a.cost 0+2 < 4*2^a.len) : False := by
  have ca := cap ha
  have bounds := steps ha
  by_cases w : r.cost 0+1 ≤ 3*2^a.len
  · obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a.len by omega)
    rw [Nat.add_comm] at e
    rw [e,Nat.pow_succ] at lo ca w hi bounds
    obtain ⟨i,p⟩ := five_band hr m (by omega) (by omega) (by omega)
    have x := spacing i m
    have y := spacing (i+2) m
    simp only [Nat.pow_succ] at y; omega
  have h : r.cost 0+1 ≠ 3*2^a.len+2^a.len/2 := by
    intro q
    have e := pow (show 1 ≤ a.len by omega)
    obtain ⟨m,f⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a.len by omega)
    rw [Nat.add_comm] at f
    have even : 2^a.len = 2*2^m := by rw [f,Nat.pow_succ]; omega
    have := seven_used hr ha bit (by simp only [l,Nat.pow_succ]; omega)
    omega
  have g : 4*(r.cost 0+1) ≠ 15*2^a.len := by
    intro q
    have := mid_used hr ha bit (c := 15) (.inl rfl) (by simp only [l,Nat.pow_succ]; omega)
    omega
  obtain ⟨i,p⟩ := band hr _ l (by omega) (by omega)
  have x := spacing i a.len
  have y := spacing (i+1) a.len
  have z := spacing (i+2) a.len
  have t := spacing (i+3) a.len
  simp only [Nat.pow_succ] at y z t
  rcases p with p|p <;> omega

private theorem far {b u s r a} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (l : a.len+4 ≤ r.len)
    (lo : 63*2^r.len < 128*(r.cost 0+a.cost 0+2))
    (hi : 2*(r.cost 0+a.cost 0+2) < 2^r.len) :
    512*(r.cost 0+a.cost 0+2) = 255*2^r.len := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show 4 ≤ r.len by omega)
  rw [Nat.add_comm] at e
  have ca := cap ha
  have u := pow (show a.len ≤ m by omega)
  simp only [e,Nat.pow_succ] at lo hi ⊢
  obtain ⟨i,p⟩ := band hr (m+1) (by omega) (by rw [Nat.pow_succ]; omega)
    (by rw [Nat.pow_succ]; omega)
  have w : r.cost 0+1 = 7*2^m ∨ 2*(r.cost 0+1) = 15*2^m := by
    have x := spacing i m
    have y := spacing (i+1) m
    have z := spacing (i+2) m
    simp only [Nat.pow_succ] at p y z; omega
  have bnd := ha.isolated
  unfold Tr.Isolated at bnd
  by_cases z : a.len = m
  · rw [z] at bnd
    rcases w with f|f
    · omega
    have v := mid_used hr ha bit (c := 15) (.inl rfl) (by simp only [e,Nat.pow_succ]; omega)
    have g := gap ha (by rw [z]; omega)
    rw [z] at v g; omega
  have y := pow (show a.len+1 ≤ m by omega)
  rw [Nat.pow_succ] at y
  by_cases f : a.len+1 = m
  · have x := congrArg (fun j => 2^j) f
    simp only [Nat.pow_succ] at x; omega
  have := pow (show a.len+2 ≤ m by omega)
  simp only [Nat.pow_succ] at this; omega


private theorem highPart {d t s n p} (h : Eval t s d) (size : 9 ≤ n)
    (l : d.len ≤ n-1) (lower : d.cost 0+1 ≤ p) (two : d.len = n-1 → p ≤ d.cost 0+3)
    (four : d.len = n-2 → p ≤ d.cost 0+5)
    (lo : 63*2^n < 256*p) (hi : 4*p < 2^n) : d.len ≤ n-3 := by
  have s := pow size
  by_cases a : d.len = n-1
  · have e : 2^n = 2*2^d.len := by rw [show n=d.len+1 by omega,Nat.pow_succ]; omega
    have := gap h (by omega)
    have := two a; omega
  by_cases b : d.len = n-2
  · have e : 2^n = 4*2^d.len := by rw [show n=d.len+2 by omega,Nat.pow_succ,Nat.pow_succ]; omega
    have x := h.isolated
    unfold Tr.Isolated at x
    have := four b; omega
  omega

private theorem separate {t s d u v a n p} (h : Eval t s d) (g : Eval u v a)
    (size : 9 ≤ n) (x : d.len < n) (y : a.len < n) (l : d.len+a.len ≤ n)
    (c : d.cost 0+1 ≤ p) (q : a.cost 0+1 ≤ p) (u : p ≤ d.cost 0+a.cost 0+2)
    (lo : 63*2^n < 256*p) (hi : 4*p < 2^n) : False := by
  have ca := cap g
  have cd := cap h
  have b := highPart h size (by omega) c
    (fun _ => by have := pow (show a.len ≤ 1 by omega); omega)
    (fun _ => by have := pow (show a.len ≤ 2 by omega); omega) lo hi
  have z := highPart g size (by omega) q
    (fun _ => by have := pow (show d.len ≤ 1 by omega); omega)
    (fun _ => by have := pow (show d.len ≤ 2 by omega); omega) lo hi
  have i := pow (show d.len+3 ≤ n by omega)
  have j := pow (show a.len+3 ≤ n by omega)
  have k : 2^(d.len+4) ≤ 2^n ∨ 2^(a.len+4) ≤ 2^n := by
    by_cases m : d.len+4 ≤ n
    · exact .inl (pow m)
    exact .inr (pow (by omega))
  simp only [Nat.pow_succ] at i j k; omega

private theorem used {b u s r a} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (size : 8 ≤ r.len) (diff : a.len < r.len)
    (lo : 63*2^r.len < 128*(r.cost 0+a.cost 0+2))
    (hi : 2*(r.cost 0+a.cost 0+2) < 2^r.len) :
    512*(r.cost 0+a.cost 0+2) = 255*2^r.len := by
  by_cases j : r.len = a.len+1
  · rw [j,Nat.pow_succ] at lo hi ⊢
    rcases one_step hr ha bit j with z|z
    · have := pow (show 7 ≤ a.len by omega)
      have := gap ha (by omega); omega
    have := nearOne ha (by omega) (by omega) (by omega); omega
  by_cases j : r.len = a.len+2
  · simp only [j,Nat.pow_succ] at lo hi ⊢
    have := two_near hr ha bit j (by omega) (by omega) (by omega)
    have := nearTwo ha (by omega) (by omega) (by omega); omega
  by_cases j : r.len = a.len+3
  · simp only [j,Nat.pow_succ] at lo hi
    exact False.elim (nearThree hr ha bit j (by omega) (by omega) (by omega))
  exact far hr ha bit (by omega) lo hi

private theorem size {n p : Nat} (lo : 63*2^n < 256*p) (hi : 4*p < 2^n) : 9 ≤ n := by
  by_cases a : n ≤ 8
  · rcases show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 by omega
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  omega

/-- Just below one quarter there is only one possible ratio. -/
theorem below {t s d} (h : Eval t s d) :
    63*2^d.len < 256*(d.cost 0+1) → 4*(d.cost 0+1) < 2^d.len →
    1024*(d.cost 0+1) = 255*2^d.len := by
  induction h with
  | var => simp [Tr.len,Tr.cost]
  | app _ ih | lam _ ih => exact ih
  | @cons i u s a d ha hd ia id =>
    intro lo hi
    have n := size lo hi
    simp [Tr.len,Tr.cost] at lo hi n ⊢
    by_cases z : a.len = 0
    · have := cap ha; rw [z] at this
      rw [z,Nat.zero_add] at lo hi ⊢
      have := id (by omega) (by omega); omega
    by_cases z : d.len = 0
    · have := cap hd; rw [z] at this
      simp only [z,Nat.add_zero] at lo hi ⊢
      have := ia (by omega) (by omega); omega
    exact False.elim (separate ha hd n (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) lo hi)
  | @cut b u s r a hr ha ir _ =>
    intro lo hi
    have n := size lo hi
    cases bit : occurs 0 b with
    | false =>
      simp [Tr.len,Tr.cost,bit] at lo hi n
      exact False.elim (separate hr ha n (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) lo hi)
    | true =>
      simp [Tr.len,Tr.cost,bit,Nat.add_comm 1 r.len,Nat.pow_succ] at lo hi n ⊢
      have := (argument_le syntaxLaws.toLaws hr ha bit).1
      by_cases z : a.len = r.len
      · have := price_used hr ha bit z 0
        have := ir (by omega) (by omega); omega
      have := used hr ha bit (by omega) (by omega) (by omega) (by omega)
      omega


private theorem at63 {n p : Nat} (e : 256*p = 63*2^n) : Product n p := by
  have s : 8 ≤ n := by
    by_cases a : n < 8
    · rcases show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 by omega
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le s
  have z : Product 8 63 := (Product.inc (.inc .unit)).mul
    (dense (n := 6) (p := 21) (by decide) (by decide))
  rw [Nat.pow_add] at e
  rw [show p = 63*2^m by omega]
  exact z.mul (powers m)

private theorem at255 {n p : Nat} (e : 1024*p = 255*2^n) : Product n p := by
  have s : 10 ≤ n := by
    by_cases a : n < 10
    · rcases show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9
        by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le s
  have z : Product 10 255 := ((Product.inc (.inc .unit)).mul (powers 2).inc).mul (powers 4).inc
  rw [Nat.pow_add] at e
  rw [show p = 255*2^m by omega]
  exact z.mul (powers m)

theorem below_product {n w} (yes : Spectrum.test n w = true)
    (lo : 63*2^n ≤ 256*(w+1)) (hi : 4*(w+1) < 2^n) :
    256*(w+1) = 63*2^n ∨ 1024*(w+1) = 255*2^n := by
  by_cases q : 256*(w+1) = 63*2^n
  · exact .inl q
  obtain ⟨d,⟨_,_,_,e⟩,l,c⟩ := (Spectrum.test_iff (fun _ => .base) _ _).mp yes
  right
  rw [← l,← c] at hi lo q ⊢
  exact below e (by omega) hi

theorem below_build {n p : Nat} (h : 256*p = 63*2^n ∨ 1024*p = 255*2^n) :
    Product n p := h.elim at63 at255

theorem below_iff (n w : Nat) (lo : 63*2^n ≤ 256*(w+1)) (hi : 4*(w+1) < 2^n) :
    Spectrum.test n w = true ↔ 256*(w+1) = 63*2^n ∨ 1024*(w+1) = 255*2^n :=
  ⟨fun h => below_product h lo hi,fun h => product_sound (below_build h)⟩

end FrontierResearch.Arithmetic
