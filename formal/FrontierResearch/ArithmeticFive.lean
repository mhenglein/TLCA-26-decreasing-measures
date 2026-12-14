import FrontierResearch.Arithmetic
import FrontierResearch.ArithmeticTwo

namespace FrontierResearch.Arithmetic

/-- At length m+4, the interval just above 5·2^m has two families. -/
def Five (m p : Nat) := ∃ i : Nat, p = 5*2^m+2^i ∨ p = 5*2^m+5*2^i

private theorem cap {t s d} (h : Eval t s d) : d.cost 0+1 ≤ 2^d.len := by
  have e := (Tr.envelope h.good 0).2
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at e; omega

private theorem pow {i j : Nat} (h : i ≤ j) : 2^i ≤ 2^j :=
  Nat.pow_le_pow_right (by omega) h

private theorem spacing (i j : Nat) : 2^i = 2^j ∨ 2*2^i ≤ 2^j ∨ 2*2^j ≤ 2^i := by
  by_cases a : i < j
  · have b := pow a
    rw [Nat.pow_succ] at b; omega
  by_cases a' : j < i
  · have b := pow a'
    rw [Nat.pow_succ] at b; omega
  rw [show i = j by omega]; exact .inl rfl

private theorem step {t s d m} (h : Eval t s d) (l : d.len = m+3)
    (lo : 5*2^m < d.cost 0+2) (hi : d.cost 0+2 ≤ 6*2^m) : Five m (d.cost 0+2) := by
  obtain ⟨i,_,e⟩ := Upper.band h (m+2) l (by
    have := Nat.two_pow_pos m; rw [Nat.pow_succ,Nat.pow_succ]; omega)
  rw [Nat.pow_succ,Nat.pow_succ] at e
  have := spacing i m
  exact ⟨0,.inl (by rw [Nat.pow_zero]; omega)⟩

private theorem splitCase {t s u v d e m p} (h : Eval t s d) (g : Eval u v e)
    (k : 2 ≤ m) (x : d.len ≤ m+3) (y : e.len ≤ m+3) (l : d.len+e.len ≤ m+4)
    (c : p ≤ d.cost 0+e.cost 0+2)
    (dx : d.len = m+3 → p = d.cost 0+2) (ey : e.len = m+3 → p = e.cost 0+2)
    (lo : 5*2^m < p) (hi : p ≤ 6*2^m) : Five m p := by
  by_cases a : d.len = m+3
  · rw [dx a] at lo hi ⊢; exact step h a lo hi
  by_cases b : e.len = m+3
  · rw [ey b] at lo hi ⊢; exact step g b lo hi
  have := cap h
  have := cap g
  have := pow k
  by_cases i : d.len = m+2
  · have := pow (show e.len ≤ 2 by omega)
    have r : 2^d.len = 2^m*2*2 := by rw [i,Nat.pow_succ,Nat.pow_succ]
    omega
  by_cases j : e.len = m+2
  · have := pow (show d.len ≤ 2 by omega)
    have r : 2^e.len = 2^m*2*2 := by rw [j,Nat.pow_succ,Nat.pow_succ]
    omega
  have n := pow (show e.len ≤ m+1 by omega)
  have w := pow (show d.len ≤ m+1 by omega)
  rw [Nat.pow_succ] at n w
  omega

private theorem adjacent {b u s r a j} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (lr : r.len = j+4) (la : a.len = j+3)
    (lo : 5*2^(j+1) < r.cost 0+a.cost 0+2) (hi : r.cost 0+a.cost 0+2 ≤ 6*2^(j+1)) :
    Five (j+1) (r.cost 0+a.cost 0+2) := by
  rw [Nat.pow_succ] at lo hi
  rcases one_step hr ha bit (by omega) with inc|twice
  · obtain ⟨i,_,q⟩ := Upper.band ha (j+2) la
      (by have := Nat.two_pow_pos j; rw [Nat.pow_succ,Nat.pow_succ]; omega)
    rw [Nat.pow_succ,Nat.pow_succ] at q
    have := spacing i j
    exact ⟨0,.inl (by rw [Nat.pow_succ,Nat.pow_zero]; omega)⟩
  · obtain ⟨i,z⟩ := band ha j la (by omega) (by omega)
    have one := spacing i j
    have two := spacing (i+1) j
    have four := spacing (i+2) j
    have eight := spacing (i+3) j
    simp only [Nat.pow_succ] at two four eight
    by_cases q : r.cost 0+a.cost 0+2 = 12*2^j
    · exact ⟨j+1,.inl (by rw [Nat.pow_succ]; omega)⟩
    exact ⟨i,by rw [Nat.pow_succ]; omega⟩

private theorem lowResidual {b u s r a m} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (k : 2 ≤ m) (lr : r.len = m+3) (la : a.len ≤ m+1)
    (lo : 5*2^m < r.cost 0+a.cost 0+2) (mid : r.cost 0+1 ≤ 4*2^m) :
    Five m (r.cost 0+a.cost 0+2) := by
  have ca := cap ha
  have al : a.len = m+1 := by
    apply Classical.byContradiction; intro h
    have := pow (show a.len ≤ m by omega); omega
  obtain ⟨i,_,ai⟩ := Upper.band ha m al (by omega)
  by_cases e : r.cost 0+1 = 4*2^m
  · exact ⟨i,.inl (by omega)⟩
  rw [al,Nat.pow_succ] at ca
  by_cases p : a.cost 0+1 = 2^(m+1)
  · obtain ⟨j,q⟩ := two_step hr ha bit k al p lr (by omega) (by omega)
    rw [Nat.pow_succ] at p
    exact ⟨j,.inl (by omega)⟩
  rw [Nat.pow_succ] at p
  have sp := spacing i m
  obtain ⟨j,q⟩ := band hr m lr (by omega) mid
  have x := spacing j m
  have y := spacing (j+1) m
  have z := spacing (j+2) m
  have w := spacing (i+1) m
  simp only [Nat.pow_succ] at y z w
  exact ⟨j,.inl (by omega)⟩

private theorem scaled {u a m i t v} (ha : Eval u [] a) (la : a.len ≤ m+1)
    (l : m+3 = a.len+t) (c : 4*2^m+2^i = (a.cost 0+1)*2^t)
    (e : v = 4*2^m+2^i+(a.cost 0+1)) (lo : 5*2^m < v) (hi : v ≤ 6*2^m) :
    Five m v := by
  have tm := Nat.two_pow_pos m
  have pi := spacing i m
  have ca := cap ha
  cases z : a.len with
  | zero =>
    rw [z] at ca
    rw [show a.cost 0+1 = 1 by omega,Nat.one_mul,← show m+3 = t by omega] at c
    simp only [Nat.pow_succ] at c; omega
  | succ k =>
    have above : 2^k < a.cost 0+1 := by
      apply Classical.byContradiction; intro h
      have w := Nat.mul_le_mul_right (2^t) (show a.cost 0+1 ≤ 2^k by omega)
      rw [← Nat.pow_add,show k+t = m+2 by omega,Nat.pow_succ,Nat.pow_succ] at w
      have := Nat.two_pow_pos i; omega
    obtain ⟨j,_,aj⟩ := Upper.band ha k z above
    rw [aj,Nat.add_mul,← Nat.pow_add,show k+t = m+2 by omega,Nat.pow_succ,
      Nat.pow_succ,← Nat.pow_add] at c
    have ij : i = j+t := by
      have eq : 2^i = 2^(j+t) := by omega
      exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq))
        ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq.symm))
    by_cases x : i = m
    · have eq : k = j+2 := by omega
      rw [eq,Nat.pow_succ,Nat.pow_succ] at aj
      rw [x] at e
      exact ⟨j,.inr (by omega)⟩
    have li : i+1 ≤ m := by
      apply Classical.byContradiction; intro h
      have := pow (show m+1 ≤ i by omega)
      rw [Nat.pow_succ] at this; omega
    have s := pow li
    rw [Nat.pow_succ] at s
    by_cases y : k = m
    · rw [y] at aj
      rw [show i = j+2 by omega,Nat.pow_succ,Nat.pow_succ] at e
      exact ⟨j,.inr (by omega)⟩
    have eq : k+1 = m := by
      apply Classical.byContradiction; intro h
      have := pow (show a.len+1 ≤ m by omega)
      rw [Nat.pow_succ] at this; omega
    have q : i+1 = m := by
      apply Classical.byContradiction; intro h
      have x := pow (show i+2 ≤ m by omega)
      rw [Nat.pow_succ,Nat.pow_succ] at x
      rw [show a.len = m by omega] at ca
      rw [show i = j+3 by omega,Nat.pow_succ 2 (j+2),Nat.pow_succ 2 (j+1),
        Nat.pow_succ 2 j] at e x
      rw [← eq,Nat.pow_succ] at e lo x
      omega
    rw [show i = k by omega] at e
    exact ⟨j,.inl (by rw [← eq,Nat.pow_succ] at e ⊢; omega)⟩

private theorem highResidual {b u s r a m} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (lr : r.len = m+3) (la : a.len ≤ m+1)
    (lo : 5*2^m < r.cost 0+a.cost 0+2) (hi : r.cost 0+a.cost 0+2 ≤ 6*2^m)
    (mid : 4*2^m < r.cost 0+1) : Five m (r.cost 0+a.cost 0+2) := by
  obtain ⟨i,_,e⟩ := Upper.band hr (m+2) lr (by rw [Nat.pow_succ,Nat.pow_succ]; omega)
  rw [Nat.pow_succ,Nat.pow_succ] at e
  rcases ratios hr ha bit (by rw [lr,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]; omega) with
    peak|⟨t,l,c⟩|⟨runner,nine⟩
  · have := spacing i m
    have := spacing a.len m
    have := Nat.two_pow_pos i
    by_cases q : 2^i = 2^m
    · exact ⟨a.len,.inl (by omega)⟩
    exact ⟨i,.inl (by omega)⟩
  · exact scaled (i := i) (t := t) ha la (by omega) (by omega) (by omega) lo hi
  · rw [lr,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at nine
    have sa := spacing a.len m
    have p := pow la
    rw [Nat.pow_succ] at p
    by_cases x : 2^a.len = 2^m
    · have z : 2^i*2 = 2^m := by omega
      cases i with
      | zero => rw [Nat.pow_zero] at z; omega
      | succ j =>
        rw [Nat.pow_succ] at z
        exact ⟨j,.inl (by omega)⟩
    exact ⟨m,.inl (by omega)⟩

private theorem large {m p : Nat} (lo : 5*2^m < p) (hi : p ≤ 6*2^m)
    (next : 2 ≤ m → Five m p) : Five m p := by
  by_cases k : 2 ≤ m
  · exact next k
  have := pow (show m ≤ 1 by omega)
  by_cases h : p = 5*2^m+1
  · exact ⟨0,.inl h⟩
  exact ⟨1,.inl (by omega)⟩

private theorem unit {t s d} (h : Eval t s d) (l : d.len = 1) : d.cost 0 = 1 := by
  have c := cap h
  have := (Tr.envelope h.good 0).1
  rw [l] at c; simp at c; omega

/-- The next band down, including three eighths of the maximum. -/
theorem five_band {t s d} (h : Eval t s d) :
    ∀ m, d.len = m+4 → 5*2^m < d.cost 0+1 → d.cost 0+1 ≤ 6*2^m →
      Five m (d.cost 0+1) := by
  induction h with
  | var => intro m l; simp [Tr.len] at l
  | app _ ih | lam _ ih => exact ih
  | @cons i u s a d ha hd ia id =>
    intro m l lo hi
    simp only [Tr.cost,Tr.len] at l lo hi ⊢
    by_cases za : a.len = 0
    · have c := cap ha
      simp [za] at c
      rw [c,Nat.zero_add] at lo hi ⊢
      exact id m (by omega) lo hi
    by_cases zd : d.len = 0
    · have c := cap hd
      simp [zd] at c
      rw [c,Nat.add_zero] at lo hi ⊢
      exact ia m (by omega) lo hi
    apply large lo hi
    intro k
    refine splitCase ha hd k (by omega) (by omega) (by omega) (by omega) ?_ ?_ lo hi
    · intro x; have := unit hd (by omega); omega
    · intro x; have := unit ha (by omega); omega
  | @cut b u s r a hr ha ir _ =>
    intro m l lo hi
    simp [Tr.cost,Tr.len] at l lo hi ⊢
    have eq : 1+r.cost 0+a.cost 0+1 = r.cost 0+a.cost 0+2 := by omega
    rw [eq] at lo hi ⊢
    apply large lo hi
    intro k
    cases bit : occurs 0 b with
    | false =>
      simp [bit] at l
      refine splitCase hr ha k (by omega) (by omega) (by omega) (by omega) ?_ ?_ lo hi
      · intro x; have c := cap ha; rw [show a.len = 0 by omega] at c; simp at c; omega
      · intro x; have c := cap hr; rw [show r.len = 0 by omega] at c; simp at c; omega
    | true =>
      simp [bit] at l
      have le := (argument_le syntaxLaws.toLaws hr ha bit).1
      by_cases z : a.len = r.len
      · have same := price_used hr ha bit z 0
        cases m with
        | zero => omega
        | succ m =>
          rw [Nat.pow_succ] at lo hi
          obtain ⟨i,f⟩ := ir m (by omega) (by omega) (by omega)
          exact ⟨i+1,by rw [Nat.pow_succ,Nat.pow_succ 2 i]; omega⟩
      by_cases y : a.len = m+2
      · cases m with
        | zero => omega
        | succ j => exact adjacent hr ha bit (by omega) y lo hi
      by_cases mid : r.cost 0+1 ≤ 4*2^m
      · exact lowResidual hr ha bit k (by omega) (by omega) lo mid
      exact highResidual hr ha bit (by omega) (by omega) lo hi (by omega)

theorem product_five {m p} (pat : Five m p) (hi : p ≤ 6*2^m) :
    Product (m+4) p := by
  obtain ⟨i,e⟩ := pat
  have le : i ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have five : Product 3 5 := .inc (powers 2)
  have q := powers (m-i)
  have f : 2^(m-i)*2^i = 2^m := by rw [← Nat.pow_add,Nat.sub_add_cancel le]
  rcases e with e|e
  · have g := ((five.mul q).inc).mul (powers i)
    rw [Nat.add_mul,Nat.mul_assoc,f,Nat.one_mul,show 3+(m-i)+1+i = m+4 by omega] at g
    exact e.symm ▸ g
  · have g := five.mul (q.inc.mul (powers i))
    rw [Nat.add_mul,f,Nat.one_mul,Nat.mul_add,show 3+(m-i+1+i) = m+4 by omega] at g
    exact e.symm ▸ g

/-- Exact membership in the second band. -/
theorem five_iff (m w : Nat) (lo : 5*2^m < w+1) (hi : w+1 ≤ 6*2^m) :
    Spectrum.test (m+4) w = true ↔ Five m (w+1) := by
  constructor
  · intro z
    obtain ⟨d,⟨_,_,_,e⟩,l,c⟩ := (Spectrum.test_iff (fun _ => .base) _ _).mp z
    rw [← c] at lo hi ⊢
    exact five_band e m l lo hi
  · exact fun pat => product_sound (product_five pat hi)

def fiveTest (m w : Nat) : Bool :=
  let x := w+1 - 5*2^m
  x == 2^x.log2 || x == 5*2^(x.log2-2)

private theorem bits {x : Nat} :
    (x = 2^x.log2 ∨ x = 5*2^(x.log2-2)) ↔
    ∃ i : Nat, x = 2^i ∨ x = 5*2^i := by
  constructor
  · rintro (e|e)
    · exact ⟨_,.inl e⟩
    · exact ⟨_,.inr e⟩
  · rintro ⟨i,e⟩
    have : 1 ≤ 2^i := Nat.one_le_pow _ _ (by omega)
    rcases e with e|e
    · have eq : x.log2 = i := (Nat.log2_eq_iff (by omega)).mpr (by rw [Nat.pow_succ]; omega)
      exact .inl (by rw [eq,e])
    · have eq : x.log2 = i+2 := (Nat.log2_eq_iff (by omega)).mpr
        (by simp only [Nat.pow_succ]; omega)
      exact .inr (by rw [eq,Nat.add_sub_cancel,e])

theorem five_test (m w : Nat) (lo : 5*2^m < w+1) (hi : w+1 ≤ 6*2^m) :
    fiveTest m w = Spectrum.test (m+4) w := by
  apply Bool.eq_iff_iff.mpr
  rw [five_iff m w lo hi]
  simp only [fiveTest,Bool.or_eq_true,beq_iff_eq,bits,Five]
  exact exists_congr fun i => by omega

end FrontierResearch.Arithmetic
