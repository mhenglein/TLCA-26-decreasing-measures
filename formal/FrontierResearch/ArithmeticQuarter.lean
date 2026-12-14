import FrontierResearch.ArithmeticHalf
import FrontierResearch.ArithmeticExtension

namespace FrontierResearch.Arithmetic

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

private theorem nearHalf {d t s} (h : Eval t s d)
    (l : 7*2^d.len < 16*(d.cost 0+1)) (u : 2*(d.cost 0+1) < 2^d.len) :
    32*(d.cost 0+1) = 15*2^d.len := by
  by_cases a : d.len < 3
  · have le := (Tr.envelope h.good 0).1
    rcases show d.len = 0 ∨ d.len = 1 ∨ d.len = 2 by omega with z|z|z <;>
      rw [z] at le u <;> omega
  obtain ⟨m,s⟩ := Nat.exists_eq_add_of_le (show 3 ≤ d.len by omega)
  rw [Nat.add_comm] at s
  simp only [s,Nat.pow_succ] at l u ⊢
  obtain ⟨i,q⟩ := band h m s (by omega) (by omega)
  have := spacing i m
  have x := spacing (i+1) m
  have y := spacing (i+2) m
  simp only [Nat.pow_succ] at x y
  omega

private theorem upperChild {b u s r a m} (hr : Eval (inst b u) s r)
    (ha : Eval u [] a) (bit : occurs 0 b = true)
    (lr : r.len = m+1) (la : a.len < m) (h : 2^m < r.cost 0+1) :
    Shape m (r.cost 0+a.cost 0+2) := by
  obtain ⟨i,_,p⟩ := Upper.band hr m lr h
  rcases ratios hr ha bit (by rw [lr,Nat.pow_succ]; omega) with
    peak|⟨j,l,c⟩|⟨runner,nine⟩
  · exact .two i a.len (by omega)
  · cases j with
    | zero => omega
    | succ j =>
      have ge : 2^a.len < 2*(a.cost 0+1) := by
        have x : 2^r.len < 2*(r.cost 0+1) := by rw [lr,Nat.pow_succ]; omega
        rw [l,Nat.pow_add,c,← Nat.mul_assoc] at x
        exact Nat.lt_of_mul_lt_mul_right x
      exact .factor a.len j (a.cost 0+1) (by omega)
        (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (2^(j+1))]; omega) (product_high ha (by omega))
  · have two : 2 ≤ a.len := by
      by_cases k : a.len ≤ 1
      · rcases show a.len = 0 ∨ a.len = 1 by omega with z|z <;> rw [z] at runner <;> omega
      omega
    obtain ⟨k,l⟩ := Nat.exists_eq_add_of_le two
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
    rw [Nat.add_comm] at l e
    simp only [lr,l,e,Nat.pow_succ] at nine runner
    have := pow (show k ≤ j by omega)
    have w : Product (j+3) (3*2^j+2^k) := product_band ⟨k,.inl rfl⟩ (by omega)
    exact .factor (j+3) 0 (3*2^j+2^k) e (by omega) w

private theorem far {r a t s u m} (hr : Eval t s r) (ha : Eval u [] a)
    (lr : r.len = m+1) (la : a.len+3 ≤ m) (h : r.cost 0+1 < 2^m)
    (lo : 2^m < r.cost 0+a.cost 0+2) : Shape m (r.cost 0+a.cost 0+2) := by
  have ca := cap ha
  have pa := pow la
  simp only [Nat.pow_succ] at pa
  have q := nearHalf hr (by rw [lr,Nat.pow_succ]; omega) (by rw [lr,Nat.pow_succ]; omega)
  rw [lr,Nat.pow_succ] at q
  have e : a.len+3 = m := by
    apply Classical.byContradiction
    intro z
    have w := pow (show a.len+4 ≤ m by omega)
    simp only [Nat.pow_succ] at w; omega
  cases k : a.len with
  | zero =>
    rw [k] at e
    rw [← e] at q
    omega
  | succ j =>
    rw [k] at e
    have pm : 2^m = 16*2^j := by rw [← e]; simp only [Nat.pow_succ]; omega
    obtain ⟨i,_,x⟩ := Upper.band ha j k (by omega)
    exact .one i (by omega)

private theorem three {b u s r a} (hr : Eval (inst b u) s r)
    (ha : Eval u [] a) (bit : occurs 0 b = true)
    (lr : r.len = a.len+3) (h : r.cost 0+1 < 2^(a.len+2))
    (lo : 2^(a.len+2) < r.cost 0+a.cost 0+2) :
    Shape (a.len+2) (r.cost 0+a.cost 0+2) := by
  have ca := cap ha
  simp only [Nat.pow_succ] at lo h
  obtain ⟨i,f⟩ := band hr a.len lr (by omega) (by omega)
  have ip := Nat.two_pow_pos i
  have sp := spacing i a.len
  have s2 := spacing (i+1) a.len
  have s4 := spacing (i+2) a.len
  have s8 := spacing (i+3) a.len
  simp only [Nat.pow_succ] at s2 s4 s8
  by_cases peak : a.cost 0+1 = 2^a.len
  · rcases f with p|p
    · exact .one i (by simp only [Nat.pow_succ]; omega)
    · exact .two i (i+1) (by simp only [Nat.pow_succ]; omega)
  have bound := ha.isolated.resolve_left peak
  rcases f with e|e
  · have eq : 2^a.len = 2*2^i := by omega
    cases k : a.len with
    | zero => rw [k] at eq; omega
    | succ j =>
      rw [k,Nat.pow_succ] at eq
      obtain ⟨l,_,q⟩ := Upper.band ha j k (by rw [k,Nat.pow_succ] at lo e; omega)
      exact .one l (by rw [k,Nat.pow_succ] at e; simp only [Nat.pow_succ]; omega)
  by_cases eq : 2^a.len = 4*2^i
  · have q := mid_used hr ha bit (c := 15) (.inl rfl)
      (by simp only [lr,Nat.pow_succ]; omega)
    by_cases g : 2*(a.cost 0+1) < 2^a.len
    · have z := nearHalf ha (by have := Nat.two_pow_pos a.len; omega) g
      exact .factor a.len 2 (a.cost 0+1) rfl (by omega) (product_high ha (by omega))
    by_cases w : 2*(a.cost 0+1) = 2^a.len
    · exact .one i (by simp only [Nat.pow_succ]; omega)
    cases k : a.len with
    | zero => rw [k] at eq; omega
    | succ j =>
      rw [k,Nat.pow_succ] at eq g w e
      obtain ⟨l,_,p⟩ := Upper.band ha j k (by omega)
      exact .two i l (by simp only [Nat.pow_succ]; omega)
  have eq' : 2^a.len = 8*2^i := by omega
  cases k : a.len with
  | zero => rw [k] at eq'; omega
  | succ j =>
    rw [k,Nat.pow_succ] at eq' bound e
    obtain ⟨l,_,p⟩ := Upper.band ha j k (by rw [k,Nat.pow_succ] at lo; omega)
    have := spacing l (i+1)
    rw [Nat.pow_succ] at this
    exact .one i (by rw [k,Nat.pow_succ] at lo; simp only [Nat.pow_succ]; omega)

private theorem other {b u s r a m} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (lr : r.len = m+1) (la : a.len < r.len)
    (lo : 2^m < r.cost 0+a.cost 0+2) : Shape m (r.cost 0+a.cost 0+2) := by
  by_cases eq : a.len = m
  · subst m
    rcases one_step hr ha bit lr with inc|dbl
    · have := cap ha
      by_cases z : 2*(a.cost 0+1) = 2^a.len
      · exact .one 0 (by omega)
      cases k : a.len with
      | zero => rw [k] at this; exact .two 0 0 (by omega)
      | succ j =>
        rw [k,Nat.pow_succ] at lo z
        obtain ⟨i,_,p⟩ := Upper.band ha j k (by omega)
        exact .two (i+1) 0 (by simp only [Nat.pow_succ,Nat.pow_zero]; omega)
    · exact .factor a.len 0 (a.cost 0+1) rfl (by omega) (product_high ha (by omega))
  by_cases g : 2^m < r.cost 0+1
  · exact upperChild hr ha bit lr (by omega) g
  by_cases y : r.cost 0+1 = 2^m
  · have w := mid_used hr ha bit (c := 16) (.inr rfl) (by rw [lr,Nat.pow_succ]; omega)
    exact Shape.half ha (by omega) (by omega)
  by_cases j : m = a.len+1
  · subst m
    exact distance_two hr ha bit lr lo
  by_cases z : m = a.len+2
  · subst m
    exact three hr ha bit lr (by omega) lo
  exact far hr ha lr (by omega) (by omega) lo

private theorem separate {m d e t s u v p} (h : Eval t s d) (g : Eval u v e)
    (x : d.len ≤ m+1) (y : e.len ≤ m+1) (l : d.len+e.len ≤ m+2)
    (c : p ≤ d.cost 0+e.cost 0+2)
    (dx : d.len = m+1 → p = d.cost 0+2) (ey : e.len = m+1 → p = e.cost 0+2)
    (lo : 2^m < p) : Shape m p := by
  by_cases a : d.len = m+1
  · exact Shape.increment h a (dx a) lo
  by_cases b : e.len = m+1
  · exact Shape.increment g b (ey b) lo
  have cd := cap h
  have ce := cap g
  by_cases q : p ≤ 2^m+3
  · exact Shape.small lo q
  by_cases j : d.len = m
  · have z := pow (show e.len ≤ 2 by omega)
    rw [j] at cd
    have w : p = 2^m+4 := by omega
    exact .one 2 w
  by_cases k : e.len = m
  · have z := pow (show d.len ≤ 2 by omega)
    rw [k] at ce
    have w : p = 2^m+4 := by omega
    exact .one 2 w
  have i := pow (show d.len+1 ≤ m by omega)
  have j := pow (show e.len+1 ≤ m by omega)
  rw [Nat.pow_succ] at i j; omega

private theorem unit {t s d} (h : Eval t s d) (l : d.len = 1) : d.cost 0 = 1 := by
  have c := cap h
  have := (Tr.envelope h.good 0).1
  rw [l] at c; simp at c; omega

/-- Necessity in the whole second quarter. The trace may be untyped,
    but it must be an actual finite evaluation. -/
theorem quarter {t s d} (h : Eval t s d) :
    ∀ m, d.len = m+2 → 2^m < d.cost 0+1 → d.cost 0+1 ≤ 2*2^m →
      Shape m (d.cost 0+1) := by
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
    refine separate ha hd (by omega) (by omega) (by omega) (by omega) ?_ ?_ lo
    · intro x; have := unit hd (by omega); omega
    · intro x; have := unit ha (by omega); omega
  | @cut b u s r a hr ha ir _ =>
    intro m l lo hi
    simp [Tr.cost,Tr.len] at l lo hi ⊢
    have eq : 1+r.cost 0+a.cost 0+1 = r.cost 0+a.cost 0+2 := by omega
    rw [eq] at lo hi ⊢
    cases bit : occurs 0 b with
    | false =>
      simp [bit] at l
      refine separate hr ha (by omega) (by omega) (by omega) (by omega) ?_ ?_ lo
      · intro x; have c := cap ha; rw [show a.len = 0 by omega] at c; simp at c; omega
      · intro x; have c := cap hr; rw [show r.len = 0 by omega] at c; simp at c; omega
    | true =>
      simp [bit] at l
      have le := (argument_le syntaxLaws.toLaws hr ha bit).1
      by_cases z : a.len = r.len
      · have same := price_used hr ha bit z 0
        cases m with
        | zero => exact Shape.small lo (by omega)
        | succ m =>
          rw [Nat.pow_succ] at lo hi
          have g := (ir m (by omega) (by omega) (by omega)).double
          rwa [show (r.cost 0+1)*2 = r.cost 0+a.cost 0+2 by omega] at g
      exact other hr ha bit (by omega) (by omega) lo

theorem quarter_iff (m w : Nat) (size : 2 ≤ m) (lo : 2^m < w+1) (hi : w+1 ≤ 2*2^m) :
    Spectrum.test (m+2) w = true ↔ Shape m (w+1) := by
  constructor
  · intro z
    obtain ⟨d,⟨_,_,_,e⟩,l,c⟩ := (Spectrum.test_iff (fun _ => .base) _ _).mp z
    rw [← c] at lo hi ⊢
    exact quarter e m l lo hi
  · exact fun z => product_sound (z.product size hi)

/-- The product grammar is exact strictly above one quarter, including
    all small lengths. Outside that region it remains sufficient. -/
theorem product_iff (n w : Nat) (lo : 2^n < 4*(w+1)) :
    Spectrum.test n w = true ↔ Product n (w+1) := by
  refine ⟨?_,product_sound⟩
  intro z
  obtain ⟨d,⟨_,_,_,e⟩,l,c⟩ := (Spectrum.test_iff (fun _ => .base) _ _).mp z
  by_cases g : 5*2^n < 16*(w+1)
  · rw [← l,← c] at g ⊢; exact product_high e g
  have := (Tr.envelope e.good 0).1
  have h : 4 ≤ n := by
    by_cases f : n < 4
    · rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl|rfl|rfl|rfl <;> omega
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [Nat.add_comm] at hm
  rw [hm,Nat.pow_succ,Nat.pow_succ] at g lo
  rw [hm,← c]
  exact (quarter e m (by omega) (by omega) (by omega)).product (by omega) (by omega)

end FrontierResearch.Arithmetic
