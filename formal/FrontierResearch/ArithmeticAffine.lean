import FrontierResearch.ArithmeticBits

namespace FrontierResearch.Arithmetic

/-- Attainability with the shifted count, including outside the quarter theorem. -/
def Attains (n p : Nat) : Prop :=
  ∃ d, Profiles.Real (fun _ => .base) d ∧ d.len = n ∧ d.cost 0+1 = p

theorem attains_iff (n w : Nat) : Attains n (w+1) ↔ Spectrum.test n w = true := by
  rw [Spectrum.test_iff (fun _ => .base)]
  simp [Attains]

theorem Product.attains {n p} (z : Product n p) : Attains n p := by
  have pos : 0 < p := by
    induction z with
    | unit => decide
    | inc => omega
    | mul _ _ x y => exact Nat.mul_pos x y
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  exact (attains_iff _ _).mpr (product_sound z)

theorem Attains.double {n p} (z : Attains n p) : Attains (n+1) (2*p) := by
  obtain ⟨_,⟨_,_,ht,e⟩,l,c⟩ := z
  refine ⟨_,⟨_,_,ht.keep,e.keep⟩,?_,?_⟩ <;> simp [Tr.len,Tr.cost] <;> omega

theorem Attains.inc {n p} (z : Attains n p) : Attains (n+1) (p+1) := by
  obtain ⟨_,⟨_,_,ht,e⟩,l,c⟩ := z
  have hv : Has (fun _ => .base) (.var 0) .base := .var
  refine ⟨_,⟨_,_,ht.discard hv,e.discard (.var (i := 0))⟩,?_,?_⟩ <;>
    simp [Tr.len,Tr.cost] <;> omega

private def wrap (t : T) : Nat → T
  | 0 => t
  | i+1 => .app (.lam (.var 0)) (wrap t i)

private theorem ty {Γ t A} (h : Has Γ t A) (i) : Has Γ (wrap t i) A := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih.keep

private theorem used (i t) : occurs 0 (wrap t i) = occurs 0 t := by
  induction i <;> simp_all [wrap,occurs]

private theorem subst (i t u) : inst (wrap t i) u = wrap (inst t u) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change T.app _ (inst (wrap t i) u) = _
    rw [ih]; rfl

private theorem ev {t d} (h : Eval t [] d) (i) :
    ∃ e, Eval (wrap t i) [] e ∧ e.len = d.len+i ∧ e.cost 0+1 = 2^i*(d.cost 0+1) := by
  induction i with
  | zero => exact ⟨_,h,rfl,by simp⟩
  | succ i ih =>
    obtain ⟨e,g,l,c⟩ := ih
    refine ⟨_,g.keep,by simp [Tr.len]; omega,?_⟩
    rw [Nat.pow_succ,Nat.mul_right_comm,← c]
    simp [Tr.cost]; omega

/-- A used argument occurs inside an erasing cut, with identities
    on both sides. This can exceed the product grammar. -/
theorem Attains.affine {n p} (z : Attains n p) (l r : Nat) :
    Attains (n+r+l+2) ((2^(l+r)+1)*p+2^l) := by
  obtain ⟨d,⟨t,A,h,e⟩,ln,cp⟩ := z
  let Γ := fun _ : Nat => Ty.base
  have a : Has (extend A Γ) (.var 1) .base := .var
  have b : Has (extend A Γ) (.var 0) A := .var
  let body := wrap (.app (.lam (.var 2)) (wrap (.var 0) r)) l
  have bt : Has (extend A Γ) body .base := ty (a.discard (ty b r)) l
  have bit : occurs 0 body = true := by simp [body,used,occurs]
  obtain ⟨f,hf,lf,cf⟩ := ev e r
  obtain ⟨g,hg,lg,cg⟩ := ev ((Eval.var (i := 0)).discard hf) l
  have y : Eval (inst body t) [] g := by
    rw [show inst body t = wrap (.app (.lam (.var 1)) (wrap t r)) l by
      unfold body
      rw [subst]
      change wrap (.app _ (inst (wrap _ r) t)) _ = _
      rw [subst]; rfl]
    exact hg
  refine ⟨_,⟨_,_,.app (.lam bt) h,.app (.cut y e)⟩,?_,?_⟩
  · simp [Tr.len,bit] at lg ⊢; omega
  · rw [Nat.add_mul,Nat.one_mul,Nat.pow_add,Nat.mul_assoc,← cp,← cf]
    simp [Tr.cost,Nat.mul_add] at cg ⊢; omega


private theorem minimum {n p} (h : Product n p) : n < p := by
  obtain ⟨d,⟨_,_,_,e⟩,l,c⟩ := h.attains
  have := (Tr.envelope e.good 0).1
  omega

-- Remove any products with the zero-cost unit before looking at the root.
private theorem last {n p} (h : Product n p) (l : n > 0) :
    Product (n-1) (p-1) ∨ ∃ x y, 2 ≤ x ∧ 2 ≤ y ∧ p = x*y := by
  induction h with
  | unit => omega
  | inc h => exact .inl h
  | @mul m p n q f g ih jh =>
    have a := minimum f
    have b := minimum g
    by_cases v : p = 1
    · rw [show m = 0 by omega,v,Nat.zero_add,Nat.one_mul]
      exact jh (by omega)
    by_cases w : q = 1
    · rw [show n = 0 by omega,w,Nat.add_zero,Nat.mul_one]
      exact ih (by omega)
    exact .inr ⟨p,q,by omega,by omega,rfl⟩

private theorem prime {p : Nat} (u : p = 47 ∨ p = 59)
    (h : quick 7 (p-2) = some false) : ¬Product 8 p := by
  intro w
  rcases last w (by decide) with a | ⟨x,y,l,r,e⟩
  · have f : Product 7 (p-2+1) := by rwa [show p-2+1=p-1 by omega]
    have z := product_sound f
    rw [quick_sound h] at z; contradiction
  · by_cases s : x < 8
    · rcases show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 by omega with
        rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    by_cases t : y < 8
    · rcases show y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 by omega with
        rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have := Nat.mul_le_mul (show 8 ≤ x by omega) (show 8 ≤ y by omega)
    omega

private theorem small {n p} (h : quick n (p-1) = some true)
    (a : 2^n < 4*p) (b : 0 < p) : Product n p := by
  have w := (product_iff n (p-1) (by omega)).mp (quick_sound h)
  rwa [Nat.sub_add_cancel b] at w

private theorem three : Attains 2 3 := (Product.inc (.inc .unit)).attains

theorem outside : (Attains 8 47 ∧ ¬Product 8 47) ∧ (Attains 8 59 ∧ ¬Product 8 59) :=
  ⟨⟨(dense (n := 3) (p := 5) (by decide) (by decide)).attains.affine 1 2,
    prime (.inl rfl) (by decide)⟩,
    ⟨three.affine 3 1,prime (.inr rfl) (by decide)⟩⟩

private theorem predecessor {n p} (h : quick n (p-2) = some true) (l : 2 ≤ p) :
    Attains (n+1) p := by
  have g := ((attains_iff _ _).mpr (quick_sound h)).inc
  rwa [show p-2+1+1=p by omega] at g

private theorem seed8 {p} (l : 8 < p) (u : p ≤ 70) : Attains 8 p := by
  by_cases q : p ≤ first 8
  · exact (dense l q).attains
  have : first 8 = 45 := rfl
  by_cases e : p%2 = 0
  · have z := (dense (n := 7) (p := p/2) (by omega)
      (by rw [show first 7 = 42 by rfl]; omega)).attains.double
    rwa [show 2*(p/2) = p by omega] at z
  by_cases g : p = 47
  · exact g.symm ▸ outside.1.1
  by_cases b : p = 59
  · exact b.symm ▸ outside.2.1
  by_cases a : p = 63
  · subst p; exact ((Product.inc (.inc .unit)).mul
      (dense (n := 6) (p := 21) (by decide) (by decide))).attains
  apply predecessor (n := 7) _ (by omega)
  rcases show p = 49 ∨ p = 51 ∨ p = 53 ∨ p = 55 ∨ p = 57 ∨ p = 61 ∨
      p = 65 ∨ p = 67 ∨ p = 69 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem seed9 {p} (l : 9 < p) (u : p ≤ 126) : Attains 9 p := by
  by_cases q : p ≤ first 9
  · exact (dense l q).attains
  have : first 9 = 85 := rfl
  by_cases e : p%2 = 0
  · have z := (seed8 (p := p/2) (by omega) (by omega)).double
    rwa [show 2*(p/2) = p by omega] at z
  by_cases j : p%3 = 0
  · have z := ((Product.inc (.inc .unit)).mul
      (dense (n := 7) (p := p/3) (by omega)
        (by rw [show first 7 = 42 by rfl]; omega))).attains
    rwa [show 3*(p/3) = p by omega] at z
  by_cases v : p = 107
  · subst p; exact three.affine 3 2
  by_cases w : p = 115
  · subst p; exact three.affine 4 1
  by_cases a : p = 119
  · subst p; exact ((dense (n := 4) (p := 7) (by decide) (by decide)).mul
      (small (n := 5) (p := 17) (by decide) (by decide) (by decide))).attains
  by_cases b : p = 95 ∨ p = 125
  · have f : Product 3 5 := .inc (powers 2)
    rcases b with rfl|rfl
    · exact (f.mul (dense (n := 6) (p := 19) (by decide) (by decide))).attains
    · exact (f.mul (f.mul f)).attains
  apply predecessor (n := 8) _ (by omega)
  rcases show p = 89 ∨ p = 91 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 109 ∨
      p = 113 ∨ p = 121 by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem triple {n p} (h : Attains n p) : Attains (n+2) (3*p) := by
  obtain ⟨d,⟨t,A,ht,ev⟩,l,c⟩ := h
  have v : Has (extend A (fun _ => .base)) (.var 0) A := .var
  have r : Eval (inst (ids 1) t) [] (.cut true d d) := ev.keep
  refine ⟨_,⟨_,_,Has.app (Has.lam v.keep) ht,Eval.app (Eval.cut r ev)⟩,?_,?_⟩ <;>
    simp [Tr.len,Tr.cost,occurs] <;> omega

private theorem seed10 {p} (l : 10 < p) (u : p ≤ 178) : Attains 10 p := by
  by_cases low : p ≤ 141
  · by_cases q : p ≤ first 10
    · exact (dense l q).attains
    have : first 10 = 91 := rfl
    by_cases even : p%2 = 0
    · have a := (seed9 (p := p/2) (by omega) (by omega)).double
      rwa [show 2*(p/2)=p by omega] at a
    have a := (seed8 (p := p/2) (by omega) (by omega)).double.inc
    rwa [show 2*(p/2)+1=p by omega] at a
  by_cases even : p%2 = 0
  · have a := (seed9 (p := p/2) (by omega) (by omega)).double
    rwa [show 2*(p/2)=p by omega] at a
  by_cases tr : p%3 = 0
  · have a := triple (seed8 (p := p/3) (by omega) (by omega))
    rwa [show 3*(p/3)=p by omega] at a
  have five := (powers 2).inc
  by_cases f : p = 167 ∨ p = 173
  · rcases f with rfl|rfl
    · exact five.attains.affine 1 4
    · exact five.attains.affine 3 2
  by_cases g : p = 143
  · subst p
    exact ((small (n := 5) (p := 11) (by decide) (by decide) (by decide)).mul
      (small (n := 5) (p := 13) (by decide) (by decide) (by decide))).attains
  by_cases a : p=155 ∨ p=175
  · have z := five.mul (dense (n := 7) (p := p/5) (by omega)
        (by rw [show first 7=42 by rfl]; omega))
    rw [show (2^2+1)*(p/5)=p by omega] at z
    exact z.attains
  have q : quarterTest 7 (p-2) = true := by
    rcases show p=145 ∨ p=149 ∨ p=151 ∨ p=157 ∨ p=161 ∨ p=163 ∨ p=169 by omega
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [quarter_test 7 (p-2) (by decide) (by omega) (by omega)] at q
  have z := ((attains_iff _ _).mpr q).inc
  rwa [show p-2+1+1=p by omega] at z

/-- Inclusive endpoint for shifted counts at lengths at least eight. -/
def initial (n : Nat) : Nat :=
  if n = 8 then 70 else (if n%2 = 0 then 179 else 127)*2^((n-9)/2)-1

private theorem step {n} (h : 11 ≤ n) : initial n = 2*initial (n-2)+1 := by
  unfold initial
  rw [if_neg (by omega : n ≠ 8),if_neg (by omega : n-2 ≠ 8),show n%2 = (n-2)%2 by omega,
      show (n-9)/2 = (n-2-9)/2+1 by omega,Nat.pow_succ]
  have := Nat.two_pow_pos ((n-2-9)/2)
  split <;> omega

private theorem rise {n} (h : 8 ≤ n) : initial n ≤ initial (n+1) := by
  by_cases k : n = 8
  · subst n; decide
  unfold initial
  rw [if_neg k,if_neg (by omega : n+1 ≠ 8)]
  by_cases l : n%2 = 0
  · rw [if_pos l,if_neg (show (n+1)%2 ≠ 0 by omega),
        show (n+1-9)/2 = (n-9)/2+1 by omega,Nat.pow_succ]; omega
  rw [if_neg l,if_pos (show (n+1)%2 = 0 by omega),
      show (n+1-9)/2 = (n-9)/2 by omega]; omega

theorem interval {n p} (h : 8 ≤ n) (l : n < p) (u : p ≤ initial n) : Attains n p := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases a : n = 8
    · subst n; exact seed8 l u
    by_cases b : n = 9
    · subst n; exact seed9 l u
    by_cases c : n = 10
    · subst n; exact seed10 l u
    have e := step (n := n) (by omega)
    have m := rise (n := n-2) (by omega)
    rw [show n-2+1=n-1 by omega] at m
    by_cases low : p ≤ 2*n
    · exact (linear l low).attains
    by_cases even : p%2 = 0
    · have z := (ih (n-1) (by omega) (p := p/2) (by omega) (by omega) (by omega)).double
      rwa [show n-1+1=n by omega,show 2*(p/2)=p by omega] at z
    have z := (ih (n-2) (by omega) (p := p/2) (by omega) (by omega) (by omega)).double.inc
    rwa [show n-2+1+1=n by omega,show 2*(p/2)+1=p by omega] at z

theorem endpoint {n} (h : 5 ≤ n) : Product n (2^(n-2)) := by
  have z := (dense (n := 5) (p := 8) (by decide) (by decide)).mul (powers (n-5))
  rwa [show 5+(n-5)=n by omega,show (8:Nat) = 2^3 by decide,← Nat.pow_add,
       show 3+(n-5)=n-2 by omega] at z


private theorem enough {n} (h : 8 ≤ n) : 3*n ≤ initial n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n < 11
    · rcases show n=8 ∨ n=9 ∨ n=10 by omega with rfl|rfl|rfl <;> decide
    have := ih (n-2) (by omega) (by omega)
    rw [step (by omega)]; omega

/-- Three units of length suffice per ternary digit. The zero digit
    uses two, with the saved unit charged to the prefix. -/
theorem ternary {n k p} (h : 8 ≤ n) (l : n+3*k < p)
    (u : p < (initial n+1)*3^k) : Attains (n+3*k) p := by
  induction k generalizing n p with
  | zero => simp at u; exact interval h l (Nat.le_of_lt_succ u)
  | succ k ih =>
    by_cases low : p ≤ 3*(n+3*(k+1))
    · exact interval (by omega) l (Nat.le_trans low (enough (by omega)))
    rw [Nat.pow_succ,← Nat.mul_assoc] at u
    by_cases d : p%3 = 0
    · have a := Nat.mul_le_mul_right (3^k) (show initial n+1 ≤ initial (n+1)+1 from
        Nat.succ_le_succ (rise h))
      have w := triple (ih (n := n+1) (p := p/3) (by omega) (by omega) (by omega))
      rwa [show n+1+3*k+2=n+3*(k+1) by omega,show 3*(p/3)=p by omega] at w
    have w := ih (p := p/3) h (by omega) (by omega)
    rcases show p%3 = 1 ∨ p%3 = 2 by omega with q|q
    · have a : Attains (n+3*k+3) (3*(p/3)+1) := w.affine 0 1
      rwa [show n+3*k+3=n+3*(k+1) by omega,show 3*(p/3)+1=p by omega] at a
    · have a : Attains (n+3*k+3) (3*(p/3)+2) := w.affine 1 0
      rwa [show n+3*k+3=n+3*(k+1) by omega,show 3*(p/3)+2=p by omega] at a

/-- A dyadic lower bound so the executable filter uses shifts only
    for potentially large powers. Each block of 36 buys 19 bits. -/
def reach (n : Nat) : Nat :=
  let b := 9+(n-9)%36
  if n=8 then 70 else (initial b+1)*2^(19*((n-9)/36))-1

theorem reachable {n p} (h : 8 ≤ n) (l : n < p) (u : p ≤ reach n) : Attains n p := by
  by_cases a : n=8
  · subst n; exact seed8 l u
  simp only [reach,if_neg a] at u
  let b := 9+(n-9)%36
  let k := (n-9)/36
  have e : b+3*(12*k) = n := by unfold b k; omega
  have r : 2^(19*k) ≤ 3^(12*k) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have t := Nat.mul_le_mul_left (initial b+1) r
  change p ≤ (initial b+1)*2^(19*k)-1 at u
  rw [← e]
  exact ternary (by unfold b; omega) (by omega) (by omega)

end FrontierResearch.Arithmetic
