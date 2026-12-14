import FrontierResearch.ArithmeticRatios

namespace FrontierResearch.Arithmetic

-- With two extra steps, a peak of price 2^(k+1) cannot sit below
-- the triple-excess cases of the three-eighths band.
private def Gap (k p : Nat) :=
  3*2^k+2 < p → p < 4*2^k → ∃ i : Nat, p = 3*2^k+2^i

private def Two (a d : Tr) :=
  a.len ≤ d.len ∧ (d.len = a.len → d.cost 0 = a.cost 0) ∧
    (d.len = a.len+1 → d.cost 0 = a.cost 0+1 ∨ d.cost 0 = 2*a.cost 0+1) ∧
    ∀ k, 2 ≤ k → a.len = k+1 → a.cost 0+1 = 2^(k+1) →
      d.len = k+3 → Gap k (d.cost 0+1)

private theorem chain {x y z} (a : Two x y) (b : Two y z) : Two x z := by
  obtain ⟨l,c,p,f⟩ := a
  obtain ⟨m,d,q,g⟩ := b
  refine ⟨by omega,by omega,by omega,?_⟩
  intro k h e r s
  by_cases i : y.len = x.len
  · exact g k h (by omega) (by omega) s
  by_cases j : z.len = y.len
  · rw [d j]; exact f k h e r (by omega)
  rw [Nat.pow_succ] at r
  intro u v
  omega

private theorem cap {t s d} (h : Eval t s d) : d.cost 0+1 ≤ 2^d.len := by
  have e := (Tr.envelope h.good 0).2
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at e; omega

private theorem light {t s r a k} (hr : Eval t s r)
    (l : r.len ≤ k+2) (u : a ≤ 2) (v : 1 ≤ a) :
    Gap k (r.cost 0+1+a) := by
  intro lo hi
  by_cases e : r.len = k+2
  · have x := hr.isolated
    unfold Tr.Isolated at x
    rw [e,Nat.pow_succ,Nat.pow_succ] at x
    omega
  have w := Nat.pow_le_pow_right (n := 2) (by omega) (show r.len ≤ k+1 by omega)
  have := cap hr
  rw [Nat.pow_succ] at w; omega

private theorem twoApp {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) : Two v d ∧ Two a d := by
  obtain ⟨_,_,e,g,_,c⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
  rw [e.unique x,g.unique y] at c
  have l := c (v.mass+a.mass+d.mass)
  rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at l
  obtain ⟨p,q⟩ := price_app h x y
  obtain ⟨i,j⟩ := one_app h x y
  suffices z : ∀ k, 2 ≤ k →
      (v.len = k+1 ∧ v.cost 0+1 = 2^(k+1) ∨ a.len = k+1 ∧ a.cost 0+1 = 2^(k+1)) →
      d.len = k+3 → Gap k (d.cost 0+1) from
    ⟨⟨by omega,fun w => p w 0,fun w => .inl (i w),fun k t b r => z k t (.inl ⟨b,r⟩)⟩,
      by omega,fun w => q w 0,j,fun k t b r => z k t (.inr ⟨b,r⟩)⟩
  intro k hk target size
  have big := Nat.pow_le_pow_right (n := 2) (by omega) hk
  rcases heads f with hn|⟨b,rfl⟩|⟨b,w,s,rfl⟩
  · obtain ⟨m,t⟩ := neutral_extend (s := []) hn x y
    rw [h.unique (.app m),(Tr.snoc_eq t a).2.1]
    have := cap x
    have := cap y
    rw [Nat.pow_succ] at target
    intro lo
    rcases target with r|r
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (show a.len ≤ 2 by omega); omega
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (show v.len ≤ 2 by omega); omega
  · cases x with
    | lam body =>
      cases h with
      | app h =>
        cases h with
        | @cut _ _ _ r _ hr ha =>
          rw [ha.unique y] at *
          have lr : r.len ≤ k+2 := by simp only [Tr.len] at size; omega
          have cv : v.len + a.len < k+3 := by
            obtain ⟨_,q,_,m,pay⟩ := (inverse_pair syntaxLaws.toLaws r).2
              (σ := extend u T.var) (t := b) hr
            rw [q.unique body] at m pay
            cases bit : occurs 0 b with
            | true =>
              have z := pay bit y (r.mass+v.mass+a.mass)
              rw [v.stable (by omega),a.stable (by omega),r.stable (by omega)] at z
              omega
            | false =>
              have z := m (r.mass+v.mass)
              rw [v.stable (by omega),r.stable (by omega)] at z
              simp [Tr.len,bit] at size; omega
          simp [Tr.cost]
          rw [show 1+r.cost 0+a.cost 0+1 = r.cost 0+1+(a.cost 0+1) by omega]
          rcases target with t|t
          · have := Nat.pow_le_pow_right (n := 2) (by omega) (show a.len ≤ 1 by omega)
            have := cap y
            exact light hr lr (by omega) (by omega)
          · rw [Nat.pow_succ] at t
            cases bit : occurs 0 b with
            | true =>
              have := (argument_le syntaxLaws.toLaws hr y bit).2 0
              intro _ hi; omega
            | false =>
              simp [Tr.len,bit] at size
              have := Nat.pow_le_pow_right (n := 2) (by omega) (show r.len ≤ 1 by omega)
              have := cap hr
              intro lo; omega
  · rw [← apps_snoc] at h
    obtain ⟨r,z,hr,hz,rfl⟩ := split_redex h
    obtain ⟨b',m,hb,hm,rfl⟩ := split_redex x
    rw [hm.unique hz] at *
    have lt : z.len < (Tr.cut (occurs 0 b) b' z).len := by
      cases bit : occurs 0 b with
      | true =>
        have := (argument_le syntaxLaws.toLaws (eval_iff.mp hb) hz bit).1
        simp [Tr.len]; omega
      | false => simp [Tr.len]; omega
    have lr : r.len ≤ k+2 := by simp only [Tr.len] at size; omega
    simp [Tr.cost]
    rw [show 1+r.cost 0+z.cost 0+1 = r.cost 0+1+(z.cost 0+1) by omega]
    rcases target with ⟨t,c⟩|t
    · have top := (Tr.peak_iff _ x.good).mp (by rw [t]; exact c)
      cases bit : occurs 0 b with
      | false =>
        rw [bit] at top t
        simp [Tr.Peak,Tr.len] at top t; omega
      | true =>
        rw [bit] at top t size
        have e := (z.peak_iff hz.good).mpr top.2.1
        have := top.2.2
        simp [Tr.len] at t size
        rw [show z.len = k by omega] at e
        intro lo _
        obtain ⟨i,_,u⟩ := Upper.band hr (k+1) (by omega) (by rw [Nat.pow_succ]; omega)
        rw [Nat.pow_succ] at u
        exact ⟨i,by omega⟩
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (show z.len ≤ 1 by omega)
      have := cap hz
      exact light hr lr (by omega) (by omega)

/-- Exclude a peak argument two steps below the residual unless the
    excess over three eighths of the residual maximum is a power of two. -/
theorem two_step {b u s r a k} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (hk : 2 ≤ k) (la : a.len = k+1)
    (ca : a.cost 0+1 = 2^(k+1)) (lr : r.len = k+3)
    (lo : 3*2^k < r.cost 0+1) (hi : r.cost 0+1 < 4*2^k) :
    ∃ i : Nat, r.cost 0+1 = 3*2^k+2^i := by
  by_cases z : 3*2^k+2 < r.cost 0+1
  · have f := through_used (R := Two) (fun _ => ⟨Nat.le_refl _,fun _ => rfl,by omega,fun _ _ _ _ _ => by omega⟩) chain twoApp hr ha bit
    exact f.2.2.2 k hk la ca lr z hi
  by_cases h : r.cost 0+1 = 3*2^k+1
  · exact ⟨0,h⟩
  exact ⟨1,by omega⟩

end FrontierResearch.Arithmetic
