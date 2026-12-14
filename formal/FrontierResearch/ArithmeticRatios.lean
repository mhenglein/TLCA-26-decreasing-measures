import FrontierResearch.ArithmeticPeak

namespace FrontierResearch.Arithmetic

private def Above (d : Tr) := 2^d.len < 2*(d.cost 0+1)
private def Runner (d : Tr) := 4*(d.cost 0+1) = 3*2^d.len
private def Nine (d : Tr) := 16*(d.cost 0+1) = 9*2^d.len
private def Scale (a d : Tr) := ∃ i, d.len = a.len+i ∧ d.cost 0+1 = (a.cost 0+1)*2^i

private theorem comp {a b d} (i : Scale a b) (j : Scale b d) : Scale a d := by
  obtain ⟨x,l,c⟩ := i
  obtain ⟨y,u,w⟩ := j
  exact ⟨x+y,by omega,by rw [w,c,Nat.pow_add,Nat.mul_assoc]⟩

private theorem same {a d} (h : Scale a d) (x y : Nat) :
    x*(d.cost 0+1) = y*2^d.len ↔ x*(a.cost 0+1) = y*2^a.len := by
  obtain ⟨i,l,c⟩ := h
  rw [l,c,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos i),fun z => by rw [z]⟩

private theorem above {a d} (s : Scale a d) (h : Above d) : Above a := by
  obtain ⟨i,l,c⟩ := s
  unfold Above at *
  rw [l,c,Nat.pow_add,← Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right h

private def Rel (a d : Tr) := Above d →
  (a.cost 0+1 = 2^a.len ∨ Scale a d ∨ (Runner a ∧ Nine d))

private theorem trans {a b d} (i : Rel a b) (j : Rel b d) : Rel a d := by
  intro h
  rcases j h with z|s|⟨r,n⟩
  · have one := Nat.two_pow_pos b.len
    rcases i (by unfold Above; omega) with p|t|⟨_,q⟩
    · exact .inl p
    · left; simpa using (same t 1 1).mp (by simp [z])
    · unfold Nine at q; omega
  · rcases i (above s h) with z|t|⟨r,n⟩
    · exact .inl z
    · exact .inr (.inl (comp t s))
    · exact .inr (.inr ⟨r,(same s 16 9).mpr n⟩)
  · have one := Nat.two_pow_pos b.len
    unfold Runner at r
    rcases i (by unfold Above; omega) with z|s|⟨_,q⟩
    · exact .inl z
    · exact .inr (.inr ⟨(same s 4 3).mp r,n⟩)
    · unfold Nine at q; omega

private theorem cap {t s d} (h : Eval t s d) : d.cost 0+1 ≤ 2^d.len := by
  have e := (Tr.envelope h.good 0).2
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at e; omega

private theorem tiny {t s a d} (x : Eval t s a) (l : a.len ≤ 1) : Rel a d := by
  have := cap x
  have := (Tr.envelope x.good 0).1
  intro _
  left
  rcases show a.len = 0 ∨ a.len = 1 by omega with e|e <;> simp only [e] at * <;> omega

private theorem pow {i j : Nat} (h : i ≤ j) : 2^i ≤ 2^j :=
  Nat.pow_le_pow_right (by omega) h

private theorem runner {t s a} (ha : Eval t s a) (hi : 2*2^a.len < 3*(a.cost 0+1)) :
    a.Peak ∨ Runner a := by
  by_cases p : a.Peak
  · exact .inl p
  have ne := mt (a.peak_iff ha.good).mp p
  right
  unfold Runner
  cases l : a.len with
  | zero => rw [l] at hi ne; have := cap ha; rw [l] at this; omega
  | succ k =>
    rw [l,Nat.pow_succ] at hi ne
    obtain ⟨i,le,e⟩ := Upper.band ha k l (by omega)
    by_cases h : i = k
    · rw [h] at e; omega
    by_cases h' : i+1 = k
    · rw [← h',Nat.pow_succ] at e
      rw [← h',Nat.pow_succ,Nat.pow_succ]; omega
    have w := pow (show i+2 ≤ k by omega)
    simp only [Nat.pow_succ] at w; omega

private theorem cutCases {b u s r a} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (h : Above (.cut (occurs 0 b) r a)) :
    (r.Peak ∧ a.Peak) ∨
    (occurs 0 b = true ∧ ((a.len = r.len ∧ r.cost 0 = a.cost 0) ∨
      (a.len+1 = r.len ∧ (a.Peak ∨ (Runner a ∧ Nine (.cut true r a)))))) := by
  have cr := cap hr
  have ca := cap ha
  cases bit : occurs 0 b with
  | false =>
    left
    simp [Above,Tr.cost,Tr.len,bit] at h
    rw [show 1+r.len+a.len = r.len+a.len+1 by omega,Nat.pow_succ] at h
    have total : 2^r.len+2^a.len ≤ 2^(r.len+a.len)+1 := by
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos r.len)
      obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos a.len)
      rw [Nat.pow_add,hx,hy,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]; omega
    exact ⟨(r.peak_iff hr.good).mp (by omega),(a.peak_iff ha.good).mp (by omega)⟩
  | true =>
    by_cases top : r.Peak
    · have := Lower.used hr ha bit
      unfold Lower.Below at this
      have := (r.peak_iff hr.good).mpr top
      exact .inl ⟨top,(a.peak_iff ha.good).mp (by omega)⟩
    right
    refine ⟨rfl,?_⟩
    by_cases e : a.len = r.len
    · exact .inl ⟨e,(price_used hr ha bit e 0).symm⟩
    have ub := hr.isolated.resolve_left (mt (r.peak_iff hr.good).mp top)
    have le := (argument_le syntaxLaws.toLaws hr ha bit).1
    simp [Above,Tr.cost,Tr.len,bit] at h
    rw [Nat.add_comm 1 r.len,Nat.pow_succ] at h
    have l : r.len = a.len+1 := by
      apply Classical.byContradiction; intro ne
      have x := pow (show a.len+2 ≤ r.len by omega)
      simp only [Nat.pow_succ] at x; omega
    rw [l,Nat.pow_succ] at h ub
    refine .inr ⟨l.symm,?_⟩
    rcases one_step hr ha bit l with z|z
    · exact .inl ((a.peak_iff ha.good).mp (by omega))
    · rcases runner ha (by omega) with p|p
      · exact .inl p
      refine .inr ⟨p,?_⟩
      unfold Runner at p
      simp [Nine,Tr.len,Tr.cost,l,Nat.add_comm 1 (a.len+1),Nat.pow_succ]
      omega

private theorem peel {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) : v.len+a.len ≤ d.len := by
  obtain ⟨_,_,e,g,_,c⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
  rw [e.unique x,g.unique y] at c
  have l := c (v.mass+a.mass+d.mass)
  rwa [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at l

private theorem neutral {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (n : Neutral f) (big : Above d) :
    0 < v.len → 0 < a.len → v.Peak ∧ a.Peak := by
  intro i j
  obtain ⟨e,p⟩ := neutral_extend (s := []) n x y
  unfold Above at big
  rw [h.unique (.app e),(Tr.snoc_eq p a).2.1,(Tr.snoc_eq p a).2.2] at big
  have l := cap x
  have r := cap y
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show v.len ≠ 0 by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show a.len ≠ 0 by omega)
  have s : 2^k+2^m ≤ 2^(k+m)+1 := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos k)
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos m)
    rw [Nat.pow_add,hz,hw,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]; omega
  rw [show v.len+a.len = k+m+2 by omega,Nat.pow_succ,Nat.pow_succ] at big
  rw [← (v.peak_iff x.good),← (a.peak_iff y.good)]
  simp only [hk,hm,Nat.pow_succ] at l r ⊢
  omega

private theorem equalRel {a d : Tr} (l : d.len = a.len) (c : d.cost 0 = a.cost 0) :
    Rel a d := fun _ => .inr (.inl ⟨0,l,by simp [c]⟩)

private theorem appRel {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) : Rel v d ∧ Rel a d := by
  suffices p : Above d → Rel v d ∧ Rel a d from
    ⟨fun z => (p z).1 z,fun z => (p z).2 z⟩
  intro big
  have le := peel h x y
  obtain ⟨pv,pa⟩ := price_app h x y
  by_cases e : d.len = v.len
  · exact ⟨equalRel e (pv e 0),tiny y (by omega)⟩
  by_cases g : d.len = a.len
  · exact ⟨tiny x (by omega),equalRel g (pa g 0)⟩
  rcases heads f with hn|⟨b,rfl⟩|⟨b,w,s,rfl⟩
  · obtain ⟨hg,p⟩ := neutral_extend (s := []) hn x y
    rw [h.unique (.app hg),(Tr.snoc_eq p a).2.2] at e g
    obtain ⟨i,j⟩ := neutral h x y hn big (by omega) (by omega)
    exact ⟨fun _ => .inl ((v.peak_iff x.good).mpr i),fun _ => .inl ((a.peak_iff y.good).mpr j)⟩
  · cases x with
    | lam body =>
      cases h with
      | app h =>
        cases h with
        | @cut _ _ _ r _ hr ha =>
          rw [ha.unique y] at *
          rcases cutCases hr ha big with ⟨r,t⟩|⟨bit,k⟩
          · have z := peak_reflect (σ := extend u T.var) body hr r
            exact ⟨fun _ => .inl ((v.peak_iff body.good).mpr z),
              fun _ => .inl ((a.peak_iff y.good).mpr t)⟩
          rw [bit] at le ⊢
          simp [Tr.len] at le
          obtain ⟨_,q,_,_,pay⟩ := (inverse_pair syntaxLaws.toLaws r).2
            (σ := extend u T.var) (t := b) hr
          rw [q.unique body] at pay
          have l := pay bit y (r.mass+v.mass+a.mass)
          rw [v.stable (by omega),a.stable (by omega),r.stable (by omega)] at l
          refine ⟨tiny body (by omega),?_⟩
          intro _
          rcases k with ⟨l,c⟩|⟨_,p|p⟩
          · exact .inr (.inl ⟨1,by simp [Tr.len]; omega,by simp [Tr.cost]; omega⟩)
          · exact .inl ((a.peak_iff y.good).mpr p)
          · exact .inr (.inr p)
  · rw [← apps_snoc] at h
    obtain ⟨r,k,hr,hk,rfl⟩ := split_redex h
    obtain ⟨t,j,ht,hj,rfl⟩ := split_redex x
    rw [hj.unique hk] at *
    have cases' := cutCases (eval_iff.mp hr) hk big
    rw [apps_snoc] at hr
    rcases cases' with
      ⟨pr,pk⟩|⟨bit,bnd⟩
    · obtain ⟨pt,pu,z⟩ := peak_app hr ht y pr
      simp only [Tr.len] at e le
      have zt : t.len = 0 := by omega
      have zk : k.len = 0 := by
        cases bit : occurs 0 b with
        | true =>
          have := (argument_le syntaxLaws.toLaws (eval_iff.mp ht) hk bit).1
          omega
        | false =>
          simp [Above,Tr.len,Tr.cost,bit] at big
          simp [bit] at le
          have i := cap hr
          have j := cap hk
          by_cases q : k.len = 0
          · exact q
          have b1 := pow (show k.len+1 ≤ r.len+k.len by omega)
          have b2 := pow (show r.len+1 ≤ r.len+k.len by omega)
          rw [show 1+r.len+k.len = r.len+k.len+1 by omega,Nat.pow_succ] at big
          rw [Nat.pow_succ] at b1 b2; omega
      exact ⟨tiny x (by simp [Tr.len,zt,zk]),fun _ => .inl ((a.peak_iff y.good).mpr pu)⟩
    · have lt := (argument_le syntaxLaws.toLaws (eval_iff.mp ht) hk bit).1
      rw [bit] at le e ⊢
      simp [Tr.len] at le e
      have eq : k.len = t.len := by omega
      have c := price_used (eval_iff.mp ht) hk bit eq 0
      refine ⟨?_,tiny y (by omega)⟩
      intro _
      rcases bnd with z|⟨_,p|⟨p,q⟩⟩
      · omega
      · have := (k.peak_iff hk.good).mpr p
        left
        simp [Tr.len,Tr.cost,← eq,Nat.add_comm 1 k.len,Nat.pow_succ]; omega
      · refine .inr (.inr ⟨?_,q⟩)
        unfold Runner at p ⊢
        simp [Tr.len,Tr.cost,← eq,Nat.add_comm 1 k.len,Nat.pow_succ]; omega

/-- Below an upper-half residual, a used argument is maximal, has the
    same normalized price, or is a runner-up below a 9/16 residual. -/
theorem ratios {b u s r a} (hr : Eval (inst b u) s r)
    (ha : Eval u [] a) (bit : occurs 0 b = true) (h : 2^r.len < 2*(r.cost 0+1)) :
    a.cost 0+1 = 2^a.len ∨
    (∃ i, r.len = a.len+i ∧ r.cost 0+1 = (a.cost 0+1)*2^i) ∨
    (4*(a.cost 0+1) = 3*2^a.len ∧ 16*(r.cost 0+1) = 9*2^r.len) :=
  through_used (R := Rel) (fun _ => equalRel rfl rfl) trans appRel hr ha bit h

private theorem positiveRatio {a d} (z : Above d) (h : Rel a d) : Above a := by
  rcases h z with p|k|⟨h,_⟩
  · have := Nat.two_pow_pos a.len; unfold Above; omega
  · exact above k z
  · have := Nat.two_pow_pos a.len; unfold Runner at h; unfold Above; omega

theorem above_app {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (z : 2^d.len < 2*(d.cost 0+1)) :
    2^v.len < 2*(v.cost 0+1) ∧ 2^a.len < 2*(a.cost 0+1) :=
  ⟨positiveRatio z (appRel h x y).1,positiveRatio z (appRel h x y).2⟩

end FrontierResearch.Arithmetic
