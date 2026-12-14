import FrontierResearch.ArithmeticBand

namespace FrontierResearch.Arithmetic

private theorem peel {f u d} (h : Eval (.app f u) [] d) :
    ∃ v a, Eval f [] v ∧ Eval u [] a ∧ 1+v.mass+a.mass ≤ d.mass ∧ v.len+a.len ≤ d.len := by
  obtain ⟨v,a,e,g,m,c⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
  have l := c (v.mass+a.mass+d.mass)
  rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at l
  exact ⟨_,_,e,g,m,l⟩

private theorem leSub {σ t v d} (h : Eval (sub σ t) [] d) (x : Eval t [] v) :
    v.len ≤ d.len := by
  obtain ⟨_,g,_,c,_⟩ := (inverse_pair syntaxLaws.toLaws _).2 h
  rw [g.unique x] at c
  have l := c (v.mass+d.mass)
  rwa [v.stable (by omega),d.stable (by omega)] at l

private theorem appLe {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) : v.len+a.len ≤ d.len := by
  obtain ⟨_,_,e,g,_,l⟩ := peel h
  rwa [← e.unique x,← g.unique y]

private theorem argLt {b u s r a} (h : Eval (inst b u) s r)
    (y : Eval u [] a) : a.len < (Tr.cut (occurs 0 b) r a).len := by
  cases bit : occurs 0 b with
  | false => simp [Tr.len]; omega
  | true =>
    have := (argument_le syntaxLaws.toLaws h y bit).1
    simp [Tr.len]; omega

-- If an immediate subterm accounts for all steps after substitution,
-- it already did so before substitution.
private theorem backApp {σ f u d v a e w c} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (g : Eval (sub σ (.app f u)) [] e)
    (j : Eval (sub σ f) [] w) (k : Eval (sub σ u) [] c) :
    (e.len = w.len → d.len = v.len) ∧ (e.len = c.len → d.len = a.len) := by
  induction n : d.mass using Nat.strongRecOn generalizing f u d v a e w c with
  | ind n ih =>
    have le := appLe g j k
    rcases heads f with hn|⟨b,rfl⟩|⟨b,z,s,rfl⟩
    · obtain ⟨t,p⟩ := neutral_extend (s := []) hn x y
      rw [h.unique (.app t),(Tr.snoc_eq p a).2.2]
      have := leSub j x
      have := leSub k y
      omega
    · cases j with
      | lam body =>
        cases g with
        | app g =>
          cases g with
          | @cut _ _ _ r _ hr ha =>
            have := argLt hr ha
            have := leSub (σ := extend (sub σ u) T.var) hr body
            rw [ha.unique k] at *
            simp only [Tr.len] at *
            omega
    · rw [sub,sub_apps,sub,sub,← apps_snoc] at g
      rw [sub_apps,sub,sub] at j
      rw [← apps_snoc] at h
      obtain ⟨r,t,hr,ht,rfl⟩ := split_redex h
      obtain ⟨p,m,hp,hm,rfl⟩ := split_redex x
      obtain ⟨r',t',gr,gt,rfl⟩ := split_redex g
      obtain ⟨p',m',gp,gm,rfl⟩ := split_redex j
      rw [hm.unique ht,gm.unique gt] at *
      rw [apps_snoc] at hr
      rw [apps_snoc,← sub_inst,← sub_apps] at gr
      rw [← sub_inst,← sub_apps] at gp
      have q := ih r.mass (by simp [Tr.mass] at *; omega) hr hp y gr gp k rfl
      have := appLe gr gp k
      simp only [Tr.len] at *
      omega

private theorem backSub {b τ σ d d' a a' i}
    (h : Eval (sub τ b) [] d) (g : Eval (sub σ (sub τ b)) [] d')
    (x : Eval (τ i) [] a) (y : Eval (sub σ (τ i)) [] a')
    (bit : occurs i b = true) (eq : d'.len = a'.len) : d.len = a.len := by
  induction b generalizing τ σ i d d' with
  | var j =>
    have e : i = j := by simpa [occurs] using bit
    subst j
    rw [h.unique x]
  | lam b ih =>
    cases h with
    | lam h =>
      cases g with
      | lam g =>
        have z : Eval (sub (liftSub σ) (liftSub τ (i+1))) [] a' := by
          change Eval (sub _ (ren Nat.succ (τ i))) [] a'
          rw [sub_ren]
          have p := y.renaming Nat.succ
          rw [ren_sub] at p
          exact p
        exact ih (i := i+1) h g (x.renaming Nat.succ) z bit eq
  | app f u il ir =>
    obtain ⟨_,_,p,q,_,_⟩ := peel h
    obtain ⟨_,_,p',q',_,l⟩ := peel g
    have r := backApp h p q g p' q'
    rcases Bool.or_eq_true_iff.mp bit with e|e
    · have z := (price_sub (σ := sub σ ∘ τ) (b := f) (i := i)
        (by rw [← sub_sub]; exact p') y e).1
      exact (r.1 (by omega)).trans (il p p' x y e (by omega))
    · have z := (price_sub (σ := sub σ ∘ τ) (b := u) (i := i)
        (by rw [← sub_sub]; exact q') y e).1
      exact (r.2 (by omega)).trans (ir q q' x y e (by omega))

private theorem backUsed {b u s σ r r' a a'}
    (h : Eval (apps (inst b u) s) [] r) (g : Eval (sub σ (apps (inst b u) s)) [] r')
    (x : Eval u [] a) (y : Eval (sub σ u) [] a')
    (bit : occurs 0 b = true) (eq : r'.len = a'.len) : r.len = a.len := by
  have aux : ∀ (s : List T) {t d d'}, Eval (apps t s) [] d → Eval (sub σ (apps t s)) [] d' →
      ∃ e e', Eval t [] e ∧ Eval (sub σ t) [] e' ∧ e'.len ≤ d'.len ∧
        (e'.len = d'.len → e.len = d.len) := by
    intro l
    induction l with
    | nil => exact fun h g => ⟨_,_,h,g,Nat.le_refl _,fun _ => rfl⟩
    | cons z l ih =>
      intro t d d' h g
      obtain ⟨_,_,f,f',le,same⟩ := ih (t := .app t z) h g
      obtain ⟨_,_,k,v,_,_⟩ := peel f
      obtain ⟨_,_,k',v',_,ll⟩ := peel f'
      have bk := backApp f k v f' k' v'
      exact ⟨_,_,k,k',by omega,by omega⟩
  obtain ⟨_,_,f,f',le,same⟩ := aux s h g
  have z := (price_sub (σ := sub σ ∘ extend u T.var) (b := b) (i := 0)
    (by rw [← sub_sub]; exact f') y bit).1
  exact (same (by omega)).symm.trans
    (backSub (τ := extend u T.var) (i := 0) f f' x y bit (by omega))

private theorem cap {t s d} (h : Eval t s d) : d.cost 0+1 ≤ 2^d.len := by
  have e := (Tr.envelope h.good 0).2
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at e; omega

private theorem peakBelow {t s a d} (h : Eval t s a) (g : d.Good) (p : d.Peak)
    (l : Lower.Below a d) : a.Peak := by
  have := (d.peak_iff g).mpr p
  have := cap h
  unfold Lower.Below at l
  exact (a.peak_iff h.good).mp (by omega)

-- In a peak application a nonzero left prefix must already pay for
-- the whole term. In particular no nonzero trailing work can be hidden.
theorem peak_app {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (p : d.Peak) :
    v.Peak ∧ a.Peak ∧ (v.len = 0 ∨ v.len = d.len) := by
  obtain ⟨i,j⟩ := Lower.app h x y
  refine ⟨peakBelow x h.good p i,peakBelow y h.good p j,?_⟩
  have le := appLe h x y
  rcases heads f with hn|⟨b,rfl⟩|⟨b,w,s,rfl⟩
  · obtain ⟨hg,plain⟩ := neutral_extend (s := []) hn x y
    have e := (d.peak_iff h.good).mpr p
    rw [h.unique (.app hg),(Tr.snoc_eq plain a).2.2,(Tr.snoc_eq plain a).2.1] at e
    rw [h.unique (.app hg),(Tr.snoc_eq plain a).2.2]
    have := cap x
    have := cap y
    by_cases r : v.len = 0
    · exact .inl r
    by_cases z : a.len = 0
    · right; omega
    have s := Nat.pow_le_pow_right (n := 2) (by omega) (show v.len+1 ≤ v.len+a.len by omega)
    have t := Nat.pow_le_pow_right (n := 2) (by omega) (show a.len+1 ≤ v.len+a.len by omega)
    rw [Nat.pow_succ] at s t; omega
  · cases x with
    | lam body =>
      cases h with
      | app h =>
        cases h with
        | @cut _ _ _ r _ hr ha =>
          rw [ha.unique y] at *
          obtain ⟨_,q,_,_,pay⟩ := (inverse_pair syntaxLaws.toLaws r).2
            (t := b) (σ := extend u T.var) hr
          rw [q.unique body] at pay
          have := leSub (σ := extend u T.var) hr body
          cases bit : occurs 0 b with
          | true =>
            rw [bit] at p
            have eq := p.2.2
            have ll := pay bit y (v.mass+a.mass+r.mass)
            rw [v.stable (by omega),a.stable (by omega),r.stable (by omega)] at ll
            left; omega
          | false =>
            rw [bit] at p
            left; have := p.1; omega
  · rw [← apps_snoc] at h
    obtain ⟨r,k,hr,hk,rfl⟩ := split_redex h
    obtain ⟨q,z,hq,hz,rfl⟩ := split_redex x
    rw [hz.unique hk] at *
    have lt := argLt (eval_iff.mp hq) hk
    cases bit : occurs 0 b with
    | true =>
      rw [bit] at p le lt
      have := p.2.2
      simp [Tr.len] at le lt ⊢; omega
    | false =>
      rw [bit] at p le lt
      have := p.1
      simp [Tr.len] at le lt ⊢; omega

/-- Maximality after an arbitrary substitution forces maximality of
    the original term at its own length. No typing assumptions are needed. -/
theorem peak_reflect {σ t d e} (h : Eval t [] d) (g : Eval (sub σ t) [] e)
    (p : e.Peak) : d.Peak := by
  induction n : d.mass using Nat.strongRecOn generalizing σ t d e with
  | ind n ih =>
    induction t generalizing σ with
    | var => cases h; trivial
    | lam t it =>
      cases h with
      | lam h =>
        cases g with
        | lam g => exact it h g
    | app f u _ _ =>
      rcases heads (.app f u) with hn|⟨_,bad⟩|⟨b,v,s,eq⟩
      · cases hn with
        | app hn =>
          obtain ⟨x,y,hx,hy,m,_⟩ := peel h
          obtain ⟨x',y',gx,gy,_,l⟩ := peel g
          obtain ⟨px,py,q⟩ := peak_app g gx gy p
          have xx := ih x.mass (by omega) hx gx px rfl
          have yy := ih y.mass (by omega) hy gy py rfl
          have := leSub gx hx
          have := leSub gy hy
          have z : x.len = 0 ∨ y.len = 0 := by omega
          obtain ⟨j,w⟩ := neutral_extend (s := []) hn hx hy
          apply (d.peak_iff h.good).mp
          rw [h.unique (.app j),(Tr.snoc_eq w y).2.2,(Tr.snoc_eq w y).2.1]
          have i := (x.peak_iff hx.good).mpr xx
          have k := (y.peak_iff hy.good).mpr yy
          rcases z with z|z <;> simp [z] at i k ⊢ <;> omega
      · contradiction
      · rw [eq] at h g
        rw [sub_apps,sub,sub] at g
        obtain ⟨r,a,hr,ha,rfl⟩ := split_redex h
        obtain ⟨r',a',gr,ga,rfl⟩ := split_redex g
        rw [← sub_inst,← sub_apps] at gr
        rw [occ_bound] at p
        cases bit : occurs 0 b with
        | false =>
          rw [bit] at p
          have := leSub gr hr
          have := leSub ga ha
          simp only [Tr.Peak] at p ⊢; omega
        | true =>
          rw [bit] at p
          exact ⟨ih _ (by simp [Tr.mass] at n; omega) hr gr p.1 rfl,
            ih _ (by simp [Tr.mass] at n; omega) ha ga p.2.1 rfl,
            (backUsed hr gr ha ga bit p.2.2.symm).symm⟩



private theorem mix {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (big : High d)
    (l : 0 < v.len) (r : 0 < a.len) : v.len = 1 ∧ a.Peak := by
  have z := appLe h x y
  have small : a.len = 1 → a.Peak := by
    intro e
    have := (Tr.envelope y.good 0).1
    have c := cap y
    apply (a.peak_iff y.good).mp
    rw [e] at c this ⊢; omega
  by_cases s : d.len < 3
  · exact ⟨by omega,small (by omega)⟩
  have jump : v.len+1 ≠ d.len := by
    intro b
    have := (one_app h x y).1 b.symm
    have := cap x
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ v.len by omega)
    unfold High at big
    rw [← b,Nat.pow_succ] at big; omega
  rcases heads f with hn|⟨b,rfl⟩|⟨b,w,k,rfl⟩
  · obtain ⟨e,g⟩ := neutral_extend (s := []) hn x y
    rw [h.unique (.app e),(Tr.snoc_eq g a).2.2] at z s jump
    have i := cap x
    have j := cap y
    have q := Nat.pow_le_pow_right (n := 2) (by omega) (show v.len+2 ≤ v.len+a.len by omega)
    have p := Nat.pow_le_pow_right (n := 2) (by omega) (show a.len+1 ≤ v.len+a.len by omega)
    unfold High at big
    rw [h.unique (.app e),(Tr.snoc_eq g a).2.1,(Tr.snoc_eq g a).2.2] at big
    simp only [Nat.pow_succ] at q p
    omega
  · have z' : v.len + a.len < d.len := by cases x with | lam body => exact lamLen h body y
    cases h with
    | app h =>
      cases h with
      | cut hr ha =>
        rw [ha.unique y] at *
        obtain ⟨bit,z''⟩ := high_cut hr y big (by omega)
        simp [bit,Tr.len] at z'
        rcases z'' with q|q
        · omega
        exact ⟨by omega,q.2.1⟩
  · rw [← apps_snoc] at h
    obtain ⟨d',a',hr,ha,rfl⟩ := split_redex h
    obtain ⟨t,j,ht,hj,rfl⟩ := split_redex x
    rw [hj.unique ha] at *
    obtain ⟨bit,p⟩ := high_cut (eval_iff.mp hr) ha big (by omega)
    have := (argument_le syntaxLaws.toLaws (eval_iff.mp ht) ha bit).1
    simp [bit,Tr.len] at z jump
    omega

/-- A substitution attaining one of the top two prices starts from
    a term at or above its own midpoint. -/
theorem runner_reflect {σ t d e} (h : Eval t [] d) (g : Eval (sub σ t) [] e)
    (big : High e) : 2^d.len ≤ 2*(d.cost 0+1) := by
  induction n : d.mass using Nat.strongRecOn generalizing σ t d e with
  | ind n ih =>
    by_cases s : d.len ≤ 2
    · have := (Tr.envelope h.good 0).1
      rcases show d.len = 0 ∨ d.len = 1 ∨ d.len = 2 by omega with w|w|w <;>
        rw [w] at this ⊢ <;> omega
    have size : 3 ≤ e.len := by have := leSub g h; omega
    induction t generalizing σ with
    | var => cases h; contradiction
    | lam t it =>
      cases h with
      | lam h =>
        cases g with
        | lam g => exact it h g
    | app f u _ _ =>
      rcases heads (.app f u) with hn|⟨_,bad⟩|⟨b,v,l,eq⟩
      · cases hn with
        | app hn =>
          obtain ⟨x,y,hx,hy,m,_⟩ := peel h
          obtain ⟨x',y',gx,gy,_,_⟩ := peel g
          obtain ⟨px,py⟩ := high_app g gx gy big
          have xx := ih x.mass (by omega) hx gx px rfl
          have yy := ih y.mass (by omega) hy gy py rfl
          obtain ⟨j,w⟩ := neutral_extend (s := []) hn hx hy
          rw [h.unique (.app j),(Tr.snoc_eq w y).2.2,(Tr.snoc_eq w y).2.1]
          by_cases a : x.len = 0
          · rw [a,Nat.zero_add]; omega
          by_cases c : y.len = 0
          · rw [c,Nat.add_zero]; omega
          have := leSub gx hx
          have := leSub gy hy
          obtain ⟨l,p⟩ := mix g gx gy big (by omega) (by omega)
          have z := (y.peak_iff hy.good).mpr (peak_reflect hy gy p)
          rw [show x.len=1 by omega,Nat.add_comm 1 y.len,Nat.pow_succ]; omega
      · contradiction
      · rw [eq] at h g
        rw [sub_apps,sub,sub] at g
        obtain ⟨r,a,hr,ha,rfl⟩ := split_redex h
        obtain ⟨r',a',gr,ga,rfl⟩ := split_redex g
        obtain ⟨bit,z⟩ := high_cut (eval_iff.mp gr) ga big size
        rw [occ_bound] at bit
        rw [← sub_inst,← sub_apps] at gr
        simp [Tr.len,Tr.cost,bit,Nat.add_comm 1 r.len,Nat.pow_succ]
        rcases z with ⟨q,p⟩|⟨_,_,p⟩
        · have eq := backUsed hr gr ha ga bit q.symm
          have := price_used (eval_iff.mp hr) ha bit eq.symm 0
          have := ih _ (by simp [Tr.mass] at n; omega) hr gr p rfl
          omega
        have := (r.peak_iff hr.good).mpr (peak_reflect hr gr p)
        omega

end FrontierResearch.Arithmetic
