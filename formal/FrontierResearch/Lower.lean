import FrontierResearch.Upper

namespace FrontierResearch.Lower

private theorem cap {d : Tr} (h : d.Good) : d.cost 0 + 1 ≤ 2^d.len := by
  have e := (Tr.envelope h 0).2
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at e; omega

private theorem pow {i j : Nat} (h : i ≤ j) : 2^i ≤ 2^j :=
  Nat.pow_le_pow_right (by omega) h

private theorem together {x y n : Nat} (h : x+y ≤ n) : 2^x+2^y ≤ 2^n+1 := by
  have a : 1 ≤ 2^x := Nat.one_le_pow _ _ (by omega)
  have b : 1 ≤ 2^y := Nat.one_le_pow _ _ (by omega)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le b
  have c := pow h
  rw [Nat.pow_add,hs,ht,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at c
  omega

/-- Order traces by the absolute shortfall from their respective maxima. -/
def Below (a d : Tr) := d.cost 0 + 2^a.len ≤ a.cost 0 + 2^d.len

private theorem chain {u t d} (i : Below u t) (j : Below t d) : Below u d := by
  unfold Below at *; omega

private theorem lower_cut {d e r a : Tr} (hr : r.Good) (ha : a.Good)
    (c : d.cost 0 = 1 + r.cost 0 + a.cost 0) (l : r.len < d.len)
    (f : a.len + e.len < d.len) : Below e d := by
  have q := together (show a.len+e.len ≤ d.len-1 by omega)
  have := cap ha
  have := cap hr
  have := pow (show r.len ≤ d.len-1 by omega)
  have g : 2^d.len = 2^(d.len-1)*2 := by
    conv => lhs; rw [show d.len = d.len-1+1 by omega,Nat.pow_succ]
  unfold Below; omega

private theorem pay {d r a : Tr} (hr : r.Good)
    (c : d.cost 0 = 1 + r.cost 0 + a.cost 0) (l : r.len < d.len)
    {e : Tr} (le : a.cost 0 ≤ e.cost 0) (f : e.len < d.len) : Below e d := by
  have := cap hr
  have := pow (show r.len ≤ d.len-1 by omega)
  have := pow (show e.len ≤ d.len-1 by omega)
  have g : 2^d.len = 2^(d.len-1)*2 := by
    conv => lhs; rw [show d.len = d.len-1+1 by omega,Nat.pow_succ]
  unfold Below; omega

theorem app {d : Tr} {f u v a} (h : Eval (.app f u) [] d)
    (hf : Eval f [] v) (ha : Eval u [] a) : Below v d ∧ Below a d := by
  obtain ⟨_,_,q,g,_,c⟩ := (inverse_pair syntaxLaws.toLaws d).1 h
  rw [q.unique hf,g.unique ha] at c
  have le := c (v.mass+a.mass+d.mass)
  rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at le
  rcases heads f with hn | ⟨b,rfl⟩ | ⟨b,w,s,rfl⟩
  · obtain ⟨hg,p⟩ := neutral_extend (s := []) hn hf ha
    have e := h.unique (.app hg)
    have := together le
    have := cap ha.good
    have := cap hf.good
    have val : d.cost 0 = v.cost 0 + a.cost 0 := by rw [e,(Tr.snoc_eq p a).2.1]
    unfold Below; omega
  · cases hf with
    | lam hb =>
      cases h with
      | app hh =>
        cases hh with
        | @cut _ _ _ r z hr hz =>
          rw [hz.unique ha]
          obtain ⟨_,hv,_,m,payB⟩ := (inverse_pair syntaxLaws.toLaws r).2
            (t := b) (σ := extend u T.var) hr
          rw [hv.unique hb] at m payB
          have ls : a.len + v.len < (Tr.cut (occurs 0 b) r a).len := by
            cases bit : occurs 0 b with
            | true =>
              have p := payB bit ha (r.mass + v.mass + a.mass)
              rw [v.stable (by omega),a.stable (by omega),r.stable (by omega)] at p
              simp [Tr.len]; omega
            | false =>
              have p := m (r.mass + v.mass)
              rw [v.stable (by omega),r.stable (by omega)] at p
              simp [Tr.len]; omega
          have lr : r.len < (Tr.cut (occurs 0 b) r a).len := by simp only [Tr.len]; omega
          exact ⟨lower_cut hr.good ha.good (by simp [Tr.cost]) lr ls,pay (a := a) hr.good (by simp [Tr.cost]) lr (Nat.le_refl _) (by omega)⟩
  · have eq := (price_app h hf ha).1
    rw [← apps_snoc] at h
    obtain ⟨r,e,hr,he,rfl⟩ := split_redex h
    obtain ⟨p,z,hp,hz,rfl⟩ := split_redex hf
    rw [hz.unique he] at *
    have le' : e.len < (Tr.cut (occurs 0 b) p e).len := by
      cases bit : occurs 0 b with
      | true =>
        have := (argument_le syntaxLaws.toLaws (eval_iff.mp hp) he bit).1
        simp [Tr.len]; omega
      | false => simp [Tr.len]; omega
    have lr : r.len < (Tr.cut (occurs 0 b) r e).len := by simp only [Tr.len]; omega
    refine ⟨?_,lower_cut hr.good he.good (by simp [Tr.cost]) lr (by omega)⟩
    by_cases z : (Tr.cut (occurs 0 b) r e).len = (Tr.cut (occurs 0 b) p e).len
    · unfold Below; rw [eq z 0,z]; exact Nat.le_refl _
    · exact pay (a := e) hr.good (by simp [Tr.cost]) lr (by simp [Tr.cost]) (by omega)

theorem substituted {b σ d a i} (h : Eval (sub σ b) [] d)
    (hu : Eval (σ i) [] a) (occ : occurs i b = true) : Below a d := by
  induction b generalizing σ i d with
  | var j =>
    have : i = j := by simpa [occurs] using occ
    subst j
    rw [hu.unique h]; exact Nat.le_refl _
  | lam b ih =>
    cases h with
    | lam g => exact ih (i := i+1) g (hu.renaming Nat.succ) occ
  | app f u il ir =>
    obtain ⟨_,_,hf,hv,_,_⟩ := (inverse_pair syntaxLaws.toLaws d).1 h
    have both := app h hf hv
    rcases Bool.or_eq_true_iff.mp occ with hl | hr
    · exact chain (il hf hu hl) both.1
    · exact chain (ir hv hu hr) both.2

theorem used {b u s r a} (h : Eval (inst b u) s r)
    (ha : Eval u [] a) (occ : occurs 0 b = true) : Below a r := by
  have aux : ∀ (s : List T) {t d}, Eval t s d → ∃ p, Eval t [] p ∧ Below p d := by
    intro l
    induction l with
    | nil => exact fun g => ⟨_,g,Nat.le_refl _⟩
    | cons x l ih =>
      intro t d g
      obtain ⟨_,w,hw⟩ := ih (t := .app t x) (.app g)
      obtain ⟨_,_,ht,hx,_,_⟩ := (inverse_pair syntaxLaws.toLaws _).1 w
      exact ⟨_,ht,chain (app w ht hx).1 hw⟩
  obtain ⟨_,v,p⟩ := aux s h
  exact chain (substituted (i := 0) (σ := extend u T.var) v ha occ) p


private theorem trunc {t s d k} (h : Eval t s d) (l : d.len ≤ k) :
    d.cost 0 + 1 = 2^k ∨ 4*(d.cost 0+1) ≤ 3*2^k := by
  by_cases e : d.len = k
  · simpa [Tr.Isolated,e] using h.isolated
  have b := pow (show d.len+1 ≤ k by omega)
  rw [Nat.pow_succ] at b
  have := cap h.good
  right; omega

private theorem split {m t s d u a v} (hd : Eval t s d) (ha : Eval u v a)
    (ld : d.len ≤ m+4) (la : a.len ≤ m+4) (l : d.len+a.len ≤ m+5)
    (b : d.cost 0 + a.cost 0 + 1 < 16*2^m) :
    d.cost 0 + a.cost 0 + 2 ≤ 15*2^m := by
  have cd := cap hd.good
  have ca := cap ha.good
  have x : 1 ≤ 2^m := Nat.one_le_pow _ _ (by omega)
  by_cases e : d.len = m+4
  · have i := trunc hd ld
    have j := pow (show a.len ≤ 1 by omega)
    simp only [Nat.pow_succ,Nat.pow_zero] at i j
    omega
  by_cases f : a.len = m+4
  · have i := trunc ha la
    have j := pow (show d.len ≤ 1 by omega)
    simp only [Nat.pow_succ,Nat.pow_zero] at i j
    omega
  have p := pow (show a.len ≤ m+3 by omega)
  have q := pow (show d.len ≤ m+3 by omega)
  have z : 2^a.len ≤ 2^(m+2) ∨ 2^d.len ≤ 2^(m+2) := by
    by_cases g : a.len ≤ m+2
    · exact .inl (pow g)
    exact .inr (pow (by omega))
  simp only [Nat.pow_succ] at p q z
  omega

private theorem unequal {m r a t s u} (hr : Eval t s r) (ha : Eval u [] a)
    (lr : r.len = m+4) (la : a.len < r.len) (c : a.cost 0 ≤ r.cost 0)
    (sub : Below a r) (b : r.cost 0 + 1 + (a.cost 0 + 1) < 16*2^m) :
    r.cost 0 + 1 + (a.cost 0 + 1) ≤ 15*2^m := by
  apply Classical.byContradiction
  intro large
  have ta := trunc ha (show a.len ≤ m+3 by omega)
  simp only [Nat.pow_succ] at ta
  obtain ⟨i,hi,ri⟩ := Upper.band hr (m+3) lr (by simp only [Nat.pow_succ]; omega)
  simp only [Nat.pow_succ] at ri
  by_cases h : i = m+3
  · rw [h] at ri; simp only [Nat.pow_succ] at ri; omega
  by_cases g : i = m+2
  · rw [g] at ri; simp only [Nat.pow_succ] at ri
    by_cases z : a.len ≤ m+2
    · have q := trunc ha z
      simp only [Nat.pow_succ] at q; omega
    unfold Below at sub
    rw [lr,show a.len = m+3 by omega] at sub
    simp only [Nat.pow_succ] at sub; omega
  have bound := pow (show i ≤ m+1 by omega)
  rw [Nat.pow_succ] at bound
  have al : a.len = m+3 := by
    apply Classical.byContradiction
    intro nope
    have := cap ha.good
    have x := pow (show a.len ≤ m+2 by omega)
    simp only [Nat.pow_succ] at x; omega
  obtain ⟨j,hj,aj⟩ := Upper.band ha (m+2) al (by simp only [Nat.pow_succ]; omega)
  simp only [Nat.pow_succ] at aj
  have bj : j ≤ m+1 := by
    apply Classical.byContradiction
    intro h
    rw [show j=m+2 by omega] at aj; simp only [Nat.pow_succ] at aj; omega
  have t := pow bj
  rw [Nat.pow_succ] at t
  have ie : i = m+1 := by
    apply Classical.byContradiction
    intro z
    have := pow (show i ≤ m by omega)
    omega
  have je : j = m+1 := by
    apply Classical.byContradiction
    intro z
    have := pow (show j ≤ m by omega)
    omega
  rw [ie,Nat.pow_succ] at ri
  rw [je,Nat.pow_succ] at aj
  omega

/-- Exclude a whole interval immediately below the midpoint. -/
theorem gap {t s d} (h : Eval t s d) :
    ∀ m, d.len = m+5 → d.cost 0+1 < 16*2^m → d.cost 0+1 ≤ 15*2^m := by
  induction h with
  | var => intro m l; simp [Tr.len] at l
  | app _ i | lam _ i => exact i
  | @cons i u s a d ha hd ia id =>
    intro m l b
    simp only [Tr.cost,Tr.len] at l b ⊢
    by_cases e : a.len = 0
    · have x := cap ha.good
      simp [e] at x
      exact (show a.cost 0+d.cost 0+1 ≤ 15*2^m from by
        have := id m (by omega) (by omega)
        omega)
    by_cases f : d.len = 0
    · have x := cap hd.good
      simp [f] at x
      have := ia m (by omega) (by omega)
      omega
    have := split ha hd (m := m) (by omega) (by omega) (by omega) b
    omega
  | @cut b u s r a hr ha ir ia =>
    intro m l z
    cases bit : occurs 0 b with
    | false =>
      rw [bit] at l z
      simp [Tr.len,Tr.cost] at l z ⊢
      have := split hr ha (m := m) (by omega) (by omega) (by omega) (by omega)
      omega
    | true =>
      rw [bit] at l z
      simp [Tr.len,Tr.cost] at l z ⊢
      obtain ⟨e,p⟩ := argument_le syntaxLaws.toLaws hr ha bit
      by_cases eq : a.len = r.len
      · have q := price_used hr ha bit eq 0
        cases m with
        | zero => simp at z ⊢; omega
        | succ m =>
          rw [Nat.pow_succ] at z ⊢
          have := ir m (by omega) (by omega)
          omega
      · have := unequal (m := m) hr ha (by omega) (by omega) (p 0)
          (used hr ha bit) (by omega)
        omega


private theorem triple {Γ d} (h : Profiles.Real Γ d) :
    ∃ e, Profiles.Real Γ e ∧ e.len = d.len+2 ∧ e.cost 0+1 = 3*(d.cost 0+1) := by
  obtain ⟨t,A,ht,ev⟩ := h
  have v : Has (extend A Γ) (.var 0) A := .var
  have r : Eval (inst (ids 1) t) [] (.cut true d d) := ev.keep
  have g := Eval.app (Eval.cut r ev)
  refine ⟨_,⟨_,_,Has.app (Has.lam v.keep) ht,g⟩,?_,?_⟩ <;>
    simp [Tr.len,Tr.cost,ids,occurs] <;> omega

private theorem doubles {Γ d} (h : Profiles.Real Γ d) (m) :
    ∃ e, Profiles.Real Γ e ∧ e.len = d.len+m ∧ e.cost 0+1 = (d.cost 0+1)*2^m := by
  induction m with
  | zero => exact ⟨_,h,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨e,⟨_,_,ht,g⟩,l,c⟩ := ih
    refine ⟨_,⟨_,_,ht.keep,g.keep⟩,?_,?_⟩
    · simp [Tr.len]; omega
    · rw [Nat.pow_succ,← Nat.mul_assoc,← c]; simp [Tr.cost]; omega

/-- The two endpoints of the empty open interval are both attained. -/
theorem endpoints (Γ : Nat → Ty) (m : Nat) :
    (∃ d, Profiles.Real Γ d ∧ d.len = m+5 ∧ d.cost 0+1 = 15*2^m) ∧
    (∃ d, Profiles.Real Γ d ∧ d.len = m+5 ∧ d.cost 0+1 = 16*2^m) := by
  obtain ⟨p,hp,lp,cp⟩ := Upper.witness Γ 2 0 (by omega)
  obtain ⟨q,hq,lq,cq⟩ := triple hp
  obtain ⟨d,hd,ld,cd⟩ := doubles hq m
  have v : Has Γ (.var 0) (Γ 0) := .var
  have g := Eval.keep (t := .var 0) Eval.var
  have h : Profiles.Real Γ (.cut false (.cut true .zero .zero) (.cut true .zero .zero)) :=
    ⟨_,_,v.keep.discard v.keep,g.discard g⟩
  obtain ⟨e,he,le,ce⟩ := doubles h (m+2)
  refine ⟨⟨_,hd,by omega,?_⟩, ⟨_,he,?_,?_⟩⟩
  · rw [cd,cq,cp]
  · simp [Tr.len] at le; omega
  · simp [Tr.cost,Nat.pow_succ] at ce; omega

end FrontierResearch.Lower
