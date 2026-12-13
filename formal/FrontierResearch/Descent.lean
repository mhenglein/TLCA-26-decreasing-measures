import FrontierResearch.Residual

namespace FrontierResearch

/-- No head redex straddles the boundary when t is already an application. -/
theorem paid_split {t s v q} (nt : ∀ b, t ≠ T.lam b)
    (h : Paid (apps t s) v q) :
    (∃ z, Paid t z q ∧ v = apps z s) ∨
    (∃ l, v = apps t l ∧ ∀ y, Paid (apps y s) (apps y l) q) := by
  induction s generalizing t v with
  | nil => exact .inl ⟨_,h,rfl⟩
  | cons a s ih =>
    rcases ih (t := .app t a) (fun _ h => by contradiction) h with
      ⟨_,g,rfl⟩ | ⟨l,rfl,g⟩
    · cases g with
      | root => exact False.elim (nt _ rfl)
      | left f => exact .inl ⟨_,f,rfl⟩
      | @right _ _ a' _ f =>
        exact .inr ⟨a' :: s,rfl,fun _ => (Paid.right f).spine s⟩
    · exact .inr ⟨a :: l,rfl,fun y => g (.app y a)⟩

def Drops (d w p : Tr) : Prop := ∀ k, w.cost k + p.cost k < d.cost k

def Desc (t : T) (d : Tr) : Prop := ∀ {v q}, Paid t v q →
  ∃ w p, Eval v [] w ∧ Eval q [] p ∧ Drops d w p

def Smaller (n : Nat) : Prop :=
  ∀ {t d}, Eval t [] d → d.cost 0 < n → Desc t d

theorem Copies.drops {e t v} (g : Copies e t v) {n} (ih : Smaller n)
    {d} (h : Eval t [] d) (lt : d.cost 0 < n) :
    ∃ w, Eval v [] w ∧ Drops d w e := by
  induction g generalizing d with
  | one g he =>
    obtain ⟨w,p,hw,hp,dr⟩ := ih h lt g
    exact ⟨w,hw,he.unique hp ▸ dr⟩
  | trans _ _ ia ib =>
    obtain ⟨w,hw,dr⟩ := ia h lt
    obtain ⟨z,hz,dz⟩ := ib hw (by have := dr 0; omega)
    exact ⟨z,hz,fun k => by have := dr k; have := dz k; omega⟩

private theorem cut_body (laws : Laws) {b c u q s r a n}
    (g : Paid b c q) (hr : Eval (apps (inst b u) s) [] r)
    (ha : Eval u [] a) (ih : Smaller n) (lt : r.cost 0 < n) :
    ∃ w p, Eval (apps (.app (.lam c) u) s) [] w ∧ Eval q [] p ∧
      Drops (.cut (occurs 0 b) r a) w p := by
  obtain ⟨τ,h,f⟩ := g.transport laws (extend u T.var)
  obtain ⟨z,y,hz,hy,dz⟩ := ih hr lt (h.spine s)
  obtain ⟨p,hp,_,cp,bp⟩ := (inverse_pair laws _).2 hy
  refine ⟨_,_,.redex hz ha,hp,?_⟩
  intro k
  have z1 := dz (k-1)
  have p1 := cp (k-1)
  have p2 := p.antitone (i := k-1) (j := k) (by omega)
  by_cases hg : occurs 0 b = true ∧ occurs 0 c = false
  · obtain ⟨x,hx,hp'⟩ := f 0 hg.1 hg.2
    have pay := bp hx (hp' ha) (k-1)
    simp only [Tr.cost,hg.1,hg.2,Bool.false_and,Bool.false_eq_true,if_false]
    omega
  · cases hb : occurs 0 b <;> cases hc : occurs 0 c <;>
      simp [hb,hc] at hg <;> simp only [Tr.cost] <;>
      cases k <;> simp at * <;> omega

private theorem cut_arg (laws : SyntaxLaws) {b u v q s r a n}
    (g : Paid u v q) (hr : Eval (apps (inst b u) s) [] r)
    (ha : Eval u [] a) (ih : Smaller n) (lt : r.cost 0 < n) (la : a.cost 0 < n) :
    ∃ w p, Eval (apps (.app (.lam b) v) s) [] w ∧ Eval q [] p ∧
      Drops (.cut (occurs 0 b) r a) w p := by
  obtain ⟨z,p,hz,hp,dz⟩ := ih ha la g
  have same : ∀ i, i ≠ 0 → extend u T.var i = extend v T.var i := by
    intro i hi; cases i <;> simp_all only [ne_eq,not_true_eq_false,extend]
  rcases copies_sub laws b same g hp with ⟨hb,eq⟩ | ⟨hb,gs⟩
  · change inst b u = inst b v at eq
    rw [eq] at hr
    refine ⟨_,_,.redex hr hz,hp,?_⟩
    intro k
    have h1 := dz (k-1)
    have h2 := p.antitone (i := k-1) (j := k) (by omega)
    simp [Tr.cost,hb]; omega
  · obtain ⟨w,hw,dw⟩ := (gs.spine s).drops ih hr lt
    refine ⟨_,_,.redex hw hz,hp,?_⟩
    intro k
    have h1 := dz (k-1)
    have h2 := p.antitone (i := k-1) (j := k) (by omega)
    have h3 := dw (k-1)
    simp only [Tr.cost]; split <;> omega

private theorem cut_desc (laws : SyntaxLaws) {b u s r a n}
    (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (ih : Smaller n) (lt : (Tr.cut (occurs 0 b) r a).cost 0 ≤ n) :
    Desc (apps (.lam b) (u :: s)) (.cut (occurs 0 b) r a) := by
  intro v q h
  have h0 := eval_iff.mpr hr
  have le : r.cost 0 < n ∧ a.cost 0 < n := by simp [Tr.cost] at lt; omega
  rcases paid_split (t := .app (.lam b) u) (s := s)
      (fun _ eq => by contradiction) h with ⟨_,g,rfl⟩|⟨l,rfl,g⟩
  · cases g with
    | root =>
      unfold bill
      cases hb : occurs 0 b
      · refine ⟨_,_,h0,ha,?_⟩
        intro k
        have := r.antitone (i := k-1) (j := k) (by omega)
        have := a.antitone (i := k-1) (j := k) (by omega)
        simp [Tr.cost]; omega
      · refine ⟨_,_,h0,.lam .var,?_⟩
        intro k
        have := r.antitone (i := k-1) (j := k) (by omega)
        simp only [Tr.cost]; omega
    | left gb =>
      cases gb with
      | lam f => exact cut_body laws.toLaws f h0 ha ih le.1
    | right gu => exact cut_arg laws gu h0 ha ih le.1 le.2
  · obtain ⟨w,p,hw,hp,dw⟩ := ih h0 le.1 (g (inst b u))
    refine ⟨_,_,.redex hw ha,hp,?_⟩
    intro k
    have := dw (k-1)
    have := p.antitone (i := k-1) (j := k) (by omega)
    simp only [Tr.cost]; omega

private theorem descend_aux (laws : SyntaxLaws) {n} (ih : Smaller n)
    {t s d} (h : Eval t s d) (lt : d.cost 0 ≤ n) : Desc (apps t s) d := by
  induction h with
  | var => intro v q g; cases g
  | @cons i u s a d ha hd ia id =>
    simp only [Tr.cost] at lt
    intro v q h
    rcases paid_split (t := .app (.var i) u) (s := s)
        (fun _ eq => by contradiction) h with ⟨_,g,rfl⟩|⟨l,rfl,g⟩
    · cases g with
      | left g => cases g
      | right g =>
        obtain ⟨w,p,hw,hp,dw⟩ := ia (by omega) g
        refine ⟨_,_,eval_iff.mpr (.app (.cons hw hd)),hp,?_⟩
        intro k; have := dw k; simp only [Tr.cost]; omega
    · obtain ⟨w,p,hw,hp,dw⟩ := id (by omega) (g (.var i))
      refine ⟨_,_,eval_iff.mpr (.app (.cons ha (eval_iff.mp hw))),hp,?_⟩
      intro k; have := dw k; simp only [Tr.cost]; omega
  | lam _ ib =>
    intro v q g
    cases g with
    | lam f =>
      obtain ⟨w,p,hw,hp,dw⟩ := ib lt f
      exact ⟨_,_,.lam hw,hp,dw⟩
  | cut hr ha _ _ =>
    exact cut_desc laws hr ha ih lt
  | app _ it => exact it lt

theorem all_drop (laws : SyntaxLaws) {t d} (h : Eval t [] d) : Desc t d := by
  suffices h' : ∀ n, Smaller n from fun {_ _} g => h' _ h (Nat.lt_succ_self _) g
  intro n
  induction n with
  | zero => intro t d h lt; omega
  | succ n ih =>
    intro t d h lt; exact descend_aux laws ih h (by omega)

end FrontierResearch
