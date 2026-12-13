import FrontierResearch.Heads

namespace FrontierResearch

/-- These two algebraic laws are discharged by the syntax library at the end. -/
structure Laws : Prop where
  commute : ∀ σ b u, sub σ (inst b u) = inst (sub (liftSub σ) b) (sub σ u)
  shift : ∀ {t d}, Eval t [] d → Eval (ren Nat.succ t) [] d

def Inverts (d : Tr) : Prop :=
  ∀ {t σ}, Eval (sub σ t) [] d →
    ∃ e, Eval t [] e ∧ e.mass ≤ d.mass ∧ (∀ k, e.cost k ≤ d.cost k) ∧
      ∀ {x a}, occurs x t = true → Eval (σ x) [] a →
        ∀ k, e.cost k + a.cost k ≤ d.cost k

def Peels (d : Tr) : Prop :=
  ∀ {t u}, Eval (.app t u) [] d →
    ∃ e a, Eval t [] e ∧ Eval u [] a ∧
      1 + e.mass + a.mass ≤ d.mass ∧ ∀ k, e.cost k + a.cost k ≤ d.cost k

private theorem peel_aux (d : Tr)
    (ih : ∀ e : Tr, e.mass < d.mass → Peels e ∧ Inverts e) : Peels d := by
  intro t u h
  rcases heads t with hn | ⟨b,rfl⟩ | ⟨b,v,s,rfl⟩
  · cases h with
    | app g =>
      obtain ⟨e,a,he,ha,rfl,p⟩ := neutral_split (s := []) hn g
      have q := Tr.snoc_eq p a
      exact ⟨_,_,he,ha,Nat.le_of_eq q.1.symm,fun k => Nat.le_of_eq (q.2.1 k).symm⟩
  · cases h with
    | app g =>
      cases g with
      | @cut _ _ _ r a hr ha =>
        obtain ⟨e,he,m,c,bonus⟩ := (ih _ (by simp [Tr.mass]; omega)).2
          (t := b) (σ := extend u T.var) hr
        refine ⟨_,_,.lam he,ha,by simp [Tr.mass]; omega,?_⟩
        intro k
        have mc := c (k-1)
        have me := e.antitone (i := k-1) (j := k) (by omega)
        have ma := a.antitone (i := k-1) (j := k) (by omega)
        cases hx : occurs 0 b with
        | false => simp [Tr.cost]; omega
        | true =>
          have bb := bonus hx ha (k-1)
          simp only [Tr.cost]
          omega
  · rw [← apps_snoc] at h
    obtain ⟨r,a,hr,ha,rfl⟩ := split_redex h
    rw [apps_snoc] at hr
    obtain ⟨e,w,he,hw,m,c⟩ := (ih _ (by simp [Tr.mass]; omega)).1 hr
    refine ⟨_,_,.redex he ha,hw,by simp [Tr.mass]; omega,?_⟩
    intro k
    have h1 := c (k-1)
    have h2 := w.antitone (i := k-1) (j := k) (by omega)
    simp only [Tr.cost]
    omega

private theorem inv_aux (laws : Laws) (d : Tr)
    (ih : ∀ e : Tr, e.mass < d.mass → Peels e ∧ Inverts e)
    (peel : Peels d) : Inverts d := by
  intro t
  induction t with
  | var i =>
    intro σ h
    refine ⟨_,.var,Nat.zero_le _,fun _ => Nat.zero_le _,?_⟩
    intro x a hx ha k
    have : x = i := by simpa [occurs] using hx
    subst x
    rw [Eval.unique ha h]; simp [Tr.cost]
  | lam b ib =>
    intro σ h
    cases h with
    | lam h =>
      obtain ⟨e,he,m,c,bonus⟩ := ib h
      refine ⟨_,.lam he,m,c,?_⟩
      intro x a hx ha k
      exact bonus (x := x+1) hx (laws.shift ha) k
  | app f u _ _ =>
    intro σ h
    rcases heads (.app f u) with hn | ⟨_,hbad⟩ | ⟨b,v,s,eq⟩
    · cases hn with
      | app hf =>
        obtain ⟨g,a,hg,ha,m,c⟩ := peel h
        obtain ⟨z,hz,mz,cz,bz⟩ := (ih g (by omega)).2 (t := f) (σ := σ) hg
        obtain ⟨w,hw,mw,cw,bw⟩ := (ih a (by omega)).2 (t := u) (σ := σ) ha
        obtain ⟨hs,p⟩ := neutral_extend hf hz hw
        obtain ⟨mm,cc,_⟩ := Tr.snoc_eq p w
        refine ⟨_,.app hs,by omega,?_,?_⟩
        · intro k
          rw [cc]; exact Nat.le_trans (Nat.add_le_add (cz k) (cw k)) (c k)
        · intro x q hx hq k
          rw [cc]
          have h1 := c k
          have h2 := cz k
          have h3 := cw k
          rcases Bool.or_eq_true_iff.mp hx with l|r
          · have := bz l hq k; omega
          · have := bw r hq k; omega
    · contradiction
    · rw [eq] at h ⊢
      rw [sub_apps,sub,sub] at h
      obtain ⟨r,a,hr,ha,rfl⟩ := split_redex h
      rw [← laws.commute, ← sub_apps] at hr
      obtain ⟨z,hz,mz,cz,bz⟩ := (ih r (by simp [Tr.mass]; omega)).2 hr
      obtain ⟨w,hw,mw,cw,bw⟩ := (ih a (by simp [Tr.mass]; omega)).2 ha
      rw [occ_bound]
      refine ⟨_,.redex hz hw,by simp [Tr.mass]; omega,?_,?_⟩
      · intro k
        have h1 := cz (k-1)
        have h2 := cw (k-1)
        simp only [Tr.cost]; split <;> omega
      · intro x q hx hq k
        have h1 := cz (k-1)
        have h2 := cw (k-1)
        have h3 := q.antitone (i := k-1) (j := k) (by omega)
        by_cases hxr : occurs x (apps (inst b v) s) = true
        · have h4 := bz hxr hq (k-1)
          simp only [Tr.cost]; split <;> omega
        · simp only [occ_apps,occ_inst,occurs,Bool.or_eq_true] at hxr hx
          have hv : occurs x v = true := by
            rcases hx with (hl|hr)|ht
            · exact False.elim (hxr (.inl (.inl hl)))
            · exact hr
            · exact False.elim (hxr (.inr ht))
          have h0 : occurs 0 b = false := Bool.eq_false_iff.mpr
            (fun hb => hxr (.inl (.inr ⟨hb,hv⟩)))
          have h4 := bw hv hq (k-1)
          simp [Tr.cost,h0]; omega

theorem inverse_pair (laws : Laws) (d : Tr) : Peels d ∧ Inverts d := by
  suffices h : ∀ n, ∀ e : Tr, e.mass = n → Peels e ∧ Inverts e from h _ d rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e he
    have i : ∀ f : Tr, f.mass < e.mass → Peels f ∧ Inverts f :=
      fun f h => ih f.mass (by omega) f rfl
    exact ⟨peel_aux e i,inv_aux laws e i (peel_aux e i)⟩

end FrontierResearch
