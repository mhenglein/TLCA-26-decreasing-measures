import FrontierResearch.Inverse

namespace FrontierResearch

structure SyntaxLaws : Prop extends Laws where
  renComm : ∀ ρ b u, ren ρ (inst b u) = inst (ren (up ρ) b) (ren ρ u)
  move : ∀ {t d}, Eval t [] d → ∀ ρ, Eval (ren ρ t) [] d

def dummy := T.lam (.var 0)

def bill (b u : T) := if occurs 0 b then dummy else u

/-- A step labelled by the discarded subterm, kept in its local context.
    For a non-erasing step the label is a closed normal term of cost zero. -/
inductive Paid : T → T → T → Prop where
  | root {b u} : Paid (.app (.lam b) u) (inst b u) (bill b u)
  | lam {b c q} : Paid b c q → Paid (.lam b) (.lam c) q
  | left {t v u q} : Paid t v q → Paid (.app t u) (.app v u) q
  | right {t u v q} : Paid u v q → Paid (.app t u) (.app t v) q

theorem Beta.label {t v} (h : Beta t v) : ∃ q, Paid t v q := by
  induction h with
  | root => exact ⟨_,.root⟩
  | lam _ ih => obtain ⟨_,g⟩ := ih; exact ⟨_,.lam g⟩
  | left _ ih => obtain ⟨_,g⟩ := ih; exact ⟨_,.left g⟩
  | right _ ih => obtain ⟨_,g⟩ := ih; exact ⟨_,.right g⟩

theorem Paid.spine {t v q} (h : Paid t v q) (s : List T) :
    Paid (apps t s) (apps v s) q := by
  induction s generalizing t v with
  | nil => exact h
  | cons a s ih => exact ih (.left h)

theorem Paid.rename (laws : SyntaxLaws) {t v q} (h : Paid t v q) (ρ : Nat → Nat) :
    ∃ r, Paid (ren ρ t) (ren ρ v) r ∧
      ∀ {e}, Eval q [] e → Eval r [] e := by
  induction h generalizing ρ with
  | @root b u =>
    have h0 : occurs 0 (ren (up ρ) b) = occurs 0 b := by
      apply occ_ren_test
      intro i; cases i <;> simp [up,extend]
    rw [ren,ren,laws.renComm]
    refine ⟨_,.root,?_⟩
    intro e he
    simp only [bill,h0] at he ⊢
    split at he
    · rename_i h; rw [if_pos h]; exact he
    · rename_i h; rw [if_neg h]; exact laws.move he _
  | lam _ ih =>
    obtain ⟨_,g,p⟩ := ih (up ρ); exact ⟨_,.lam g,p⟩
  | left _ ih =>
    obtain ⟨_,g,p⟩ := ih ρ; exact ⟨_,.left g,p⟩
  | right _ ih =>
    obtain ⟨_,g,p⟩ := ih ρ; exact ⟨_,.right g,p⟩

/-- If the step loses x, a shifted copy of the substituted value for x
    occurs in the new label. The shift accounts for intervening binders. -/
theorem Paid.transport (laws : Laws) {t v q} (h : Paid t v q) (σ : Nat → T) :
    ∃ τ, Paid (sub σ t) (sub σ v) (sub τ q) ∧
      ∀ x, occurs x t = true → occurs x v = false →
        ∃ y, occurs y q = true ∧ ∀ {e}, Eval (σ x) [] e → Eval (τ y) [] e := by
  induction h generalizing σ with
  | @root b u =>
    refine ⟨σ,?_,?_⟩
    · rw [sub,sub,laws.commute]
      have eq : sub σ (bill b u) = bill (sub (liftSub σ) b) (sub σ u) := by
        simp only [bill,occ_bound]; split <;> rfl
      rw [eq]; exact .root
    · intro x hx hv
      have hn : ¬ occurs x (inst b u) = true := by simp [hv]
      rw [occ_inst] at hn
      have hu : occurs x u = true := (Bool.or_eq_true_iff.mp hx).resolve_left
        (fun h' => hn (.inl h'))
      have hb : ¬ occurs 0 b = true := fun h' => hn (.inr ⟨h',hu⟩)
      exact ⟨x,by simp [bill,hb,hu],fun he => he⟩
  | lam _ ih =>
    obtain ⟨τ,g,p⟩ := ih (liftSub σ)
    refine ⟨τ,.lam g,?_⟩
    intro x hx hv
    obtain ⟨y,hy,f⟩ := p (x+1) hx hv
    exact ⟨y,hy,fun he => f (laws.shift he)⟩
  | left _ ih =>
    obtain ⟨τ,g,p⟩ := ih σ
    refine ⟨τ,.left g,?_⟩
    intro x hx hv
    simp only [occurs,Bool.or_eq_true,Bool.or_eq_false_iff] at hx hv
    exact p x (hx.resolve_right (by simp [hv.2])) hv.1
  | right _ ih =>
    obtain ⟨τ,g,p⟩ := ih σ
    refine ⟨τ,.right g,?_⟩
    intro x hx hv
    simp only [occurs,Bool.or_eq_true,Bool.or_eq_false_iff] at hx hv
    exact p x (hx.resolve_left (by simp [hv.1])) hv.2

inductive Copies (e : Tr) : T → T → Prop where
  | one {t v q} : Paid t v q → Eval q [] e → Copies e t v
  | trans {t u v} : Copies e t u → Copies e u v → Copies e t v

theorem Copies.left {e t v} (h : Copies e t v) (u : T) :
    Copies e (.app t u) (.app v u) := by
  induction h with
  | one g he => exact .one (.left g) he
  | trans _ _ i j => exact .trans i j

theorem Copies.right {e t v} (h : Copies e t v) (u : T) :
    Copies e (.app u t) (.app u v) := by
  induction h with
  | one g he => exact .one (.right g) he
  | trans _ _ i j => exact .trans i j

theorem Copies.lam {e t v} (h : Copies e t v) :
    Copies e (.lam t) (.lam v) := by
  induction h with
  | one g he => exact .one (.lam g) he
  | trans _ _ i j => exact .trans i j

theorem Copies.spine {e t v} (h : Copies e t v) (s : List T) :
    Copies e (apps t s) (apps v s) := by
  induction s generalizing t v with
  | nil => exact h
  | cons a s ih => exact ih (h.left a)

theorem copies_sub (laws : SyntaxLaws) {e : Tr} (b : T) {x σ τ q}
    (heq : ∀ i, i ≠ x → σ i = τ i) (h : Paid (σ x) (τ x) q) (hq : Eval q [] e) :
    (occurs x b = false ∧ sub σ b = sub τ b) ∨
    (occurs x b = true ∧ Copies e (sub σ b) (sub τ b)) := by
  induction b generalizing x σ τ q with
  | var i =>
    by_cases hi : i = x
    · subst i; exact .inr ⟨by simp [occurs],.one h hq⟩
    · exact .inl ⟨by simp [occurs,Ne.symm hi],heq i hi⟩
  | lam b ih =>
    have eq : ∀ i, i ≠ x+1 → liftSub σ i = liftSub τ i := by
      intro i hi; cases i with
      | zero => rfl
      | succ j => simp [liftSub,extend,heq j (by omega)]
    obtain ⟨r,g,p⟩ := h.rename laws Nat.succ
    rcases ih eq g (p hq) with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact .inl ⟨h1,congrArg T.lam h2⟩
    · exact .inr ⟨h1,h2.lam⟩
  | app t u it iu =>
    rcases it heq h hq with ⟨ht,gt⟩|⟨ht,gt⟩ <;>
      rcases iu heq h hq with ⟨hu,gu⟩|⟨hu,gu⟩ <;>
      simp only [occurs,ht,hu,sub,Bool.false_or,Bool.true_or]
    · exact .inl ⟨trivial,by rw [gt,gu]⟩
    · exact .inr ⟨trivial,by rw [gt]; exact gu.right _⟩
    · exact .inr ⟨trivial,by rw [gu]; exact gt.left _⟩
    · exact .inr ⟨trivial,.trans (gt.left _) (gu.right _)⟩

end FrontierResearch
