import FrontierResearch.Length

namespace FrontierResearch

theorem Has.reindex {Γ t A} (h : Has Γ t A) {Δ : Nat → Ty} {ρ : Nat → Nat}
    (f : ∀ i, Δ (ρ i) = Γ i) : Has Δ (ren ρ t) A := by
  induction h generalizing ρ Δ with
  | @var Γ i => rw [← f i]; exact .var
  | app _ _ it iu => exact .app (it f) (iu f)
  | lam _ ih =>
    apply Has.lam
    apply ih
    intro i; cases i <;> simp [up,extend,f]

theorem Has.weaken {Γ t A} (h : Has Γ t A) (B : Ty) :
    Has (extend B Γ) (ren Nat.succ t) A := h.reindex (fun _ => rfl)

theorem Has.replace {Γ t A} (h : Has Γ t A) {Δ σ}
    (f : ∀ i, Has Δ (σ i) (Γ i)) : Has Δ (sub σ t) A := by
  induction h generalizing σ Δ with
  | var => exact f _
  | app _ _ it iu => exact .app (it f) (iu f)
  | lam _ ih =>
    apply Has.lam
    apply ih
    intro i; cases i with
    | zero => exact .var
    | succ i => exact (f i).weaken _

theorem Has.preserve {Γ t u A} (h : Has Γ t A) (g : Beta t u) : Has Γ u A := by
  induction g generalizing Γ A with
  | root =>
    cases h with
    | app f a =>
      cases f with
      | lam b =>
        apply b.replace
        intro i; cases i with
        | zero => exact a
        | succ => exact .var
  | lam _ ih => cases h with | lam b => exact .lam (ih b)
  | left _ ih => cases h with | app f a => exact .app (ih f) a
  | right _ ih => cases h with | app f a => exact .app f (ih a)

theorem Path.preserve {Γ t u n A} (p : Path t u n) (h : Has Γ t A) : Has Γ u A := by
  induction p with
  | nil => exact h
  | cons g _ ih => exact ih (h.preserve g)

private theorem sub_cancel {ρ : Nat → Nat} {σ : Nat → T}
    (eq : ∀ i, σ (ρ i) = T.var i) (t : T) : sub σ (ren ρ t) = t := by
  induction t generalizing ρ σ with
  | var => exact eq _
  | app _ _ it iu => rw [ren,sub,it eq,iu eq]
  | lam b ih =>
    rw [ren,sub]
    apply congrArg T.lam
    apply ih
    intro i; cases i <;> simp [liftSub,up,extend,eq,ren]

theorem cancel_inst (t u) : inst (ren Nat.succ t) u = t :=
  sub_cancel (ρ := Nat.succ) (σ := extend u T.var) (fun _ => rfl) t

theorem Eval.keep {t d} (h : Eval t [] d) :
    Eval (.app (.lam (.var 0)) t) [] (.cut true d d) :=
  .app (.cut h h)

theorem Eval.discard {t u d a} (h : Eval t [] d) (g : Eval u [] a) :
    Eval (.app (.lam (ren Nat.succ t)) u) [] (.cut false d a) := by
  have hb : occurs 0 (ren Nat.succ t) = false := occ_ren_none (by simp)
  have hr : Eval (inst (ren Nat.succ t) u) [] d := by rw [cancel_inst]; exact h
  simpa only [hb] using Eval.app (Eval.cut hr g)

theorem Has.keep {Γ t A} (h : Has Γ t A) :
    Has Γ (.app (.lam (.var 0)) t) A := .app (.lam .var) h

theorem Has.discard {Γ t u A B} (h : Has Γ t A) (g : Has Γ u B) :
    Has Γ (.app (.lam (ren Nat.succ t)) u) A := .app (.lam (h.weaken B)) g

end FrontierResearch
