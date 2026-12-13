import FrontierResearch.Typed

namespace FrontierResearch

theorem ren_id (t : T) : ren id t = t := by
  have hid : up id = id := by funext i; cases i <;> rfl
  induction t <;> simp_all [ren]

theorem sub_id (t : T) : sub T.var t = t := by
  have hid : liftSub T.var = T.var := by funext i; cases i <;> rfl
  induction t <;> simp_all [sub]

theorem ren_ren (ρ τ : Nat → Nat) (t) :
    ren ρ (ren τ t) = ren (ρ ∘ τ) t := by
  induction t generalizing ρ τ with
  | var => rfl
  | app f u i j => simp only [ren,i,j]
  | lam b ih =>
    have h : up ρ ∘ up τ = up (ρ ∘ τ) := by funext i; cases i <;> rfl
    rw [ren,ren,ih,h,ren]

theorem sub_ren (σ : Nat → T) (ρ : Nat → Nat) (t) :
    sub σ (ren ρ t) = sub (σ ∘ ρ) t := by
  induction t generalizing σ ρ with
  | var => rfl
  | app f u i j => simp only [ren,sub,i,j]
  | lam b ih =>
    have h : liftSub σ ∘ up ρ = liftSub (σ ∘ ρ) := by funext i; cases i <;> rfl
    rw [ren,sub,ih,h,sub]

theorem lift_ren (ρ : Nat → Nat) (σ : Nat → T) :
    ren (up ρ) ∘ liftSub σ = liftSub (ren ρ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ren (up ρ) (ren Nat.succ (σ i)) = ren Nat.succ (ren ρ (σ i))
    rw [ren_ren,ren_ren]; rfl

theorem ren_sub (ρ : Nat → Nat) (σ : Nat → T) (t) :
    ren ρ (sub σ t) = sub (ren ρ ∘ σ) t := by
  induction t generalizing ρ σ with
  | var => rfl
  | app f u i j => simp only [ren,sub,i,j]
  | lam b ih => rw [sub,ren,ih,lift_ren,sub]

theorem sub_sub (σ τ : Nat → T) (t) :
    sub σ (sub τ t) = sub (sub σ ∘ τ) t := by
  induction t generalizing σ τ with
  | var => rfl
  | app f u i j => simp only [sub,i,j]
  | lam b ih =>
    have h : sub (liftSub σ) ∘ liftSub τ = liftSub (sub σ ∘ τ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change sub (liftSub σ) (ren Nat.succ (τ i)) = ren Nat.succ (sub σ (τ i))
        rw [sub_ren,ren_sub]; rfl
    rw [sub,sub,ih,h,sub]

theorem ren_inst (ρ b u) : ren ρ (inst b u) = inst (ren (up ρ) b) (ren ρ u) := by
  unfold inst
  rw [ren_sub,sub_ren]
  apply congrArg (fun f => sub f b)
  funext i; cases i <;> rfl

theorem plug (σ b u) : inst (sub (liftSub σ) b) u = sub (extend u σ) b := by
  unfold inst
  rw [sub_sub]
  apply congrArg (fun f => sub f b)
  funext i; cases i with
  | zero => rfl
  | succ i => exact cancel_inst (σ i) u

theorem sub_inst (σ b u) : sub σ (inst b u) = inst (sub (liftSub σ) b) (sub σ u) := by
  rw [plug,inst,sub_sub]
  apply congrArg (fun f => sub f b)
  funext i; cases i <;> rfl

theorem Eval.renaming {t s d} (h : Eval t s d) (ρ : Nat → Nat) :
    Eval (ren ρ t) (s.map (ren ρ)) d := by
  induction h generalizing ρ with
  | var => exact .var
  | cons _ _ iu is => exact .cons (iu ρ) (is ρ)
  | lam _ ib => exact .lam (ib (up ρ))
  | app _ it => exact .app (it ρ)
  | @cut b u s r a _ _ ir ia =>
    have h := ir ρ
    rw [ren_inst] at h
    have ho : occurs 0 (ren (up ρ) b) = occurs 0 b := by
      apply occ_ren_test; intro i; cases i <;> simp [up,extend]
    rw [← ho]
    exact .cut h (ia ρ)

theorem syntaxLaws : SyntaxLaws :=
  { commute := sub_inst
    shift := fun h => h.renaming Nat.succ
    renComm := ren_inst
    move := fun h ρ => h.renaming ρ }

/- Tests recurse only on the type. No reference to beta paths, lengths or ranks. -/
def Tests : Ty → List T → Prop
  | .base, s => s = []
  | .arr _ _, [] => True
  | .arr A B, u :: s =>
    (∀ ρ l, Tests A l → ∃ d, Eval (ren ρ u) l d) ∧ Tests B s

def Red (A : Ty) (t : T) := ∀ ρ l, Tests A l → ∃ d, Eval (ren ρ t) l d

theorem Red.run {A t} (h : Red A t) : ∃ d, Eval t [] d := by
  have hs : Tests A [] := by cases A <;> simp [Tests]
  simpa only [ren_id] using h id [] hs

theorem Red.move {A t} (h : Red A t) (ρ) : Red A (ren ρ t) := by
  intro τ l g
  rw [ren_ren]
  exact h _ _ g

theorem var_red (A : Ty) (i) : Red A (.var i) := by
  intro ρ l
  induction l generalizing A with
  | nil => exact fun _ => ⟨_,.var⟩
  | cons u s ih =>
    cases A with
    | base => simp [Tests]
    | arr X Y =>
      intro h
      change Red X u ∧ Tests Y s at h
      obtain ⟨a,ha⟩ := h.1.run
      obtain ⟨d,hd⟩ := ih Y h.2
      exact ⟨_,.cons ha hd⟩

theorem fundamental {Γ t A} (h : Has Γ t A) (σ : Nat → T)
    (g : ∀ i, Red (Γ i) (σ i)) : Red A (sub σ t) := by
  induction h generalizing σ with
  | var => exact g _
  | @app Γ f u X Y _ _ i j =>
    intro ρ l test
    have hu := (j σ g).move ρ
    obtain ⟨d,hd⟩ := i σ g ρ (ren ρ (sub σ u) :: l)
      (show Red X (ren ρ (sub σ u)) ∧ Tests Y l from ⟨hu,test⟩)
    exact ⟨_,.app hd⟩
  | @lam Γ b X Y _ ih =>
    intro ρ l test
    rw [sub,ren,ren_sub,lift_ren]
    cases l with
    | nil =>
      have g' : ∀ i, Red (extend X Γ i) (liftSub (ren ρ ∘ σ) i) := by
        intro i; cases i with
        | zero => exact var_red X 0
        | succ i => exact ((g i).move ρ).move Nat.succ
      obtain ⟨d,hd⟩ := (ih _ g').run
      exact ⟨_,.lam hd⟩
    | cons u s =>
      change Red X u ∧ Tests Y s at test
      have g' : ∀ i, Red (extend X Γ i) (extend u (ren ρ ∘ σ) i) := by
        intro i; cases i with
        | zero => exact test.1
        | succ i => exact (g i).move ρ
      obtain ⟨a,ha⟩ := test.1.run
      obtain ⟨d,hd⟩ := ih _ g' id s test.2
      rw [ren_id,← plug] at hd
      exact ⟨_,.cut hd ha⟩

theorem total {Γ t A} (h : Has Γ t A) : ∃ d, Eval t [] d := by
  simpa only [sub_id] using (fundamental h T.var (fun i => var_red (Γ i) i)).run

end FrontierResearch
