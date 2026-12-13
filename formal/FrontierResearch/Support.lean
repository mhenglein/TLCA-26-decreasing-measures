import FrontierResearch.Syntax

namespace FrontierResearch

theorem Eval.unique {t s d} (h : Eval t s d) {d'} (g : Eval t s d') : d = d' := by
  induction h generalizing d' with
  | var => cases g; rfl
  | lam _ ih => cases g; apply ih; assumption
  | app _ ih => cases g; apply ih; assumption
  | cons _ _ ia ib =>
    cases g with | cons a b => rw [ia a, ib b]
  | cut _ _ ia ib =>
    cases g with | cut a b => rw [ia a, ib b]

theorem eval_apps {t s d l} :
    Eval (apps t s) l d ↔ Eval t (s ++ l) d := by
  induction s generalizing t with
  | nil => exact Iff.rfl
  | cons u s ih =>
    rw [apps, ih]
    exact ⟨fun h => by cases h; assumption, .app⟩

theorem eval_iff {t s d} : Eval (apps t s) [] d ↔ Eval t s d := by
  simp [eval_apps]

theorem sub_apps (σ : Nat → T) (t s) :
    sub σ (apps t s) = apps (sub σ t) (s.map (sub σ)) := by
  induction s generalizing t with
  | nil => rfl
  | cons a s ih => rw [apps, ih]; rfl

theorem occ_ren_test {x y ρ t} (eq : ∀ i, ρ i = y ↔ i = x) :
    occurs y (ren ρ t) = occurs x t := by
  induction t generalizing x y ρ with
  | var i =>
    apply Bool.eq_iff_iff.mpr
    simp only [occurs, ren, beq_iff_eq]
    exact Eq.comm.trans ((eq i).trans Eq.comm)
  | app t u it iu => rw [ren, occurs, occurs, it eq, iu eq]
  | lam b ih =>
    apply ih (x := x+1) (y := y+1) (ρ := up ρ)
    intro i; cases i <;> simp [up, extend, eq]

theorem occ_ren_none {x ρ t} (eq : ∀ i, ρ i ≠ x) :
    occurs x (ren ρ t) = false := by
  induction t generalizing x ρ with
  | var i => simp [occurs, ren, Ne.symm (eq i)]
  | app t u it iu => rw [ren, occurs, it eq, iu eq]; rfl
  | lam b ih =>
    apply ih (x := x+1) (ρ := up ρ)
    intro i; cases i <;> simp [up, extend, eq]

theorem occ_shift (x : Nat) (t : T) :
    occurs (x+1) (ren Nat.succ t) = occurs x t :=
  occ_ren_test (by simp)

theorem occ_sub_rule {x σ t} (p : Nat → Bool)
    (hp : ∀ i, occurs x (σ i) = p i) :
    occurs x (sub σ t) = true ↔ ∃ i, occurs i t = true ∧ p i = true := by
  induction t generalizing x σ p with
  | var i => simp [sub, occurs, hp]
  | app t u it iu =>
    simp only [sub, occurs, Bool.or_eq_true, it p hp, iu p hp]
    constructor
    · rintro (⟨i,h,a⟩ | ⟨i,h,a⟩)
      · exact ⟨i,.inl h,a⟩
      · exact ⟨i,.inr h,a⟩
    · rintro ⟨i,h|h,a⟩
      · exact .inl ⟨i,h,a⟩
      · exact .inr ⟨i,h,a⟩
  | lam b ih =>
    have q : ∀ i, occurs (x+1) (liftSub σ i) = extend false p i := by
      intro i; cases i <;> simp [liftSub, extend, occurs, occ_shift, hp]
    rw [sub, occurs, ih _ q]
    constructor
    · rintro ⟨_|i, h, a⟩
      · contradiction
      · exact ⟨i,h,a⟩
    · rintro ⟨i,h,a⟩; exact ⟨i+1,h,a⟩

theorem occ_sub {x σ t} : occurs x (sub σ t) = true ↔
    ∃ i, occurs i t = true ∧ occurs x (σ i) = true :=
  occ_sub_rule _ (fun _ => rfl)

theorem occ_bound (σ b) : occurs 0 (sub (liftSub σ) b) = occurs 0 b := by
  apply Bool.eq_iff_iff.mpr
  rw [occ_sub]
  constructor
  · rintro ⟨_|i,h,a⟩
    · exact h
    · have z : occurs 0 (ren Nat.succ (σ i)) = false := occ_ren_none (by simp)
      exact absurd a (by simp [liftSub, extend, z])
  · intro h; exact ⟨0,h,rfl⟩

theorem occ_inst {x b u} :
    occurs x (inst b u) = true ↔ occurs (x+1) b = true ∨
    (occurs 0 b = true ∧ occurs x u = true) := by
  rw [inst, occ_sub]
  constructor
  · rintro ⟨_|i,h,a⟩
    · exact .inr ⟨h,a⟩
    · have e : x = i := by simpa [extend,occurs] using a
      exact .inl (e.symm ▸ h)
  · rintro (h|⟨h,a⟩)
    · exact ⟨x+1,h,by simp [occurs,extend]⟩
    · exact ⟨0,h,a⟩

theorem occ_apps {x t s} : occurs x (apps t s) = true ↔
    occurs x t = true ∨ ∃ a ∈ s, occurs x a = true := by
  induction s generalizing t with
  | nil => simp [apps]
  | cons a s ih => simp [apps, ih, occurs, or_assoc]

theorem Tr.antitone (d : Tr) {i j} (h : i ≤ j) : d.cost j ≤ d.cost i := by
  induction d generalizing i j with
  | zero => exact Nat.le_refl _
  | pair a d ia id => exact Nat.add_le_add (ia h) (id h)
  | cut used r a ir ia =>
    have m := ir (i := i-1) (j := j-1) (by omega)
    have n := ia (i := i-1) (j := j-1) (by omega)
    cases used <;> cases i <;> cases j <;> simp [cost] <;> simp at m n <;> omega

/- A strictly increasing size for the application inequality. Neutral
   arguments each add one. No reduction theorem for this size is assumed. -/
def Tr.mass : Tr → Nat
  | .zero => 0
  | .pair a d | .cut _ a d => 1 + a.mass + d.mass

end FrontierResearch
