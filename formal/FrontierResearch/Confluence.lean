import FrontierResearch.Wrapper

namespace FrontierResearch.Wrappers

/-!  The unrestricted wrapper calculus.

The relation below allows wrappers in the abstraction body, in the argument,
and in the leading memory.  This is the relation used for the confluence
transfer; `Step` above is the restricted relation used to construct the
canonical normal form.
-/

def upM (ρ : Nat → Nat) := extend 0 (fun i => ρ i + 1)

def renM (ρ : Nat → Nat) : M → M
  | .var i => .var (ρ i)
  | .lam b => .lam (renM (upM ρ) b)
  | .app t u => .app (renM ρ t) (renM ρ u)
  | .save t u => .save (renM ρ t) (renM ρ u)

def liftSubM (σ : Nat → M) := extend (.var 0) (fun i => renM Nat.succ (σ i))

def subM (σ : Nat → M) : M → M
  | .var i => σ i
  | .lam b => .lam (subM (liftSubM σ) b)
  | .app t u => .app (subM σ t) (subM σ u)
  | .save t u => .save (subM σ t) (subM σ u)

def instM (b u : M) := subM (extend u M.var) b

inductive FullStep : M → M → Prop where
  | cut {b u : M} {l : List M} :
      FullStep (.app (memory (.lam b) l) u)
        (memory (.save (instM b u) u) l)
  | left {t t' u} : FullStep t t' → FullStep (.app t u) (.app t' u)
  | right {t u u'} : FullStep u u' → FullStep (.app t u) (.app t u')
  | lam {b b'} : FullStep b b' → FullStep (.lam b) (.lam b')
  | body {t t' u} : FullStep t t' → FullStep (.save t u) (.save t' u)
  | saved {t u u'} : FullStep u u' → FullStep (.save t u) (.save t u')

inductive FullSteps : M → M → Prop where
  | nil {t} : FullSteps t t
  | cons {t u v} : FullStep t u → FullSteps u v → FullSteps t v

theorem FullSteps.trans {t u v} (h : FullSteps t u) (g : FullSteps u v) :
    FullSteps t v := by
  induction h with
  | nil => exact g
  | cons s _ ih => exact .cons s (ih g)

theorem ren_renM (ρ τ : Nat → Nat) (t) :
    renM ρ (renM τ t) = renM (ρ ∘ τ) t := by
  induction t generalizing ρ τ with
  | var => rfl
  | app f u i j | save f u i j => simp only [renM,i,j]
  | lam b ih =>
    have h : upM ρ ∘ upM τ = upM (ρ ∘ τ) := by funext i; cases i <;> rfl
    rw [renM,renM,ih,h,renM]

theorem sub_renM (σ : Nat → M) (ρ : Nat → Nat) (t) :
    subM σ (renM ρ t) = subM (σ ∘ ρ) t := by
  induction t generalizing σ ρ with
  | var => rfl
  | app f u i j | save f u i j => simp only [renM,subM,i,j]
  | lam b ih =>
    have h : liftSubM σ ∘ upM ρ = liftSubM (σ ∘ ρ) := by funext i; cases i <;> rfl
    rw [renM,subM,ih,h,subM]

theorem lift_renM (ρ : Nat → Nat) (σ : Nat → M) :
    renM (upM ρ) ∘ liftSubM σ = liftSubM (renM ρ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change renM (upM ρ) (renM Nat.succ (σ i)) = renM Nat.succ (renM ρ (σ i))
    rw [ren_renM,ren_renM]; rfl

theorem ren_subM (ρ : Nat → Nat) (σ : Nat → M) (t) :
    renM ρ (subM σ t) = subM (renM ρ ∘ σ) t := by
  induction t generalizing ρ σ with
  | var => rfl
  | app f u i j | save f u i j => simp only [renM,subM,i,j]
  | lam b ih => rw [subM,renM,ih,lift_renM,subM]

theorem sub_subM (σ τ : Nat → M) (t) :
    subM σ (subM τ t) = subM (subM σ ∘ τ) t := by
  induction t generalizing σ τ with
  | var => rfl
  | app f u i j | save f u i j => simp only [subM,i,j]
  | lam b ih =>
    have h : subM (liftSubM σ) ∘ liftSubM τ = liftSubM (subM σ ∘ τ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change subM (liftSubM σ) (renM Nat.succ (τ i)) = renM Nat.succ (subM σ (τ i))
        rw [sub_renM,ren_subM]; rfl
    rw [subM,subM,ih,h,subM]

theorem ren_instM (ρ b u) : renM ρ (instM b u) = instM (renM (upM ρ) b) (renM ρ u) := by
  unfold instM
  rw [ren_subM,sub_renM]
  apply congrArg (fun f => subM f b)
  funext i; cases i <;> rfl

private theorem sub_cancelM {ρ : Nat → Nat} {σ : Nat → M}
    (eq : ∀ i, σ (ρ i) = M.var i) (t : M) : subM σ (renM ρ t) = t := by
  induction t generalizing ρ σ with
  | var => exact eq _
  | app _ _ it iu | save _ _ it iu => rw [renM,subM,it eq,iu eq]
  | lam b ih =>
    rw [renM,subM]
    apply congrArg M.lam
    apply ih
    intro i; cases i <;> simp [liftSubM,upM,extend,eq,renM]

theorem cancel_instM (t u) : instM (renM Nat.succ t) u = t :=
  sub_cancelM (ρ := Nat.succ) (σ := extend u M.var) (fun _ => rfl) t

theorem plugM (σ b u) : instM (subM (liftSubM σ) b) u = subM (extend u σ) b := by
  unfold instM
  rw [sub_subM]
  apply congrArg (fun f => subM f b)
  funext i; cases i with
  | zero => rfl
  | succ i => exact cancel_instM (σ i) u

theorem sub_instM (σ b u) : subM σ (instM b u) = instM (subM (liftSubM σ) b) (subM σ u) := by
  rw [plugM,instM,sub_subM]
  apply congrArg (fun f => subM f b)
  funext i; cases i <;> rfl

/-- Carry a head contraction through the leading memory. Called only
    for an operator with an exposed lambda. -/
def hit : M → M → M
  | .lam b, a => .save (instM b a) a
  | .save f u, a => .save (hit f a) u
  | f, a => .app f a

private theorem hit_memory (l : List M) (f a) :
    hit (memory f l) a = memory (hit f a) l := by
  induction l generalizing f with
  | nil => rfl
  | cons u l i => exact i _

private theorem block_memory (l : List M) (f) : blocked (memory f l) ↔ blocked f := by
  induction l generalizing f with
  | nil => exact Iff.rfl
  | cons _ _ i => exact i _

private theorem hit_ren {f} (h : ¬blocked f) (ρ a) :
    ¬blocked (renM ρ f) ∧ renM ρ (hit f a) = hit (renM ρ f) (renM ρ a) := by
  induction f with
  | var | app => exact False.elim (h trivial)
  | lam b => simp [blocked,renM,hit,ren_instM]
  | save f u i _ =>
    exact ⟨(i h).1,congrArg (fun x => M.save x (renM ρ u)) (i h).2⟩

private theorem hit_sub {f} (h : ¬blocked f) (σ a) :
    ¬blocked (subM σ f) ∧ subM σ (hit f a) = hit (subM σ f) (subM σ a) := by
  induction f with
  | var | app => exact False.elim (h trivial)
  | lam b => simp [blocked,subM,hit,sub_instM]
  | save f u i _ =>
    exact ⟨(i h).1,congrArg (fun x => M.save x (subM σ u)) (i h).2⟩

inductive Sim : M → M → Prop where
  | var {i} : Sim (.var i) (.var i)
  | lam {b c} : Sim b c → Sim (.lam b) (.lam c)
  | app {f g a b} : Sim f g → Sim a b → Sim (.app f a) (.app g b)
  | save {f g a b} : Sim f g → Sim a b → Sim (.save f a) (.save g b)
  | fire {f g a b} : ¬blocked f → Sim f g → Sim a b → Sim (.app f a) (hit g b)

theorem Sim.refl (t) : Sim t t := by
  induction t with
  | var => exact .var
  | lam _ i => exact .lam i
  | app _ _ i j => exact .app i j
  | save _ _ i j => exact .save i j

theorem Sim.head {t v} (h : Sim t v) (n : ¬blocked t) : ¬blocked v := by
  induction h with
  | lam => exact n
  | save _ _ i _ => exact i n
  | _ => exact False.elim (n trivial)

theorem Sim.rename {t v} (h : Sim t v) (ρ) : Sim (renM ρ t) (renM ρ v) := by
  induction h generalizing ρ with
  | var => exact .var
  | lam _ i => exact .lam (i _)
  | app _ _ i j => exact .app (i _) (j _)
  | save _ _ i j => exact .save (i _) (j _)
  | fire n f _ i j =>
    rw [(hit_ren (f.head n) _ _).2]
    exact .fire (hit_ren n _ (.var 0)).1 (i _) (j _)

theorem Sim.under {t v} (h : Sim t v) {σ τ} (g : ∀ i, Sim (σ i) (τ i)) :
    Sim (subM σ t) (subM τ v) := by
  induction h generalizing σ τ with
  | var => exact g _
  | lam _ i =>
    apply Sim.lam
    apply i
    intro k
    cases k with
    | zero => exact .var
    | succ k => exact (g k).rename _
  | app _ _ i j => exact .app (i g) (j g)
  | save _ _ i j => exact .save (i g) (j g)
  | fire n f _ i j =>
    rw [(hit_sub (f.head n) _ _).2]
    exact .fire (hit_sub n _ (.var 0)).1 (i g) (j g)

theorem Sim.contract {f g a b} (h : Sim f g) (n : ¬blocked f) (s : Sim a b) :
    Sim (hit f a) (hit g b) := by
  induction h with
  | lam q =>
    apply Sim.save _ s
    apply q.under
    intro i
    cases i with
    | zero => exact s
    | succ => exact .var
  | save _ q i _ => exact .save (i n) q
  | _ => exact False.elim (n trivial)

noncomputable def develop : M → M
  | .var i => .var i
  | .lam b => .lam (develop b)
  | .save b a => .save (develop b) (develop a)
  | .app f a => by
    classical
    exact if blocked f then .app (develop f) (develop a) else hit (develop f) (develop a)

theorem Sim.triangle {t v} (h : Sim t v) : Sim v (develop t) := by
  induction h with
  | var => exact .var
  | lam _ i => exact .lam i
  | save _ _ i j => exact .save i j
  | app f _ i j =>
    rw [develop]; split
    · exact .app i j
    · rename_i n; exact .fire (f.head n) i j
  | fire n f _ i j =>
    rw [develop,if_neg n]
    exact i.contract (f.head n) j

theorem FullStep.sim {t u} (h : FullStep t u) : Sim t u := by
  induction h with
  | @cut b a l =>
    have n : ¬blocked (memory (.lam b) l) := by simp [block_memory,blocked]
    have z := Sim.fire n (.refl _) (.refl a)
    rw [hit_memory] at z
    exact z
  | lam _ i => exact .lam i
  | left _ i => exact .app i (.refl _)
  | right _ i => exact .app (.refl _) i
  | body _ i => exact .save i (.refl _)
  | saved _ i => exact .save (.refl _) i

theorem FullSteps.map {t u} (h : FullSteps t u) (f : M → M)
    (hf : ∀ {a b}, FullStep a b → FullStep (f a) (f b)) :
    FullSteps (f t) (f u) := by
  induction h with
  | nil => exact .nil
  | cons s _ ih => exact .cons (hf s) ih

private theorem exposed_hit {f} (n : ¬blocked f) (a) : FullStep (.app f a) (hit f a) := by
  have ex : ∀ g, ¬blocked g → ∃ b l, g = memory (.lam b) l := by
    intro g
    induction g with
    | var | app => exact fun x => False.elim (x trivial)
    | lam => exact fun _ => ⟨_,[],rfl⟩
    | save g u i _ =>
      intro x
      obtain ⟨b,l,e⟩ := i x
      have snoc : ∀ t, memory t (l ++ [u]) = .save (memory t l) u := by
        clear e
        induction l with
        | nil => exact fun _ => rfl
        | cons v l j => exact fun t => j (.save t v)
      exact ⟨b,l++[u],by rw [snoc,e]⟩
  obtain ⟨b,l,rfl⟩ := ex f n
  rw [hit_memory]
  exact .cut

theorem FullSteps.app {t v u w} (h : FullSteps t v) (g : FullSteps u w) :
    FullSteps (.app t u) (.app v w) :=
  (h.map (fun x => .app x u) FullStep.left).trans (g.map (M.app v) FullStep.right)

theorem Sim.serial {t v} (h : Sim t v) : FullSteps t v := by
  induction h with
  | var => exact .nil
  | lam _ i => exact i.map M.lam FullStep.lam
  | app _ _ i j => exact i.app j
  | @save f g a b _ _ i j =>
    exact (i.map (fun x => .save x a) FullStep.body).trans (j.map (M.save g) FullStep.saved)
  | fire n f _ i j => exact (i.app j).trans (.cons (exposed_hit (f.head n) _) .nil)

theorem FullSteps.strip {t u v} (p : FullSteps t u) (g : Sim t v) :
    ∃ z, Sim u z ∧ FullSteps v z := by
  induction p generalizing v with
  | nil => exact ⟨_,g,.nil⟩
  | cons s _ i =>
    obtain ⟨z,h,q⟩ := i s.sim.triangle
    exact ⟨z,h,g.triangle.serial.trans q⟩

theorem confluence {t u v} (p : FullSteps t u) (q : FullSteps t v) :
    ∃ z, FullSteps u z ∧ FullSteps v z := by
  induction q generalizing u with
  | nil => exact ⟨_,.nil,p⟩
  | cons s _ i =>
    obtain ⟨y,g,f⟩ := p.strip s.sim
    obtain ⟨z,h,q⟩ := i f
    exact ⟨z,g.serial.trans h,q⟩

theorem normal_stuck {t u} (h : Normal t) (g : FullStep t u) : False := by
  induction g with
  | cut =>
    have f := (block_memory _ _).mp h.1
    exact f
  | lam _ i => exact i h
  | left _ i => exact i h.2.1
  | right _ i => exact i h.2.2
  | body _ i => exact i h.1
  | saved _ i => exact i h.2

theorem FullSteps.id_of_normal {t u} (g : FullSteps t u) (h : Normal t) : t = u := by
  cases g with
  | nil => rfl
  | cons s _ => exact False.elim (normal_stuck h s)

theorem unique_normal {t u v} (p : FullSteps t u) (q : FullSteps t v)
    (hu : Normal u) (hv : Normal v) : u = v := by
  obtain ⟨z,r,s⟩ := confluence p q
  exact (r.id_of_normal hu).trans (s.id_of_normal hv).symm

private theorem pure_ren (ρ t) : pureT (ren ρ t) = renM ρ (pureT t) := by
  induction t generalizing ρ with
  | var => rfl
  | lam _ i => exact congrArg M.lam (i _)
  | app _ _ i j => rw [ren,pureT,pureT,renM,i,j]

private theorem pure_sub (σ t) : pureT (sub σ t) = subM (pureT ∘ σ) (pureT t) := by
  induction t generalizing σ with
  | var => rfl
  | lam _ i =>
    have eq : pureT ∘ liftSub σ = liftSubM (pureT ∘ σ) := by
      funext j
      cases j with
      | zero => rfl
      | succ j => exact pure_ren _ _
    rw [sub,pureT,pureT,subM,i,eq]
  | app _ _ i j => rw [sub,pureT,pureT,subM,i,j]

theorem Step.full {t v} (g : Step t v) : FullStep t v := by
  induction g with
  | @cut b a l =>
    have eq : pureT ∘ extend a T.var = extend (pureT a) M.var := by
      funext i; cases i <;> rfl
    rw [inst,pure_sub,eq]
    exact .cut
  | left _ i => exact .left i
  | right _ i => exact .right i
  | lam _ i => exact .lam i
  | body _ i => exact .body i
  | saved _ i => exact .saved i

theorem Steps.full {t v} (g : Steps t v) : FullSteps t v := by
  induction g with
  | nil => exact .nil
  | cons h _ i => exact .cons h.full i

theorem all_endpoints {t d v} (h : Eval t [] d) (g : FullSteps (pureT t) v)
    (n : Normal v) : count v = d.cost 0 := by
  obtain ⟨_,p,q,e⟩ := normal_form h
  rw [unique_normal g p.full n q,e]

end FrontierResearch.Wrappers
