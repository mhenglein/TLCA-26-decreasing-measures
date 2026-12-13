import FrontierResearch.Basis

namespace FrontierResearch.Mixed

/-- Full beta and eta contraction. Renaming by successor makes the
    freshness condition of the eta rule explicit. -/
inductive Step : T → T → Prop where
  | beta {b u} : Step (.app (.lam b) u) (inst b u)
  | eta {f} : Step (.lam (.app (ren Nat.succ f) (.var 0))) f
  | lam {b c} : Step b c → Step (.lam b) (.lam c)
  | left {t v u} : Step t v → Step (.app t u) (.app v u)
  | right {t u v} : Step u v → Step (.app t u) (.app t v)

theorem beta_step {t v} (h : Beta t v) : Step t v := by
  induction h with
  | root => exact .beta
  | lam _ i => exact .lam i
  | left _ i => exact .left i
  | right _ i => exact .right i

theorem Step.under {t v} (h : Step t v) (σ) : Step (sub σ t) (sub σ v) := by
  induction h generalizing σ with
  | beta => rw [sub_inst]; exact .beta
  | @eta f =>
    have e : sub (liftSub σ) (ren Nat.succ f) = ren Nat.succ (sub σ f) := by
      rw [sub_ren,ren_sub]; rfl
    rw [sub,sub,e]; exact .eta
  | lam _ i => exact .lam (i _)
  | left _ i => exact .left (i _)
  | right _ i => exact .right (i _)

theorem Step.rename {t v} (h : Step t v) (ρ) : Step (ren ρ t) (ren ρ v) := by
  have e := h.under (ren ρ ∘ T.var)
  rw [← ren_sub,← ren_sub,sub_id,sub_id] at e
  exact e

theorem Step.spine {t v} (h : Step t v) (s) : Step (apps t s) (apps v s) := by
  induction s generalizing t v with
  | nil => exact h
  | cons _ _ i => exact i (.left h)

inductive Many : T → T → Prop where
  | nil {t} : Many t t
  | one {t v} : Step t v → Many t v
  | trans {t u v} : Many t u → Many u v → Many t v

theorem Many.map {t v} (h : Many t v) (f : T → T)
    (g : ∀ {a b}, Step a b → Step (f a) (f b)) : Many (f t) (f v) := by
  induction h with
  | nil => exact .nil
  | one s => exact .one (g s)
  | trans _ _ i j => exact .trans i j

theorem copies (b : T) {σ τ} (g : ∀ i, Many (σ i) (τ i)) :
    Many (sub σ b) (sub τ b) := by
  induction b generalizing σ τ with
  | var i => exact g i
  | lam b ih =>
    apply Many.map (f := T.lam) _ Step.lam
    apply ih
    intro i
    cases i with
    | zero => exact .nil
    | succ i => exact (g i).map (ren Nat.succ) (fun h => h.rename _)
  | app f u i j =>
    exact .trans ((i g).map (fun x => .app x (sub σ u)) Step.left)
      ((j g).map (T.app (sub τ f)) Step.right)

private theorem split {t s v} (nt : ∀ b, t ≠ T.lam b) (h : Step (apps t s) v) :
    (∃ z, Step t z ∧ v = apps z s) ∨
    (∃ l, v = apps t l ∧ ∀ y, Step (apps y s) (apps y l)) := by
  induction s generalizing t v with
  | nil => exact .inl ⟨_,h,rfl⟩
  | cons a s ih =>
    rcases ih (t := .app t a) (fun _ h => by contradiction) h with
      ⟨_,g,rfl⟩ | ⟨l,rfl,g⟩
    · cases g with
      | beta => exact False.elim (nt _ rfl)
      | left f => exact .inl ⟨_,f,rfl⟩
      | @right _ _ a' f =>
        exact .inr ⟨a' :: s,rfl,fun _ => (Step.right f).spine s⟩
    · exact .inr ⟨a :: l,rfl,fun y => g (.app y a)⟩

def Falls (t : T) (d : Tr) := ∀ {v}, Step t v → ∃ w, Eval v [] w ∧ w.mass < d.mass

def Below (n : Nat) := ∀ {t d}, Eval t [] d → d.mass < n → Falls t d

private theorem weak {n} (ih : Below n) {t v} (g : Many t v)
    {d} (h : Eval t [] d) (lt : d.mass < n) :
    ∃ w, Eval v [] w ∧ w.mass ≤ d.mass := by
  induction g generalizing d with
  | nil => exact ⟨_,h,Nat.le_refl _⟩
  | one s =>
    obtain ⟨_,q,p⟩ := ih h lt s
    exact ⟨_,q,Nat.le_of_lt p⟩
  | trans _ _ i j =>
    obtain ⟨_,q,p⟩ := i h lt
    obtain ⟨_,r,z⟩ := j q (by omega)
    exact ⟨_,r,Nat.le_trans z p⟩

private theorem cut {n} (ih : Below n) {b u s r a}
    (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (lt : 1 + r.mass + a.mass ≤ n) :
    Falls (apps (.app (.lam b) u) s) (.cut (occurs 0 b) r a) := by
  intro v h
  have h0 := eval_iff.mpr hr
  rcases split (t := .app (.lam b) u) (s := s) (fun _ eq => by contradiction) h with
    ⟨_,g,rfl⟩ | ⟨l,rfl,g⟩
  · cases g with
    | beta => exact ⟨_,h0,by simp [Tr.mass]; omega⟩
    | left gb =>
      cases gb with
      | lam f =>
        obtain ⟨_,hz,dz⟩ := ih h0 (by omega) ((f.under (extend u T.var)).spine s)
        exact ⟨_,.redex hz ha,by simp only [Tr.mass]; omega⟩
      | @eta f =>
        unfold inst at h0
        rw [sub,show sub (extend u T.var) (ren Nat.succ _) = _ from cancel_inst _ u] at h0
        exact ⟨_,h0,by simp only [Tr.mass]; omega⟩
    | @right _ _ u' g =>
      have c : Many (inst b u) (inst b u') := by
        apply copies
        intro i
        cases i with
        | zero => exact .one g
        | succ => exact .nil
      obtain ⟨_,hz,dz⟩ := weak ih (c.map (fun t => apps t s) (fun f => f.spine s)) h0 (by omega)
      obtain ⟨_,hw,dw⟩ := ih ha (by omega) g
      exact ⟨_,.redex hz hw,by simp only [Tr.mass]; omega⟩
  · obtain ⟨_,hw,dw⟩ := ih h0 (by omega) (g (inst b u))
    exact ⟨_,.redex hw ha,by simp only [Tr.mass]; omega⟩

private theorem descend {n} (ih : Below n) {t s d} (h : Eval t s d) (lt : d.mass ≤ n) :
    Falls (apps t s) d := by
  induction h with
  | var => intro v q; cases q
  | @cons i u s a d ha hd ia id =>
    simp only [Tr.mass] at lt
    intro v h
    rcases split (t := .app (.var i) u) (s := s)
        (fun _ eq => by contradiction) h with ⟨_,g,rfl⟩|⟨l,rfl,g⟩
    · cases g with
      | left g => cases g
      | right g =>
        obtain ⟨_,hw,dw⟩ := ia (by omega) g
        exact ⟨_,eval_iff.mpr (.app (.cons hw hd)),by simp only [Tr.mass]; omega⟩
    · obtain ⟨_,hw,dw⟩ := id (by omega) (g (.var i))
      exact ⟨_,eval_iff.mpr (.app (.cons ha (eval_iff.mp hw))),by simp only [Tr.mass]; omega⟩
  | lam hb ib =>
    intro v g
    cases g with
    | lam f =>
      obtain ⟨_,hw,dw⟩ := ib lt f
      exact ⟨_,.lam hw,dw⟩
    | @eta f =>
      obtain ⟨_,_,hf,_,m,_⟩ := (inverse_pair syntaxLaws.toLaws _).1 hb
      have e := hf.renaming Nat.pred
      rw [ren_ren,show Nat.pred ∘ Nat.succ = id by rfl,ren_id] at e
      exact ⟨_,e,by omega⟩
  | cut hr ha _ _ => exact cut ih hr ha lt
  | app _ it => exact it lt

theorem all_steps {t d} (h : Eval t [] d) : Falls t d := by
  suffices ht : ∀ n, Below n from fun {_} g => ht _ h (Nat.lt_succ_self _) g
  intro n
  induction n with
  | zero => intro t d h lt; omega
  | succ n ih => intro t d h lt; exact descend ih h (by omega)

theorem typed {Γ t A} (h : Has Γ t A) : ∃ d, Eval t [] d ∧ Falls t d := by
  obtain ⟨_,e⟩ := total h
  exact ⟨_,e,all_steps e⟩

end FrontierResearch.Mixed
