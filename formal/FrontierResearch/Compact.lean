import FrontierResearch.Sweep

namespace FrontierResearch.Wrappers

/-- Keep an arrow only when some lambda or application in the given
    derivation needs its outer constructor. Equal types are trimmed alike. -/
def trim (s : List Ty) : Ty → Ty
  | .base => .base
  | .arr A B => if Ty.arr A B ∈ s then .arr (trim s A) (trim s B) else .base

private def below (s : List Ty) (X : Ty) :=
  s.countP (fun C => decide (ht C ≤ ht X))

private theorem below_lt {X Y} (l : ht X < ht Y) (s : List Ty) :
    below s X ≤ below s Y ∧ (Y ∈ s → below s X < below s Y) := by
  induction s with
  | nil => simp [below]
  | cons a s i =>
    simp only [below,List.countP_cons,decide_eq_true_eq,List.mem_cons] at *
    by_cases e : Y = a
    · subst a
      simp [Nat.not_le.mpr l]; omega
    · simp only [e,false_or]
      constructor
      · split <;> split <;> omega
      · intro hy
        have ih := i.2 hy
        split <;> split <;> omega

private theorem trim_le (s X) : ht (trim s X) ≤ below s X := by
  induction X with
  | base => exact Nat.zero_le _
  | arr A B i j =>
    rw [trim]
    split
    · rename_i h
      have a := (below_lt (X := A) (Y := .arr A B) (by rw [ht]; omega) s).2 h
      have b := (below_lt (X := B) (Y := .arr A B) (by rw [ht]; omega) s).2 h
      rw [ht]; omega
    · exact Nat.zero_le _

theorem trim_height (s X) : ht (trim s X) ≤ s.length :=
  Nat.le_trans (trim_le s X) List.countP_le_length

/-- A syntax-sized list of constraints works inside any larger list
    used to trim the types of an enclosing derivation. -/
theorem constraints {Γ t A} (h : Has Γ t A) :
    ∃ p : List Ty, p.length ≤ Probe.nodes t ∧ ∀ s : List Ty,
      (∀ X, X ∈ p → X ∈ s) →
      Bound s.length (trim s ∘ Γ) (pureT t) (trim s A) := by
  induction h with
  | var => exact ⟨[],Nat.zero_le _,fun _ _ => .var⟩
  | @lam Γ b X Y _ i =>
    obtain ⟨p,sp,g⟩ := i
    refine ⟨Ty.arr X Y :: p,by simpa [Probe.nodes] using sp,?_⟩
    intro s hs
    have hn := hs (.arr X Y) (by simp)
    have w := g s (fun _ e => hs _ (List.mem_cons_of_mem _ e))
    have ctx : trim s ∘ extend X Γ = extend (trim s X) (trim s ∘ Γ) := by
      funext i; cases i <;> rfl
    rw [ctx] at w
    rw [trim,if_pos hn]
    exact .lam w
  | @app Γ f u X Y _ _ i j =>
    obtain ⟨p,sp,g⟩ := i
    obtain ⟨q,sq,hq⟩ := j
    refine ⟨Ty.arr X Y :: (p ++ q),by simp [Probe.nodes]; omega,?_⟩
    intro s hs
    have hn := hs (.arr X Y) (by simp)
    have vf := g s (fun _ e => hs _ (List.mem_cons_of_mem _ (List.mem_append_left _ e)))
    have vu := hq s (fun _ e => hs _ (List.mem_cons_of_mem _ (List.mem_append_right _ e)))
    have hh := trim_height s (.arr X Y)
    rw [trim,if_pos hn] at vf hh
    exact .app vf vu (.inr hh)

/-- A fresh typing of the same raw term with every redex degree at most
    its node count. The original typing need not satisfy the bound. -/
theorem compact {Γ t A} (h : Has Γ t A) :
    ∃ Δ B, Bound (Probe.nodes t) Δ (pureT t) B := by
  obtain ⟨p,s,g⟩ := constraints h
  exact ⟨_,_,(g p (fun _ e => e)).raise s⟩

theorem path_cap {Γ t A L} (h : Has Γ t A) (p : Longest t L) :
    L ≤ Probe.tower (5*Probe.nodes t+5) := by
  obtain ⟨_,_,g⟩ := compact h
  obtain ⟨_,e⟩ := total h
  exact Nat.le_trans ((e.longest syntaxLaws).2 L p.1) (source_length g (by omega) e)

end FrontierResearch.Wrappers

namespace FrontierResearch.Probe

/-- Numerical separation for every all-atomic input. The only premises
    on R are strict contextual descent and the specified growth bound. -/
theorem compare_typed {R k c} (strict : StrictRank R) (lim : Limited R k c)
    {t} (ht : Has atoms t .base) :
    ∃ i m, Path t (.var i) m ∧ ∀ j, i ≠ j →
      R (probe t (height (5*nodes t+5) k c) j) <
      R (probe t (height (5*nodes t+5) k c) i) :=
  compare_rank strict lim ht (by omega) (fun _ p => Wrappers.path_cap ht p)

end FrontierResearch.Probe
