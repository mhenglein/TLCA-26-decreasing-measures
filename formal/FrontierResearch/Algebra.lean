import FrontierResearch.Wrapper
import FrontierResearch.Extrema

namespace FrontierResearch.Algebra

/- The mathematical measurement algebra in Dershowitz's presentation of
   de Vrijer. The star component is stored separately at each arrow. -/
def Val : Ty → Type
  | .base => Nat
  | .arr A B => (Val A → Val B) × Nat

def star : (A : Ty) → Val A → Nat
  | .base, x => x
  | .arr _ _, x => x.2

def plus : (A : Ty) → Nat → Val A → Val A
  | .base, k, x => Nat.add x k
  | .arr _ B, k, x => (fun a => plus B k (x.1 a), x.2 + k)

def canon : (A : Ty) → Nat → Val A
  | .base, n => n
  | .arr A B, n => (fun a => canon B (n + star A a), n)

def absVal (A B : Ty) (f : Val A → Val B) : Val (.arr A B) :=
  (fun a => plus B (star A a + 1) (f a), star B (f (canon A 0)))

/-- Type derivations in Type allow structural computation. Erasing the
    derivation annotations gives the original raw term. -/
inductive Der : (Nat → Ty) → T → Ty → Type where
  | var {Γ i} : Der Γ (.var i) (Γ i)
  | lam {Γ b A B} : Der (extend A Γ) b B → Der Γ (.lam b) (.arr A B)
  | app {Γ t u A B} : Der Γ t (.arr A B) → Der Γ u A → Der Γ (.app t u) B

theorem derives {Γ t A} (h : Has Γ t A) : Nonempty (Der Γ t A) := by
  induction h with
  | var => exact ⟨.var⟩
  | lam _ i => obtain ⟨b⟩ := i; exact ⟨.lam b⟩
  | app _ _ i j => obtain ⟨f⟩ := i; obtain ⟨a⟩ := j; exact ⟨.app f a⟩

abbrev Env (Γ : Nat → Ty) := (i : Nat) → Val (Γ i)

def push {Γ A} (v : Val A) (γ : Env Γ) : Env (extend A Γ)
  | 0 => v
  | i+1 => γ i

def denote {Γ t X} (h : Der Γ t X) (γ : Env Γ) : Val X :=
  match h with
  | .var (i := i) => γ i
  | .lam (A := A) (B := B) b => absVal A B (fun a => denote b (push a γ))
  | .app f u => (denote f γ).1 (denote u γ)

def Same (t : T) (n : Nat) := ∃ d, Eval t [] d ∧ d.cost 0 = n

def Rel : (A : Ty) → T → Val A → Prop
  | .base, t, x => Same t x
  | .arr A B, t, x => Same t x.2 ∧
      ∀ ρ u a, Rel A u a → Rel B (.app (ren ρ t) u) (x.1 a)

theorem Rel.star_eq {A t x} (h : Rel A t x) : Same t (star A x) := by
  cases A with
  | base => exact h
  | arr => exact h.1

theorem Rel.rename {A t x} (h : Rel A t x) (ρ) : Rel A (ren ρ t) x := by
  have eq : Same (ren ρ t) (star A x) := by
    obtain ⟨d,hd,e⟩ := h.star_eq
    exact ⟨_,hd.renaming ρ,e⟩
  cases A with
  | base => exact eq
  | arr =>
    refine ⟨eq,?_⟩
    intro τ u a hu
    rw [ren_ren]; exact h.2 _ _ _ hu

theorem neutral_rename {t} (h : Neutral t) (ρ) : Neutral (ren ρ t) := by
  induction h with
  | var => exact .var
  | app _ i => exact .app i

theorem neutral_value (A : Ty) {t n} (hn : Neutral t) (h : Same t n) :
    Rel A t (canon A n) := by
  induction A generalizing t n with
  | base => exact h
  | arr A B _ ib =>
    refine ⟨h,?_⟩
    intro ρ u a hu
    obtain ⟨d,hd,e⟩ := h
    obtain ⟨v,hv,q⟩ := hu.star_eq
    have hn' := neutral_rename hn ρ
    obtain ⟨hz,p⟩ := neutral_extend (s := []) hn' (hd.renaming ρ) hv
    apply ib (.app hn')
    exact ⟨_,.app hz,by rw [(Tr.snoc_eq p v).2.1,e,q]⟩

def Extra (t v : T) (k : Nat) :=
  ∀ ρ s d, Eval (ren ρ t) s d →
    ∃ e, Eval (ren ρ v) s e ∧ e.cost 0 = d.cost 0 + k

theorem transfer (A) {x t v k} (h : Rel A t x) (g : Extra t v k) :
    Rel A v (plus A k x) := by
  induction A generalizing t v with
  | base =>
    obtain ⟨d,hd,e⟩ := h.star_eq
    obtain ⟨w,hw,p⟩ := g id [] d (by simpa only [ren_id] using hd)
    rw [ren_id] at hw
    exact ⟨_,hw,by rw [p,e]; rfl⟩
  | arr A B _ ib =>
    obtain ⟨d,hd,e⟩ := h.star_eq
    obtain ⟨w,hw,p⟩ := g id [] d (by simpa only [ren_id] using hd)
    rw [ren_id] at hw
    refine ⟨⟨_,hw,by rw [p,e]; rfl⟩,?_⟩
    intro ρ u a hu
    apply ib (h.2 ρ u a hu)
    intro τ s z hz
    rw [ren,ren_ren] at hz ⊢
    cases hz with
    | app f =>
      obtain ⟨j,hj,l⟩ := g _ _ _ f
      exact ⟨_,.app hj,l⟩

theorem head_charge {u n} (b) (h : Same u n) :
    Extra (inst b u) (.app (.lam b) u) (n+1) := by
  intro ρ s d hd
  obtain ⟨a,ha,e⟩ := h
  rw [ren_inst] at hd
  refine ⟨_,.app (.cut hd (ha.renaming ρ)),?_⟩
  simp [Tr.cost,e]; omega

theorem interpret {Γ t A} (d : Der Γ t A) (σ : Nat → T) (γ : Env Γ)
    (g : ∀ i, Rel (Γ i) (σ i) (γ i)) :
    Rel A (sub σ t) (denote d γ) := by
  induction d generalizing σ with
  | var => exact g _
  | app _ _ ifn iu =>
    have h := (ifn σ γ g).2 id _ _ (iu σ γ g)
    rw [ren_id] at h; exact h
  | @lam Γ b X Y d ih =>
    have gf : ∀ i, Rel (extend X Γ i) (liftSub σ i) (push (canon X 0) γ i) := by
      intro i; cases i with
      | zero => exact neutral_value X .var ⟨_,.var,rfl⟩
      | succ i => exact (g i).rename _
    obtain ⟨z,hz,lz⟩ := (ih _ _ gf).star_eq
    refine ⟨⟨_,.lam hz,lz⟩,?_⟩
    intro ρ u a hu
    have gu : ∀ i, Rel (extend X Γ i) (extend u (ren ρ ∘ σ) i) (push a γ i) := by
      intro i; cases i with
      | zero => exact hu
      | succ i => exact (g i).rename _
    have h := ih _ _ gu
    rw [← plug] at h
    rw [sub,ren,ren_sub,lift_ren]
    exact transfer Y h (head_charge _ hu.star_eq)

def score {Γ t A} (d : Der Γ t A) : Nat :=
  star A (denote d (fun i => canon (Γ i) 0))

theorem correspondence {Γ t A} (d : Der Γ t A) :
    ∃ e, Eval t [] e ∧ score d = e.cost 0 ∧
    Wrappers.Ends (Wrappers.pureT t) (score d) ∧ Longest t e.len ∧
    e.len ≤ score d ∧ score d + 1 ≤ 2^e.len := by
  have h := interpret d T.var (fun i => canon (Γ i) 0)
    (fun _ => neutral_value _ .var ⟨_,.var,rfl⟩)
  rw [sub_id] at h
  obtain ⟨e,he,eq⟩ := h.star_eq
  change e.cost 0 = score d at eq
  have p := Tr.envelope he.good 0
  rw [← eq]
  refine ⟨e,he,rfl,Wrappers.normal_form he,he.longest syntaxLaws,p.1,?_⟩
  have q : 1 ≤ 2^e.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at p; omega

/-- Different contexts, result types and derivations give the same score. -/
theorem score_unique {Γ Δ t A B} (d : Der Γ t A) (f : Der Δ t B) : score d = score f := by
  obtain ⟨_,h,e,_⟩ := correspondence d
  obtain ⟨_,q,p,_⟩ := correspondence f
  rw [e,p,h.unique q]

/-- The total extension outside the domain of evaluation is arbitrary.
    Evaluation on a typing derivation itself is structural and uses no choice. -/
noncomputable def raw (t : T) : Nat := by
  classical
  exact if h : ∃ e, Eval t [] e then (Classical.choose h).cost 0 else 0

theorem raw_eval {t e} (h : Eval t [] e) : raw t = e.cost 0 := by
  have w : ∃ v, Eval t [] v := ⟨e,h⟩
  rw [raw,dif_pos w,(Classical.choose_spec w).unique h]

theorem raw_score {Γ t A} (d : Der Γ t A) : raw t = score d := by
  obtain ⟨_,h,e,_⟩ := correspondence d
  rw [raw_eval h,e]

theorem raw_decreases {Γ t A u} (h : Has Γ t A) (g : Beta t u) : raw u < raw t := by
  obtain ⟨_,p⟩ := total h
  obtain ⟨_,q,_,v⟩ := p.descend syntaxLaws g
  rw [raw_eval p,raw_eval q]
  exact v 0

theorem score_decreases {Γ Δ t u A B} (d : Der Γ t A) (f : Der Δ u B) (g : Beta t u) :
    score f < score d := by
  obtain ⟨_,p,e,_⟩ := correspondence d
  obtain ⟨_,q,r,_⟩ := correspondence f
  obtain ⟨_,s,_,v⟩ := p.descend syntaxLaws g
  rw [e,r,q.unique s]
  exact v 0

end FrontierResearch.Algebra
