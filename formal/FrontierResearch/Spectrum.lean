import FrontierResearch.Demand
import FrontierResearch.Shrink
import FrontierResearch.Finite
import FrontierResearch.Lower

namespace FrontierResearch.Spectrum

open Wrappers Probe

/-- A bound on the number of syntax nodes, before closing the witness. -/
def limit (w : Nat) := 9*(w*w+2*w)+1

theorem small {Γ t A d} (h : Has Γ t A) (e : Eval t [] d) :
    ∃ Δ u v, Has Δ u A ∧ nodes u ≤ limit (d.cost 0) ∧
      Eval u [] v ∧ v.len = d.len ∧ v.cost 0 = d.cost 0 := by
  obtain ⟨p,rfl,m,pay⟩ := Paint.mark e
  obtain ⟨Δ,u,v,g,l,c,i,j⟩ := Paint.shrink h pay
  exact ⟨_,_,_,g,by unfold limit; omega,c,i,j⟩

private def types : Nat → List Ty
  | 0 => [.base]
  | k+1 =>
    let K := types k
    .base :: K.flatMap (fun X => K.map (Ty.arr X))

private theorem listed {A b} (h : ht A ≤ b) : A ∈ types b := by
  induction b generalizing A with
  | zero =>
    cases A <;> simp [types,ht] at h ⊢
  | succ k ih =>
    cases A with
    | base => simp [types]
    | arr X Y =>
      rw [ht] at h
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨X,ih (by omega),List.mem_map.mpr ⟨Y,ih (by omega),rfl⟩⟩)

private def compose (p q : T × Ty) : List (T × Ty) :=
  match p.2 with
  | .base => []
  | .arr X Y => if X = q.2 then [(.app p.1 q.1,Y)] else []

private def generate (K : List Ty) (Γ : Nat → Ty) (v : Nat) : Nat → List (T × Ty)
  | 0 => []
  | b+1 =>
    let vars := (List.range v).map (fun i => (T.var i,Γ i))
    let lams := K.flatMap fun X =>
      (generate K (extend X Γ) (v+1) b).map (fun z => (T.lam z.1,Ty.arr X z.2))
    let subterms := generate K Γ v b
    let apps := subterms.flatMap fun p => subterms.flatMap (compose p)
    vars ++ lams ++ apps.filter (fun p => decide (nodes p.1 ≤ b+1))

private theorem sound {Γ K v b t A} (h : (t,A) ∈ generate K Γ v b) :
    Has Γ t A ∧ nodes t ≤ b := by
  induction b generalizing Γ v t A with
  | zero => simp [generate] at h
  | succ b ih =>
    rw [generate] at h
    rcases List.mem_append.mp h with r | r
    · rcases List.mem_append.mp r with z|z
      · obtain ⟨i,_,e⟩ := List.mem_map.mp z
        cases e
        exact ⟨.var,by simp [nodes]⟩
      · obtain ⟨X,_,q⟩ := List.mem_flatMap.mp z
        obtain ⟨⟨s,B⟩,hs,e⟩ := List.mem_map.mp q
        cases e
        have g := ih hs
        exact ⟨.lam g.1,Nat.succ_le_succ g.2⟩
    · obtain ⟨p,ok⟩ := List.mem_filter.mp r
      obtain ⟨⟨f,C⟩,hf,q⟩ := List.mem_flatMap.mp p
      obtain ⟨⟨u,X⟩,hu,e⟩ := List.mem_flatMap.mp q
      refine ⟨?_,of_decide_eq_true ok⟩
      cases C with
      | base => simp [compose] at e
      | arr Z Y =>
        by_cases z : Z = X
        · subst Z
          simp [compose] at e
          obtain ⟨rfl,rfl⟩ := e
          exact .app (ih hf).1 (ih hu).1
        · simp [compose,z] at e

private theorem apply_mem {K Γ v f u X Y b}
    (f' : (f,Ty.arr X Y) ∈ generate K Γ v b) (u' : (u,X) ∈ generate K Γ v b)
    (le : nodes (.app f u) ≤ b+1) :
    (T.app f u,Y) ∈ generate K Γ v (b+1) := by
  rw [generate]
  apply List.mem_append_right
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,f',List.mem_flatMap.mpr
    ⟨_,u',by simp [compose]⟩⟩,decide_eq_true le⟩

-- Gather precisely the arrows inspected in this typing. The same trimming
-- and free variable renaming are used throughout the term.
private theorem cover {Γ t A} (h : Has Γ t A) :
    ∃ p : List Ty, p.length ≤ nodes t ∧ ∀ s : List Ty,
      (∀ X, X ∈ p → X ∈ s) → ∀ {K : List Ty}, (∀ X, trim s X ∈ K) →
      ∀ {Δ : Nat → Ty} {v b : Nat} {ρ : Nat → Nat},
      (∀ i, ρ i < v ∧ Δ (ρ i) = trim s (Γ i)) → nodes t ≤ b →
      (ren ρ t,trim s A) ∈ generate K Δ v b := by
  induction h with
  | @var Γ i =>
    refine ⟨[],Nat.zero_le _,?_⟩
    intro s hs K hk Δ v b ρ h l
    cases b with
    | zero => simp [nodes] at l
    | succ b =>
      rw [generate]
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr (h i).1,by simp [ren,(h i).2]⟩
  | @lam Γ a X Y _ ih =>
    obtain ⟨p,l,g⟩ := ih
    refine ⟨Ty.arr X Y :: p,by simpa [nodes] using l,?_⟩
    intro s hs K hk Δ v b ρ h n
    cases b with
    | zero => simp [nodes] at n
    | succ b =>
      have e := hs (.arr X Y) (by simp)
      rw [generate,trim,if_pos e]
      apply List.mem_append_left
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨_,hk X,List.mem_map.mpr ⟨_,
        g s (fun _ z => hs _ (List.mem_cons_of_mem _ z)) hk (ρ := up ρ) ?_ (Nat.le_of_succ_le_succ n),rfl⟩⟩
      intro i; cases i with
      | zero => exact ⟨Nat.zero_lt_succ _,rfl⟩
      | succ i => exact ⟨Nat.succ_lt_succ (h i).1,(h i).2⟩
  | @app Γ t u X Y _ _ i j =>
    obtain ⟨p,l,f⟩ := i
    obtain ⟨q,m,g⟩ := j
    refine ⟨Ty.arr X Y :: (p ++ q),by simp [nodes]; omega,?_⟩
    intro s hs K hk Δ v b ρ h n
    simp only [nodes] at n
    cases b with
    | zero => omega
    | succ b =>
      have e := hs (.arr X Y) (by simp)
      have a := f s (fun _ z => hs _ (List.mem_cons_of_mem _ (List.mem_append_left _ z)))
        hk (b := b) h (by omega)
      have c := g s (fun _ z => hs _ (List.mem_cons_of_mem _ (List.mem_append_right _ z)))
        hk (b := b) h (by omega)
      rw [trim,if_pos e] at a
      exact apply_mem a c (by simp only [nodes,nodes_ren]; omega)



private def ctx (K : List Ty) (i : Nat) := (K[i]?).getD .base

private def candidates (b : Nat) :=
  let K := types b
  generate K (ctx K) K.length b

private theorem complete {Γ t A b d} (h : Has Γ t A) (e : Eval t [] d) (l : nodes t ≤ b) :
    ∃ u B, (u,B) ∈ candidates b ∧ Eval u [] d := by
  obtain ⟨p,hp,g⟩ := cover h
  let K := types b
  have hk : ∀ X, trim p X ∈ K := fun X => listed
    (Nat.le_trans (trim_height p X) (by omega))
  let ρ := fun i => K.idxOf (trim p (Γ i))
  have hr : ∀ i, ρ i < K.length ∧ ctx K (ρ i) = trim p (Γ i) := by
    intro i
    have le := List.idxOf_lt_length_iff.mpr (hk (Γ i))
    exact ⟨le,by unfold ctx ρ; rw [List.getElem?_eq_getElem le,List.getElem_idxOf le]; rfl⟩
  exact ⟨_,_,g p (fun _ z => z) hk hr l,e.renaming ρ⟩

private theorem variable_bound (t : T) :
    ∃ n : Nat, ∀ i, n ≤ i → occurs i t = false := by
  induction t with
  | var j =>
    exact ⟨j+1,fun i h => by simp [occurs,show i ≠ j by omega]⟩
  | lam _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,fun i e => h (i+1) (by omega)⟩
  | app _ _ f u =>
    obtain ⟨n,h⟩ := f
    obtain ⟨m,g⟩ := u
    exact ⟨max n m,fun i e => by simp [occurs,h i (by omega),g i (by omega)]⟩

private theorem close_all {Γ t A d} (h : Has Γ t A) (e : Eval t [] d) :
    ∃ u B, (∀ Δ, Has Δ u B) ∧ (∀ i, occurs i u = false) ∧ Eval u [] d := by
  obtain ⟨n,hc⟩ := variable_bound t
  induction n generalizing t A Γ with
  | zero =>
    have replace : ∀ {Γ t A}, Has Γ t A → ∀ Δ,
        (∀ i, occurs i t = true → Δ i = Γ i) → Has Δ t A := by
      intro Γ t A ht
      induction ht with
      | var =>
        intro Δ hδ
        rw [← hδ _ (by simp [occurs])]
        exact .var
      | app _ _ f u =>
        intro Δ hδ
        exact .app (f _ (fun i x => hδ i (by simp [occurs,x])))
          (u _ (fun i x => hδ i (by simp [occurs,x])))
      | lam _ ib =>
        intro Δ hδ
        apply Has.lam
        apply ib
        intro i x
        cases i with
        | zero => rfl
        | succ i => exact hδ i x
    exact ⟨_,_,fun Δ => replace h Δ (fun i => by simp [hc i (Nat.zero_le _)]),
      fun i => hc i (Nat.zero_le _),e⟩
  | succ n ih =>
    have eq : Γ = extend (Γ 0) (Γ ∘ Nat.succ) := by funext i; cases i <;> rfl
    rw [eq] at h
    exact ih (Has.lam h) (Eval.lam e) (fun i l => hc (i+1) (Nat.succ_le_succ l))

private def accepts (n w : Nat) (t : T) : Bool :=
  match Finite.evalFuel w t [] with
  | none => false
  | some d => d.len == n && d.cost 0 == w

private theorem accepts_iff (t n w) :
    accepts n w t = true ↔ ∃ d, Eval t [] d ∧ d.len = n ∧ d.cost 0 = w := by
  constructor
  · unfold accepts
    cases h : Finite.evalFuel w t [] with
    | none => simp
    | some d =>
      simp only [Bool.and_eq_true,beq_iff_eq]
      exact fun a => ⟨_,Finite.eval_of_evalFuel _ _ _ _ h,a⟩
  · rintro ⟨d,e,rfl,rfl⟩
    simp [accepts,Finite.evalFuel_of_eval e (Nat.le_refl _)]

/-- Exhaustive finite test, specified for arbitrary source size cutoffs. -/
def check (b n w : Nat) : Bool := (candidates b).any (fun p => accepts n w p.1)

theorem check_iff (b n w : Nat) :
    check b n w = true ↔
      ∃ Γ t A d, Has Γ t A ∧ nodes t ≤ b ∧ Eval t [] d ∧ d.len = n ∧ d.cost 0 = w := by
  rw [check,List.any_eq_true]
  constructor
  · rintro ⟨⟨t,A⟩,g,c⟩
    obtain ⟨h,l⟩ := sound g
    obtain ⟨d,e,v,x⟩ := (accepts_iff t n w).mp c
    exact ⟨_,_,_,_,h,l,e,v,x⟩
  · rintro ⟨Γ,t,A,d,h,l,e,v,x⟩
    obtain ⟨u,B,g,s⟩ := complete h e l
    exact ⟨_,g,(accepts_iff u n w).mpr ⟨_,s,v,x⟩⟩

private theorem bounded_closed (n w : Nat) :
    check (limit w) n w = true ↔ ∃ t A d, (∀ Γ, Has Γ t A) ∧ (∀ i, occurs i t = false) ∧
      Eval t [] d ∧ d.len = n ∧ d.cost 0 = w := by
  rw [check_iff]
  constructor
  · rintro ⟨Γ,t,A,d,h,_,e,v,x⟩
    obtain ⟨_,_,f,c,s⟩ := close_all h e
    exact ⟨_,_,_,f,c,s,v,x⟩
  · rintro ⟨t,A,d,h,_,e,v,x⟩
    obtain ⟨_,_,_,f,l,s,y,z⟩ := small (h (fun _ => .base)) e
    rw [x] at l
    exact ⟨_,_,_,_,f,l,s,y.trans v,z.trans x⟩

private theorem bounded_iff (Γ : Nat → Ty) (n w : Nat) :
    check (limit w) n w = true ↔ ∃ d, Profiles.Real Γ d ∧ d.len = n ∧ d.cost 0 = w := by
  constructor
  · intro a
    obtain ⟨t,A,d,h,_,e,l,c⟩ := (bounded_closed _ _).mp a
    exact ⟨d,⟨t,A,h Γ,e⟩,l,c⟩
  · rintro ⟨d,⟨t,A,h,e⟩,l,c⟩
    obtain ⟨_,_,_,f,k,s,y,z⟩ := small h e
    rw [c] at k
    exact (check_iff _ _ _).mpr ⟨_,_,_,_,f,k,s,y.trans l,z.trans c⟩

private def build : Nat → List Nat
  | 0 => [0]
  | n+1 =>
    let a := build n
    a.map (· + 1) ++ a.map (fun w => 2*w+1) ++
      (if 5 ≤ n+1 then [15*2^(n+1-5)-1] else [])

-- The cheap witness constructors cover the whole lower half through length five.
private theorem builds (Γ : Nat → Ty) {n w} (h : w ∈ build n) :
    ∃ d, Profiles.Real Γ d ∧ d.len = n ∧ d.cost 0 = w := by
  have v : Has Γ (.var 0) (Γ 0) := .var
  induction n generalizing w with
  | zero =>
    simp [build] at h
    subst w
    exact ⟨_,⟨_,_,v,.var⟩,rfl,rfl⟩
  | succ n ih =>
    rw [build] at h
    rcases List.mem_append.mp h with a|a
    · rcases List.mem_append.mp a with b|b
      · obtain ⟨x,g,rfl⟩ := List.mem_map.mp b
        obtain ⟨d,⟨_,_,f,e⟩,l,c⟩ := ih g
        exact ⟨_,⟨_,_,f.discard v,e.discard (.var (i := 0))⟩,
          by simp [Tr.len]; omega,by simp [Tr.cost]; omega⟩
      · obtain ⟨x,g,rfl⟩ := List.mem_map.mp b
        obtain ⟨d,⟨_,_,f,e⟩,l,c⟩ := ih g
        exact ⟨_,⟨_,_,f.keep,e.keep⟩,by simp [Tr.len]; omega,by simp [Tr.cost]; omega⟩
    · split at a
      · obtain ⟨d,h,l,c⟩ := (Lower.endpoints Γ (n+1-5)).1
        simp only [List.mem_singleton] at a
        exact ⟨_,h,by omega,by omega⟩
      · contradiction

/-- Quick decisions avoid generation when the upper theorem, the lower gap,
    the envelope or a cheap witness suffices. All other inputs use the cutoff. -/
def test (n w : Nat) : Bool :=
  if w < n ∨ 2^n ≤ w then false
  else if 0 < n ∧ 2^(n-1) ≤ w then
    (List.range n).any (fun i => w+1 == 2^(n-1)+2^i)
  else if 5 ≤ n ∧ 15*2^(n-5) < w+1 ∧ w+1 < 16*2^(n-5) then false
  else if w ∈ build n then true
  else check (limit w) n w

theorem test_iff (Γ : Nat → Ty) (n w : Nat) :
    test n w = true ↔ ∃ d, Profiles.Real Γ d ∧ d.len = n ∧ d.cost 0 = w := by
  unfold test
  split
  · refine ⟨by simp,?_⟩
    rintro ⟨d,⟨_,_,_,e⟩,l,c⟩
    have b := Tr.envelope e.good 0
    have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
    simp [Tr.bound,l] at b
    rw [l] at this
    omega
  split
  · rename_i g
    cases n with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel,List.any_eq_true,List.mem_range,beq_iff_eq]
      constructor
      · rintro ⟨i,h,e⟩
        obtain ⟨d,p,l,c⟩ := Upper.witness Γ n i (by omega)
        exact ⟨_,p,l,by omega⟩
      · rintro ⟨d,⟨_,_,_,a⟩,l,c⟩
        obtain ⟨i,h,e⟩ := Upper.band a n l (by simp only [Nat.add_sub_cancel] at g; omega)
        exact ⟨i,by omega,by omega⟩
  split
  · refine ⟨by simp,?_⟩
    rintro ⟨d,⟨_,_,_,e⟩,l,c⟩
    have := Lower.gap e (n-5) (by omega) (by omega)
    omega
  split
  · rename_i h
    exact ⟨fun _ => builds Γ h,fun _ => rfl⟩
  exact bounded_iff Γ n w

theorem closed_iff (n w : Nat) :
    test n w = true ↔ ∃ t A d, (∀ Γ, Has Γ t A) ∧ (∀ i, occurs i t = false) ∧
      Eval t [] d ∧ d.len = n ∧ d.cost 0 = w := by
  rw [test_iff (fun _ => .base),← bounded_iff, bounded_closed]

/-- A finite list of exactly the attainable wrapper counts at length n. -/
def spectrum (n : Nat) : List Nat :=
  (List.range (2^n)).filter (fun w => decide (n ≤ w) && test n w)

theorem spectrum_iff (Γ : Nat → Ty) (n w : Nat) :
    w ∈ spectrum n ↔ ∃ d, Profiles.Real Γ d ∧ d.len = n ∧ d.cost 0 = w := by
  simp only [spectrum,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  rw [test_iff Γ]
  refine ⟨fun g => g.2.2,?_⟩
  rintro ⟨d,⟨t,A,h,e⟩,rfl,rfl⟩
  have b := Tr.envelope e.good 0
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at b
  exact ⟨by omega,by omega,_,⟨_,_,h,e⟩,rfl,rfl⟩

theorem budget_iff (Γ : Nat → Ty) (k n w : Nat) :
    (∃ d, Profiles.Real Γ d ∧ d.len = n+k ∧ d.cost k = w) ↔
      ∃ v ∈ spectrum n, v+k = w := by
  rw [Profiles.spectrum_iff]
  constructor
  · rintro ⟨d,h,l,c⟩
    exact ⟨_,(spectrum_iff Γ _ _).mpr ⟨_,h,l,rfl⟩,c⟩
  · rintro ⟨v,p,rfl⟩
    obtain ⟨d,h,l,rfl⟩ := (spectrum_iff Γ _ _).mp p
    exact ⟨_,h,l,rfl⟩

/-- For a given typed term, the two trace coordinates specify the longest
    full β-path and the number of saves after descending memory sweeps. -/
theorem coordinates {Γ t A d} (ht : Has Γ t A) (e : Eval t [] d) (n w : Nat) :
    (Longest t n ∧ WValue t w) ↔ d.len = n ∧ d.cost 0 = w := by
  have l := e.longest syntaxLaws
  rw [wrapper_value ht e w]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨Nat.le_antisymm (h.2 _ l.1) (l.2 _ h.1),g.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨l,rfl⟩

/-- Direct spectrum statement. The same term must have both properties.
    The typing context is fixed. The result type is quantified inside. -/
theorem attainable_iff (Γ : Nat → Ty) (n w : Nat) :
    w ∈ spectrum n ↔ ∃ t A, Has Γ t A ∧ Longest t n ∧ WValue t w := by
  rw [spectrum_iff Γ]
  constructor
  · rintro ⟨d,⟨t,A,h,e⟩,l,c⟩
    exact ⟨_,_,h,(coordinates h e n w).mpr ⟨l,c⟩⟩
  · rintro ⟨t,A,h,l,c⟩
    obtain ⟨d,e⟩ := total h
    exact ⟨d,⟨_,_,h,e⟩,(coordinates h e n w).mp ⟨l,c⟩⟩

/-- The quadratic bound is for an open term in a possibly new context. -/
theorem small_iff (n w : Nat) :
    test n w = true ↔ ∃ Δ t A, Has Δ t A ∧ nodes t ≤ 9*(w*w+2*w)+1 ∧
      Longest t n ∧ WValue t w := by
  rw [test_iff (fun _ => .base), ← bounded_iff, check_iff]
  constructor
  · rintro ⟨Δ,t,A,d,h,b,e,l,c⟩
    exact ⟨_,_,_,h,b,(coordinates h e n w).mpr ⟨l,c⟩⟩
  · rintro ⟨Δ,t,A,h,b,l,c⟩
    obtain ⟨d,e⟩ := total h
    exact ⟨_,_,_,_,h,b,e,(coordinates h e n w).mp ⟨l,c⟩⟩

/-- Closing the witness may change its type and size. -/
theorem closed_pair_iff (n w : Nat) :
    test n w = true ↔ ∃ t A, (∀ Γ, Has Γ t A) ∧ (∀ i, occurs i t = false) ∧
      Longest t n ∧ WValue t w := by
  rw [closed_iff]
  constructor
  · rintro ⟨t,A,d,h,v,e,l,c⟩
    exact ⟨_,_,h,v,(coordinates (h (fun _ => .base)) e n w).mpr ⟨l,c⟩⟩
  · rintro ⟨t,A,h,v,l,c⟩
    have ht := h (fun _ => .base)
    obtain ⟨d,e⟩ := total ht
    exact ⟨_,_,_,h,v,e,(coordinates ht e n w).mp ⟨l,c⟩⟩

end FrontierResearch.Spectrum
