import FrontierResearch.Confluence
import FrontierResearch.Growth
import FrontierResearch.Rigidity

namespace FrontierResearch.Wrappers

def ht : Ty → Nat
  | .base => 0
  | .arr A B => max (ht A) (ht B) + 1

/-- A typing derivation with an upper bound on the degree of each
    redex. A blocked function position imposes no degree constraint. -/
inductive Bound (n : Nat) : (Nat → Ty) → M → Ty → Prop where
  | var {Γ i} : Bound n Γ (.var i) (Γ i)
  | lam {Γ b A B} : Bound n (extend A Γ) b B → Bound n Γ (.lam b) (.arr A B)
  | app {Γ f u A B} : Bound n Γ f (.arr A B) → Bound n Γ u A →
      (blocked f ∨ ht (.arr A B) ≤ n) → Bound n Γ (.app f u) B
  | save {Γ f u A B} : Bound n Γ f A → Bound n Γ u B → Bound n Γ (.save f u) A

theorem Bound.raise {d Γ t A} (h : Bound d Γ t A) {n} (le : d ≤ n) :
    Bound n Γ t A := by
  induction h with
  | var => exact .var
  | lam _ i => exact .lam i
  | app _ _ p i j => exact .app i j (p.imp id (fun q => Nat.le_trans q le))
  | save _ _ i j => exact .save i j

theorem Bound.start {Γ t A} (h : Has Γ t A) : ∃ d, Bound d Γ (pureT t) A := by
  induction h with
  | var => exact ⟨0,.var⟩
  | lam _ i =>
    obtain ⟨_,g⟩ := i
    exact ⟨_,.lam g⟩
  | @app _ _ _ X Y _ _ i j =>
    obtain ⟨n,g⟩ := i
    obtain ⟨m,f⟩ := j
    exact ⟨max (max n m) (ht (.arr X Y)),.app (g.raise (by omega))
      (f.raise (by omega)) (.inr (by omega))⟩

theorem Bound.zero {Γ t A} (h : Bound 0 Γ t A) : Normal t := by
  induction h with
  | var => trivial
  | lam _ i => exact i
  | app _ _ p i j =>
    have hb := p.resolve_right (by simp [ht])
    exact ⟨hb,i,j⟩
  | save _ _ i j => exact ⟨i,j⟩

private theorem blocked_ren (t ρ) : blocked (renM ρ t) ↔ blocked t := by
  induction t generalizing ρ <;> simp_all [renM,blocked]

theorem Bound.ren {d Γ t A} (h : Bound d Γ t A) {Δ : Nat → Ty} {ρ}
    (eq : ∀ i, Δ (ρ i) = Γ i) : Bound d Δ (renM ρ t) A := by
  induction h generalizing Δ ρ with
  | @var Γ i => rw [← eq i]; exact .var
  | lam _ i =>
    apply Bound.lam
    apply i
    intro j; cases j <;> simp [upM,extend,eq]
  | app _ _ p i j =>
    exact .app (i eq) (j eq) (p.imp (blocked_ren _ _).mpr id)
  | save _ _ i j => exact .save (i eq) (j eq)

def Small (d) (Γ Δ : Nat → Ty) (σ : Nat → M) :=
  ∀ i, Bound d Δ (σ i) (Γ i) ∧ (d < ht (Γ i) → blocked (σ i))

private theorem Small.lift {d Γ Δ σ} (h : Small d Γ Δ σ) (X) :
    Small d (extend X Γ) (extend X Δ) (liftSubM σ) := by
  intro i
  cases i with
  | zero => exact ⟨.var,fun _ => trivial⟩
  | succ i =>
    exact ⟨(h i).1.ren (ρ := Nat.succ) (fun _ => rfl),
      fun p => (blocked_ren _ _).mpr ((h i).2 p)⟩

theorem Bound.substitute {d Γ t A} (h : Bound d Γ t A) {Δ σ} (g : Small d Γ Δ σ) :
    Bound d Δ (subM σ t) A ∧ (d < ht A → blocked t → blocked (subM σ t)) := by
  induction h generalizing Δ σ with
  | @var Γ i => exact ⟨(g i).1,fun p _ => (g i).2 p⟩
  | lam _ i => exact ⟨.lam (i (g.lift _)).1,fun _ f => False.elim f⟩
  | @app Γ f u X Y _ _ p i j =>
    obtain ⟨q,b⟩ := i g
    refine ⟨.app q (j g).1 ?_,fun _ _ => trivial⟩
    by_cases e : ht (.arr X Y) ≤ d
    · exact .inr e
    · exact .inl (b (by omega) (p.resolve_right e))
  | save _ _ i j => exact ⟨.save (i g).1 (j g).1,(i g).2⟩

theorem Bound.plug {d Γ b A B u} (h : Bound d (extend A Γ) b B)
    (g : Bound d Γ u A) (a : ht A ≤ d) : Bound d Γ (instM b u) B := by
  apply (h.substitute (σ := extend u M.var) (Δ := Γ) _).1
  intro i
  cases i with
  | zero => exact ⟨g,fun p => False.elim ((Nat.not_lt.mpr a) p)⟩
  | succ => exact ⟨.var,fun _ => trivial⟩

private theorem mem_append (t : M) (l r) :
    memory t (l++r) = memory (memory t l) r := by
  induction l generalizing t with
  | nil => rfl
  | cons _ _ i => exact i _

private theorem reveal {d Γ t A} (h : Bound d Γ t A) (b : ¬blocked t) :
    ∃ v l, t = memory (.lam v) l := by
  induction h with
  | var | app => exact False.elim (b trivial)
  | lam => exact ⟨_,[],rfl⟩
  | @save Γ f a X Y _ _ i _ =>
    obtain ⟨v,l,e⟩ := i b
    exact ⟨v,l++[a],by rw [mem_append,e]; rfl⟩

private theorem strip {d Γ t A l} (h : Bound d Γ (memory t l) A) :
    Bound d Γ t A ∧ ∀ {v B}, Bound d Γ v B → Bound d Γ (memory v l) B := by
  induction l generalizing t with
  | nil => exact ⟨h,fun g => g⟩
  | cons a l ih =>
    obtain ⟨q,g⟩ := ih (t := .save t a) h
    cases q with
    | save f u =>
      exact ⟨f,fun hb => g (.save hb u)⟩

private theorem bound_cut {d Γ b u l A B}
    (f : Bound d Γ (memory (.lam b) l) (.arr A B)) (a : Bound d Γ u A)
    (z : ht (.arr A B) = d+1) :
    Bound d Γ (memory (.save (instM b u) u) l) B := by
  obtain ⟨g,w⟩ := strip f
  cases g with
  | lam q => exact w (.save (q.plug a (by simp [ht] at z; omega)) a)

/-- One degree-(d+1) simplification. Test redex status on the original
    operator, but contract with the two swept components. -/
inductive Pass (d : Nat) : (Nat → Ty) → M → Ty → M → Prop where
  | var {Γ i} : Pass d Γ (.var i) (Γ i) (.var i)
  | lam {Γ b A B c} : Pass d (extend A Γ) b B c →
      Pass d Γ (.lam b) (.arr A B) (.lam c)
  | app {Γ f u A B v w} : Pass d Γ f (.arr A B) v → Pass d Γ u A w →
      (blocked f ∨ ht (.arr A B) ≤ d) → Pass d Γ (.app f u) B (.app v w)
  | cut {Γ f u A B b l w} : Pass d Γ f (.arr A B) (memory (.lam b) l) →
      Pass d Γ u A w → ¬blocked f → ht (.arr A B) = d+1 →
      Pass d Γ (.app f u) B (memory (.save (instM b w) w) l)
  | save {Γ f u A B v w} : Pass d Γ f A v → Pass d Γ u B w →
      Pass d Γ (.save f u) A (.save v w)

theorem Pass.bound {d Γ t A v} (h : Pass d Γ t A v) :
    Bound d Γ v A ∧ (d < ht A → (blocked t ↔ blocked v)) := by
  induction h with
  | var => exact ⟨.var,fun _ => Iff.rfl⟩
  | lam _ i => exact ⟨.lam i.1,fun _ => Iff.rfl⟩
  | @app Γ f u A B v w _ _ p i j =>
    refine ⟨.app i.1 j.1 ?_,fun _ => Iff.rfl⟩
    by_cases le : ht (.arr A B) ≤ d
    · exact .inr le
    · exact .inl ((i.2 (by omega)).mp (p.resolve_right le))
  | cut _ _ _ h i j =>
    exact ⟨bound_cut i.1 j.1 h,fun _ => by simp [ht] at h; omega⟩
  | save _ _ i j => exact ⟨.save i.1 j.1,i.2⟩

theorem pass_exists {d Γ t A} (h : Bound (d+1) Γ t A) :
    ∃ v, Pass d Γ t A v := by
  classical
  induction h with
  | var => exact ⟨_,.var⟩
  | lam _ i => obtain ⟨_,f⟩ := i; exact ⟨_,.lam f⟩
  | save _ _ i j =>
    obtain ⟨_,f⟩ := i; obtain ⟨_,a⟩ := j
    exact ⟨_,.save f a⟩
  | @app Γ f u X Y _ _ p i j =>
    obtain ⟨v,q⟩ := i; obtain ⟨w,a⟩ := j
    by_cases b : blocked f
    · exact ⟨_,.app q a (.inl b)⟩
    have high := p.resolve_left b
    by_cases low : ht (.arr X Y) ≤ d
    · exact ⟨_,.app q a (.inr low)⟩
    obtain ⟨t,l,rfl⟩ := reveal q.bound.1 (fun x => b ((q.bound.2 (by omega)).mpr x))
    exact ⟨_,.cut q a b (by omega)⟩

private theorem lift_steps {t u} (h : FullSteps t u) (f : M → M)
    (hf : ∀ {a b}, FullStep a b → FullStep (f a) (f b)) :
    FullSteps (f t) (f u) := by
  induction h with
  | nil => exact .nil
  | cons s _ ih => exact .cons (hf s) ih

private theorem app_steps {f v u w} (h : FullSteps f v) (g : FullSteps u w) :
    FullSteps (.app f u) (.app v w) :=
  (lift_steps h (fun t => .app t u) FullStep.left).trans
    (lift_steps g (M.app v) FullStep.right)

theorem Pass.reaches {d Γ t A v} (h : Pass d Γ t A v) : FullSteps t v := by
  induction h with
  | var => exact .nil
  | lam _ i => exact lift_steps i M.lam FullStep.lam
  | app _ _ _ i j => exact app_steps i j
  | cut _ _ _ _ i j => exact (app_steps i j).trans (.cons .cut .nil)
  | @save Γ f u A B v w _ _ i j =>
    exact (lift_steps i (fun t => .save t u) FullStep.body).trans
      (lift_steps j (M.save v) FullStep.saved)

/-- Descending degree passes, including empty passes. At zero no redex
    remains. Starting at the maximum redex degree gives Definition 5. -/
inductive Sweep : Nat → (Nat → Ty) → M → Ty → M → Prop where
  | done {Γ t A} : Bound 0 Γ t A → Sweep 0 Γ t A t
  | next {d Γ t A v y} : Pass d Γ t A v → Sweep d Γ v A y → Sweep (d+1) Γ t A y

theorem sweep_exists {d Γ t A} (h : Bound d Γ t A) : ∃ v, Sweep d Γ t A v := by
  induction d generalizing t with
  | zero => exact ⟨_,.done h⟩
  | succ d ih =>
    obtain ⟨_,p⟩ := pass_exists h
    obtain ⟨_,g⟩ := ih p.bound.1
    exact ⟨_,.next p g⟩

theorem Sweep.normal {d Γ t A v} (h : Sweep d Γ t A v) :
    FullSteps t v ∧ Normal v := by
  induction h with
  | done f => exact ⟨.nil,f.zero⟩
  | next p _ i => exact ⟨p.reaches.trans i.1,i.2⟩

def msize : M → Nat
  | .var _ => 1
  | .lam b => msize b + 1
  | .app t u | .save t u => msize t + msize u + 1

private theorem size_pos (t) : 1 ≤ msize t := by
  cases t <;> simp [msize]

private theorem size_ren (ρ t) : msize (renM ρ t) = msize t := by
  induction t generalizing ρ <;> simp_all [msize,renM]

private theorem size_sub {s : Nat} (hs : 1 ≤ s) {σ} (h : ∀ i, msize (σ i) ≤ s) (t : M) :
    msize (subM σ t) ≤ s * msize t := by
  induction t generalizing σ with
  | var i => simpa [subM,msize] using h i
  | lam b ib =>
    have f : ∀ i, msize (liftSubM σ i) ≤ s := by
      intro i; cases i with
      | zero => exact hs
      | succ i => simpa [liftSubM,extend,size_ren] using h i
    have := ib f
    rw [subM,msize,msize,Nat.mul_add,Nat.mul_one]; omega
  | app f u i j | save f u i j =>
    have := i h
    have := j h
    simp only [subM,msize,Nat.mul_add,Nat.mul_one]; omega

private theorem overhead (l : List M) :
    ∃ p, ∀ b, msize (memory b l) = msize b + p := by
  induction l with
  | nil => exact ⟨0,fun _ => rfl⟩
  | cons a l i =>
    obtain ⟨p,h⟩ := i
    exact ⟨msize a + 1 + p,fun b => by rw [memory,h,msize]; omega⟩

private theorem cut_size (l b u) :
    msize (memory (.save (instM b u) u) l) + 1 ≤
      (msize (memory (.lam b) l) + 1) * (msize u + 1) := by
  obtain ⟨p,h⟩ := overhead l
  have g : ∀ i, msize (extend u M.var i) ≤ msize u := by
    intro i; cases i with
    | zero => exact Nat.le_refl _
    | succ => exact size_pos u
  have e := size_sub (size_pos u) g b
  rw [Nat.mul_comm] at e
  rw [h,h,msize,msize]
  unfold instM
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega

private theorem combine {a b x y : Nat} (h : a+1 ≤ 2^x) (g : b+1 ≤ 2^y)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a+b+1+1 ≤ 2^(x+y+1) := by
  have u : 1 ≤ a*b := Nat.mul_pos ha hb
  rw [Nat.pow_succ,Nat.pow_add]
  have := Nat.mul_le_mul h g
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at this; omega

theorem Pass.size {d Γ t A v} (h : Pass d Γ t A v) : msize v + 1 ≤ 2^msize t := by
  induction h with
  | var => simp [msize]
  | lam _ i => rw [msize,msize,Nat.pow_succ]; omega
  | app _ _ _ i j | save _ _ i j => exact combine i j (size_pos _) (size_pos _)
  | @cut Γ f u A B b l w _ _ _ _ i j =>
    rw [msize,Nat.pow_succ,Nat.pow_add]
    have le := Nat.le_trans (cut_size l b w) (Nat.mul_le_mul i j)
    omega

theorem Sweep.size {d Γ t A v} (h : Sweep d Γ t A v) {n}
    (s : msize t ≤ Probe.tower n) : msize v ≤ Probe.tower (n+d) := by
  induction h generalizing n with
  | done => exact s
  | @next d Γ t A v y p _ i =>
    have a := p.size
    have le : 2^msize t ≤ 2^Probe.tower n := Nat.pow_le_pow_right (by omega) s
    rw [show n+(d+1)=n+1+d by omega]
    exact i (n := n+1) (by rw [Probe.tower]; omega)

theorem count_le (t : M) : count t ≤ msize t := by
  induction t <;> simp only [count,msize] <;> omega

theorem pure_size (t) : msize (pureT t) = Probe.nodes t := by
  induction t <;> simp_all [msize,pureT,Probe.nodes]

/-- Every degree sweep sequence yields the canonical price, independently
    of the upper degree bound and any consistent choice of types. -/
theorem Sweep.price {d Γ t A v e} (q : Sweep d Γ (pureT t) A v)
    (p : Eval t [] e) : count v = e.cost 0 :=
  all_endpoints p q.normal.1 q.normal.2

def WValue (t : T) (n : Nat) :=
  ∃ d Γ A v, Sweep d Γ (pureT t) A v ∧ count v = n

theorem wrapper_value {Γ t A e} (ht : Has Γ t A) (p : Eval t [] e) (n : Nat) :
    WValue t n ↔ n = e.cost 0 := by
  constructor
  · rintro ⟨_,_,_,_,q,rfl⟩
    exact q.price p
  · intro eq
    obtain ⟨_,h⟩ := Bound.start ht
    obtain ⟨_,q⟩ := sweep_exists h
    exact ⟨_,_,_,_,q,(q.price p).trans eq.symm⟩

theorem wrapper_rank {Γ t A} (ht : Has Γ t A) :
    ∃ n L, WValue t n ∧ Longest t L ∧ L ≤ n ∧ n+1 ≤ 2^L ∧
      (n+1 = 2^L ∨ 4*(n+1) ≤ 3*2^L) ∧
      ∀ u, Beta t u → ∃ m, WValue u m ∧ m < n := by
  obtain ⟨d,h⟩ := total ht
  have lo := Tr.envelope h.good 0
  have hi : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at lo
  refine ⟨d.cost 0,d.len,(wrapper_value ht h _).mpr rfl,h.longest syntaxLaws,
    by omega,by omega,h.isolated,?_⟩
  intro u g
  obtain ⟨_,he,_,p⟩ := h.descend syntaxLaws g
  exact ⟨_,(wrapper_value (ht.preserve g) he _).mpr rfl,p 0⟩

/-- It suffices to exhibit a typing whose redex degree is linearly
    bounded. The type graph construction itself is an ordinary proof. -/
theorem source_length {Γ t A d} (g : Bound d Γ (pureT t) A)
    (hd : d ≤ 3*Probe.nodes t+1) {e} (p : Eval t [] e) :
    e.len ≤ Probe.tower (5*Probe.nodes t+5) := by
  obtain ⟨v,q⟩ := sweep_exists g
  have z := size_pos (pureT t)
  rw [pure_size] at z
  have small := Probe.linear_floor (Probe.nodes t)
  have h := q.size (n := Probe.nodes t+5) (by rw [pure_size]; omega)
  have f := count_le v
  rw [q.price p] at f
  exact Nat.le_trans (Tr.envelope p.good 0).1
    (Nat.le_trans f (Nat.le_trans h (Probe.mono (by omega))))

end FrontierResearch.Wrappers
