import FrontierResearch.Spectrum

namespace FrontierResearch.Arithmetic

/- A forbidden free variable may occur at empty stack, but must never
   receive an argument. Track both children, including a saved argument. -/
private def lift (p : Nat → Prop) := extend False p

private inductive Guard : (Nat → Prop) → T → List T → Prop where
  | var {p i} : Guard p (.var i) []
  | cons {p i u s} : ¬p i → Guard p u [] → Guard p (.var i) s →
      Guard p (.var i) (u :: s)
  | lam {p b} : Guard (lift p) b [] → Guard p (.lam b) []
  | cut {p b u s} : Guard p (inst b u) s → Guard p u [] → Guard p (.lam b) (u :: s)
  | app {p t u s} : Guard p t (u :: s) → Guard p (.app t u) s

private theorem spine {p t s l} :
    Guard p (apps t s) l ↔ Guard p t (s ++ l) := by
  induction s generalizing t with
  | nil => exact Iff.rfl
  | cons u s ih =>
    rw [apps,ih]
    exact ⟨fun h => by cases h; assumption,.app⟩

private theorem fold {p t s} : Guard p (apps t s) [] ↔ Guard p t s := by
  simp [spine]

private theorem unrename {t s d} (h : Eval t s d) {p q : Nat → Prop} {ρ : Nat → Nat}
    (f : ∀ i, p i → q (ρ i))
    (g : Guard q (ren ρ t) (s.map (ren ρ))) : Guard p t s := by
  induction h generalizing p q ρ with
  | var => exact .var
  | cons _ _ a b =>
    cases g with
    | cons e x y => exact .cons (fun z => e (f _ z)) (a f x) (b f y)
  | lam _ ih =>
    cases g with
    | lam e =>
      apply Guard.lam
      refine ih (ρ := up ρ) ?_ e
      intro i; cases i with
      | zero => exact id
      | succ => exact f _
  | cut _ _ a b =>
    cases g with
    | cut x y =>
      rw [← ren_inst] at x
      exact .cut (a f x) (b f y)
  | app _ ih =>
    cases g with
    | app e => exact .app (ih f e)

private theorem neutral_guard {p t s u} (hn : Neutral t) (h : Guard p t (s ++ [u])) :
    Guard p t s ∧ Guard p u [] := by
  induction hn generalizing s with
  | var =>
    induction s with
    | nil => cases h with | cons _ a => exact ⟨.var,a⟩
    | cons _ _ ih =>
      cases h with
      | cons e x y => exact ⟨.cons e x (ih y).1,(ih y).2⟩
  | app _ ih =>
    cases h with
    | app e =>
      have z := ih (s := _ :: s) e
      exact ⟨.app z.1,z.2⟩

private def PeelsG (d : Tr) :=
  ∀ {p t u}, Eval (.app t u) [] d → Guard p (.app t u) [] → Guard p t [] ∧ Guard p u []

private def PullsG (d : Tr) :=
  ∀ {p σ t}, Eval (sub σ t) [] d → Guard p (sub σ t) [] →
    (∀ {q : Nat → Prop}, (∀ i, q i → ∃ j, σ i = .var j ∧ p j) → Guard q t []) ∧
    ∀ {i a}, occurs i t = true → Eval (σ i) [] a → Guard p (σ i) []

private theorem peelGuard (d : Tr)
    (ih : ∀ e : Tr, e.mass < d.mass → PeelsG e ∧ PullsG e) : PeelsG d := by
  intro p t u h g
  rcases heads t with hn|⟨b,rfl⟩|⟨b,v,s,rfl⟩
  · cases g with | app a => exact neutral_guard (s := []) hn a
  · cases h with
    | app h =>
      cases h with
      | @cut _ _ _ r a hr ha =>
        cases g with
        | app e =>
          cases e with
          | cut x y =>
            have f := (ih r (by simp [Tr.mass]; omega)).2
              (t := b) (σ := extend u T.var) hr x
            refine ⟨.lam (f.1 ?_),y⟩
            intro i hi
            cases i with
            | zero => contradiction
            | succ i => exact ⟨i,rfl,hi⟩
  · rw [← apps_snoc] at h g
    obtain ⟨r,a,hr,_,rfl⟩ := split_redex h
    rw [apps_snoc] at hr
    cases fold.mp g with
    | app e =>
      cases e with
      | cut x y =>
        have z := fold.mpr x
        rw [apps_snoc] at z
        have f := (ih r (by simp [Tr.mass]; omega)).1 hr z
        exact ⟨fold.mpr (.app (.cut (fold.mp f.1) y)),f.2⟩

private theorem allow {p q : Nat → Prop} {σ t s v}
    (f : ∀ i, q i → ∃ j, σ i = T.var j ∧ p j)
    (n : Neutral t) (g : Guard q t s) (a : Guard q v [])
    (h : Guard p (sub σ t) ((s ++ [v]).map (sub σ))) :
    Guard q t (s ++ [v]) := by
  induction n generalizing s with
  | @var i =>
    have ok : ¬q i := by
      intro e
      obtain ⟨j,r,z⟩ := f i e
      rw [sub,r] at h
      cases s <;> cases h with | cons k => exact k z
    clear h
    induction s with
    | nil => exact .cons ok a .var
    | cons x s ih =>
      cases g with
      | cons _ y z => exact .cons ok y (ih z)
  | @app t u _ ih =>
    cases g with
    | app b =>
      cases h with
      | app c => exact .app (ih (s := u :: s) b c)

private theorem pullGuard (d : Tr)
    (ih : ∀ e : Tr, e.mass < d.mass → PeelsG e ∧ PullsG e)
    (peel : PeelsG d) : PullsG d := by
  intro p σ t
  induction t generalizing d p σ with
  | var i =>
    intro _ g
    refine ⟨fun _ => .var,?_⟩
    intro j a occ _
    have h : j = i := by simpa [occurs] using occ
    subst j; exact g
  | lam t it =>
    intro h g
    cases h with
    | lam h =>
      cases g with
      | lam g =>
        have z := it _ ih peel h g
        constructor
        · intro q f
          refine .lam (z.1 ?_)
          intro i hi
          cases i with
          | zero => contradiction
          | succ i =>
            obtain ⟨j,hj,e⟩ := f i hi
            exact ⟨j+1,by simp [liftSub,extend,hj,ren],e⟩
        · intro i a occ ha
          exact unrename ha (ρ := Nat.succ) (q := lift p) (fun _ e => e)
            (z.2 (i := i+1) occ (ha.renaming Nat.succ))
  | app t u _ _ =>
    intro h g
    rcases heads (.app t u) with hn|⟨_,bad⟩|⟨b,v,s,eq⟩
    · cases hn with
      | app ht =>
        obtain ⟨x,y,hx,hy,m,_⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
        obtain ⟨gx,gy⟩ := peel h g
        have tx := (ih x (by omega)).2 (t := t) hx gx
        have uy := (ih y (by omega)).2 (t := u) hy gy
        constructor
        · intro q f
          cases g with
          | app g => exact .app (allow (s := []) f ht (tx.1 f) (uy.1 f) g)
        · intro i a occ ha
          rcases Bool.or_eq_true_iff.mp occ with e|e
          · exact tx.2 e ha
          · exact uy.2 e ha
    · contradiction
    · rw [eq] at h g ⊢
      rw [sub_apps,sub,sub] at h g
      obtain ⟨r,a,hr,ha,rfl⟩ := split_redex h
      cases fold.mp g with
      | app g =>
        cases g with
        | cut x y =>
          have z := fold.mpr x
          rw [← sub_inst,← sub_apps] at hr z
          have fr := (ih r (by simp [Tr.mass]; omega)).2 hr z
          have fa := (ih a (by simp [Tr.mass]; omega)).2 (t := v) ha y
          constructor
          · intro q f
            exact fold.mpr (.app (.cut (fold.mp (fr.1 f)) (fa.1 f)))
          · intro i w occ hw
            by_cases e : occurs i (apps (inst b v) s) = true
            · exact fr.2 e hw
            have k : occurs i v = true := by
              simp only [occ_apps,occ_inst,occurs,Bool.or_eq_true] at occ e
              rcases occ with (hb|hv)|hs
              · exact False.elim (e (.inl (.inl hb)))
              · exact hv
              · exact False.elim (e (.inr hs))
            exact fa.2 k hw

private theorem inverseG (d : Tr) : PeelsG d ∧ PullsG d := by
  suffices h : ∀ n, ∀ e : Tr, e.mass = n → PeelsG e ∧ PullsG e from h _ d rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e he
    have i : ∀ f : Tr, f.mass < e.mass → PeelsG f ∧ PullsG f :=
      fun f h => ih f.mass (by omega) f rfl
    exact ⟨peelGuard e i,pullGuard e i (peelGuard e i)⟩

private theorem cap {t s d} (h : Eval t s d) : d.cost 0 + 1 ≤ 2^d.len := by
  have e := (Tr.envelope h.good 0).2
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at e; omega

private theorem peelLen {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) : v.len + a.len ≤ d.len := by
  obtain ⟨_,_,e,g,_,c⟩ := (inverse_pair syntaxLaws.toLaws d).1 h
  rw [e.unique x,g.unique y] at c
  have l := c (v.mass+a.mass+d.mass)
  rwa [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at l

private theorem inverseLen {σ t e d} (h : Eval (sub σ t) [] d) (a : Eval t [] e) :
    e.len ≤ d.len := by
  obtain ⟨_,f,_,c,_⟩ := (inverse_pair syntaxLaws.toLaws d).2 h
  rw [f.unique a] at c
  have l := c (e.mass+d.mass)
  rwa [e.stable (by omega),d.stable (by omega)] at l

private theorem lamLen {b u d v a} (h : Eval (.app (.lam b) u) [] d)
    (x : Eval b [] v) (y : Eval u [] a) : v.len + a.len < d.len := by
  cases h with
  | app h =>
    cases h with
    | @cut _ _ _ r _ hr ha =>
      rw [ha.unique y]
      obtain ⟨_,z,_,_,pay⟩ := (inverse_pair syntaxLaws.toLaws r).2
        (t := b) (σ := extend u T.var) hr
      rw [z.unique x] at pay
      have := inverseLen (σ := extend u T.var) hr x
      cases bit : occurs 0 b with
      | false => simp [Tr.len]; omega
      | true =>
        have l := pay bit y (v.mass+a.mass+r.mass)
        rw [v.stable (by omega),a.stable (by omega),r.stable (by omega)] at l
        simp [Tr.len]; omega

private theorem stack (i : Nat) {f s d v} (h : Eval f s d) (x : Eval f [] v) :
    ∃ w, Eval (.var i) s w ∧ v.len + w.len ≤ d.len ∧
      (Neutral f → d.len = v.len+w.len ∧ d.cost 0 = v.cost 0+w.cost 0) ∧
      (s ≠ [] → v.len = 0 → w.len = d.len → Neutral f) := by
  induction s generalizing f d v with
  | nil =>
    rw [h.unique x]
    exact ⟨_,.var,Nat.le_refl _,fun _ => ⟨rfl,rfl⟩,fun z => False.elim (z rfl)⟩
  | cons u s ih =>
    have g := Eval.app h
    obtain ⟨b,y,_⟩ := g.head_le syntaxLaws.toLaws
    obtain ⟨_,a,_,z,_,_⟩ := (inverse_pair syntaxLaws.toLaws b).1 y
    have m := peelLen y x z
    obtain ⟨w,e,l,q,_⟩ := ih g y
    refine ⟨_,.cons z e,by simp only [Tr.len]; omega,?_,?_⟩
    · intro n
      obtain ⟨p,t⟩ := neutral_extend (s := []) n x z
      have eq := y.unique (.app p)
      obtain ⟨i,j⟩ := q (.app n)
      rw [eq,(Tr.snoc_eq t a).2.2] at i
      rw [eq,(Tr.snoc_eq t a).2.1] at j
      simp only [Tr.len,Tr.cost]; omega
    · intro _ zero same
      simp only [Tr.len] at same
      rcases heads f with n|⟨b,rfl⟩|⟨b,u,s,rfl⟩
      · exact n
      · cases x with
        | lam body => have := lamLen y body z; omega
      · obtain ⟨_,_,_,_,rfl⟩ := split_redex x
        simp [Tr.len] at zero

private def Normal (σ : Nat → T) := ∀ i, ∃ a, Eval (σ i) [] a ∧ a.len = 0

private theorem liftNormal {σ} (n : Normal σ) : Normal (liftSub σ) := by
  intro i
  cases i with
  | zero => exact ⟨_,.var,rfl⟩
  | succ i =>
    obtain ⟨_,e,l⟩ := n i
    exact ⟨_,e.renaming Nat.succ,l⟩

private def blocked (σ : Nat → T) := fun i => ¬ Neutral (σ i)

private theorem blockedLift (σ) : blocked (liftSub σ) = lift (blocked σ) := by
  have iff (t) (ρ) : Neutral (ren ρ t) ↔ Neutral t := by
    induction t with
    | var => exact ⟨fun _ => .var,fun _ => .var⟩
    | lam => constructor <;> intro h <;> cases h
    | app _ _ i _ =>
      exact ⟨fun h => by cases h with | app h => exact .app (i.mp h),
        fun h => by cases h with | app h => exact .app (i.mpr h)⟩
  funext i
  cases i with
  | zero => exact propext ⟨fun h => h .var,False.elim⟩
  | succ i => exact propext (not_congr (iff (σ i) Nat.succ))

private theorem stackLe {σ i s d v} (h : Eval (.var i) s d)
    (e : Eval (.var i) (s.map (sub σ)) v) : d.len ≤ v.len := by
  induction s generalizing d v with
  | nil => cases h; cases e; exact Nat.le_refl _
  | cons _ _ ih =>
    cases h with
    | cons a b =>
      cases e with
      | cons c f => exact Nat.add_le_add (inverseLen c a) (ih b f)

private theorem extendStack {f v i s w} (n : Neutral f) (e : Eval f [] v)
    (h : Eval (.var i) s w) : ∃ d, Eval f s d ∧ d.len = v.len+w.len ∧
      d.cost 0 = v.cost 0+w.cost 0 := by
  induction s generalizing w f v with
  | nil => cases h; exact ⟨_,e,rfl,rfl⟩
  | cons u s ih =>
    cases h with
    | @cons _ _ _ a _ ha hw =>
      obtain ⟨y,t⟩ := neutral_extend (s := []) n e ha
      obtain ⟨d,g,l,c⟩ := ih (.app n) (.app y) hw
      rw [(Tr.snoc_eq t a).2.2] at l
      rw [(Tr.snoc_eq t a).2.1] at c
      cases g with
      | app g => exact ⟨_,g,by simp only [Tr.len]; omega,by simp only [Tr.cost]; omega⟩

private theorem usedGuard {b u s r a p} (hr : Eval (inst b u) s r)
    (ha : Eval u [] a) (gr : Guard p (inst b u) s) (bit : occurs 0 b = true) :
    Guard p u [] := by
  have aux : ∀ (l : List T) {t d}, Eval t l d → Guard p t l → Guard p t [] := by
    intro l
    induction l with
    | nil => exact fun _ g => g
    | cons x l ih =>
      intro t d h g
      obtain ⟨_,f,_⟩ := (Eval.app h).head_le syntaxLaws.toLaws
      exact ((inverseG _).1 f (ih (.app h) (.app g))).1
  obtain ⟨_,f,_⟩ := hr.head_le syntaxLaws.toLaws
  exact ((inverseG _).2 (t := b) (σ := extend u T.var) f (aux s hr gr)).2 bit ha

private theorem ofLen {t s d} (h : Eval t s d) {σ v} (n : Normal σ)
    (e : Eval (sub σ t) (s.map (sub σ)) v) (same : v.len = d.len) :
    Guard (blocked σ) t s := by
  induction h generalizing σ v with
  | var => exact .var
  | @cons i u s a d ha hd ia id =>
    obtain ⟨_,x,z⟩ := n i
    obtain ⟨_,g,l,_,force⟩ := stack i e x
    have le := stackLe (.cons ha hd) g
    have neu := force (by simp) z (by omega)
    cases g with
    | cons y w =>
      have := inverseLen y ha
      have := stackLe hd w
      obtain ⟨_,q,k,_⟩ := extendStack neu x w
      simp only [Tr.len] at le l same
      exact .cons (fun bad => bad neu) (ia n y (by omega)) (id n q (by omega))
  | lam _ ih =>
    cases e with
    | lam f =>
      have z := ih (liftNormal n) f same
      rw [blockedLift] at z
      exact .lam z
  | app _ ih =>
    cases e with
    | app f => exact .app (ih n f same)
  | @cut b u s r a hr ha ir ia =>
    cases e with
    | cut y w =>
      rw [← sub_inst] at y
      have f := eval_iff.mpr y
      rw [← sub_apps] at f
      have := inverseLen f (eval_iff.mpr hr)
      have := inverseLen w ha
      simp only [Tr.len,occ_bound] at same
      have gr := ir n y (by split at same <;> omega)
      cases bit : occurs 0 b with
      | true => exact .cut gr (usedGuard hr ha gr bit)
      | false => exact .cut gr (ia n w (by simp [bit] at same; omega))

private theorem guardCost {t s d} (h : Eval t s d) {σ v} (n : Normal σ)
    (e : Eval (sub σ t) (s.map (sub σ)) v) (g : Guard (blocked σ) t s) :
    v.cost 0 = d.cost 0 := by
  induction h generalizing σ v with
  | @var i =>
    obtain ⟨_,f,l⟩ := n i
    rw [e.unique f]
    have c := cap f
    simp [l] at c
    exact c
  | @cons i u s a d ha hd ia id =>
    cases g with
    | cons ok gu gs =>
      have neu : Neutral (σ i) := Classical.byContradiction ok
      obtain ⟨_,x,z⟩ := n i
      obtain ⟨_,b,_,c,_⟩ := stack i e x
      cases b with
      | cons y w =>
        obtain ⟨_,q,_,k⟩ := extendStack neu x w
        have := (c neu).2
        have := ia n y gu
        have := id n q gs
        simp only [Tr.cost] at *
        omega
  | lam _ ih =>
    cases e with
    | lam f =>
      cases g with
      | lam z => exact ih (liftNormal n) f (by rw [blockedLift]; exact z)
  | app _ ih =>
    cases e with
    | app f => cases g with | app z => exact ih n f z
  | cut _ _ ir ia =>
    cases e with
    | cut y w =>
      rw [← sub_inst] at y
      cases g with
      | cut gr ga => simp [Tr.cost,ir n y gr,ia n w ga]

/-- No extra longest-path steps after substituting normal terms means
    that the saved copies also have unchanged total cost. -/
theorem normal_sub {t σ d v} (h : Eval t [] d)
    (n : ∀ i, ∃ a, Eval (σ i) [] a ∧ a.len = 0)
    (e : Eval (sub σ t) [] v) (l : v.len = d.len) : v.cost 0 = d.cost 0 :=
  guardCost h n e (ofLen h n e l)

/-- The one-step alternatives for immediate applications. -/
theorem one_app {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) :
    (d.len = v.len+1 → d.cost 0 = v.cost 0+1) ∧
    (d.len = a.len+1 → d.cost 0 = a.cost 0+1 ∨ d.cost 0 = 2*a.cost 0+1) := by
  suffices aux : ∀ n, ∀ {f u d v a}, Tr.mass d = n → Eval (.app f u) [] d →
      Eval f [] v → Eval u [] a →
      (d.len = v.len+1 → d.cost 0 = v.cost 0+1) ∧
      (d.len = a.len+1 → d.cost 0 = a.cost 0+1 ∨ d.cost 0 = 2*a.cost 0+1)
    from aux _ rfl h x y
  clear h x y f u d v a
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f u d v a en h x y
    rcases heads f with hn|⟨b,rfl⟩|⟨b,z,s,rfl⟩
    · obtain ⟨e,p⟩ := neutral_extend (s := []) hn x y
      rw [h.unique (.app e),(Tr.snoc_eq p a).2.1,(Tr.snoc_eq p a).2.2]
      have unit : ∀ {t w}, Eval t [] w → w.len = 1 → w.cost 0 = 1 := by
        intro t w hw l
        have c := cap hw
        have := (Tr.envelope hw.good 0).1
        rw [l] at c; simp at c; omega
      exact ⟨fun l => by rw [unit y (by omega)],fun l => .inl (by rw [unit x (by omega)]; omega)⟩
    · cases x with
      | lam body =>
        have ll := lamLen h body y
        cases h with
        | app h =>
          cases h with
          | @cut _ _ _ r _ hr ha =>
            rw [ha.unique y] at ll ⊢
            constructor
            · intro l
              have zero : a.len = 0 := by omega
              have z := cap y
              simp [zero] at z
              have nt : Normal (extend u T.var) := by
                intro i
                cases i with
                | zero => exact ⟨_,y,zero⟩
                | succ => exact ⟨_,.var,rfl⟩
              have eq := normal_sub body nt hr (by simp [Tr.len,zero] at l; omega)
              simp [Tr.cost]; omega
            · intro l
              cases bit : occurs 0 b with
              | false =>
                simp [Tr.len,bit] at l
                have z := cap hr
                rw [show r.len = 0 by omega] at z
                simp at z
                simp [Tr.cost]; omega
              | true =>
                simp [Tr.len,bit] at l
                have eq := price_used hr y bit (by omega) 0
                simp [Tr.cost]; omega
    · have le := peelLen h x y
      rw [← apps_snoc] at h
      obtain ⟨r,c,hr,hc,rfl⟩ := split_redex h
      obtain ⟨w,k,hw,hk,rfl⟩ := split_redex x
      rw [hk.unique hc] at *
      rw [apps_snoc] at hr
      have z := ih _ (show r.mass < n by simp [Tr.mass] at en; omega) rfl hr hw y
      simp [Tr.len,Tr.cost] at le ⊢
      constructor
      · intro l; have := z.1 (by omega); omega
      · intro l
        have arg := peelLen hr hw y
        have ck : c.len = 0 := by
          cases bit : occurs 0 b with
          | false => simp [bit] at l; omega
          | true =>
            have := (argument_le syntaxLaws.toLaws (eval_iff.mp hw) hc bit).1
            omega
        have zero := cap hc
        simp [ck] at zero
        have eq := (price_app hr hw y).2 (by omega) 0
        omega

/-- Lift an application invariant through a surviving substituted occurrence
    and the pending spine. The occurrence can be under arbitrary binders. -/
theorem through_used {R : Tr → Tr → Prop} (refl : ∀ d, R d d)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (step : ∀ {f u d v a}, Eval (.app f u) [] d → Eval f [] v → Eval u [] a → R v d ∧ R a d)
    {b u s r a} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) : R a r := by
  have app : ∀ (s : List T) {t d}, Eval t s d → ∃ e, Eval t [] e ∧ R e d := by
    intro l
    induction l with
    | nil => exact fun h => ⟨_,h,refl _⟩
    | cons x l ih =>
      intro t d h
      obtain ⟨_,e,w⟩ := ih (t := .app t x) (.app h)
      obtain ⟨_,_,f,g,_,_⟩ := (inverse_pair syntaxLaws.toLaws _).1 e
      exact ⟨_,f,trans (step e f g).1 w⟩
  have pull : ∀ (t : T) {σ d i}, Eval (sub σ t) [] d → Eval (σ i) [] a →
      occurs i t = true → R a d := by
    intro t
    induction t with
    | var j =>
      intro σ d i h g occ
      have e : i = j := by simpa [occurs] using occ
      subst j; rw [h.unique g]; exact refl _
    | lam t ih =>
      intro σ d i h g occ
      cases h with
      | lam f => exact ih (i := i+1) f (g.renaming Nat.succ) occ
    | app t v il ir =>
      intro σ d i h g occ
      obtain ⟨_,_,x,y,_,_⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
      rcases Bool.or_eq_true_iff.mp occ with o|o
      · exact trans (il x g o) (step h x y).1
      · exact trans (ir y g o) (step h x y).2
  obtain ⟨_,h,w⟩ := app s hr
  exact trans (pull b (σ := extend u T.var) (i := 0) h ha bit) w

private def Near (a d : Tr) :=
  a.len ≤ d.len ∧ (a.len = d.len → a.cost 0 = d.cost 0) ∧
    (d.len = a.len+1 → d.cost 0 = a.cost 0+1 ∨ d.cost 0 = 2*a.cost 0+1)

/-- At distance one the shifted price can only increment or double. -/
theorem one_step {b u s r a} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (l : r.len = a.len+1) :
    r.cost 0 = a.cost 0+1 ∨ r.cost 0 = 2*a.cost 0+1 := by
  have tr : ∀ {x y z}, Near x y → Near y z → Near x z := by
    intro x y z i j; unfold Near at *; omega
  have step : ∀ {f u d v a}, Eval (.app f u) [] d → Eval f [] v → Eval u [] a →
      Near v d ∧ Near a d := by
    intro f u d v a h x y
    have le := peelLen h x y
    obtain ⟨p,q⟩ := price_app h x y
    obtain ⟨c,e⟩ := one_app h x y
    exact ⟨⟨by omega,fun i => (p i.symm 0).symm,fun i => .inl (c i)⟩,
      by omega,fun i => (q i.symm 0).symm,e⟩
  exact (through_used (R := Near) (fun _ => by unfold Near; omega) tr step hr ha bit).2.2 l

end FrontierResearch.Arithmetic
