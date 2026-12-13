import FrontierResearch.Paint

namespace FrontierResearch.Paint

private def B (x y : Bool) := x = true → y = true

private inductive Add : D → D → Prop where
  | var {i c e} : B c e → Add (.var c i) (.var e i)
  | lam {b d c e} : B c e → Add b d → Add (.lam c b) (.lam e d)
  | app {f u t v c e} : B c e → Add f t → Add u v → Add (.app c f u) (.app e t v)

private theorem Add.same (x) : Add x x := by
  induction x with
  | var => exact .var id
  | lam _ _ ih => exact .lam id ih
  | app _ _ _ i j => exact .app id i j

private theorem Add.next {x y z} (h : Add x y) (g : Add y z) : Add x z := by
  induction h generalizing z with
  | var c => cases g with | var d => exact .var (d ∘ c)
  | lam c _ ih => cases g with | lam d a => exact .lam (d ∘ c) (ih a)
  | app c _ _ i j => cases g with | app d a b => exact .app (d ∘ c) (i a) (j b)

private theorem Add.raw {x y} (h : Add x y) : x.raw = y.raw := by
  induction h <;> simp_all [D.raw]

private theorem Add.ren {x y} (h : Add x y) (ρ) : Add (x.ren ρ) (y.ren ρ) := by
  induction h generalizing ρ with
  | var c => exact .var c
  | lam c _ i => exact .lam c (i _)
  | app c _ _ i j => exact .app c (i _) (j _)

private theorem Add.live {x y} (h : Add x y) (i) : B (x.live i) (y.live i) := by
  induction h generalizing i with
  | var c => simp only [B,D.live,Bool.and_eq_true] at *; exact fun a => ⟨c a.1,a.2⟩
  | lam _ _ j => exact j _
  | app _ _ _ a b =>
    simp only [B,D.live,Bool.or_eq_true] at *
    exact fun z => Or.imp (a _) (b _) z

private theorem live_raw (x : D) (i) : B (x.live i) (occurs i x.raw) := by
  induction x generalizing i with
  | var => simp [B,D.live,D.raw,occurs]
  | lam _ _ j => exact j _
  | app _ _ _ a b =>
    simp only [B,D.live,D.raw,occurs,Bool.or_eq_true] at *
    exact fun z => Or.imp (a _) (b _) z

-- Count marked operations and marked free leaves. Even an unmarked lambda
-- pays one if it binds a live leaf in its body. The first k variables are
-- local to a larger expression and will be paid for by their binders.
private def load (k : Nat) : D → Nat
  | .var c i => if k ≤ i then c.toNat else 0
  | .lam c b => (c || b.live 0).toNat + load (k+1) b
  | .app c f u => c.toNat + load k f + load k u

private theorem load_drop (x : D) (k) : load (k+1) x ≤ load k x ∧
    (load (k+1) x = 0 → x.live k = false → load k x = 0) := by
  induction x generalizing k with
  | var c i =>
    by_cases h : i = k
    · subst i; simp [load,D.live,show ¬ k+1 ≤ k by omega]
    have eq : (k ≤ i) = (k+1 ≤ i) := propext (by omega)
    simp [load,eq]; exact fun a _ => a
  | lam c b ih =>
    have := ih (k+1)
    simp only [load,D.live]
    refine ⟨by omega,fun h e => ?_⟩
    have := (ih (k+1)).2 (by omega) e
    omega
  | app c f u i j =>
    have := i k
    have := j k
    simp only [load,D.live,Bool.or_eq_false_iff]
    refine ⟨by omega,fun h e => ?_⟩
    have := (i k).2 (by omega) e.1
    have := (j k).2 (by omega) e.2
    omega

private theorem no_load {x} (h : load 0 x = 0) : x.marks = 0 := by
  induction x with
  | var c i => simpa [load,D.marks] using h
  | lam c b i =>
    have e := (load_drop b 0).2
    cases c <;> cases hb : b.live 0 <;> simp [load,D.marks,hb] at h ⊢
    exact i (e h hb)
  | app c f u i j =>
    simp only [load,D.marks] at *
    have := i (by omega)
    have := j (by omega)
    omega

private def blank : T → D
  | .var i => .var false i
  | .lam b => .lam false (blank b)
  | .app f u => .app false (blank f) (blank u)

private theorem blank_eq (t : T) : (blank t).raw = t ∧ (blank t).marks = 0 ∧
    (∀ i, (blank t).live i = false) ∧ ∀ k, load k (blank t) = 0 := by
  induction t <;> simp_all [blank,D.raw,D.marks,D.live,load]

private theorem zero_add {x y : D} (h : x.raw = y.raw) (z : x.marks = 0) :
    Add x y ∧ Add x y.off := by
  induction x generalizing y with
  | var c i =>
    cases y <;> simp [D.raw] at h
    subst_vars
    cases c <;> simp [D.marks] at z
    exact ⟨.var (by simp [B]),.var (by simp [B])⟩
  | lam c b i =>
    cases y <;> simp [D.raw] at h
    cases c <;> simp [D.marks] at z
    exact ⟨.lam (by simp [B]) (i h z).1,.lam (by simp [B]) (i h z).2⟩
  | app c f u i j =>
    cases y <;> simp [D.raw] at h
    cases c <;> simp [D.marks] at z
    exact ⟨.app (by simp [B]) (i h.1 z.1).1 (j h.2 z.2).1,
      .app (by simp [B]) (i h.1 z.1).2 (j h.2 z.2).2⟩

private theorem or_count (a b : Bool) : (a || b).toNat ≤ a.toNat + b.toNat := by
  cases a <;> cases b <;> decide

private theorem union {x y : D} (h : x.raw = y.raw) (k) :
    ∃ z, Add x z ∧ Add y z ∧ z.marks ≤ x.marks + y.marks ∧
    load k z ≤ load k x + load k y ∧ ∀ i, z.live i = (x.live i || y.live i) := by
  induction x generalizing y k with
  | var c i =>
    cases y with
    | var e j =>
      have : i = j := by simpa [D.raw] using h
      subst j
      refine ⟨.var (c || e) i,.var (by simp [B]; grind),.var (by simp [B]; grind),
        or_count _ _,?_,?_⟩
      · simp only [load]; split
        · exact or_count _ _
        · omega
      · intro a; cases c <;> cases e <;> simp [D.live]
    | _ => contradiction
  | lam c b ih =>
    cases y with
    | lam e d =>
      obtain ⟨z,a,g,l,p,r⟩ := ih (y := d) (by simpa [D.raw] using h) (k+1)
      refine ⟨.lam (c || e) z,.lam (by simp [B]; grind) a,.lam (by simp [B]; grind) g,?_,?_,fun i => r (i+1)⟩
      · have := or_count c e; simp only [D.marks]; omega
      · have t := or_count (c || b.live 0) (e || d.live 0)
        rw [show ((c || b.live 0) || (e || d.live 0)) = ((c || e) || (b.live 0 || d.live 0))
          by simp only [Bool.or_assoc,Bool.or_left_comm]] at t
        simp only [load,r]; omega
    | _ => contradiction
  | app c f u i j =>
    cases y with
    | app e t v =>
      simp only [D.raw,T.app.injEq] at h
      obtain ⟨q,a,g,l,p,r⟩ := i h.1 k
      obtain ⟨z,b,m,o,s,hz⟩ := j h.2 k
      have := or_count c e
      refine ⟨.app (c || e) q z,.app (by simp [B]; grind) a b,.app (by simp [B]; grind) g m,?_,?_,?_⟩
      · simp only [D.marks]; omega
      · simp only [load]; omega
      · intro x; simp only [D.live,r,hz,Bool.or_assoc,Bool.or_left_comm]
    | _ => contradiction


private theorem unrename {p : D} {ρ : Nat → Nat} {u l k}
    (e : p.raw = ren ρ u) (h : ∀ i, l ≤ i ↔ k ≤ ρ i) :
    ∃ z, z.raw = u ∧ p = z.ren ρ ∧ z.marks = p.marks ∧ load l z = load k p ∧
    ∀ i j, (∀ v, v = i ↔ ρ v = j) → z.live i = p.live j := by
  induction u generalizing p ρ k l with
  | var i =>
    cases p with
    | var c x =>
      have ex : x = ρ i := by simpa [ren,D.raw] using e
      subst x
      refine ⟨.var c i,rfl,rfl,rfl,by simp [load,h],?_⟩
      intro a b g
      apply Bool.eq_iff_iff.mpr
      simp only [D.live,Bool.and_eq_true,beq_iff_eq]
      exact and_congr Iff.rfl (Eq.comm.trans ((g i).trans Eq.comm))
    | _ => contradiction
  | lam b ih =>
    cases p with
    | lam c x =>
      obtain ⟨z,g,rfl,m,s,a⟩ := ih (p := x) (ρ := up ρ) (l := l+1) (k := k+1)
        (by simpa [ren,D.raw] using e) (by intro i; cases i <;> simp [up,extend,h])
      have q := a 0 0 (by intro i; cases i <;> simp [up,extend])
      refine ⟨.lam c z,by simp [D.raw,g],rfl,by simp [D.marks,m],by simp [load,s,q],?_⟩
      intro i j hh
      apply a (i+1) (j+1)
      intro x; cases x <;> simp [up,extend,hh]
    | _ => contradiction
  | app f u i j =>
    cases p with
    | app c x y =>
      simp only [D.raw,ren,T.app.injEq] at e
      obtain ⟨z,g,rfl,m,s,a⟩ := i e.1 h
      obtain ⟨v,t,rfl,n,w,b⟩ := j e.2 h
      refine ⟨.app c z v,by simp [D.raw,g,t],rfl,by simp [D.marks,m,n],by simp [load,s,w],?_⟩
      intro l r hh
      simp only [D.live,a l r hh,b l r hh]
    | _ => contradiction

private def atVar (k i : Nat) := if i < k then i else i-1

private def bind (k : Nat) (u : T) (i : Nat) :=
  if i = k then ren (fun j => j+k) u else T.var (atVar k i)

private def paintAt (k : Nat) (z : D) (i : Nat) :=
  if i = k then z.ren (fun j => j+k) else D.var true (atVar k i)

private theorem lift_bind (k u) : liftSub (bind k u) = bind (k+1) u := by
  funext i
  cases i with
  | zero => simp [liftSub,extend,bind,atVar]
  | succ i =>
    by_cases eq : i = k
    · subst i; simp only [liftSub,extend,bind,↓reduceIte,ren_ren]; rfl
    · simp only [liftSub,extend,bind,Nat.succ.injEq,eq,↓reduceIte,ren,atVar]
      split <;> split <;> congr 1 <;> omega

private theorem ren_paint (ρ τ : Nat → Nat) (x : D) :
    (x.ren τ).ren ρ = x.ren (ρ ∘ τ) := by
  induction x generalizing ρ τ with
  | var => rfl
  | app _ _ _ i j => simp [D.ren,i,j]
  | lam _ _ i =>
    have a : up ρ ∘ up τ = up (ρ ∘ τ) := by funext i; cases i <;> rfl
    simp only [D.ren,i,a]

private theorem lift_paint (k z) : D.lift (paintAt k z) = paintAt (k+1) z := by
  funext i
  cases i with
  | zero => simp [D.lift,extend,paintAt,atVar]
  | succ i =>
    by_cases eq : i = k
    · subst i; simp only [D.lift,extend,paintAt,↓reduceIte,ren_paint]; rfl
    · simp only [D.lift,extend,paintAt,Nat.succ.injEq,eq,↓reduceIte,D.ren,atVar]
      split <;> split <;> congr 1 <;> omega


private theorem raw_ren (x : D) (ρ) : (x.ren ρ).raw = ren ρ x.raw := by
  induction x generalizing ρ <;> simp_all [D.ren,D.raw,ren]

-- Pull one residual demand back through substitution. Every copy contributes
-- its bits to one shared argument. Charge its pointer only for a nonempty copy.
private theorem pull {p : D} {b u k} (e : p.raw = sub (bind k u) b) :
    ∃ q z, q.raw = b ∧ z.raw = u ∧
    q.marks + z.marks ≤ p.marks + load k p ∧
    load (k+1) q + load 0 z ≤ load k p ∧
    (∀ j, j < k → B (q.live j) (p.live j)) ∧
    ∀ q' z', Add q q' → Add z z' → Add p (q'.sub (paintAt k z')) := by
  induction b generalizing k p with
  | var i =>
    by_cases same : i = k
    · subst i
      simp only [sub,bind,↓reduceIte] at e
      obtain ⟨z,r,rfl,m,s,_⟩ := unrename (l := 0) (k := k) e (by intro i; omega)
      let c := decide (z.marks ≠ 0)
      have a : c.toNat ≤ load 0 z := by
        by_cases f : load 0 z = 0
        · simp [c,no_load f]
        cases c <;> simp <;> omega
      refine ⟨.var c k,z,rfl,r,?_,?_,?_,?_⟩
      · simp only [D.marks]; omega
      · simp [load,show ¬ k+1 ≤ k by omega,s]
      · intro j h
        simp [B,D.live,show j ≠ k by omega]
      · intro q w aq aw
        cases aq with
        | @var _ _ d hx =>
          cases d with
          | true =>
            simp only [D.sub,paintAt,↓reduceIte]
            exact aw.ren _
          | false =>
            have f : z.marks = 0 := by
              apply Classical.byContradiction
              intro hz
              have := hx (by simp [c,hz])
              contradiction
            simp only [D.sub,paintAt,Bool.false_eq_true,↓reduceIte]
            exact (zero_add (by rw [raw_ren,raw_ren,aw.raw]) (by omega)).2
    · simp only [sub,bind,same,↓reduceIte] at e
      cases p with
      | var c a =>
        have eq : a = atVar k i := by simpa [D.raw] using e
        subst a
        obtain ⟨h,z,_,l⟩ := blank_eq u
        refine ⟨.var c i,blank u,rfl,h,?_,?_,?_,?_⟩
        · simp [D.marks,z]
        · simp only [load,l,Nat.add_zero,atVar]; split <;> split <;> split <;> omega
        · intro j hj
          simp only [D.live,B,Bool.and_eq_true,beq_iff_eq,atVar]
          rintro ⟨a,rfl⟩
          simp [hj,a]
        · intro q w aq _
          cases aq with
          | @var _ _ d hx =>
            cases d <;> simp [D.sub,paintAt,same,D.off] <;> exact .var hx
      | _ => contradiction
  | lam c ih =>
    cases p with
    | lam f d =>
      simp only [D.raw,sub,T.lam.injEq,lift_bind] at e
      obtain ⟨q,z,g,r,m,l,j,h⟩ := ih e
      have a : (f || q.live 0).toNat ≤ (f || d.live 0).toNat := by
        have x := j 0 (by omega)
        unfold B at x
        cases f <;> cases bq : q.live 0 <;> cases bd : d.live 0 <;> first
          | decide
          | exact absurd (x bq) (by simp [bd])
      refine ⟨.lam f q,z,by simp [D.raw,g],r,?_,?_,fun i hi => j _ (by omega),?_⟩
      · simp only [D.marks,load]; omega
      · simp only [load]; omega
      · intro t v ht hv
        cases ht with
        | lam b a =>
          rw [D.sub,lift_paint]
          exact .lam b (h _ _ a hv)
    | _ => contradiction
  | app f v i j =>
    cases p with
    | app c t x =>
      simp only [D.raw,sub,T.app.injEq] at e
      obtain ⟨q,z,g,r,m,l,a,h⟩ := i e.1
      obtain ⟨y,w,f',v',n,o,b,s⟩ := j e.2
      obtain ⟨p,hz,hw,mg,lg,_⟩ := union (r.trans v'.symm) 0
      refine ⟨.app c q y,p,by simp [D.raw,g,f'],hz.raw.symm.trans r,?_,?_,?_,?_⟩
      · simp only [D.marks,load]; omega
      · simp only [load]; omega
      · intro j hj
        simp only [B,D.live,Bool.or_eq_true]
        exact Or.imp (a j hj) (b j hj)
      · intro t' z' ht hv
        cases ht with
        | app d e f => exact .app d (h _ _ e (hz.next hv)) (s _ _ f (hw.next hv))
    | _ => contradiction


private theorem point {x : D} {k} (h : occurs k x.raw = true) :
    ∃ y, Add x y ∧ y.marks ≤ x.marks + 1 ∧ load (k+1) y ≤ load (k+1) x ∧
      y.live k = true ∧ ∀ j, j < k → y.live j = x.live j := by
  induction x generalizing k with
  | var c i =>
    have e : k = i := by simpa [D.raw,occurs] using h
    subst i
    refine ⟨.var true k,.var (by simp [B]),?_,?_,by simp [D.live],?_⟩
    · simp [D.marks]
    · simp [load,show ¬ k+1 ≤ k by omega]
    · intro j hj; simp [D.live,show (j == k) = false by simp; omega]
  | lam c b i =>
    obtain ⟨z,a,b,e,f,g⟩ := i (k := k+1) h
    exact ⟨.lam c z,.lam id a,by simp only [D.marks]; omega,
      by simp only [load,g 0 (by omega)]; omega,f,fun j h => g (j+1) (by omega)⟩
  | app c f u i j =>
    rcases Bool.or_eq_true_iff.mp h with a|a
    · obtain ⟨z,e,m,l,b,g⟩ := i a
      exact ⟨.app c z u,.app id e (Add.same _),by simp only [D.marks]; omega,
        by simp only [load]; omega,by simp [D.live,b],fun j h => by simp [D.live,g j h]⟩
    · obtain ⟨z,e,m,l,b,g⟩ := j a
      exact ⟨.app c f z,.app id (Add.same _) e,by simp only [D.marks]; omega,
        by simp only [load]; omega,by simp [D.live,b],fun j h => by simp [D.live,g j h]⟩

private theorem tag (x : D) :
    ∃ y, Add x y ∧ y.marks ≤ x.marks+1 ∧ load 1 y ≤ load 1 x ∧
      ∀ z, Add y z → z.live 0 = occurs 0 x.raw := by
  cases h : occurs 0 x.raw with
  | true =>
    obtain ⟨y,a,b,c,d,_⟩ := point h
    exact ⟨y,a,b,c,fun _ g => g.live 0 d⟩
  | false =>
    refine ⟨x,Add.same _,by omega,Nat.le_refl _,?_⟩
    intro z g
    have a := live_raw z 0
    rw [← g.raw,h] at a
    exact Bool.eq_false_iff.mpr (fun b => by have := a b; contradiction)

private abbrev S := List (Bool × D)
private def erase (s : S) := s.map (fun x => x.2.raw)

private def weight : S → Nat
  | [] => 0
  | (c,t)::s => c.toNat+t.marks+weight s

private def work : S → Nat
  | [] => 0
  | (c,t)::s => c.toNat+load 0 t+work s

private inductive More : S → S → Prop where
  | nil : More [] []
  | cons {c e x y s t} : B c e → Add x y → More s t → More ((c,x)::s) ((e,y)::t)

private theorem reset (u) : bind 0 u = extend u T.var := by
  funext i
  cases i with
  | zero => exact ren_id u
  | succ => simp [bind,extend,atVar]

private theorem start (z) : paintAt 0 z = extend z (.var true) := by
  have e : ∀ x : D, x.ren id = x := by
    have f : up id = id := by funext i; cases i <;> rfl
    intro x
    induction x <;> simp_all [D.ren]
  funext i
  cases i with
  | zero => simpa only [paintAt,↓reduceIte,extend,show (fun i : Nat => i + 0) = id from rfl] using e z
  | succ => simp [paintAt,extend,atVar]


private theorem credit (x : D) (k) :
    load (k+1) x + (x.live k).toNat ≤ load k x := by
  induction x generalizing k with
  | var c i =>
    by_cases e : k = i
    · subst i; simp [D.live,load,show ¬ k+1 ≤ k by omega]
    simp [D.live,load,show (k == i) = false by simp [e]]
    split <;> split <;> omega
  | lam c b i =>
    have := i (k+1)
    simp only [load,D.live]; omega
  | app c f u i j =>
    have := i k
    have := j k
    have := or_count (f.live k) (u.live k)
    simp only [load,D.live]; omega

private def size (w : Nat) := w*w + 2*w

private theorem sizes (a b : Nat) :
    size a + size b ≤ size (a+b) ∧ size a + size b + 2*a + 3 ≤ size (1+a+b) := by
  simp only [size,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega

private theorem extract {t s d} (h : Eval t s d) :
    ∃ x y, x.raw = t ∧ erase y = s ∧ x.marks + weight y ≤ size (d.cost 0) ∧
      load 0 x + work y ≤ 2*d.cost 0 ∧
      ∀ x' y', Add x x' → More y y' → Run x' y' d.len (d.cost 0) := by
  induction h with
  | @var i =>
    refine ⟨.var false i,[],rfl,rfl,Nat.le_refl _,Nat.le_refl _,?_⟩
    intro x y a b
    cases a; cases b; exact .var
  | @cons i u s a d _ _ iu is =>
    obtain ⟨p,l,e,el,m,x,f⟩ := iu
    cases l with
    | cons => contradiction
    | nil =>
      obtain ⟨q,z,g,ez,n,y,t⟩ := is
      cases q with
      | var c j =>
        have eq : j = i := by simpa [D.raw] using g
        subst j
        refine ⟨.var c i,(false,p)::z,rfl,by simp [erase,e,← ez],?_,?_,?_⟩
        · have := (sizes (a.cost 0) (d.cost 0)).1
          simp only [Tr.cost,weight,Bool.toNat_false] at *; omega
        · simp only [Tr.cost,work,Bool.toNat_false] at *; omega
        · intro v w av aw
          cases av with
          | var ac =>
            cases aw with
            | cons _ b r => exact .cons (f _ _ b .nil) (t _ _ (.var ac) r)
      | _ => contradiction
  | @lam b d _ ih =>
    obtain ⟨p,l,e,el,m,x,f⟩ := ih
    cases l with
    | cons => contradiction
    | nil =>
      refine ⟨.lam false p,[],by simp [D.raw,e],rfl,by simpa [D.marks] using m,?_,?_⟩
      · have := credit p 0
        simp only [load,Bool.false_or,work] at x ⊢; omega
      · intro v w av aw
        cases aw
        cases av with
        | lam _ a => exact .lam (f _ _ a .nil)
  | @app t u s d _ ih =>
    obtain ⟨p,l,e,el,m,x,f⟩ := ih
    cases l with
    | nil => contradiction
    | cons a l =>
      obtain ⟨c,q⟩ := a
      simp only [erase,List.map_cons,List.cons.injEq] at el
      refine ⟨.app c p q,l,by simp [D.raw,e,el.1],el.2,?_,?_,?_⟩
      · simp only [D.marks,weight] at m ⊢; omega
      · simp only [load,work] at x ⊢; omega
      · intro v w av aw
        cases av with
        | app a b r => exact .app (f _ _ b (.cons a r aw))
  | @cut b u s r a _ _ ir ia =>
    obtain ⟨p,l,e,el,m,x,f⟩ := ir
    obtain ⟨v,w,g,ew,n,y,t⟩ := ia
    cases w with
    | cons => contradiction
    | nil =>
      rw [inst,← reset] at e
      obtain ⟨q,z,hq,hz,mq,lq,_,restore⟩ := pull e
      obtain ⟨b',hb,mb,lb,bit⟩ := tag q
      obtain ⟨u',hu,hv,mu,lu,_⟩ := union (hz.trans g.symm) 0
      refine ⟨.lam true b',(true,u')::l,by simp [D.raw,← hb.raw,hq],
        by simp [erase,← hu.raw,hz,← el],?_,?_,?_⟩
      · have le := (sizes (r.cost 0) (a.cost 0)).2
        simp [Tr.cost,D.marks,weight] at n ⊢
        omega
      · simp [Tr.cost,load,work] at y lq ⊢
        omega
      · intro c j ac aj
        cases ac with
        | @lam _ d _ k z' ad =>
          have ek := z' rfl
          subst k
          cases aj with
          | @cons _ k _ u'' _ s' e' a' l' =>
            have ek := e' rfl
            subst k
            have pr := restore _ _ (hb.next ad) (hu.next a')
            rw [start] at pr
            have rr := Run.cut (b := d) (u := u'') (f _ _ pr l') (t _ _ (hv.next a') .nil)
            simp only [bit d ad,hq] at rr
            simpa [Tr.len,Tr.cost] using rr

/-- Each cut marks two operators and at most one extra use, plus a pointer
    for each copy demanded in the residual. The total is quadratic in W. -/
theorem mark {t d} (h : Eval t [] d) :
    ∃ p : D, p.raw = t ∧ p.marks ≤ d.cost 0 * d.cost 0 + 2*d.cost 0 ∧
      Run p [] d.len (d.cost 0) := by
  obtain ⟨p,l,e,el,m,x,f⟩ := extract h
  cases l with
  | cons => contradiction
  | nil => exact ⟨_,e,m,f _ _ (Add.same _) .nil⟩

end FrontierResearch.Paint

