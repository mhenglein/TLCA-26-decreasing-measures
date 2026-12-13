import FrontierResearch.Paint
import FrontierResearch.Growth

namespace FrontierResearch.Paint

open Probe

/- A passive fragment can supply no term or a single payload of any type.
   Only a ready term may occupy an active position. -/
private inductive V where
  | nil
  | bare (t : T)
  | ready (t : T)

private def V.get : V → Option T
  | .nil => none
  | .bare t | .ready t => some t

private def V.map (f : T → T) : V → V
  | .nil => .nil
  | .bare t => .bare (f t)
  | .ready t => .ready (f t)

private theorem V.get_map (v : V) (f) :
    (v.map f).get = v.get.map f := by cases v <;> rfl

-- k is the number of surrounding binders. Heads introduced at or above k
-- are free. A payload needs its type restored only at an active boundary.
private inductive Seal (k : Nat) : Option T → V → Prop where
  | empty : Seal k none .nil
  | leave {t} : Seal k (some t) (.bare t)
  | zero {i} : k ≤ i → Seal k none (.ready (.var i))
  | cast {i t} : k ≤ i → Seal k (some t) (.ready (.app (.var i) t))

private inductive Merge (k : Nat) : Option T → Option T → Option T → Prop where
  | left {p} : Merge k p none p
  | right {q} : Merge k none q q
  | both {a b i} : k ≤ i →
      Merge k (some a) (some b) (some (.app (.app (.var i) a) b))

private def Agree (k i j : Nat) := i = j ∨ (k ≤ i ∧ k ≤ j)

private inductive R : Nat → D → V → Prop where
  | var {k i j} : Agree k i j → R k (.var true i) (.ready (.var j))
  | hole {k i v} : Seal k none v → R k (.var false i) v
  | lam {k c b t} : R (k+1) b (.ready t) → R k (.lam c b) (.ready (.lam t))
  | skip {k b v z} : R (k+1) b (V.map (ren Nat.succ) v) → Seal k v.get z →
      R k (.lam false b) z
  | app {k f u t a} : R k f (.ready t) → R k u (.ready a) →
      R k (.app true f u) (.ready (.app t a))
  | join {k f u v w p z} : R k f v → R k u w → Merge k v.get w.get p →
      Seal k p z → R k (.app false f u) z

private theorem Seal.map {k p v l} (h : Seal k p v) {f : T → T}
    (a : ∀ i, k ≤ i → ∃ j, l ≤ j ∧ f (.var i) = .var j)
    (b : ∀ i t, f (.app (.var i) t) = .app (f (.var i)) (f t)) :
    Seal l (p.map f) (v.map f) := by
  cases h with
  | empty => exact .empty
  | leave => exact .leave
  | @zero i hi =>
    obtain ⟨j,hj,e⟩ := a i hi
    simp only [V.map,e]; exact .zero hj
  | @cast i t hi =>
    obtain ⟨j,hj,e⟩ := a i hi
    simp only [V.map,b,e]; exact .cast hj

private theorem Merge.map {k p q r l} (h : Merge k p q r) {f : T → T}
    (a : ∀ i, k ≤ i → ∃ j, l ≤ j ∧ f (.var i) = .var j)
    (b : ∀ t u, f (.app t u) = .app (f t) (f u)) :
    Merge l (p.map f) (q.map f) (r.map f) := by
  cases h with
  | left => exact .left
  | right => exact .right
  | @both x y i hi =>
    obtain ⟨j,hj,e⟩ := a i hi
    simp only [Option.map_some,b,e]
    exact .both hj

private theorem R.move {k p v l} (h : R k p v) (ρ : Nat → Nat)
    (a : ∀ i, k ≤ i → l ≤ ρ i) : R l (p.ren ρ) (v.map (ren ρ)) := by
  induction h generalizing ρ l with
  | var e =>
    apply R.var
    rcases e with rfl|⟨x,y⟩
    · exact .inl rfl
    · exact .inr ⟨a _ x,a _ y⟩
  | hole s => exact .hole (s.map (fun i hi => ⟨_,a i hi,rfl⟩) (fun _ _ => rfl))
  | lam _ ih =>
    apply R.lam
    apply ih (up ρ)
    intro i hi
    cases i with
    | zero => omega
    | succ i => exact Nat.succ_le_succ (a i (by omega))
  | @skip k b v z _ s ih =>
    have g := ih (up ρ) (l := l+1) (by
      intro i hi
      cases i with
      | zero => omega
      | succ i => exact Nat.succ_le_succ (a i (by omega)))
    have eq : (v.map (ren Nat.succ)).map (ren (up ρ)) =
        (v.map (ren ρ)).map (ren Nat.succ) := by
      cases v <;> simp only [V.map,ren_ren] <;> rfl
    rw [eq] at g
    apply R.skip g
    rw [V.get_map]; exact s.map (fun i hi => ⟨_,a i hi,rfl⟩) (fun _ _ => rfl)
  | app _ _ i j => exact .app (i ρ a) (j ρ a)
  | join _ _ m s i j =>
    refine R.join (i ρ a) (j ρ a) ?_ (s.map (fun i hi => ⟨_,a i hi,rfl⟩) (fun _ _ => rfl))
    rw [V.get_map,V.get_map]
    exact m.map (fun i hi => ⟨_,a i hi,rfl⟩) (fun _ _ => rfl)

private theorem off_nil (d : D) (k) : R k d.off .nil := by
  induction d generalizing k with
  | var => exact .hole .empty
  | lam _ _ i => exact .skip (v := .nil) (i _) .empty
  | app _ _ _ i j => exact .join (i _) (j _) .left .empty

private theorem R.replace {k p v l} (h : R k p v) (σ : Nat → D) (τ : Nat → T)
    (a : ∀ i j, Agree k i j → R l (σ i) (.ready (τ j)))
    (b : ∀ i, k ≤ i → ∃ j, l ≤ j ∧ τ i = .var j) :
    R l (p.sub σ) (v.map (sub τ)) := by
  induction h generalizing σ τ l with
  | var e => exact a _ _ e
  | @hole k i v s =>
    cases s with
    | empty => exact off_nil _ _
    | @zero x hx =>
      obtain ⟨j,hj,e⟩ := b x hx
      simp only [V.map,sub,e,D.sub,Bool.false_eq_true,↓reduceIte]
      induction σ i generalizing l with
      | var => exact .hole (.zero hj)
      | lam _ _ => exact .skip (v := .nil) (off_nil _ _) (.zero hj)
      | app _ _ _ => exact .join (off_nil _ _) (off_nil _ _) .left (.zero hj)
  | @lam k _ _ _ _ ih | @skip k _ x _ _ s ih =>
    have aa : ∀ i j, Agree (k+1) i j → R (l+1) (D.lift σ i) (.ready (liftSub τ j)) := by
      intro i j e
      cases i <;> cases j <;> simp only [Agree] at e
      · exact .var (.inl rfl)
      · omega
      · omega
      · exact (a _ _ (by unfold Agree; omega)).move Nat.succ (fun _ h => Nat.succ_le_succ h)
    have bb : ∀ i, k+1 ≤ i → ∃ j, l+1 ≤ j ∧ liftSub τ i = .var j := by
      intro i hi
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨j,hj,e⟩ := b i (by omega)
        exact ⟨_,Nat.succ_le_succ hj,by simp [liftSub,extend,e,ren]⟩
    have g := ih _ _ aa bb
    first
    | exact .lam g
    | have eq : (x.map (ren Nat.succ)).map (sub (liftSub τ)) =
          (x.map (sub τ)).map (ren Nat.succ) := by
        cases x <;> simp only [V.map,sub_ren,ren_sub] <;> rfl
      rw [eq] at g
      apply R.skip g
      rw [V.get_map]
      exact s.map b (fun _ _ => rfl)
  | app _ _ i j => exact .app (i _ _ a b) (j _ _ a b)
  | join _ _ m s i j =>
    refine .join (i _ _ a b) (j _ _ a b) ?_ (s.map b (fun _ _ => rfl))
    rw [V.get_map,V.get_map]
    exact m.map b (fun _ _ => rfl)

private theorem R.plug {k b t u x} (h : R (k+1) b (.ready t)) (g : R k u (.ready x)) :
    R k (b.inst u) (.ready (inst t x)) := by
  refine h.replace (extend u (.var true)) (extend x T.var) ?_ ?_
  · intro i j e
    cases i <;> cases j <;> simp only [Agree] at e
    · exact g
    · omega
    · omega
    · exact .var (by unfold Agree; omega)
  · intro i hi
    cases i with
    | zero => omega
    | succ i => exact ⟨i,by omega,rfl⟩

private def mentions (i : Nat) (v : V) : Bool :=
  match v with
  | .nil => false
  | .bare t | .ready t => occurs i t

private def occ (i : Nat) : Option T → Bool
  | none => false
  | some t => occurs i t

private theorem occ_get (i) (v : V) : occ i v.get = mentions i v := by cases v <;> rfl

private theorem Seal.occ_eq {k p v i} (s : Seal k p v) (a : i < k) :
    mentions i v = occ i p := by
  cases s with
  | empty | leave => rfl
  | @zero j hj | @cast j _ hj =>
    simp [mentions,occ,occurs,show i ≠ j by omega]

private theorem Merge.occ_eq {k p q r i} (h : Merge k p q r) (a : i < k) :
    occ i r = (occ i p || occ i q) := by
  cases h with
  | left | right => simp [occ]
  | @both _ _ j hj => simp [occ,occurs,show (i == j) = false by simp; omega]

private theorem R.occ_eq {k p v i} (h : R k p v) (a : i < k) :
    mentions i v = p.live i := by
  induction h generalizing i with
  | var e =>
    simp only [mentions,occurs,D.live,Bool.true_and,Agree] at *
    apply Bool.eq_iff_iff.mpr
    simp; omega
  | hole s => rw [s.occ_eq a]; rfl
  | lam _ ih => exact ih (Nat.succ_lt_succ a)
  | @skip k b v z _ s ih =>
    rw [s.occ_eq a,occ_get]
    have eq : mentions (i+1) (v.map (ren Nat.succ)) = mentions i v := by
      cases v <;> simp [mentions,V.map,occ_shift]
    exact eq.symm.trans (ih (Nat.succ_lt_succ a))
  | app _ _ f u => exact congr (congrArg Bool.or (f a)) (u a)
  | join _ _ m s f u =>
    rw [s.occ_eq a,m.occ_eq a,occ_get,occ_get,f a,u a]; rfl

/- A fresh neutral at every type can be supplied once for the whole proof. -/
private def Rich (k : Nat) (Γ : Nat → Ty) : Prop := ∀ A, ∃ i, k ≤ i ∧ Γ i = A

private theorem Rich.next {Γ k} (r : Rich k Γ) (A) : Rich (k+1) (extend A Γ) := by
  intro B
  obtain ⟨i,hi,e⟩ := r B
  exact ⟨i+1,Nat.succ_le_succ hi,e⟩

private theorem var_type {Γ : Nat → Ty} {i A} (h : Γ i = A) : Has Γ (.var i) A := by
  rw [← h]; exact .var

private theorem reidx {t Γ Δ A} (ht : Has Γ t A) {ρ : Nat → Nat}
    (eq : ∀ i, occurs i t = true → Δ (ρ i) = Γ i) : Has Δ (ren ρ t) A := by
  induction ht generalizing ρ Δ with
  | var => apply var_type; exact eq _ (by simp [occurs])
  | lam _ i =>
    apply Has.lam
    apply i
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact eq j hj
  | app _ _ i j =>
    exact .app (i (fun x h => eq x (by simp [occurs,h]))) (j (fun x h => eq x (by simp [occurs,h])))

private theorem move_id {t : T} {ρ : Nat → Nat}
    (e : ∀ i, occurs i t = true → ρ i = i) : ren ρ t = t := by
  induction t generalizing ρ with
  | var i => simp [ren,e i (by simp [occurs])]
  | lam _ i =>
    rw [ren,i]
    intro j h
    cases j with
    | zero => rfl
    | succ j => exact congrArg Nat.succ (e j h)
  | app _ _ i j =>
    rw [ren,i (fun x h => e x (by simp [occurs,h])), j (fun x h => e x (by simp [occurs,h]))]

private def Fits (Γ : Nat → Ty) (A : Ty) : V → Prop
  | .nil => True
  | .bare t => ∃ B, Has Γ t B
  | .ready t => Has Γ t A

private def V.size : V → Nat
  | .nil => 0
  | .bare t | .ready t => nodes t + 3

private theorem lower {Γ X A v} (h : Fits (extend X Γ) A v) (off : mentions 0 v = false) :
    Fits Γ A (v.map (ren Nat.pred)) ∧
    (v.map (ren Nat.pred)).map (ren Nat.succ) = v ∧ (v.map (ren Nat.pred)).size = v.size := by
  have go : ∀ {t B}, Has (extend X Γ) t B → occurs 0 t = false →
      Has Γ (ren Nat.pred t) B ∧ ren Nat.succ (ren Nat.pred t) = t := by
    intro t B g hg
    refine ⟨reidx g ?_,?_⟩
    · intro i hi
      cases i with
      | zero => rw [hg] at hi; contradiction
      | succ => rfl
    · rw [ren_ren]
      apply move_id
      intro i hi
      cases i with
      | zero => rw [hg] at hi; contradiction
      | succ => rfl
  cases v with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | bare t =>
    obtain ⟨B,g⟩ := h
    obtain ⟨f,e⟩ := go g off
    exact ⟨⟨_,f⟩,by simp [V.map,e],by simp [V.map,V.size,nodes_ren]⟩
  | ready t =>
    obtain ⟨f,e⟩ := go h off
    exact ⟨f,by simp [V.map,e],by simp [V.map,V.size,nodes_ren]⟩

private theorem fill {Γ k d v A} (h : R k d v) (f : Fits Γ A v) (r : Rich k Γ) :
    ∃ t, R k d (.ready t) ∧ Has Γ t A ∧ nodes t ≤ v.size + 1 := by
  have aux : ∀ {p v}, Seal k p v → Fits Γ A v →
      ∃ t, Seal k p (.ready t) ∧ Has Γ t A ∧ nodes t ≤ v.size + 1 := by
    intro p v s g
    cases s with
    | empty =>
      obtain ⟨i,a,b⟩ := r A
      exact ⟨_,.zero a,var_type b,Nat.le_refl _⟩
    | leave =>
      obtain ⟨B,hb⟩ := g
      obtain ⟨i,a,b⟩ := r (.arr B A)
      exact ⟨_,.cast a,.app (var_type b) hb,by simp [nodes,V.size] <;> omega⟩
    | zero a => exact ⟨_,.zero a,g,by simp [nodes,V.size]⟩
    | cast a => exact ⟨_,.cast a,g,by simp [nodes,V.size] <;> omega⟩
  cases h with
  | var a => exact ⟨_,.var a,f,by simp [nodes,V.size]⟩
  | lam a => exact ⟨_,.lam a,f,by simp [nodes,V.size] <;> omega⟩
  | app a b => exact ⟨_,.app a b,f,by simp [nodes,V.size] <;> omega⟩
  | hole s =>
    obtain ⟨t,g,b,e⟩ := aux s f
    exact ⟨_,.hole g,b,e⟩
  | skip a s =>
    obtain ⟨t,g,b,e⟩ := aux s f
    exact ⟨_,.skip a g,b,e⟩
  | join a b m s =>
    obtain ⟨t,g,c,e⟩ := aux s f
    exact ⟨_,.join a b m g,c,e⟩



private def idx : Ty → Nat
  | .base => 0
  | .arr A B => (idx A + idx B) * (idx A + idx B) + idx A + 1

private theorem idx_unique {A B} (h : idx A = idx B) : A = B := by
  have sq : ∀ a b : Nat, a < b → a*a + a < b*b := by
    intro a b hab
    have e := Nat.mul_le_mul hab hab
    rw [Nat.succ_mul,Nat.mul_succ] at e
    omega
  induction A generalizing B with
  | base => cases B <;> simp [idx] at h ⊢
  | arr X Y i j =>
    cases B with
    | base => simp [idx] at h
    | arr U V =>
      simp only [idx] at h
      have e : idx X + idx Y = idx U + idx V := by
        have := sq (idx X + idx Y) (idx U + idx V)
        have := sq (idx U + idx V) (idx X + idx Y)
        omega
      rw [e] at h
      rw [i (B := U) (by omega),j (B := V) (by omega)]

private theorem rich_exists : ∃ Γ, Rich 0 Γ := by
  classical
  let Γ := fun n : Nat =>
    if h : ∃ A, idx A = n then Classical.choose h else Ty.base
  refine ⟨Γ,fun A => ⟨idx A,Nat.zero_le _,?_⟩⟩
  have h : ∃ B, idx B = idx A := ⟨_,rfl⟩
  simp only [Γ,dif_pos h]
  exact idx_unique (Classical.choose_spec h)

private def debit (k : Nat) : D → Nat
  | .var c i => if k ≤ i then c.toNat else 0
  | .lam _ b => debit (k+1) b
  | .app _ f u => debit k f + debit k u

private theorem paid (k p) : debit (k+1) p + (p.live k).toNat ≤ debit k p := by
  induction p generalizing k with
  | var c i =>
    by_cases h : k = i
    · subst i; simp [debit,D.live,show ¬ k + 1 ≤ k by omega]
    · simp [debit,D.live,show (k == i) = false by simp [h]]; split <;> split <;> omega
  | lam _ _ i => exact i (k+1)
  | app _ f u i j =>
    have hi := i k
    have hj := j k
    simp only [debit,D.live]
    cases ef : f.live k <;> cases eu : u.live k <;>
      simp only [ef,eu,Bool.or_true,Bool.or_false,Bool.toNat_true,Bool.toNat_false] at hi hj ⊢ <;> omega

private def space : Option T → Nat
  | none => 0
  | some t => nodes t + 3

private def Typed (Γ : Nat → Ty) : Option T → Prop
  | none => True
  | some t => ∃ A, Has Γ t A

private theorem Fits.take {Γ A v} (h : Fits Γ A v) :
    Typed Γ v.get ∧ space v.get = v.size := by
  cases v with
  | nil | bare => exact ⟨h,rfl⟩
  | ready => exact ⟨⟨_,h⟩,rfl⟩

private theorem pack {Γ k A p} (h : Typed Γ p) :
    ∃ v, Seal k p v ∧ Fits Γ A v ∧ v.size = space p := by
  cases p with
  | none => exact ⟨_,.empty,trivial,rfl⟩
  | some => exact ⟨_,.leave,h,rfl⟩

private theorem combine {Γ k p q} (r : Rich k Γ) (hp : Typed Γ p) (hq : Typed Γ q) :
    ∃ z, Merge k p q z ∧ Typed Γ z ∧ space z = space p + space q := by
  cases p with
  | none => exact ⟨_,.right,hq,(Nat.zero_add _).symm⟩
  | some t =>
    cases q with
    | none => exact ⟨_,.left,hp,rfl⟩
    | some u =>
      obtain ⟨A,ht⟩ := hp
      obtain ⟨B,hu⟩ := hq
      obtain ⟨i,hi,ei⟩ := r (.arr A (.arr B .base))
      exact ⟨_,.both hi,⟨_,.app (.app (var_type ei) ht) hu⟩,by simp [space,nodes]; omega⟩

-- A retained lambda that was not marked spends the credit of one marked
-- occurrence which becomes bound there. Passive chains carry no extra cost.
private theorem compress {Γ Δ k p A} (r : Rich k Δ) (h : Has Γ p.raw A)
    (a : ∀ i, i < k → Δ i = Γ i) :
    ∃ v, R k p v ∧ Fits Δ A v ∧ v.size + 5 * debit 0 p ≤ 9 * p.marks := by
  induction p generalizing Γ Δ k A with
  | var c i =>
    cases h
    cases c with
    | false => exact ⟨_,.hole .empty,trivial,by simp [V.size,debit,D.marks]⟩
    | true =>
      obtain ⟨j,e,hj⟩ : ∃ j, Agree k i j ∧ Δ j = Γ i := by
        by_cases b : i < k
        · exact ⟨_,.inl rfl,a i b⟩
        obtain ⟨j,hj,z⟩ := r (Γ i)
        exact ⟨j,.inr ⟨by omega,hj⟩,z⟩
      exact ⟨_,.var e,var_type hj,by simp [V.size,debit,D.marks,nodes]⟩
  | lam c b ih =>
    cases h with
    | @lam _ _ X Y ht =>
      obtain ⟨v,hv,fv,sv⟩ := ih (r.next X) ht (by
        intro j hj
        cases j with
        | zero => rfl
        | succ j => exact a j (by omega))
      have le := paid 0 b
      simp only [debit,D.marks]
      by_cases take : c = true ∨ b.live 0 = true
      · obtain ⟨t,rt,ft,st⟩ := fill hv fv (r.next X)
        refine ⟨_,.lam rt,Has.lam ft,?_⟩
        simp only [V.size,nodes]
        rcases take with g|g <;> simp only [g,Bool.toNat_true] at le ⊢ <;> omega
      · have z : b.live 0 = false := by simp_all
        have cc : c = false := by simp_all
        subst c
        have e := (hv.occ_eq (i := 0) (by omega)).trans z
        obtain ⟨f,g,s⟩ := lower fv e
        obtain ⟨w,hw,fw,sw⟩ := pack (A := Ty.arr X Y) (k := k) f.take.1
        refine ⟨_,R.skip (v := v.map (ren Nat.pred)) (by rw [g]; exact hv) hw,fw,?_⟩
        rw [sw,f.take.2,s]; omega
  | app c f u i j =>
    cases h with
    | app hf hu =>
      obtain ⟨v,hv,fv,sv⟩ := i r hf a
      obtain ⟨w,hw,fw,sw⟩ := j r hu a
      simp only [debit,D.marks]
      cases c with
      | false =>
        obtain ⟨z,m,hz,sz⟩ := combine r fv.take.1 fw.take.1
        obtain ⟨y,s,fy,sy⟩ := pack (k := k) (A := A) hz
        refine ⟨_,.join hv hw m s,fy,?_⟩
        rw [sy,sz,fv.take.2,fw.take.2]; omega
      | true =>
        obtain ⟨t,rt,ft,st⟩ := fill hv fv r
        obtain ⟨x,rx,fx,sx⟩ := fill hw fw r
        exact ⟨_,.app rt rx,Has.app ft fx,by simp only [V.size,nodes,Bool.toNat_true]; omega⟩

private def V.term : V → T
  | .nil => .var 0
  | .bare t => .app (.var 0) t
  | .ready t => t

private def Bill (t : T) (s : List T) (n w : Nat) :=
  ∃ d, Eval t s d ∧ d.len = n ∧ d.cost 0 = w

private def Pay (v : V) := Bill v.term []

private def Price : Option T → Nat → Nat → Prop
  | none, n, w => n = 0 ∧ w = 0
  | some t, n, w => Bill t [] n w

private theorem Pay.charge {v n w} (h : Pay v n w) : Price v.get n w := by
  cases v with
  | nil =>
    obtain ⟨d,h,a,b⟩ := h
    cases h; exact ⟨a.symm,b.symm⟩
  | ready => exact h
  | bare t =>
    obtain ⟨d,h,a,b⟩ := h
    cases h with
    | app g => cases g with
      | cons x y =>
        cases y
        exact ⟨_,x,by simpa [Tr.len] using a,by simpa [Tr.cost] using b⟩

private theorem Seal.pay {k p v n w} (s : Seal k p v) (h : Price p n w) :
    Neutral v.term ∧ Pay v n w := by
  cases s with
  | empty | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.var,_,.var,rfl,rfl⟩
  | leave | cast =>
    obtain ⟨d,g,rfl,rfl⟩ := h
    exact ⟨.app .var,_,.app (.cons g .var),by simp [Tr.len],by simp [Tr.cost]⟩

private theorem Merge.pay {k p q r n w l a} (m : Merge k p q r)
    (g : Price p n w) (h : Price q l a) : Price r (l+n) (a+w) := by
  cases m with
  | left =>
    obtain ⟨rfl,rfl⟩ := h
    simpa using g
  | right =>
    obtain ⟨rfl,rfl⟩ := g
    exact h
  | both =>
    obtain ⟨d,u,rfl,rfl⟩ := g
    obtain ⟨e,v,rfl,rfl⟩ := h
    exact ⟨_,.app (.app (.cons u (.cons v .var))),by simp [Tr.len,Nat.add_comm],
      by simp [Tr.cost,Nat.add_comm]⟩

private def front : List (Bool × V) → List T
  | (true,v) :: s => v.term :: front s
  | _ => []

private def back : List (Bool × V) → List (Bool × V)
  | (true,_) :: s => back s
  | s => s

private inductive Bills : List (Bool × V) → Nat → Nat → Prop where
  | nil : Bills [] 0 0
  | cons {c v s l a n w} : Pay v l a → Bills s n w → Bills ((c,v)::s) (l+n) (a+w)

private def Play (v : V) (s : List (Bool × V)) (n w : Nat) :=
  ∃ i j l a, Bill v.term (front s) i j ∧ Bills (back s) l a ∧ n = i+l ∧ w = j+a

private theorem Play.empty {v n w} : Play v [] n w ↔ Pay v n w := by
  constructor
  · rintro ⟨i,j,l,a,g,b,rfl,rfl⟩
    cases b; exact g
  · intro g
    exact ⟨_,_,_,_,g,.nil,rfl,rfl⟩

private theorem Bills.split {s n w} (b : Bills s n w) {i : Nat} :
    Play (.ready (.var i)) s n w := by
  induction b with
  | nil => exact Play.empty.mpr ⟨_,.var,rfl,rfl⟩
  | @cons c v s l a n w h b ih =>
    cases c with
    | false =>
      exact ⟨0,0,_,_,⟨_,.var,rfl,rfl⟩,.cons h b,by omega,by omega⟩
    | true =>
      obtain ⟨r,f,j,y,⟨d,g,rfl,rfl⟩,e,rfl,rfl⟩ := ih
      obtain ⟨z,hz,rfl,rfl⟩ := h
      exact ⟨_,_,_,_,⟨_,.cons hz g,rfl,rfl⟩,e,by simp [Tr.len,Nat.add_assoc],
        by simp [Tr.cost,Nat.add_assoc]⟩

private theorem Bills.play {s n w} (b : Bills s n w) {v l a}
    (p : Neutral v.term) (h : Pay v l a) : Play v s (l+n) (a+w) := by
  obtain ⟨i,j,x,y,⟨d,g,rfl,rfl⟩,q,rfl,rfl⟩ := b.split (i := 0)
  obtain ⟨z,hz,rfl,rfl⟩ := h
  have helper : ∀ {t z}, Neutral t → Eval t [] z → ∀ {s d}, Eval (.var 0) s d →
      Bill t s (z.len + d.len) (z.cost 0 + d.cost 0) := by
    intro t z nt et
    induction nt generalizing z with
    | var =>
      intro s d e
      cases et
      have aux : ∀ {s d}, Eval (.var 0) s d → ∀ i, Eval (.var i) s d := by
        intro s d r
        induction s generalizing d with
        | nil => cases r; exact fun _ => .var
        | cons u s ih => cases r with | cons a b => exact fun i => .cons a (ih b i)
      exact ⟨_,aux e _,by simp [Tr.len],by simp [Tr.cost]⟩
    | @app f u nf ih =>
      intro s d e
      cases et with
      | app eu =>
        obtain ⟨p,r,ep,er,rfl,m⟩ := neutral_split (s := []) nf eu
        obtain ⟨_,eq,le,ce⟩ := ih ep (.cons er e)
        exact ⟨_,.app eq,by rw [le,(Tr.snoc_eq m _).2.2,Tr.len,Nat.add_assoc],
          by rw [ce,(Tr.snoc_eq m _).2.1,Tr.cost,Nat.add_assoc]⟩
  exact ⟨_,_,_,_,helper p hz g,q,by omega,by omega⟩

private theorem recover {s n w i} (h : Play (.ready (.var i)) s n w) : Bills s n w := by
  induction s generalizing n w with
  | nil =>
    obtain ⟨d,g,rfl,rfl⟩ := Play.empty.mp h
    cases g
    exact .nil
  | cons x s ih =>
    obtain ⟨c,v⟩ := x
    obtain ⟨j,r,l,a,⟨d,g,rfl,rfl⟩,b,rfl,rfl⟩ := h
    cases c with
    | false =>
      cases g
      simpa [Tr.len,Tr.cost,back] using b
    | true =>
      cases g with
      | cons f u =>
        have q := ih ⟨_,_,_,_,⟨_,u,rfl,rfl⟩,b,rfl,rfl⟩
        simp only [Tr.len,Tr.cost,Nat.add_assoc]
        exact .cons ⟨_,f,rfl,rfl⟩ q

-- When the first stack bit is off, the function and argument are evaluated
-- independently. Later arguments all contribute their standalone bills.
private theorem passive {k v x y p s n w}
    (h : Play v ((false,x)::s) n w) (m : Merge k v.get x.get p) (g : Seal k p y) :
    Play y s n w := by
  obtain ⟨i,j,l,a,h,b,rfl,rfl⟩ := h
  cases b with
  | cons f u =>
    obtain ⟨e,r⟩ := g.pay (m.pay (Pay.charge (v := v) h) f.charge)
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using u.play e r

private inductive St (k : Nat) : List (Bool × D) → List (Bool × V) → Prop where
  | nil : St k [] []
  | active {u t s l} : R k u (.ready t) → St k s l →
      St k ((true,u)::s) ((true,.ready t)::l)
  | cold {u v s l} : R k u v → St k s l → St k ((false,u)::s) ((false,v)::l)

private theorem var_zero {k c i v} (h : R k (.var c i) v) : Neutral v.term ∧ Pay v 0 0 := by
  cases h with
  | var _ => exact ⟨.var,_,.var,rfl,rfl⟩
  | hole m => exact m.pay ⟨rfl,rfl⟩

private theorem simulate {d s n w} (h : Run d s n w) {k v l} (r : R k d v)
    (g : St k s l) : Play v l n w := by
  induction h generalizing k v l with
  | var =>
    cases g
    exact Play.empty.mpr (var_zero r).2
  | @cons c i j u s a b n w _ _ f h =>
    have aux : ∀ {l}, St k s l → Bills l n w := by
      intro l st
      cases c with
      | true => exact recover (h (R.var (.inl rfl)) st)
      | false =>
        have x := h (R.hole (i := i) .empty) st
        exact recover (i := 0) x
    obtain ⟨e,z⟩ := var_zero r
    cases g with
    | active hr hs =>
      have bb := Bills.cons (c := true) (Play.empty.mp (f hr .nil)) (aux hs)
      simpa only [Nat.zero_add] using bb.play e z
    | cold hr hs =>
      have bb := Bills.cons (c := false) (Play.empty.mp (f hr .nil)) (aux hs)
      simpa only [Nat.zero_add] using bb.play e z
  | @lam _ _ n w _ ih =>
    cases g
    apply Play.empty.mpr
    cases r with
    | lam b =>
      obtain ⟨d,h,rfl,rfl⟩ := Play.empty.mp (ih b .nil)
      exact ⟨_,.lam h,rfl,rfl⟩
    | @skip k b v z hb m =>
      have e := Play.empty.mp (ih hb .nil)
      have go : ∀ v : V, Pay (v.map (ren Nat.succ)) n w → Price v.get n w := by
        intro x q
        have t := q.charge
        rw [V.get_map] at t
        cases hx : x.get with
        | none => rw [hx] at t; exact t
        | some t₀ =>
          rw [hx] at t
          obtain ⟨d,h,rfl,rfl⟩ := t
          have y := h.renaming Nat.pred
          rw [ren_ren,show Nat.pred ∘ Nat.succ = id from rfl,ren_id] at y
          exact ⟨_,y,rfl,rfl⟩
      exact (m.pay (go v e)).2
  | cut _ _ ih ia =>
    cases g with
    | active hu hs =>
      cases r with
      | lam hb =>
        obtain ⟨i,j,l,a,⟨d,p,rfl,rfl⟩,q,rfl,rfl⟩ := ih (hb.plug hu) hs
        obtain ⟨e,x,rfl,rfl⟩ := Play.empty.mp (ia hu .nil)
        have tag := hb.occ_eq (i := 0) (by omega)
        simp only [mentions] at tag
        refine ⟨_,_,_,_,⟨_,.cut p x,rfl,rfl⟩,q,?_,?_⟩
        · rw [Tr.len,tag]; omega
        · simp [Tr.cost]; omega
  | app _ ih =>
    cases r with
    | app hf hu =>
      obtain ⟨i,j,l,a,⟨d,p,x,y⟩,q,e,z⟩ := ih hf (.active hu g)
      exact ⟨_,_,_,_,⟨_,.app p,x,y⟩,q,e,z⟩
    | join hf hu m z =>
      exact passive (ih hf (.cold hu g)) m z

/-- Convert a marked run to a small simply typed witness.
    The context and the result type need not be prescribed. -/
theorem shrink {Γ p A n w} (h : Has Γ p.raw A) (e : Run p [] n w) :
    ∃ Δ t d, Has Δ t A ∧ nodes t ≤ 9*p.marks+1 ∧ Eval t [] d ∧ d.len = n ∧ d.cost 0 = w := by
  obtain ⟨Δ,r⟩ := rich_exists
  obtain ⟨v,hv,fv,sv⟩ := compress r h (by intro i hi; omega)
  obtain ⟨t,rt,ft,st⟩ := fill hv fv r
  obtain ⟨d,hd,n',w'⟩ := Play.empty.mp (simulate e rt .nil)
  exact ⟨Δ,t,d,ft,by omega,hd,n',w'⟩

end FrontierResearch.Paint
