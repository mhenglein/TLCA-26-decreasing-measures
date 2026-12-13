import FrontierResearch.Descent

namespace FrontierResearch

/-- A concrete beta path. No assumption of normalization. -/
inductive Path : T → T → Nat → Prop where
  | nil {t} : Path t t 0
  | cons {t u v n} : Beta t u → Path u v n → Path t v (n+1)

theorem Path.join {t u v m n} (p : Path t u m) (q : Path u v n) : Path t v (m+n) := by
  induction p with
  | nil => simpa using q
  | cons b _ ih => rw [Nat.succ_add]; exact .cons b (ih q)

theorem Path.map {t u n} (p : Path t u n) (f : T → T)
    (g : ∀ {x y}, Beta x y → Beta (f x) (f y)) : Path (f t) (f u) n := by
  induction p with
  | nil => exact .nil
  | cons b _ ih => exact .cons (g b) ih

theorem Beta.spine {t u} (h : Beta t u) (s : List T) :
    Beta (apps t s) (apps u s) := by
  induction s generalizing t u with
  | nil => exact h
  | cons _ _ ih => exact ih (.left h)

theorem sub_ext {σ τ : Nat → T} {t} (h : ∀ x, occurs x t = true → σ x = τ x) :
    sub σ t = sub τ t := by
  induction t generalizing σ τ with
  | var i => exact h i (by simp [occurs])
  | app t u it iu =>
    rw [sub,sub,it (fun i hi => h i (by simp [occurs,hi])),
      iu (fun i hi => h i (by simp [occurs,hi]))]
  | lam b ih =>
    apply congrArg T.lam
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg (ren Nat.succ) (h i hi)

theorem inst_unused {b} (hb : occurs 0 b = false) (u v) :
    inst b u = inst b v := by
  apply sub_ext
  intro x hx
  cases x with
  | zero => simp [hb] at hx
  | succ => rfl

def Runs (t : T) (n : Nat) := ∃ v, Path t v n

private theorem path_aux {t s d} (h : Eval t s d) :
    Runs (apps t s) d.len ∧
    (∀ i, t = .var i → ∀ y, Runs (apps y s) d.len) := by
  induction h with
  | var => exact ⟨⟨_,.nil⟩,fun _ _ _ => ⟨_,.nil⟩⟩
  | @cons i u s a d _ _ ia id =>
    have all : ∀ y, Runs (apps y (u :: s)) (Tr.pair a d).len := by
      intro y
      obtain ⟨v,p⟩ := ia.1
      obtain ⟨w,q⟩ := id.2 i rfl (.app y v)
      exact ⟨_,(p.map (fun z => apps (.app y z) s)
        (fun g => (Beta.right g).spine s)).join q⟩
    exact ⟨all _,fun _ _ => all⟩
  | lam _ ib =>
    obtain ⟨v,p⟩ := ib.1
    exact ⟨⟨_,p.map T.lam (fun g => .lam g)⟩,by intro i eq; contradiction⟩
  | app _ it => exact ⟨it.1,by intro i eq; contradiction⟩
  | @cut b u s r a _ _ ir ia =>
    refine ⟨?_,by intro i eq; contradiction⟩
    obtain ⟨v,p⟩ := ir.1
    cases hb : occurs 0 b with
    | true =>
      have step : Path (apps (.app (.lam b) u) s) v (r.len+1) :=
        .cons (Beta.root.spine s) p
      exact ⟨v,by simpa [Tr.len,Nat.add_comm,apps] using step⟩
    | false =>
      obtain ⟨w,q⟩ := ia.1
      rw [inst_unused hb u w] at p
      have step : Path (apps (.app (.lam b) w) s) v (r.len+1) :=
        .cons (Beta.root.spine s) p
      have whole := (q.map (fun z => apps (.app (.lam b) z) s)
        (fun g => (Beta.right g).spine s)).join step
      refine ⟨v,?_⟩
      rw [Tr.len,show 1 + r.len + (if false then 0 else a.len) =
        a.len + (r.len+1) by simp; omega]
      exact whole

theorem Eval.attain {t d} (h : Eval t [] d) : Runs t d.len := (path_aux h).1

theorem Tr.stable (d : Tr) {k} (hk : d.mass ≤ k) : d.cost k = d.len := by
  induction d generalizing k with
  | zero => rfl
  | pair a b ia ib =>
    simp [mass] at hk
    rw [cost,len,ia (by omega),ib (by omega)]
  | cut used r a ir ia =>
    simp [mass] at hk
    have pos : k ≠ 0 := by omega
    rw [cost,len,ir (by omega),ia (by omega)]
    simp [pos]

theorem Eval.descend (laws : SyntaxLaws) {t d u} (h : Eval t [] d) (g : Beta t u) :
    ∃ w, Eval u [] w ∧ w.len < d.len ∧ ∀ k, w.cost k < d.cost k := by
  obtain ⟨q,gq⟩ := g.label
  obtain ⟨w,p,hw,_,dr⟩ := all_drop laws h gq
  refine ⟨w,hw,?_,fun k => by have := dr k; omega⟩
  have z := dr (w.mass + d.mass)
  rw [w.stable (by omega),d.stable (by omega)] at z
  omega

def Longest (t : T) (n : Nat) := Runs t n ∧ ∀ m, Runs t m → m ≤ n

theorem Eval.longest (laws : SyntaxLaws) {t d} (h : Eval t [] d) : Longest t d.len := by
  refine ⟨h.attain,?_⟩
  rintro m ⟨v,p⟩
  induction p generalizing d with
  | nil => exact Nat.zero_le _
  | cons g _ ih =>
    obtain ⟨w,hw,hlt,_⟩ := h.descend laws g
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hw) hlt)

theorem Eval.head_le (laws : Laws) {t s d} (h : Eval t s d) :
    ∃ e, Eval t [] e ∧ ∀ k, e.cost k ≤ d.cost k := by
  induction s generalizing t with
  | nil => exact ⟨d,h,fun _ => Nat.le_refl _⟩
  | cons u s ih =>
    obtain ⟨v,hv,cv⟩ := ih (t := .app t u) (.app h)
    obtain ⟨e,_,he,_,_,c⟩ := (inverse_pair laws v).1 hv
    exact ⟨_,he,fun k => by have := c k; have := cv k; omega⟩

theorem argument_le (laws : Laws) {b u s r a} (hr : Eval (inst b u) s r)
    (ha : Eval u [] a) (hb : occurs 0 b = true) :
    a.len ≤ r.len ∧ ∀ k, a.cost k ≤ r.cost k := by
  obtain ⟨d,hd,c⟩ := hr.head_le laws
  obtain ⟨e,_,_,_,bonus⟩ := (inverse_pair laws d).2 (σ := extend u T.var) (t := b) hd
  have h : ∀ k, a.cost k ≤ r.cost k := by
    intro k
    have := bonus hb ha k
    have := c k
    omega
  have z := h (a.mass + r.mass)
  rw [a.stable (by omega),r.stable (by omega)] at z
  exact ⟨z,h⟩

end FrontierResearch
