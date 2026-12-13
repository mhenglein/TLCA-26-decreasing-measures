import FrontierResearch.Rigidity

namespace FrontierResearch.Profiles

/-- The result type may vary, but all witnesses are typed in the same context. -/
def Real (Γ : Nat → Ty) (d : Tr) :=
  ∃ t A, Has Γ t A ∧ Eval t [] d

private def bundle (d e : Tr) : Tr := .pair d (.pair e .zero)

-- A fresh bound neutral head combines any two result types without spending a cut.
private theorem join {Γ d e} (p : Real Γ d) (q : Real Γ e) :
    Real Γ (bundle d e) := by
  obtain ⟨t,A,ht,et⟩ := p
  obtain ⟨u,B,hu,eu⟩ := q
  let X := Ty.arr A (.arr B .base)
  have f : Has (extend X Γ) (.var 0) X := .var
  refine ⟨_,_,.lam (.app (.app f (ht.weaken X)) (hu.weaken X)),?_⟩
  exact .lam (.app (.app (.cons (et.renaming Nat.succ) (.cons (eu.renaming Nat.succ) .var))))

private def unitTrace : Tr := .cut true .zero .zero

private theorem one (Γ) : Real Γ unitTrace := by
  have h : Has Γ (.lam (.var 0)) (.arr .base .base) := .lam .var
  exact ⟨_,_,h.keep,(Eval.lam Eval.var).keep⟩

private def Peel (Γ : Nat → Ty) (d : Tr) : Prop :=
  (d.len = 0 ∧ ∀ j, d.cost j = 0) ∨
    ∃ e, Real Γ e ∧ d.len = e.len + 1 ∧ ∀ j, d.cost (j+1) = e.cost j + 1

-- When both components lose a step, return one independent unit to the sum.
private theorem pair_peel {Γ d e} (p : Peel Γ d) (q : Peel Γ e) :
    Peel Γ (.pair d e) := by
  rcases p with ⟨z,hz⟩ | ⟨r,hr,lr,pr⟩ <;>
    rcases q with ⟨w,hw⟩ | ⟨s,hs,ls,ps⟩
  · exact .inl ⟨by simp [Tr.len,z,w],fun j => by simp [Tr.cost,hz,hw]⟩
  · exact .inr ⟨_,hs,by simp [Tr.len,z,ls],fun j => by simp [Tr.cost,hz,ps]⟩
  · exact .inr ⟨_,hr,by simp [Tr.len,lr,w],fun j => by simp [Tr.cost,pr,hw]⟩
  · refine .inr ⟨_,join (join hr hs) (one Γ),?_,fun j => ?_⟩
    · simp [bundle,unitTrace,Tr.len,lr,ls]; omega
    · simp [bundle,unitTrace,Tr.cost,pr,ps]; omega

private theorem head_type {Γ t s B} (h : Has Γ (apps t s) B) : ∃ A, Has Γ t A := by
  induction s generalizing t with
  | nil => exact ⟨B,h⟩
  | cons a s ih =>
    obtain ⟨_,p⟩ := ih (t := .app t a) h
    cases p with
    | app f _ => exact ⟨_,f⟩

-- In the tail of a neutral spine its already consumed prefix can witness
-- that the remaining arguments are typed, even if the original head cannot.
private theorem peel_aux {t s d} (h : Eval t s d) {Γ y B}
    (who : y = t ∨ ∃ i, t = .var i) (ht : Has Γ (apps y s) B) : Peel Γ d := by
  induction h generalizing Γ y B with
  | var => exact .inl ⟨rfl,fun _ => rfl⟩
  | @cons i u s a d ha hd ia id =>
    obtain ⟨_,p⟩ := head_type (t := .app y u) (s := s) ht
    cases p with
    | app _ hu =>
      exact pair_peel (ia (y := u) (.inl rfl) hu)
        (id (y := .app y u) (.inr ⟨i,rfl⟩) ht)
  | @lam b d hb ib =>
    rcases who with rfl | ⟨i,hx⟩
    case inr => contradiction
    change Has _ (.lam b) _ at ht
    cases ht with
    | lam hbody =>
      rcases ib (.inl rfl) hbody with z | ⟨e,⟨v,X,hv,ev⟩,l,c⟩
      · exact .inl z
      · exact .inr ⟨e,⟨_,_,.lam hv,.lam ev⟩,l,c⟩
  | @app t u s d h' it =>
    rcases who with rfl | ⟨i,hx⟩
    · exact it (.inl rfl) ht
    · contradiction
  | @cut b u s r a hr ha _ _ =>
    rcases who with rfl | ⟨i,hx⟩
    case inr => contradiction
    change Has Γ (apps (.app (.lam b) u) s) B at ht
    have rr : Real Γ r :=
      ⟨_,_,ht.preserve (Beta.root.spine s),eval_iff.mpr hr⟩
    obtain ⟨_,p⟩ := head_type ht
    cases p with
    | app _ hu =>
      have aa : Real Γ a := ⟨_,_,hu,ha⟩
      cases bit : occurs 0 b with
      | true =>
        exact .inr ⟨_,rr,by simp [Tr.len,Nat.add_comm],
          fun j => by simp [Tr.cost,Nat.add_comm]⟩
      | false =>
        refine .inr ⟨_,join rr aa,?_,fun j => ?_⟩
        · simp [bundle,Tr.len]; omega
        · simp [bundle,Tr.cost]; omega

/-- A single term realizes the whole tail, including its stabilized length. -/
theorem remove {Γ d} (h : Real Γ d) (k : Nat) (hk : k ≤ d.len) :
    ∃ e, Real Γ e ∧ d.len = e.len + k ∧ ∀ j, d.cost (j+k) = e.cost j + k := by
  induction k generalizing d with
  | zero => exact ⟨_,h,rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨t,A,ht,ev⟩ := h
    rcases peel_aux ev (y := t) (.inl rfl) ht with ⟨z,_⟩ | ⟨w,hw,lw,pw⟩
    · omega
    obtain ⟨e,he,le,pe⟩ := ih hw (by omega)
    refine ⟨e,he,by omega,fun j => ?_⟩
    rw [← Nat.add_assoc,pw,pe,Nat.add_assoc]

/-- Conversely k identities supply any desired prefix length. -/
theorem prefix_ids {Γ e} (h : Real Γ e) (k : Nat) :
    ∃ d, Real Γ d ∧ d.len = e.len + k ∧ ∀ j, d.cost (j+k) = e.cost j + k := by
  induction k with
  | zero => exact ⟨_,h,rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨d,⟨t,A,ht,ev⟩,ld,pd⟩ := ih
    refine ⟨.cut true d d,⟨_,_,ht.keep,ev.keep⟩,by simp [Tr.len]; omega,fun j => ?_⟩
    rw [← Nat.add_assoc]
    simp [Tr.cost,pd]
    omega

/-- Exact equality of attainable price profiles, with the same witness at all j. -/
theorem tails_iff (Γ : Nat → Ty) (k n : Nat) (p : Nat → Nat) :
    (∃ d, Real Γ d ∧ d.len = n+k ∧ ∀ j, d.cost (j+k) = p j + k) ↔
    (∃ e, Real Γ e ∧ e.len = n ∧ ∀ j, e.cost j = p j) := by
  constructor
  · rintro ⟨d,hd,l,c⟩
    obtain ⟨e,he,le,pe⟩ := remove hd k (by omega)
    exact ⟨e,he,by omega,fun j => by have := c j; have := pe j; omega⟩
  · rintro ⟨e,he,l,c⟩
    obtain ⟨d,hd,ld,pd⟩ := prefix_ids he k
    exact ⟨d,hd,by omega,fun j => by rw [pd,c]⟩

/-- In particular, shifting the length and budget shifts every attainable price. -/
theorem spectrum_iff (Γ : Nat → Ty) (k n w : Nat) :
    (∃ d, Real Γ d ∧ d.len = n+k ∧ d.cost k = w) ↔
    (∃ e, Real Γ e ∧ e.len = n ∧ e.cost 0 + k = w) := by
  constructor
  · rintro ⟨d,hd,l,c⟩
    obtain ⟨e,he,le,pe⟩ := remove hd k (by omega)
    exact ⟨e,he,by omega,by simpa [c] using (pe 0).symm⟩
  · rintro ⟨e,he,l,c⟩
    obtain ⟨d,hd,ld,pd⟩ := prefix_ids he k
    exact ⟨d,hd,by omega,by simpa [c] using pd 0⟩

/-- The sharp gap now holds at every budget. Here m+2 is the remaining length. -/
theorem gap {Γ d} (h : Real Γ d) {m k : Nat} (l : d.len = m+2+k) :
    d.cost k + 1 = 2^(m+2) + k ∨ d.cost k + 1 ≤ 3*2^m + k := by
  obtain ⟨e,⟨t,A,_,ev⟩,le,pe⟩ := remove h k (by omega)
  have len : e.len = m+2 := by omega
  have eq := pe 0
  rw [Nat.zero_add] at eq
  have iso := ev.isolated
  simp only [Tr.Isolated,len,Nat.pow_succ] at iso ⊢
  omega

private theorem ids_base (Γ : Nat → Ty) (m : Nat) :
    Has (extend .base Γ) (ids m) .base := by
  induction m with
  | zero => exact .var
  | succ m ih => exact ih.keep

/-- Both extrema below are witnessed even if the ambient context is fixed. -/
theorem top_two (Γ : Nat → Ty) (m k : Nat) :
    (∃ d, Real Γ d ∧ d.len = m+2+k ∧ d.cost k + 1 = 2^(m+2) + k) ∧
    (∃ d, Real Γ d ∧ d.len = m+2+k ∧ d.cost k + 1 = 3*2^m + k) := by
  constructor
  · obtain ⟨_,ev,l,c⟩ := identity_family (m+2)
    have rr : Real Γ (towerTrace (m+2)) := ⟨_,_,.lam (ids_base Γ _),.lam ev⟩
    obtain ⟨d,hd,ld,pd⟩ := prefix_ids rr k
    have eq := pd 0
    rw [Nat.zero_add] at eq
    exact ⟨d,hd,by omega,by omega⟩
  · obtain ⟨_,hl,e,ev,c⟩ := runner_price m
    have le := ev.longest syntaxLaws
    have eq : e.len = m+2 := Nat.le_antisymm (hl.2 _ le.1) (le.2 _ hl.1)
    have v : Has (extend .base (extend .base Γ)) (.var 0) .base := .var
    have hr : Has (extend .base Γ) (runner m) .base :=
      .app (.lam v.keep) (ids_base Γ m)
    have rr : Real Γ e := ⟨_,_,.lam hr,.lam ev⟩
    obtain ⟨d,hd,ld,pd⟩ := prefix_ids rr k
    have q := pd 0
    rw [Nat.zero_add] at q
    exact ⟨d,hd,by omega,by omega⟩

end FrontierResearch.Profiles
