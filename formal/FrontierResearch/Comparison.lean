import FrontierResearch.Basis

namespace FrontierResearch

/-- A passive replacement may change an atom into an arbitrary normal form.
    Variables of arrow type can only be renamed. -/
def Passive (Γ : Nat → Ty) (σ : Nat → T) :=
  ∀ i, (∃ j, σ i = .var j) ∨
    (Γ i = .base ∧ ∃ a, Eval (σ i) [] a ∧ a.len = 0)

theorem Passive.lift {Γ σ} (h : Passive Γ σ) (A) :
    Passive (extend A Γ) (liftSub σ) := by
  intro i
  cases i with
  | zero => exact .inl ⟨0,rfl⟩
  | succ i =>
    rcases h i with ⟨j,hj⟩|⟨ha,d,hd,ld⟩
    · exact .inl ⟨j+1,by simp [liftSub,extend,hj,ren]⟩
    · exact .inr ⟨ha,d,hd.renaming Nat.succ,ld⟩

private theorem split_type {t s Γ A} (h : Has Γ (apps t s) A) :
    ∃ B, Has Γ t B ∧ (∀ z, Has Γ z B → Has Γ (apps z s) A) := by
  induction s generalizing t with
  | nil => exact ⟨_,h,fun _ f => f⟩
  | cons u s ih =>
    obtain ⟨B,hb,f⟩ := ih (t := .app t u) h
    cases hb with
    | app ht hu => exact ⟨_,ht,fun _ g => f _ (.app g hu)⟩

private theorem split_type_cons {t u s Γ A} (h : Has Γ (apps t (u :: s)) A) :
    ∃ X Y, Has Γ t (.arr X Y) ∧ Has Γ u X ∧
      ∀ z, Has Γ z Y → Has Γ (apps z s) A := by
  obtain ⟨B,hb,f⟩ := split_type (t := .app t u) (s := s) h
  cases hb with
  | app ht hu => exact ⟨_,_,ht,hu,f⟩

private theorem var_type {i Γ A} (h : Has Γ (.var i) A) : Γ i = A := by
  cases h; rfl

private theorem passive_aux {t s d} (h : Eval t s d) {Γ σ A}
    (ht : Has Γ (apps t s) A ∨
      ∃ i j z, t = .var i ∧ σ i = .var j ∧ Has Γ (apps z s) A) (p : Passive Γ σ) :
    ∃ e, Eval (sub σ t) (s.map (sub σ)) e ∧ e.len = d.len := by
  induction h generalizing Γ σ A with
  | @var i =>
    rcases p i with ⟨j,hj⟩|⟨_,a,ha,la⟩
    · rw [sub,hj]; exact ⟨_,.var,rfl⟩
    · exact ⟨_,ha,la⟩
  | @cons i u s a d _ _ ia id =>
    obtain ⟨j,z,hj,hz⟩ : ∃ j z, σ i = .var j ∧ Has Γ (apps z (u :: s)) A := by
      rcases ht with ht|⟨i',j,z,eq,hj,hz⟩
      · obtain ⟨X,Y,hv,_,_⟩ := split_type_cons ht
        have ht' : Γ i = .arr X Y := var_type hv
        obtain ⟨j,hj⟩ := (p i).resolve_right (by simp [ht'])
        exact ⟨j,_,hj,ht⟩
      · cases eq; exact ⟨j,z,hj,hz⟩
    obtain ⟨X,Y,hv,hu,tail⟩ := split_type_cons hz
    obtain ⟨w,hw,lw⟩ := ia (A := X) (.inl hu) p
    obtain ⟨z',hz',lz⟩ := id (A := A) (.inr ⟨i,j,.app z u,rfl,hj,hz⟩) p
    rw [sub,hj] at hz' ⊢
    exact ⟨_,.cons hw hz',by simp [Tr.len,lw,lz]⟩
  | lam _ ib =>
    rcases ht with ht|⟨_,_,_,eq,_⟩
    · change Has _ (.lam _) _ at ht
      cases ht with
      | @lam _ _ U V hb =>
        obtain ⟨w,hw,lw⟩ := ib (A := V) (.inl hb) (p.lift U)
        exact ⟨_,.lam hw,lw⟩
    · contradiction
  | app _ it =>
    rcases ht with ht|⟨_,_,_,eq,_⟩
    case inr => contradiction
    obtain ⟨w,hw,lw⟩ := it (A := A) (.inl ht) p
    exact ⟨_,.app hw,lw⟩
  | @cut b u s r a _ _ ir ia =>
    rcases ht with ht|⟨_,_,_,eq,_⟩
    case inr => contradiction
    obtain ⟨X,Y,hb,hu,tail⟩ := split_type_cons ht
    obtain ⟨w,hw,lw⟩ := ia (A := X) (.inl hu) p
    obtain ⟨z,hz,lz⟩ := ir (A := A) (.inl (tail _ ((Has.app hb hu).preserve .root))) p
    rw [sub_inst] at hz
    refine ⟨_,.cut hz hw,?_⟩
    simp only [Tr.len,occ_bound,lw,lz]


theorem passive_length {t s d} (h : Eval t s d) {Γ σ A}
    (ht : Has Γ (apps t s) A) (p : Passive Γ σ) :
    ∃ e, Eval (sub σ t) (s.map (sub σ)) e ∧ e.len = d.len :=
  passive_aux h (A := A) (.inl ht) p

def atoms : Nat → Ty := fun _ => .base

/-- A fresh final argument can activate only the variable selected by the
    original head computation. The discarded arguments still pay in full. -/
def Activates (t : T) (s : List T) (d : Tr) (i : Nat) : Prop :=
  ∀ {σ v w}, Passive atoms σ → Eval (.app (σ i) v) [] w →
    ∃ e, Eval (sub σ t) (s.map (sub σ) ++ [v]) e ∧ e.len = d.len + w.len

private theorem selector_aux {t s d} (h : Eval t s d)
    (ht : Has atoms (apps t s) .base) :
    ∃ i n, Path (apps t s) (.var i) n ∧ Activates t s d i := by
  induction h with
  | @var i =>
    refine ⟨i,0,.nil,?_⟩
    intro σ v w _ hv
    cases hv with
    | app g => exact ⟨_,g,by simp [Tr.len]⟩
  | cons =>
    obtain ⟨_,_,hv,_,_⟩ := split_type_cons ht
    have hh := var_type hv
    contradiction
  | lam =>
    change Has atoms (.lam _) .base at ht
    cases ht
  | app _ it =>
    obtain ⟨i,n,hp,f⟩ := it ht
    refine ⟨i,n,hp,?_⟩
    intro σ v w p hv
    obtain ⟨e,he,l⟩ := f p hv
    exact ⟨_,.app he,l⟩
  | @cut b u s r a hr ha ir _ =>
    obtain ⟨X,Y,hb,hu,tail⟩ := split_type_cons ht
    obtain ⟨i,n,hp,f⟩ := ir (tail _ ((Has.app hb hu).preserve .root))
    refine ⟨i,n+1,.cons (Beta.root.spine s) hp,?_⟩
    intro σ v w p hv
    obtain ⟨z,hz,lz⟩ := f p hv
    obtain ⟨y,hy,ly⟩ := passive_length ha (A := X) hu p
    rw [sub_inst] at hz
    refine ⟨_,.cut hz hy,?_⟩
    simp only [Tr.len,occ_bound,lz,ly]; omega

theorem selector {t} (ht : Has atoms t .base) :
    ∃ i n L, Path t (.var i) n ∧ Longest t L ∧
      ∀ {σ v m}, Passive atoms σ → Longest (.app (σ i) v) m →
        (∃ w, Eval (.app (σ i) v) [] w) →
        Longest (.app (sub σ t) v) (L+m) := by
  obtain ⟨d,hd⟩ := total ht
  obtain ⟨i,n,hp,f⟩ := selector_aux hd ht
  refine ⟨i,n,_,hp,hd.longest syntaxLaws,?_⟩
  rintro σ v m p hm ⟨w,hw⟩
  have same : m = w.len := Nat.le_antisymm ((hw.longest syntaxLaws).2 m hm.1)
    (hm.2 _ hw.attain)
  obtain ⟨e,he,l⟩ := f p hw
  rw [same,← l]
  exact (Eval.app he).longest syntaxLaws

end FrontierResearch
