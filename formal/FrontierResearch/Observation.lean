import FrontierResearch.Typed

namespace FrontierResearch

/-- The pruned observation. At visible used nodes the argument branch is omitted.
    At hidden nodes both branches survive and the tag is set to false. -/
def Tr.view (k : Nat) : Tr → Tr
  | .zero => .zero
  | .pair x y => .pair (x.view k) (y.view k)
  | .cut used r a =>
    let keep := used && k != 0
    .cut keep (r.view (k-1)) (if keep then .zero else a.view (k-1))

theorem Tr.read (d : Tr) (k : Nat) : (d.view k).cost 0 = d.cost k := by
  induction d generalizing k with
  | zero => rfl
  | pair _ _ ix iy => simp [view,cost,ix,iy]
  | cut used _ _ ir ia =>
    cases k <;> cases used <;> simp [view,cost,ir,ia]

def arity : Nat → Ty
  | 0 => .base
  | n+1 => .arr .base (arity n)

/-- One free variable of each finite base arity. Each witness uses finitely many. -/
def Represents (k : Nat) (d : Tr) : Prop :=
  ∃ t e, Has arity t .base ∧ Eval t [] e ∧ e.view k = d.view k ∧ e.len = d.cost k

private def SpineRep (k : Nat) (d : Tr) : Prop :=
  ∃ (s : List T) (e : Tr), (∀ i, Eval (.var i) s e) ∧
    (∀ t, Has arity t (arity s.length) → Has arity (apps t s) .base) ∧
    e.view k = d.view k ∧ e.len = d.cost k

private theorem SpineRep.rep {k d} (h : SpineRep k d) : Represents k d := by
  obtain ⟨s,e,hv,ht,eq,l⟩ := h
  exact ⟨_,_,ht (.var s.length) .var,eval_iff.mpr (hv s.length),eq,l⟩

/-- A representative of maximum length in each observation class. -/
theorem realize {t s d} (h : Eval t s d) (k : Nat) : Represents k d := by
  suffices g : Represents k d ∧ (∀ i, t = .var i → SpineRep k d) from g.1
  induction h generalizing k with
  | var =>
    have p : SpineRep k .zero :=
      ⟨[],.zero,fun _ => .var,fun _ g => g,rfl,rfl⟩
    exact ⟨p.rep,fun _ _ => p⟩
  | @cons i u s a d _ _ ia id =>
    obtain ⟨x,w,hx,hw,eq1,l1⟩ := (ia k).1
    obtain ⟨l,z,hv,ht,eq2,l2⟩ := (id k).2 i rfl
    have p : SpineRep k (.pair a d) :=
      ⟨x :: l,.pair w z,fun _ => .cons hw (hv _),
        fun _ f => ht _ (.app f hx),by simp [Tr.view,eq1,eq2],
        by simp [Tr.len,Tr.cost,l1,l2]⟩
    exact ⟨p.rep,fun _ _ => p⟩
  | lam _ ib => exact ⟨(ib k).1,by intro i eq; contradiction⟩
  | app _ it => exact ⟨(it k).1,by intro i eq; contradiction⟩
  | @cut b u s r a _ _ ir ia =>
    refine ⟨?_,by intro i eq; contradiction⟩
    obtain ⟨x,w,hx,hw,eq1,l1⟩ := (ir (k-1)).1
    obtain ⟨y,z,hy,hz,eq2,l2⟩ := (ia (k-1)).1
    by_cases keep : (occurs 0 b && k != 0) = true
    · have hk : k ≠ 0 := by simp at keep; exact keep.2
      exact ⟨_,_,hx.keep,hw.keep,by simp [Tr.view,keep,hk,eq1],
        by simp [Tr.cost,Tr.len,keep,l1]⟩
    · exact ⟨_,_,hx.discard hy,hw.discard hz,
        by simp [Tr.view,Bool.eq_false_iff.mpr keep,eq1,eq2],
        by simp [Tr.cost,Tr.len,keep,l1,l2]⟩

/-- No computability, compositionality or monotonicity of the decoder is required. -/
def Ranking (k : Nat) (f : Tr → Nat) : Prop :=
  ∀ {Γ A t u d e}, Has Γ t A → Eval t [] d → Beta t u → Eval u [] e →
    f (e.view k) < f (d.view k)

theorem counted_ranks (laws : SyntaxLaws) (k : Nat) : Ranking k (Tr.cost 0) := by
  intro Γ A t u d e _ h g hu
  obtain ⟨w,hw,_,lt⟩ := h.descend laws g
  rw [Tr.read,Tr.read,hu.unique hw]
  exact lt k

theorem Ranking.path_bound {k f} (rank : Ranking k f) (laws : SyntaxLaws)
    {Γ t A d n u} (ht : Has Γ t A) (h : Eval t [] d) (p : Path t u n) :
    n ≤ f (d.view k) := by
  induction p generalizing d with
  | nil => exact Nat.zero_le _
  | cons g _ ih =>
    obtain ⟨w,hw,_,_⟩ := h.descend laws g
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (ht.preserve g) hw) (rank ht h g hw))

theorem pointwise_min (laws : SyntaxLaws) {k f} (rank : Ranking k f)
    {t s d} (h : Eval t s d) : d.cost k ≤ f (d.view k) := by
  obtain ⟨x,e,hx,he,eq,l⟩ := realize h k
  obtain ⟨v,p⟩ := he.attain
  rw [← eq,← l]
  exact rank.path_bound laws hx he p

def ids : Nat → T
  | 0 => .var 0
  | n+1 => .app (.lam (.var 0)) (ids n)

def towerTrace : Nat → Tr
  | 0 => .zero
  | n+1 => .cut true (towerTrace n) (towerTrace n)

theorem identity_family (n : Nat) : Has arity (ids n) .base ∧
    Eval (ids n) [] (towerTrace n) ∧ (towerTrace n).len = n ∧
    (towerTrace n).cost 0 + 1 = 2^n := by
  induction n with
  | zero => exact ⟨.var,.var,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨ht,h,l,c⟩ := ih
    refine ⟨ht.keep,h.keep,by simp [towerTrace,Tr.len,l,Nat.add_comm],?_⟩
    simp [towerTrace,Tr.cost,Nat.pow_succ]
    omega

theorem identity_price (k n : Nat) :
    (towerTrace n).cost k = min k n + (2^(n-k) - 1) := by
  induction n generalizing k with
  | zero => simp [towerTrace,Tr.cost]
  | succ n ih =>
    cases k with
    | zero =>
      have := (identity_family (n+1)).2.2.2
      simp only [Nat.zero_min,Nat.sub_zero,Nat.zero_add]
      omega
    | succ k =>
      simp [towerTrace,Tr.cost,ih]
      omega

end FrontierResearch
