import FrontierResearch.Profiles

namespace FrontierResearch.Upper

private theorem small {d : Tr} (h : d.Good) (n : d.len = 0) : d.Peak := by
  have e := (Tr.envelope h 0).2
  apply (d.peak_iff h).mp
  simp [Tr.bound,n] at e ⊢
  omega

private theorem snoc {d a : Tr} (p : d.plain) (h : (d.snoc a).Peak) :
    d.Peak ∧ a.Peak := by
  induction d with
  | zero =>
    exact ⟨trivial,h.1⟩
  | cut => contradiction
  | pair x y ix iy =>
    have b := iy p h.2.1
    have z := h.2.2
    rw [(Tr.snoc_eq (d := y) p a).2.2] at z
    exact ⟨⟨h.1,b.1,by omega⟩,b.2⟩

private theorem app_peak {f u d v a} (h : Eval (.app f u) [] d)
    (hf : Eval f [] v) (ha : Eval u [] a) (top : d.Peak) : v.Peak ∧ a.Peak := by
  rcases heads f with hn | ⟨b,rfl⟩ | ⟨b,w,s,rfl⟩
  · obtain ⟨g,p⟩ := neutral_extend (s := []) hn hf ha
    rw [h.unique (.app g)] at top
    exact snoc p top
  · cases hf with
    | lam hb =>
      cases h with
      | app hh =>
        cases hh with
        | @cut _ _ _ r z hr hz =>
          rw [hz.unique ha] at top
          obtain ⟨_,hv,_,c,pay⟩ := (inverse_pair syntaxLaws.toLaws r).2
            (t := b) (σ := extend u T.var) hr
          rw [hv.unique hb] at c pay
          cases bit : occurs 0 b with
          | true =>
            rw [bit] at top
            have le := pay bit ha (r.mass + v.mass + a.mass)
            rw [v.stable (by omega),a.stable (by omega),r.stable (by omega)] at le
            have eq := top.2.2
            exact ⟨small hb.good (by omega),top.2.1⟩
          | false =>
            rw [bit] at top
            have le := c (r.mass + v.mass)
            rw [v.stable (by omega),r.stable (by omega)] at le
            exact ⟨small hb.good (by have := top.1; omega),small ha.good top.2⟩
  · obtain ⟨_,_,q,g,_,c⟩ := (inverse_pair syntaxLaws.toLaws d).1 h
    rw [q.unique hf,g.unique ha] at c
    have le := c (v.mass+a.mass+d.mass)
    rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at le
    have eq := (price_app h hf ha).1
    have hd := h.good
    have hv := hf.good
    have big : d.len ≤ v.len := by
      rw [← apps_snoc] at h
      obtain ⟨r,e,_,he,rfl⟩ := split_redex h
      obtain ⟨p,z,_,hz,rfl⟩ := split_redex hf
      rw [hz.unique he] at hv ⊢
      cases bit : occurs 0 b with
      | true =>
        rw [bit] at top hv
        have := hv.2.2 rfl
        have := top.2.2
        simp [Tr.len]; omega
      | false =>
        rw [bit] at top
        have := top.1
        simp [Tr.len]; omega
    have same : d.len = v.len := by omega
    refine ⟨(v.peak_iff hv).mp ?_,small ha.good (by omega)⟩
    rw [← eq same 0,← same]
    exact (d.peak_iff hd).mpr top

/-- Substitution cannot hide a nonmaximal subterm in a maximal term. -/
theorem peak_sub {b σ d a i} (h : Eval (sub σ b) [] d)
    (hu : Eval (σ i) [] a) (occ : occurs i b = true) (top : d.Peak) : a.Peak := by
  induction b generalizing σ i d with
  | var j =>
    have : i = j := by simpa [occurs] using occ
    subst j
    rw [hu.unique h]
    exact top
  | lam b ih =>
    cases h with
    | lam g => exact ih (i := i+1) g (hu.renaming Nat.succ) occ top
  | app f u il ir =>
    obtain ⟨_,_,hf,hv,_,_⟩ := (inverse_pair syntaxLaws.toLaws d).1 h
    have both := app_peak h hf hv top
    rcases Bool.or_eq_true_iff.mp occ with hl | hr
    · exact il hf hu hl both.1
    · exact ir hv hu hr both.2

private theorem arg_peak {b u s r a} (h : Eval (inst b u) s r)
    (ha : Eval u [] a) (occ : occurs 0 b = true) (top : r.Peak) : a.Peak := by
  have aux : ∀ (s : List T) {t d}, Eval t s d → d.Peak →
      ∃ p, Eval t [] p ∧ p.Peak := by
    intro l
    induction l with
    | nil => exact fun g p => ⟨_,g,p⟩
    | cons x l ih =>
      intro t d g top
      obtain ⟨_,w,hw⟩ := ih (t := .app t x) (.app g) top
      obtain ⟨_,_,ht,hx,_,_⟩ := (inverse_pair syntaxLaws.toLaws _).1 w
      exact ⟨_,ht,(app_peak w ht hx hw).1⟩
  obtain ⟨_,v,p⟩ := aux s h top
  exact peak_sub (i := 0) (σ := extend u T.var) v ha occ p

def Band (d : Tr) : Prop :=
  ∀ n, d.len = n+1 → 2^n < d.cost 0 + 1 →
    ∃ i, i ≤ n ∧ d.cost 0 + 1 = 2^n + 2^i

private theorem cap {d : Tr} (h : d.Good) : d.cost 0 + 1 ≤ 2^d.len := by
  have m := (Tr.envelope h 0).2
  have z : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at m; omega

private theorem twice {i j : Nat} (h : i < j) : 2^i * 2 ≤ 2^j := by
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) h

-- For children of unequal lengths, a nonmaximum first child forces
-- one of the two remaining powers to fill the entire next place.
private theorem unequal {r a : Tr} (hr : r.Good) (ha : a.Good)
    (ir : Band r) (ia : Band a) (her : r.Peak → a.Peak)
    (lt : a.len < r.len) (big : 2^r.len < (r.cost 0+1) + (a.cost 0+1)) :
    ∃ i, i ≤ r.len ∧ (r.cost 0+1) + (a.cost 0+1) = 2^r.len + 2^i := by
  by_cases pr : r.Peak
  · exact ⟨a.len,Nat.le_of_lt lt,by rw [(r.peak_iff hr).mpr pr,(a.peak_iff ha).mpr (her pr)]⟩
  have hne := mt (r.peak_iff hr).mp pr
  have ca := cap ha
  cases e : r.len with
  | zero => omega
  | succ n =>
    have ac : a.cost 0 + 1 ≤ 2^n := Nat.le_trans ca (Nat.pow_le_pow_right (by omega) (by omega))
    rw [e,Nat.pow_succ] at big hne
    obtain ⟨i,hi,ri⟩ := ir n e (by omega)
    have ilt : i < n := by
      apply Classical.byContradiction
      intro h
      rw [show i = n by omega] at ri
      omega
    cases n with
    | zero => omega
    | succ m =>
      have pi : 2^i ≤ 2^m := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Nat.pow_succ] at big ri
      have abig : 2^m < a.cost 0 + 1 := by omega
      have ae : a.len = m+1 := by
        apply Classical.byContradiction
        intro h
        have : 2^a.len ≤ 2^m := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      obtain ⟨j,hj,aj⟩ := ia m ae abig
      simp only [Nat.pow_succ]
      by_cases im : i = m
      · subst i
        exact ⟨j,by omega,by omega⟩
      by_cases jm : j = m
      · subst j
        exact ⟨i,by omega,by omega⟩
      have := twice (show i < m by omega)
      have := twice (show j < m by omega)
      omega

private theorem sum_bound (u v : Nat) : 2^u+2^v ≤ 2^(u+v)+1 := by
  have hu : 1 ≤ 2^u := Nat.one_le_pow _ _ (by omega)
  have hv : 1 ≤ 2^v := Nat.one_le_pow _ _ (by omega)
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hv
  rw [Nat.pow_add,hx,hy,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]; omega

private theorem split_bound {u v n : Nat} (hu : 0 < u) (hv : 0 < v)
    (l : u+v = n+1) : 2^u+2^v ≤ 2^n + 2 := by
  cases u with
  | zero => omega
  | succ i =>
    cases v with
    | zero => omega
    | succ j =>
      have := sum_bound i j
      rw [show n=i+j+1 by omega]
      simp only [Nat.pow_succ]
      omega

/-- Necessity in the upper half, for any realizable finite trace. -/
theorem band {t s d} (h : Eval t s d) : Band d := by
  induction h with
  | var => intro n l; simp [Tr.len] at l
  | app _ ih | lam _ ih => exact ih
  | @cons i u s a d ha hd ia id =>
    intro n l big
    have ca := cap ha.good
    have cd := cap hd.good
    simp only [Tr.len,Tr.cost] at l big ⊢
    by_cases za : a.len = 0
    · rw [za] at ca
      have eq : a.cost 0 = 0 := by simp at ca; omega
      rw [eq,Nat.zero_add] at big ⊢
      exact id n (by omega) big
    by_cases zd : d.len = 0
    · rw [zd] at cd
      have eq : d.cost 0 = 0 := by simp at cd; omega
      rw [eq,Nat.add_zero] at big ⊢
      exact ia n (by omega) big
    have := split_bound (u := a.len) (v := d.len) (by omega) (by omega) l
    exact ⟨0,Nat.zero_le _,by rw [Nat.pow_zero]; omega⟩
  | @cut b u s r a hr ha ir ia =>
    intro n l big
    cases bit : occurs 0 b with
    | false =>
      rw [bit] at l big
      have ca := cap ha.good
      have cr := cap hr.good
      simp [Tr.len,Tr.cost] at l big ⊢
      have := sum_bound r.len a.len
      rw [show r.len+a.len=n by omega] at this
      exact ⟨0,Nat.zero_le _,by rw [Nat.pow_zero]; omega⟩
    | true =>
      rw [bit] at l big
      simp [Tr.len,Tr.cost] at l big ⊢
      have en : n = r.len := by omega
      subst n
      by_cases eq : a.len = r.len
      · have same := price_used hr ha bit eq 0
        cases e : r.len with
        | zero =>
          have ca := cap ha.good
          rw [eq,e] at ca
          simp at ca
          exact ⟨0,by omega,by simp; omega⟩
        | succ m =>
          rw [e,Nat.pow_succ] at big
          obtain ⟨i,hi,p⟩ := ir m e (by omega)
          exact ⟨i+1,by omega,by simp only [Nat.pow_succ]; omega⟩
      · have := (argument_le syntaxLaws.toLaws hr ha bit).1
        obtain ⟨i,hi,q⟩ := unequal hr.good ha.good ir ia (arg_peak hr ha bit)
          (by omega) (by omega)
        exact ⟨i,hi,by omega⟩

private theorem ids_type (Γ : Nat → Ty) (n : Nat) : Has Γ (ids n) (Γ 0) := by
  induction n with
  | zero => exact .var
  | succ n ih => exact ih.keep

private theorem ids_inst (m i : Nat) : inst (ids m) (ids i) = ids (i+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change T.app (.lam (.var 0)) (inst (ids m) (ids i)) = _
    rw [ih]
    rfl

private theorem ids_used (m : Nat) : occurs 0 (ids m) = true := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ids,occurs,ih]

/-- The closed witness abstracts the one free variable of
    (λa. I^(n-i) a) (I^i x). -/
theorem witness (Γ : Nat → Ty) (n i : Nat) (le : i ≤ n) :
    ∃ d, Profiles.Real Γ d ∧ d.len = n+1 ∧ d.cost 0 + 1 = 2^n + 2^i := by
  obtain ⟨_,en,ln,cn⟩ := identity_family n
  obtain ⟨_,ei,_,ci⟩ := identity_family i
  have he : Eval (inst (ids (n-i)) (ids i)) [] (towerTrace n) := by
    rw [ids_inst,show i+(n-i)=n by omega]; exact en
  have h := Eval.app (Eval.cut he ei)
  rw [ids_used] at h
  have body : Has (extend .base (extend .base Γ)) (ids (n-i)) .base :=
    ids_type _ _
  have arg : Has (extend .base Γ) (ids i) .base := ids_type _ _
  refine ⟨.cut true (towerTrace n) (towerTrace i),
    ⟨_,_,.lam (.app (.lam body) arg),.lam h⟩,?_,?_⟩
  · simp [Tr.len,ln,Nat.add_comm]
  · simp [Tr.cost]; omega

/-- Exact upper spectrum at every budget k, in the shifted coordinate
    w = F_k + 1. The result type can vary in the fixed context Γ. -/
theorem upper_iff (Γ : Nat → Ty) (n k w : Nat) :
    (2^n + k < w ∧ ∃ d, Profiles.Real Γ d ∧ d.len = n+1+k ∧ d.cost k + 1 = w) ↔
      ∃ i, i ≤ n ∧ w = 2^n + 2^i + k := by
  constructor
  · rintro ⟨b,d,hd,l,c⟩
    obtain ⟨e,⟨t,A,_,ev⟩,le,pe⟩ := Profiles.remove hd k (by omega)
    have eq := pe 0
    rw [Nat.zero_add] at eq
    obtain ⟨i,hi,p⟩ := band ev n (by omega) (by omega)
    exact ⟨i,hi,by omega⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨e,he,l,c⟩ := witness Γ n i hi
    obtain ⟨d,hd,ld,pd⟩ := Profiles.prefix_ids he k
    have eq := pd 0
    rw [Nat.zero_add] at eq
    have : 1 ≤ 2^i := Nat.one_le_pow _ _ (by omega)
    exact ⟨by omega,d,hd,by omega,by omega⟩

end FrontierResearch.Upper
