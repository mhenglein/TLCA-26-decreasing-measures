import FrontierResearch.ArithmeticStep

namespace FrontierResearch.Arithmetic

private theorem cap {t s d} (h : Eval t s d) : d.cost 0+1 ≤ 2^d.len := by
  have e := (Tr.envelope h.good 0).2
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at e; omega

private theorem pow {i j : Nat} (h : i ≤ j) : 2^i ≤ 2^j :=
  Nat.pow_le_pow_right (by omega) h

private theorem together (x y : Nat) : 2^x+2^y ≤ 2^(x+y)+1 := by
  have a : 1 ≤ 2^x := Nat.one_le_pow _ _ (by omega)
  have b : 1 ≤ 2^y := Nat.one_le_pow _ _ (by omega)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le b
  rw [Nat.pow_add,hs,ht,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

private theorem split_bound {x y k : Nat} (hx : 0 < x) (hy : 0 < y) (g : x+y = k+1) :
    2^x+2^y ≤ 2^k+2 := by
  cases x with
  | zero => omega
  | succ i =>
    cases y with
    | zero => omega
    | succ j =>
      have := together i j
      rw [show k=i+j+1 by omega]
      simp only [Nat.pow_succ]; omega

def High (d : Tr) := 3*2^d.len ≤ 4*(d.cost 0+1)

private theorem short {t s d} (h : Eval t s d) (l : d.len ≤ 2) : High d := by
  have := (Tr.envelope h.good 0).1
  unfold High
  rcases show d.len = 0 ∨ d.len = 1 ∨ d.len = 2 by omega with e|e|e <;> rw [e] <;> omega

private theorem children {b u s r a} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (big : High (.cut (occurs 0 b) r a)) (l : 3 ≤ (Tr.cut (occurs 0 b) r a).len) :
    occurs 0 b = true ∧ High a ∧
      (a.len = r.len ∨ (a.len+1 = r.len ∧ a.cost 0+1 = 2^a.len)) := by
  have ca := cap ha
  have cr := cap hr
  cases bit : occurs 0 b with
  | false =>
    simp [High,Tr.len,Tr.cost,bit] at l big
    have z := together r.len a.len
    have p := pow (show 2 ≤ r.len + a.len by omega)
    rw [show 1 + r.len + a.len = r.len+a.len+1 by omega,Nat.pow_succ] at big
    omega
  | true =>
    simp [High,Tr.len,Tr.cost,bit] at l big
    rw [Nat.add_comm 1 r.len,Nat.pow_succ] at big
    refine ⟨rfl,?_⟩
    have := (argument_le syntaxLaws.toLaws hr ha bit).1
    by_cases e : a.len = r.len
    · have eq := price_used hr ha bit e 0
      refine ⟨?_,.inl e⟩
      unfold High; rw [e]; omega
    have p := pow (show a.len+1 ≤ r.len by omega)
    rw [Nat.pow_succ] at p
    have q : a.len+1 = r.len := by
      apply Classical.byContradiction
      intro z
      have x := pow (show a.len+2 ≤ r.len by omega)
      simp only [Nat.pow_succ] at x
      omega
    unfold High; omega

theorem high_cut {b u s r a} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (big : High (.cut (occurs 0 b) r a)) (l : 3 ≤ (Tr.cut (occurs 0 b) r a).len) :
    occurs 0 b = true ∧ ((a.len = r.len ∧ High r) ∨
      (a.len+1 = r.len ∧ a.Peak ∧ r.Peak)) := by
  obtain ⟨bit,z,w⟩ := children hr ha big l
  refine ⟨bit,?_⟩
  rcases w with e|⟨e,p⟩
  · left; refine ⟨e,?_⟩
    have same := price_used hr ha bit e 0
    unfold High at z ⊢; rw [e] at z; omega
  refine .inr ⟨e,(a.peak_iff ha.good).mp p,(r.peak_iff hr.good).mp ?_⟩
  have := cap hr
  simp [High,Tr.cost,Tr.len,bit] at big
  rw [Nat.add_comm 1 r.len,Nat.pow_succ] at big
  rw [← e,Nat.pow_succ] at big this ⊢
  omega

theorem high_app {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (top : High d) : High v ∧ High a := by
  obtain ⟨_,_,q,g,_,c⟩ := (inverse_pair syntaxLaws.toLaws d).1 h
  rw [q.unique x,g.unique y] at c
  have le := c (v.mass+a.mass+d.mass)
  rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at le
  by_cases l : d.len ≤ 2
  · exact ⟨short x (by omega),short y (by omega)⟩
  obtain ⟨pv,pa⟩ := price_app h x y
  by_cases e : d.len = v.len
  · exact ⟨by unfold High at *; rw [← e,← pv e 0]; exact top,short y (by omega)⟩
  by_cases z : d.len = a.len
  · exact ⟨short x (by omega),by unfold High at *; rw [← z,← pa z 0]; exact top⟩
  rcases heads f with hn|⟨b,rfl⟩|⟨b,w,s,rfl⟩
  · obtain ⟨hg,p⟩ := neutral_extend (s := []) hn x y
    rw [h.unique (.app hg)] at e z l top
    unfold High at top
    rw [(Tr.snoc_eq p a).2.1,(Tr.snoc_eq p a).2.2] at top
    simp only [(Tr.snoc_eq p a).2.2] at l e z
    have k : v.len+a.len = (v.len+a.len-1)+1 := by omega
    have := split_bound (x := v.len) (y := a.len) (by omega) (by omega) k
    have := pow (show 2 ≤ v.len+a.len-1 by omega)
    have := cap x
    have := cap y
    rw [k,Nat.pow_succ] at top; omega
  · cases h with
    | app h =>
      cases h with
      | cut hr ha =>
        obtain ⟨bit,hi,j⟩ := children hr ha top (by omega)
        rw [ha.unique y] at *
        simp [Tr.len,bit] at le
        exact ⟨short x (by omega),hi⟩
  · rw [← apps_snoc] at h
    obtain ⟨r,k,hr,hk,rfl⟩ := split_redex h
    obtain ⟨t,j,ht,hj,rfl⟩ := split_redex x
    rw [hj.unique hk] at *
    obtain ⟨bit,_,bnd⟩ := children (eval_iff.mp hr) hk top (by omega)
    have := (argument_le syntaxLaws.toLaws (eval_iff.mp ht) hk bit).1
    simp [Tr.len,bit] at le e
    have same : k.len = t.len := by omega
    have eq := price_used (eval_iff.mp ht) hk bit same 0
    have eq' : k.cost 0+1 = 2^k.len := by omega
    refine ⟨?_,short y (by omega)⟩
    simp [High,Tr.len,Tr.cost,bit,← same,Nat.add_comm 1 k.len,Nat.pow_succ]
    omega

/-- A surviving argument of a maximum or runner-up residual has
    one of the two highest shifted prices at its own length. -/
theorem high_used {b u s r a} (hr : Eval (inst b u) s r)
    (ha : Eval u [] a) (bit : occurs 0 b = true)
    (h : 3*2^r.len ≤ 4*(r.cost 0+1)) : 3*2^a.len ≤ 4*(a.cost 0+1) :=
  through_used (R := fun x y => High y → High x) (fun _ => id)
    (fun f g z => f (g z)) (fun e x y => ⟨fun z => (high_app e x y z).1,
      fun z => (high_app e x y z).2⟩) hr ha bit h

/-- Write n = m+3. The excess over three eighths is a power of two
    or three times a power of two. Bounds on the excess are external. -/
def Pattern (m p : Nat) :=
  ∃ i : Nat, p = 3*2^m+2^i ∨ p = 3*2^m+3*2^i

private theorem base {m p} (l : m ≤ 2) (lo : 3*2^m < p) (hi : p ≤ 4*2^m) : Pattern m p := by
  have := pow l
  have e : p = 3*2^m+1 ∨ p = 3*2^m+2 ∨ p = 3*2^m+3 ∨ p = 3*2^m+4 := by omega
  rcases e with e|e|e|e
  · exact ⟨0,.inl e⟩
  · exact ⟨1,.inl e⟩
  · exact ⟨0,.inr e⟩
  · exact ⟨2,.inl e⟩

private theorem plusOne {t s d j} (h : Eval t s d)
    (l : d.len = j+5) (lo : 3*2^(j+3) < d.cost 0+2) (hi : d.cost 0+2 ≤ 4*2^(j+3)) :
    Pattern (j+3) (d.cost 0+2) := by
  have b := h.isolated
  unfold Tr.Isolated at b
  rw [l] at b
  refine ⟨0,.inl ?_⟩
  simp only [Nat.pow_succ,Nat.pow_zero] at lo hi b ⊢
  omega

private theorem splitCase {t s u v d e j p} (h : Eval t s d) (g : Eval u v e)
    (x : d.len ≤ j+5) (y : e.len ≤ j+5) (l : d.len+e.len ≤ j+6)
    (c : p ≤ d.cost 0+e.cost 0+2)
    (dx : d.len = j+5 → p = d.cost 0+2) (ey : e.len = j+5 → p = e.cost 0+2)
    (lo : 3*2^(j+3) < p) (hi : p ≤ 4*2^(j+3)) : Pattern (j+3) p := by
  by_cases a : d.len = j+5
  · rw [dx a] at *; exact plusOne h a lo hi
  by_cases b : e.len = j+5
  · rw [ey b] at *; exact plusOne g b lo hi
  have := cap h
  have := cap g
  have m := pow (show d.len ≤ j+4 by omega)
  have n := pow (show e.len ≤ j+4 by omega)
  have k : 2^d.len ≤ 2^(j+3) ∨ 2^e.len ≤ 2^(j+3) := by
    by_cases r : d.len ≤ j+3
    · exact .inl (pow r)
    · exact .inr (pow (by omega))
  rw [Nat.pow_succ] at m n
  omega

private theorem highPower {t s d} (h : Eval t s d) (l : 3*2^d.len ≤ 4*(d.cost 0+1)) :
    ∃ i : Nat, d.cost 0+1 = 2^i ∨ d.cost 0+1 = 3*2^i := by
  have k := h.isolated
  unfold Tr.Isolated at k
  rcases k with e|e
  · exact ⟨d.len,.inl e⟩
  cases z : d.len with
  | zero => rw [z] at l e; omega
  | succ m =>
    cases m with
    | zero => rw [z] at l e; omega
    | succ m =>
      rw [z,Nat.pow_succ,Nat.pow_succ] at l e
      exact ⟨m,.inr (by omega)⟩

private theorem adjacent {b u s r a j} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (lr : r.len = j+5) (la : a.len = j+4)
    (lo : 3*2^(j+3) < r.cost 0+a.cost 0+2) (hi : r.cost 0+a.cost 0+2 ≤ 4*2^(j+3)) :
    Pattern (j+3) (r.cost 0+a.cost 0+2) := by
  rcases one_step hr ha bit (by omega) with inc|twice
  · have k := ha.isolated
    unfold Tr.Isolated at k
    rw [la,Nat.pow_succ] at k
    exact ⟨0,.inl (by rw [Nat.pow_zero]; omega)⟩
  · obtain ⟨i,_,z⟩ := Upper.band ha (j+3) la (by omega)
    exact ⟨i,.inr (by omega)⟩

private theorem distant {b u s r a j} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (lr : r.len = j+5) (la : a.len ≤ j+3)
    (lo : 3*2^(j+3) < r.cost 0+a.cost 0+2) (hi : r.cost 0+a.cost 0+2 ≤ 4*2^(j+3)) :
    Pattern (j+3) (r.cost 0+a.cost 0+2) := by
  have ca := cap ha
  have pa := pow la
  obtain ⟨i,le,e⟩ := Upper.band hr (j+4) lr (by rw [Nat.pow_succ]; omega)
  rw [Nat.pow_succ] at e
  by_cases h : i = j+4
  · rw [h,Nat.pow_succ 2 (j+3)] at e; omega
  by_cases h' : i = j+3
  · rw [h'] at e
    have x := high_used hr ha bit (by rw [lr,Nat.pow_succ,Nat.pow_succ]; omega)
    obtain ⟨k,hk⟩ := highPower ha x
    exact ⟨k,by omega⟩
  have pi := pow (show i ≤ j+2 by omega)
  have eq : a.len = j+3 := by
    apply Classical.byContradiction; intro ne
    have := pow (show a.len ≤ j+2 by omega)
    rw [Nat.pow_succ] at lo e
    omega
  by_cases h'' : i = j+2
  · rw [h''] at e
    obtain ⟨k,_,q⟩ := Upper.band ha (j+2) eq (by rw [Nat.pow_succ] at lo e; omega)
    exact ⟨k,.inl (by rw [Nat.pow_succ] at e ⊢; omega)⟩
  have k := ha.isolated
  unfold Tr.Isolated at k
  rw [eq] at k
  have := pow (show i ≤ j+1 by omega)
  refine ⟨i,.inl ?_⟩
  simp only [Nat.pow_succ] at e k lo ⊢
  omega

private theorem smallOr {m p : Nat} (lo : 3*2^m < p) (hi : p ≤ 4*2^m)
    (large : ∀ j, m = j+3 → Pattern m p) : Pattern m p := by
  by_cases e : m ≤ 2
  · exact base e lo hi
  exact large (m-3) (by omega)

private theorem unit {t s d} (h : Eval t s d) (l : d.len = 1) : d.cost 0 = 1 := by
  have c := cap h
  have := (Tr.envelope h.good 0).1
  rw [l] at c; simp at c; omega

/-- Every finite evaluation in the band has the indicated arithmetic form. -/
theorem band {t s d} (h : Eval t s d) :
    ∀ m, d.len = m+3 → 3*2^m < d.cost 0+1 → d.cost 0+1 ≤ 4*2^m →
      Pattern m (d.cost 0+1) := by
  induction h with
  | var => intro m l; simp [Tr.len] at l
  | app _ ih | lam _ ih => exact ih
  | @cons i u s a d ha hd ia id =>
    intro m l lo hi
    simp only [Tr.cost,Tr.len] at l lo hi ⊢
    by_cases za : a.len = 0
    · have c := cap ha
      simp [za] at c
      rw [c,Nat.zero_add] at lo hi ⊢
      exact id m (by omega) lo hi
    by_cases zd : d.len = 0
    · have c := cap hd
      simp [zd] at c
      rw [c,Nat.add_zero] at lo hi ⊢
      exact ia m (by omega) lo hi
    apply smallOr lo hi
    rintro j rfl
    refine splitCase ha hd (by omega) (by omega) (by omega) (by omega) ?_ ?_ lo hi
    · intro x; have := unit hd (by omega); omega
    · intro x; have := unit ha (by omega); omega
  | @cut b u s r a hr ha ir _ =>
    intro m l lo hi
    simp [Tr.cost,Tr.len] at l lo hi ⊢
    have eq : 1+r.cost 0+a.cost 0+1 = r.cost 0+a.cost 0+2 := by omega
    rw [eq] at lo hi ⊢
    apply smallOr lo hi
    rintro j rfl
    cases bit : occurs 0 b with
    | false =>
      simp [bit] at l
      refine splitCase hr ha (by omega) (by omega) (by omega) (by omega) ?_ ?_ lo hi
      · intro x; have c := cap ha; rw [show a.len = 0 by omega] at c; simp at c; omega
      · intro x; have c := cap hr; rw [show r.len = 0 by omega] at c; simp at c; omega
    | true =>
      simp [bit] at l
      have le := (argument_le syntaxLaws.toLaws hr ha bit).1
      by_cases z : a.len = r.len
      · have same := price_used hr ha bit z 0
        rw [Nat.pow_succ] at lo hi
        obtain ⟨i,f⟩ := ir (j+2) (by omega) (by omega) (by omega)
        exact ⟨i+1,by rw [Nat.pow_succ,Nat.pow_succ 2 i]; omega⟩
      by_cases y : a.len = j+4
      · exact adjacent hr ha bit (by omega) y lo hi
      exact distant hr ha bit (by omega) (by omega) lo hi

end FrontierResearch.Arithmetic
