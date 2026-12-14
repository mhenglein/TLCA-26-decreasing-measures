import FrontierResearch.ArithmeticShape

namespace FrontierResearch.Arithmetic

private theorem cap {t s d} (h : Eval t s d) : d.cost 0+1 ≤ 2^d.len := by
  have e := (Tr.envelope h.good 0).2
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at e; omega

private theorem pow {i j : Nat} (h : i ≤ j) : 2^i ≤ 2^j :=
  Nat.pow_le_pow_right (by omega) h

private theorem extreme {t s d} (e : Eval t s d) (h : 5*2^d.len < 8*(d.cost 0+1)) :
    d.cost 0+1 = 2^d.len ∨ ∃ k : Nat, d.len = k+2 ∧ d.cost 0+1 = 3*2^k := by
  have ce := cap e
  by_cases p : d.cost 0+1 = 2^d.len
  · exact .inl p
  right
  cases l : d.len with
  | zero => rw [l] at h p ce; omega
  | succ m =>
    rw [l,Nat.pow_succ] at h p
    obtain ⟨i,le,z⟩ := Upper.band e m l (by omega)
    by_cases q : i = m
    · rw [q] at z; omega
    by_cases j : m = i+1
    · rw [j,Nat.pow_succ] at z; exact ⟨i,by omega,by omega⟩
    have k := pow (show i+2 ≤ m by omega)
    rw [Nat.pow_succ,Nat.pow_succ] at k
    omega

private theorem triple {a t s p c} (h : Eval t s a) (lo : 2^(a.len+1) < p)
    (f : p = 3*(a.cost 0+1)+c) (l : 1 ≤ c) (u : c ≤ 2) : Shape (a.len+1) p := by
  by_cases g : p ≤ 2^(a.len+1)+2
  · exact Shape.small lo (by omega)
  rw [Nat.pow_succ] at lo g
  rcases extreme h (by omega) with top|⟨k,lk,q⟩
  · exact Shape.plus (i := a.len) (by rw [Nat.pow_succ]; omega) l u
  · exact Shape.plus (i := k) (by rw [lk,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]; omega) l u

private theorem four {a t s p} (h : Eval t s a) (lo : 2^(a.len+1) < p)
    (f : p = 4*(a.cost 0+1)) : Shape (a.len+1) p := by
  cases l : a.len with
  | zero =>
    have := cap h
    rw [l] at this
    exact .one 1 (by omega)
  | succ m =>
    rw [l,Nat.pow_succ,Nat.pow_succ] at lo
    obtain ⟨i,_,q⟩ := Upper.band h m l (by omega)
    exact .one (i+2) (by simp only [Nat.pow_succ]; omega)

-- Peeling a common head cut does not change the increase caused
-- by the last application. In the peak case a bit plus one or two suffices.
private def Extension (v d : Tr) :=
  d.cost 0+1 ≤ 2*2^v.len+2 ∧
  (¬v.Peak → 2*(d.cost 0+1) ≤ 3*2^v.len+4) ∧
  (v.Peak → d.cost 0 ≤ v.cost 0+3 ∨
    ∃ i : Nat, v.cost 0+2^i < d.cost 0 ∧ d.cost 0 ≤ v.cost 0+2^i+2)

private theorem neutral {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (n : Neutral f) (l : d.len = v.len+2) :
    d.cost 0 ≤ v.cost 0+3 := by
  obtain ⟨g,w⟩ := neutral_extend (s := []) n x y
  rw [h.unique (.app g),(Tr.snoc_eq w a).2.2] at l
  rw [h.unique (.app g),(Tr.snoc_eq w a).2.1]
  have ca := cap y
  rw [show a.len = 2 by omega] at ca; omega

private theorem lam {b u r a v} (hr : Eval (inst b u) [] r) (y : Eval u [] a)
    (x : Eval b [] v) (l : (Tr.cut (occurs 0 b) r a).len = v.len+2) :
    a.len ≤ 1 ∧ v.len ≤ r.len ∧ r.len ≤ v.len+1 ∧ v.cost 0 ≤ r.cost 0 := by
  obtain ⟨_,z,_,c,pay⟩ := (inverse_pair syntaxLaws.toLaws r).2
    (t := b) (σ := extend u T.var) hr
  rw [z.unique x] at c pay
  have le := c (v.mass+r.mass)
  rw [v.stable (by omega),r.stable (by omega)] at le
  have := c 0
  cases bit : occurs 0 b with
  | false => simp [Tr.len,bit] at l; omega
  | true =>
    have j := pay bit y (v.mass+a.mass+r.mass)
    rw [v.stable (by omega),a.stable (by omega),r.stable (by omega)] at j
    simp [Tr.len,bit] at l; omega

private theorem extension {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (l : d.len = v.len+2) : Extension v d := by
  induction n : d.mass using Nat.strongRecOn generalizing f d v with
  | ind n ih =>
    have cv := cap x
    have pos := Nat.two_pow_pos v.len
    rcases heads f with hn|⟨b,rfl⟩|⟨b,w,s,rfl⟩
    · have := neutral h x y hn l
      have zz := x.isolated
      unfold Tr.Isolated at zz
      have z : v.len ≠ 0 → 2 ≤ 2^v.len := fun e => pow (show 1 ≤ v.len by omega)
      by_cases q : v.len = 0
      · rw [q] at cv
        have eq := (v.peak_iff x.good).mp (by rw [q]; omega)
        exact ⟨by rw [q]; omega,fun g => False.elim (g eq),fun _ => .inl this⟩
      have := z q
      unfold Extension; omega
    · cases x with
      | lam body =>
        cases h with
        | app h =>
          cases h with
          | @cut _ _ _ r _ hr ha =>
            rw [ha.unique y] at l ⊢
            obtain ⟨a1,_,r1,c⟩ := lam hr y body l
            have := cap y
            have := pow a1
            have := cap hr
            have p := pow r1
            rw [Nat.pow_succ] at p
            have small : ¬v.Peak → 4*(r.cost 0+1) ≤ 3*2^r.len := by
              intro nv
              exact hr.isolated.resolve_left (mt
                (fun e => peak_reflect (σ := extend u T.var) body hr ((r.peak_iff hr.good).mp e)) nv)
            simp [Extension,Tr.cost]
            refine ⟨by omega,fun q => by have := small q; omega,?_⟩
            intro peak
            have z := (v.peak_iff body.good).mpr peak
            by_cases q : r.cost 0+1 ≤ 2^v.len
            · left; omega
            have eq : r.len = v.len+1 := by
              apply Classical.byContradiction
              intro t
              have := pow (show r.len ≤ v.len by omega); omega
            obtain ⟨i,_,e⟩ := Upper.band hr v.len eq (by omega)
            exact .inr ⟨i,by omega⟩
    · rw [← apps_snoc] at h
      obtain ⟨r,k,hr,hk,rfl⟩ := split_redex h
      obtain ⟨t,j,ht,hj,rfl⟩ := split_redex x
      rw [hj.unique hk] at *
      rw [apps_snoc] at hr
      have lr : r.len = t.len+2 := by simp only [Tr.len] at l; omega
      have z := ih r.mass (by simp [Tr.mass] at n; omega) hr ht lr rfl
      have lt := pow (show t.len+1 ≤ (Tr.cut (occurs 0 b) t k).len by simp [Tr.len]; omega)
      have lk : k.len+1 ≤ (Tr.cut (occurs 0 b) t k).len := by
        cases bit : occurs 0 b with
        | false => simp [Tr.len]; omega
        | true =>
          have := (argument_le syntaxLaws.toLaws (eval_iff.mp ht) hk bit).1
          simp [Tr.len]; omega
      have lk' := pow lk
      rw [Nat.pow_succ] at lt lk'
      have := cap hk
      have ub := z.1
      unfold Extension
      simp [Tr.cost]
      refine ⟨by omega,fun _ => by omega,?_⟩
      intro peak
      have pt : t.Peak := by
        cases bit : occurs 0 b with
        | true => rw [bit] at peak; exact peak.1
        | false =>
          rw [bit] at peak
          have y := cap ht
          rw [peak.1] at y
          exact (t.peak_iff ht.good).mp (by rw [peak.1]; omega)
      rcases z.2.2 pt with q|⟨i,q⟩
      · left; omega
      · exact .inr ⟨i,by omega⟩

private theorem left {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (l : d.len = v.len+2)
    (lo : 2^(v.len+1) < d.cost 0+v.cost 0+2) : Shape (v.len+1) (d.cost 0+v.cost 0+2) := by
  by_cases g : d.cost 0+v.cost 0+2 ≤ 2^(v.len+1)+3
  · exact Shape.small lo g
  rw [Nat.pow_succ] at g
  by_cases z : v.Peak
  · have e := (v.peak_iff x.good).mpr z
    rcases (extension h x y l).2.2 z with q|⟨i,q⟩
    · omega
    exact Shape.plus (i := i) (c := d.cost 0-(v.cost 0+2^i))
      (by rw [Nat.pow_succ]; omega) (by omega) (by omega)
  have iso := x.isolated.resolve_left (mt (v.peak_iff x.good).mp z)
  rcases heads f with hn|⟨b,rfl⟩|⟨b,w,s,rfl⟩
  · have := neutral h x y hn l; omega
  · cases x with
    | lam body =>
      cases h with
      | app h =>
        cases h with
        | @cut _ _ _ r _ hr ha =>
          rw [ha.unique y] at l g ⊢
          obtain ⟨a1,_,r1,_⟩ := lam hr y body l
          have := cap y
          have := pow a1
          have := cap hr
          have p := pow r1
          rw [Nat.pow_succ] at p
          have nr : ¬r.Peak := fun t => z (peak_reflect (σ := extend u T.var) body hr t)
          have small := hr.isolated.resolve_left (mt (r.peak_iff hr.good).mp nr)
          simp [Tr.cost] at g ⊢
          have eq : r.len = v.len+1 := by
            apply Classical.byContradiction; intro q
            have := pow (show r.len ≤ v.len by omega); omega
          have ext := extreme hr (by omega)
          rcases ext with p|⟨k,k1,c⟩
          · exact False.elim (nr ((r.peak_iff hr.good).mp p))
          have q : v.len = k+1 := by omega
          rw [q,Nat.pow_succ] at g
          obtain ⟨i,_,e⟩ := Upper.band body k q (by omega)
          exact Shape.plus (i := i) (c := a.cost 0+1)
            (by rw [q,Nat.pow_succ,Nat.pow_succ]; omega) (by omega) (by omega)
  · rw [← apps_snoc] at h
    obtain ⟨r,k,hr,hk,rfl⟩ := split_redex h
    obtain ⟨t,j,ht,hj,rfl⟩ := split_redex x
    rw [hj.unique hk] at *
    rw [apps_snoc] at hr
    have lr : r.len = t.len+2 := by simp only [Tr.len] at l; omega
    have z := extension hr ht y lr
    have lt := pow (show t.len+1 ≤ (Tr.cut (occurs 0 b) t k).len by simp [Tr.len]; omega)
    have lk : k.len+1 ≤ (Tr.cut (occurs 0 b) t k).len := by
      cases bit : occurs 0 b with
      | false => simp [Tr.len]; omega
      | true =>
        have := (argument_le syntaxLaws.toLaws (eval_iff.mp ht) hk bit).1
        simp [Tr.len]; omega
    have lk' := pow lk
    rw [Nat.pow_succ] at lt lk'
    have := cap hk
    simp [Tr.cost] at iso g
    by_cases pt : t.Peak
    · have := (t.peak_iff ht.good).mpr pt
      have := z.1; omega
    · have := z.2.1 pt; omega

private theorem rightPrices {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (l : d.len = a.len+2)
    (g : 2*(a.cost 0+1)+3 < d.cost 0+a.cost 0+2) :
    d.cost 0+a.cost 0+2 = 3*(a.cost 0+1)+1 ∨ d.cost 0+a.cost 0+2 = 3*(a.cost 0+1)+2 ∨
      d.cost 0+a.cost 0+2 = 4*(a.cost 0+1) := by
  obtain ⟨_,_,q,z,_,price⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
  rw [q.unique x,z.unique y] at price
  have le := price (v.mass+a.mass+d.mass)
  rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at le
  have := cap y
  rcases heads f with hn|⟨b,rfl⟩|⟨b,w,s,rfl⟩
  · obtain ⟨e,p⟩ := neutral_extend (s := []) hn x y
    rw [h.unique (.app e),(Tr.snoc_eq p a).2.1] at g
    have := cap x
    have := pow (show v.len ≤ 2 by omega)
    omega
  · cases h with
    | app h =>
      cases h with
      | @cut _ _ _ r _ hr ha =>
        rw [ha.unique y] at *
        simp [Tr.cost] at g ⊢
        cases bit : occurs 0 b with
        | false =>
          simp [Tr.len,bit] at l
          have c := cap hr
          rw [show r.len = 1 by omega] at c; omega
        | true =>
          simp [Tr.len,bit] at l
          rcases one_step hr y bit (by omega) with z|z
          · omega
          · omega
  · rw [← apps_snoc] at h
    obtain ⟨r,k,hr,hk,rfl⟩ := split_redex h
    obtain ⟨t,j,ht,hj,rfl⟩ := split_redex x
    rw [hj.unique hk] at *
    rw [apps_snoc] at hr
    have lk : k.len ≤ 1 := by
      cases bit : occurs 0 b with
      | false => simp [Tr.len,bit] at l le; omega
      | true =>
        have := (argument_le syntaxLaws.toLaws (eval_iff.mp ht) hk bit).1
        simp [Tr.len,bit] at l le; omega
    have := cap hk
    have := pow lk
    have le' : r.len ≤ a.len+1 := by simp only [Tr.len] at l; omega
    simp [Tr.cost] at g ⊢
    obtain ⟨_,_,e,f,_,c⟩ := (inverse_pair syntaxLaws.toLaws _).1 hr
    rw [e.unique ht,f.unique y] at c
    have le := c (t.mass+a.mass+r.mass)
    rw [t.stable (by omega),a.stable (by omega),r.stable (by omega)] at le
    by_cases j : r.len = a.len
    · have := (price_app hr ht y).2 j 0; omega
    rcases (one_app hr ht y).2 (by omega) with z|z
    · omega
    · omega

private theorem right {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (l : d.len = a.len+2)
    (lo : 2^(a.len+1) < d.cost 0+a.cost 0+2) : Shape (a.len+1) (d.cost 0+a.cost 0+2) := by
  by_cases g : d.cost 0+a.cost 0+2 ≤ 2^(a.len+1)+3
  · exact Shape.small lo g
  rw [Nat.pow_succ] at g
  have := cap y
  rcases rightPrices h x y l (by omega) with p|p|p
  · exact triple y lo p (by decide) (by decide)
  · exact triple y lo p (by decide) (by decide)
  · exact four y lo p

private def Link (a d : Tr) :=
  a.len ≤ d.len ∧ (a.len = d.len → a.cost 0 = d.cost 0) ∧
  (d.len = a.len+1 → d.cost 0 = a.cost 0+1 ∨ d.cost 0 = 2*a.cost 0+1) ∧
  ∀ {t s z}, Eval t s z → z.len = a.len → z.cost 0 = a.cost 0 → d.len = a.len+2 →
    2^(a.len+1) < d.cost 0+a.cost 0+2 → Shape (a.len+1) (d.cost 0+a.cost 0+2)

private theorem chain {a b d} (x : Link a b) (y : Link b d) : Link a d := by
  obtain ⟨l,c,p,f⟩ := x
  obtain ⟨m,e,q,g⟩ := y
  refine ⟨by omega,by omega,by omega,?_⟩
  intro t s z h len cost j lo
  by_cases i : a.len = b.len
  · rw [i,c i] at lo ⊢
    exact g h (by omega) (by omega) (by omega) lo
  by_cases k : b.len = d.len
  · rw [← e k] at lo ⊢; exact f h len cost (by omega) lo
  rw [← len,← cost] at lo ⊢
  have := cap h
  rcases p (by omega) with u|u <;> rcases q (by omega) with v|v
  · exact Shape.small lo (by rw [Nat.pow_succ]; omega)
  · exact triple h lo (c := 2) (by omega) (by omega) (by omega)
  · exact triple h lo (c := 1) (by omega) (by omega) (by omega)
  · refine .factor z.len 1 (z.cost 0+1) rfl (by omega) (product_high h ?_)
    rw [Nat.pow_succ] at lo; omega

private theorem appLink {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) : Link v d ∧ Link a d := by
  obtain ⟨_,_,e,g,_,c⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
  rw [e.unique x,g.unique y] at c
  have l := c (v.mass+a.mass+d.mass)
  rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at l
  obtain ⟨pv,pa⟩ := price_app h x y
  obtain ⟨i,j⟩ := one_app h x y
  exact ⟨⟨by omega,fun z => (pv z.symm 0).symm,fun z => .inl (i z),
      fun _ _ _ => left h x y⟩,by omega,fun z => (pa z.symm 0).symm,j,
      fun _ _ _ => right h x y⟩

/-- The contribution of a used cut with a two-step length difference
    has one of the quarter shapes whenever it exceeds the threshold. -/
theorem distance_two {b u s r a} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (l : r.len = a.len+2)
    (lo : 2^(a.len+1) < r.cost 0+a.cost 0+2) :
    Shape (a.len+1) (r.cost 0+a.cost 0+2) := by
  have z := through_used (R := Link)
    (fun _ => ⟨Nat.le_refl _,fun _ => rfl,by omega,fun _ _ _ _ => by omega⟩)
    chain appLink hr ha bit
  exact z.2.2.2 ha rfl rfl l lo


-- Near (but strictly below) one quarter a two-step difference
-- is more rigid. Only multiplication by five can survive.
private theorem middle {a t s p} (h : Eval t s a) (size : 6 ≤ a.len)
    (lo : 63*2^a.len < 32*p) (hi : p < 2*2^a.len) :
    ¬ (2*(a.cost 0+1) ≤ p ∧ p ≤ 2*(a.cost 0+1)+3 ∨
       3*(a.cost 0+1) ≤ p ∧ p ≤ 3*(a.cost 0+1)+2 ∨ p = 4*(a.cost 0+1)) := by
  have s := pow size
  have i := h.isolated
  unfold Tr.Isolated at i
  rintro (x|x|x)
  · omega
  · rcases extreme h (by omega) with y|⟨k,eq,c⟩
    · omega
    · rw [eq,Nat.pow_succ,Nat.pow_succ] at hi; omega
  · obtain ⟨k,q⟩ := Nat.exists_eq_add_of_le (show 5 ≤ a.len by omega)
    rw [Nat.add_comm] at q
    simp only [q,Nat.pow_succ] at lo hi
    have := Lower.gap h k q (by omega); omega

private theorem leftLow {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (l : d.len = v.len+2)
    (size : 6 ≤ v.len) (lo : 63*2^v.len < 32*(d.cost 0+v.cost 0+2))
    (hi : d.cost 0+v.cost 0+2 < 2*2^v.len) : False := by
  have s := pow size
  obtain ⟨_,_,e,g,_,c⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
  rw [e.unique x,g.unique y] at c
  have := c 0
  have iso := x.isolated
  unfold Tr.Isolated at iso
  have small : 4*(v.cost 0+1) ≤ 3*2^v.len := by omega
  rcases heads f with hn|⟨b,rfl⟩|⟨b,w,t,rfl⟩
  · have := neutral h x y hn l; omega
  · cases x with
    | lam body =>
      cases h with
      | app h =>
        cases h with
        | @cut _ _ _ r _ hr ha =>
          rw [ha.unique y] at l lo hi
          obtain ⟨a1,_,r1,_⟩ := lam hr y body l
          have := cap y
          have := pow a1
          have cr := cap hr
          simp [Tr.cost] at lo hi
          have eq : r.len = v.len+1 := by
            by_cases q : r.len ≤ v.len
            · have := pow q; omega
            omega
          have high : 4*(r.cost 0+1) < 3*2^r.len := by
            by_cases j : High r
            · have := runner_reflect (σ := extend u T.var) body hr j
              unfold High at j
              rw [eq,Nat.pow_succ] at j; omega
            unfold High at j; omega
          rw [eq,Nat.pow_succ] at high
          have bound : 4*(r.cost 0+1) ≤ 5*2^v.len := by
            by_cases b : 5*2^v.len < 4*(r.cost 0+1)
            · rcases extreme hr (by rw [eq,Nat.pow_succ]; omega) with a|⟨k,j,c⟩
              · rw [eq,Nat.pow_succ] at a; omega
              rw [show v.len=k+1 by omega,Nat.pow_succ] at high; omega
            omega
          rcases extreme body (by omega) with q | ⟨k,z,big⟩
          · omega
          obtain ⟨i,_,p⟩ := Upper.band hr v.len eq (by omega)
          have j : i+2 ≤ v.len := by
            by_cases b : v.len ≤ i+1
            · have a := pow b; rw [Nat.pow_succ] at a; omega
            omega
          rw [z,Nat.pow_succ,Nat.pow_succ] at hi lo p s
          by_cases u : i = k
          · rw [u] at p; omega
          have a := pow (show i+1 ≤ k by omega)
          rw [Nat.pow_succ] at a; omega
  · rw [← apps_snoc] at h
    obtain ⟨r,k,hr,hk,rfl⟩ := split_redex h
    obtain ⟨t,j,ht,hj,rfl⟩ := split_redex x
    rw [hj.unique hk] at *
    rw [apps_snoc] at hr
    have lr : r.len = t.len+2 := by simp only [Tr.len] at l; omega
    have z := extension hr ht y lr
    let n := (Tr.cut (occurs 0 b) t k).len
    have lt : t.len+1 ≤ n := by simp [n,Tr.len]; omega
    have lk : k.len+1 ≤ n := by
      cases bit : occurs 0 b with
      | false => simp [n,Tr.len,bit]; omega
      | true =>
        have := (argument_le syntaxLaws.toLaws (eval_iff.mp ht) hk bit).1
        simp [n,Tr.len,bit]; omega
    have pt := pow lt
    have pk := pow lk
    rw [Nat.pow_succ] at pt pk
    have ck := cap hk
    have ct := cap ht
    have up := z.1
    simp [Tr.cost] at lo hi small
    have sn : 64 ≤ 2^n := s
    have ns : 6 ≤ n := size
    change 63*2^n < _ at lo
    change _ < 2*2^n at hi
    change _ ≤ 3*2^n at small
    by_cases f : t.len+1 = n
    · have kl : k.len ≤ t.len := by omega
      by_cases a : k.len = t.len
      · have bit : occurs 0 b = true := by
          cases w : occurs 0 b with
          | false => simp [n,Tr.len,w] at f ns; omega
          | true => rfl
        have eq := price_used (eval_iff.mp ht) hk bit a 0
        have nop : ¬t.Peak := by
          intro j
          have := (t.peak_iff ht.good).mpr j
          have p := congrArg (fun i => 2^i) f
          simp only [Nat.pow_succ] at p; omega
        have := z.2.1 nop; omega
      have k2 := pow (show k.len+2 ≤ n by omega)
      rw [Nat.pow_succ,Nat.pow_succ] at k2
      by_cases pt' : t.Peak
      · have tc := (t.peak_iff ht.good).mpr pt'
        have p := congrArg (fun i => 2^i) f
        simp only [Nat.pow_succ] at p
        by_cases kl : k.len+2 = n
        · have top := hk.isolated
          unfold Tr.Isolated at top
          have q := congrArg (fun i => 2^i) kl
          simp only [Nat.pow_succ] at q
          obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t.len by omega)
          rw [Nat.add_comm] at e
          have a : r.len = m+1+5 := by omega
          rw [e] at p tc
          simp only [Nat.pow_succ] at p tc
          have top' : k.cost 0+1 = 2^k.len := by omega
          have bnd : r.cost 0+1 < 16*2^(m+1) := by rw [Nat.pow_succ]; omega
          have := Lower.gap hr _ a bnd
          rw [Nat.pow_succ] at this; omega
        have k3 := pow (show k.len+3 ≤ n by omega)
        simp only [Nat.pow_succ] at k3; omega
      have := z.2.1 pt'; omega
    have t2 := pow (show t.len+2 ≤ n by omega)
    simp only [Nat.pow_succ] at t2; omega


private def Tight (a d : Tr) :=
  a.len ≤ d.len ∧ (a.len = d.len → a.cost 0 = d.cost 0) ∧
  (d.len = a.len+1 → d.cost 0 = a.cost 0+1 ∨ d.cost 0 = 2*a.cost 0+1) ∧
  ∀ {t s z}, Eval t s z → z.len = a.len → z.cost 0 = a.cost 0 → d.len = a.len+2 →
    6 ≤ a.len → 63*2^a.len < 32*(d.cost 0+a.cost 0+2) →
    d.cost 0+a.cost 0+2 < 2*2^a.len → d.cost 0+a.cost 0+2 = 5*(a.cost 0+1)

private theorem chainLow {a b d} (x : Tight a b) (y : Tight b d) : Tight a d := by
  obtain ⟨l,c,p,f⟩ := x
  obtain ⟨m,e,q,g⟩ := y
  refine ⟨by omega,by omega,by omega,?_⟩
  intro t s z h len cost j size lo hi
  by_cases i : a.len = b.len
  · rw [i,c i] at lo hi
    rw [c i]
    exact g h (by omega) (by omega) (by omega) (by omega) lo hi
  by_cases k : b.len = d.len
  · rw [← e k] at lo hi ⊢; exact f h len cost (by omega) size lo hi
  rw [← len,← cost] at lo hi
  have := middle h (by omega) lo hi
  have := p (by omega)
  have := q (by omega)
  omega

private theorem appLow {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) : Tight v d ∧ Tight a d := by
  obtain ⟨_,_,e,g,_,c⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
  rw [e.unique x,g.unique y] at c
  have l := c (v.mass+a.mass+d.mass)
  rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at l
  obtain ⟨pv,pa⟩ := price_app h x y
  obtain ⟨i,j⟩ := one_app h x y
  refine ⟨⟨by omega,fun z => (pv z.symm 0).symm,fun z => .inl (i z),
      fun _ _ _ p s a b => False.elim (leftLow h x y p s a b)⟩,
      by omega,fun z => (pa z.symm 0).symm,j,?_⟩
  intro _ _ _ _ _ _ p s a b
  have z := middle y s a b
  have := c 0
  have := rightPrices h x y p (by omega)
  omega

theorem two_near {b u s r a} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (l : r.len = a.len+2) (size : 6 ≤ a.len)
    (lo : 63*2^a.len < 32*(r.cost 0+a.cost 0+2)) (hi : r.cost 0+a.cost 0+2 < 2*2^a.len) :
    r.cost 0+a.cost 0+2 = 5*(a.cost 0+1) := by
  have z := through_used (R := Tight)
    (fun _ => ⟨Nat.le_refl _,fun _ => rfl,by omega,fun _ _ _ _ => by omega⟩)
    chainLow appLow hr ha bit
  exact z.2.2.2 ha rfl rfl l size lo hi

end FrontierResearch.Arithmetic
