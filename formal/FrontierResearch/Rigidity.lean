import FrontierResearch.Extrema

namespace FrontierResearch

private theorem no_cost {d : Tr} (h : d.Good) (e : d.len = 0) (k) : d.cost k = 0 := by
  have := (Tr.envelope h k).2
  simpa [Tr.bound,e] using this

private theorem peel_len {t u d v a} (h : Eval (.app t u) [] d)
    (hf : Eval t [] v) (ha : Eval u [] a) : v.len + a.len ≤ d.len := by
  obtain ⟨_,_,q,g,_,c⟩ := (inverse_pair syntaxLaws.toLaws d).1 h
  rw [q.unique hf,g.unique ha] at c
  have z := c (v.mass+a.mass+d.mass)
  rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at z
  exact z

private theorem new_cut {b u v a r} (hb : Eval b [] v) (hu : Eval u [] a)
    (hr : Eval (inst b u) [] r) :
    v.len + a.len < (Tr.cut (occurs 0 b) r a).len := by
  obtain ⟨_,q,_,c,bonus⟩ := (inverse_pair syntaxLaws.toLaws r).2
    (t := b) (σ := extend u T.var) hr
  rw [q.unique hb] at c bonus
  cases hx : occurs 0 b with
  | true =>
    have z := bonus hx hu (v.mass+a.mass+r.mass)
    rw [v.stable (by omega),a.stable (by omega),r.stable (by omega)] at z
    simp [Tr.len]; omega
  | false =>
    have z := c (v.mass+r.mass)
    rw [v.stable (by omega),r.stable (by omega)] at z
    simp [Tr.len]; omega

/-- If all steps fit in one immediate subterm, its entire schedule of
    prices is preserved. No typing premise is needed beyond finite traces. -/
theorem price_app {d : Tr} {f u p a} (h : Eval (.app f u) [] d)
    (hf : Eval f [] p) (hu : Eval u [] a) :
    (d.len = p.len → ∀ k, d.cost k = p.cost k) ∧
    (d.len = a.len → ∀ k, d.cost k = a.cost k) := by
  have aux : ∀ n, ∀ {d f u p a}, Tr.mass d = n → Eval (.app f u) [] d →
      Eval f [] p → Eval u [] a →
      (d.len = p.len → ∀ k, d.cost k = p.cost k) ∧
      (d.len = a.len → ∀ k, d.cost k = a.cost k) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro d f u p a en g gf gu
      have le := peel_len g gf gu
      rcases heads f with hn | ⟨b,rfl⟩ | ⟨b,v,s,rfl⟩
      · obtain ⟨hg,plain⟩ := neutral_extend (s := []) hn gf gu
        have eq := g.unique (.app hg)
        have add := (Tr.snoc_eq plain a).2.1
        constructor
        · intro l k
          rw [eq,add,no_cost gu.good (by omega)]; omega
        · intro l k
          rw [eq,add,no_cost gf.good (by omega)]; omega
      · cases gf with
        | lam hbody =>
          cases g with
          | app gx =>
            cases gx with
            | cut hr ha =>
              rw [ha.unique gu] at *
              have := new_cut hbody gu hr
              constructor <;> intro e <;> omega
      · rw [← apps_snoc] at g
        obtain ⟨r,c,hr,hc,rfl⟩ := split_redex g
        obtain ⟨w,x,hw,hx,rfl⟩ := split_redex gf
        rw [hx.unique hc] at *
        rw [apps_snoc] at hr
        have lt : r.mass < n := by simp [Tr.mass] at en; omega
        have fr := (ih _ lt rfl hr hw gu).1
        simp only [Tr.len,Tr.cost] at le ⊢
        constructor
        · intro eq k
          rw [fr (by omega)]
        · intro eq; omega
  exact aux _ rfl h hf hu

/-- A substituted occurrence that accounts for the entire path length
    also accounts for every cost, even below lambdas. -/
theorem price_sub {b σ d a i} (h : Eval (sub σ b) [] d) (hu : Eval (σ i) [] a)
    (occ : occurs i b = true) :
    a.len ≤ d.len ∧ (a.len = d.len → ∀ k, a.cost k = d.cost k) := by
  induction b generalizing σ i d with
  | var j =>
    have : i = j := by simpa [occurs] using occ
    subst j
    rw [hu.unique h]
    exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  | lam b ih =>
    cases h with
    | lam g => exact ih (i := i+1) g (hu.renaming Nat.succ) occ
  | app f u il ir =>
    obtain ⟨_,_,hf,hv,_,_⟩ := (inverse_pair syntaxLaws.toLaws d).1 h
    have le := peel_len h hf hv
    have eq := price_app h hf hv
    rcases Bool.or_eq_true_iff.mp occ with hl | hr
    · obtain ⟨l,q⟩ := il hf hu hl
      exact ⟨by omega,fun e k => (q (by omega) k).trans (eq.1 (by omega) k).symm⟩
    · obtain ⟨l,q⟩ := ir hv hu hr
      exact ⟨by omega,fun e k => (q (by omega) k).trans (eq.2 (by omega) k).symm⟩

theorem price_used {b u s r a} (h : Eval (inst b u) s r) (ha : Eval u [] a)
    (occ : occurs 0 b = true) (e : a.len = r.len) : ∀ k, a.cost k = r.cost k := by
  have aux : ∀ (s : List T) {t d}, Eval t s d →
      ∃ p, Eval t [] p ∧ p.len ≤ d.len ∧ (p.len = d.len → ∀ k, p.cost k = d.cost k) := by
    intro l
    induction l with
    | nil => exact fun g => ⟨_,g,Nat.le_refl _,fun _ _ => rfl⟩
    | cons x l ih =>
      intro t d g
      obtain ⟨_,q,lw,qw⟩ := ih (t := .app t x) (.app g)
      obtain ⟨_,_,ht,hx,_,_⟩ := (inverse_pair syntaxLaws.toLaws _).1 q
      have le := peel_len q ht hx
      have eq := (price_app q ht hx).1
      exact ⟨_,ht,by omega,fun m k => (eq (by omega) k).symm.trans (qw (by omega) k)⟩
  obtain ⟨_,p,l,q⟩ := aux s h
  obtain ⟨l',q'⟩ := price_sub (i := 0) (σ := extend u T.var) p ha occ
  exact fun k => (q' (by omega) k).trans (q (by omega) k)

private theorem cap' {d : Tr} (h : d.Good) : d.cost 0 + 1 ≤ 2^d.len := by
  have m := (Tr.envelope h 0).2
  have z : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at m; omega

private theorem two_add (n m : Nat) : 2^n+2^m ≤ 2^(n+m)+1 := by
  have hn : 1 ≤ 2^n := Nat.one_le_pow _ _ (by omega)
  have hm : 1 ≤ 2^m := Nat.one_le_pow _ _ (by omega)
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.pow_add,hx,hy,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]; omega

private theorem pair_bound {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    4 * (2^n+2^m) ≤ 3 * 2^(n+m) + 4 := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      have := two_add n m
      have hp : 1 ≤ 2^(n+m) := Nat.one_le_pow _ _ (by omega)
      rw [show n+1+(m+1)=n+m+1+1 by omega]
      simp only [Nat.pow_succ]; omega

def Tr.Isolated (d : Tr) :=
  d.cost 0 + 1 = 2^d.len ∨ 4*(d.cost 0+1) ≤ 3*2^d.len

/-- A realizable trace either attains the maximum or loses at least a
    quarter of the shifted maximum. The abstract Good property alone
    does not force this gap. -/
theorem Eval.isolated {t s d} (h : Eval t s d) : d.Isolated := by
  induction h with
  | var => exact .inl rfl
  | lam _ ih | app _ ih => exact ih
  | @cons i u s a d ha hd ia id =>
    have ca := cap' ha.good
    have cd := cap' hd.good
    simp only [Tr.Isolated,Tr.cost,Tr.len] at *
    by_cases az : a.len = 0
    · rw [az] at ca ⊢; simp at ca ⊢; omega
    by_cases dz : d.len = 0
    · rw [dz] at cd ⊢; simp at cd ⊢; omega
    have := pair_bound (n := a.len) (m := d.len) (by omega) (by omega)
    exact .inr (by omega)
  | @cut b u s r a hr ha ir _ =>
    have ca := cap' ha.good
    have cr := cap' hr.good
    cases occ : occurs 0 b with
    | false =>
      simp only [Tr.Isolated,Tr.cost,Tr.len]
      simp
      rw [show 1 + r.len + a.len = r.len+a.len+1 by omega, Nat.pow_succ]
      by_cases z : r.len+a.len = 0
      · rw [show r.len = 0 by omega] at cr
        rw [show a.len = 0 by omega] at ca
        rw [z]; simp at cr ca ⊢; omega
      have le : 2^1 ≤ 2^(r.len+a.len) := Nat.pow_le_pow_right (by omega) (by omega)
      have := two_add r.len a.len
      omega
    | true =>
      have le := (argument_le syntaxLaws.toLaws hr ha occ).1
      simp [Tr.Isolated,Tr.cost,Tr.len] at ir ⊢
      rw [show 1 + r.len = r.len+1 by omega,Nat.pow_succ]
      by_cases eq : a.len = r.len
      · have := price_used hr ha occ eq 0
        omega
      · have p : 2^(a.len+1) ≤ 2^r.len := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at p
        omega

def runner (m : Nat) : T := .app (.lam (.app (.lam (.var 0)) (.var 0))) (ids m)

/-- Every length m+2 has a second-largest price, attained at order one. -/
theorem runner_price (m : Nat) :
    Has arity (runner m) .base ∧ Longest (runner m) (m+2) ∧
    ∃ d, Eval (runner m) [] d ∧ d.cost 0 + 1 = 3*2^m := by
  obtain ⟨ht,he,el,ec⟩ := identity_family m
  have h : Eval (runner m) [] (.cut true (towerTrace (m+1)) (towerTrace m)) :=
    .app (.cut he.keep he)
  have hl := h.longest syntaxLaws
  have hp := (identity_family (m+1)).2.2.2
  have hh : Has (extend .base arity) (.var 0) .base := .var
  refine ⟨.app (.lam hh.keep) ht,?_,_,h,?_⟩
  · rw [show (Tr.cut true (towerTrace (m+1)) (towerTrace m)).len = m+2 by
      simp [Tr.len,(identity_family (m+1)).2.2.1]; omega] at hl
    exact hl
  · rw [Nat.pow_succ] at hp
    simp only [Tr.cost]
    simp
    omega

end FrontierResearch
