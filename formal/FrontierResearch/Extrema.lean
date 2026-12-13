import FrontierResearch.Basis
import FrontierResearch.Observation
import FrontierResearch.Envelope

namespace FrontierResearch

theorem Eval.good {t s d} (h : Eval t s d) : d.Good := by
  induction h with
  | var => trivial
  | cons _ _ ia id => exact ⟨ia,id⟩
  | lam _ ib => exact ib
  | app _ it => exact it
  | cut hr ha ir ia =>
    exact ⟨ir,ia,fun hb => (argument_le syntaxLaws.toLaws hr ha hb).1⟩

namespace Tr

def Tight : Tr → Prop
  | .zero => True
  | .pair x y => x.Tight ∧ y.Tight
  | .cut used r a => r.Tight ∧ a.Tight ∧ (used = true → a.len = 0)

def Peak : Tr → Prop
  | .zero => True
  | .pair x y => x.Peak ∧ y.Peak ∧ (x.len = 0 ∨ y.len = 0)
  | .cut true r a => r.Peak ∧ a.Peak ∧ a.len = r.len
  | .cut false r a => r.len = 0 ∧ a.len = 0

theorem tight_iff (d : Tr) (h : d.Good) : d.cost 0 = d.len ↔ d.Tight := by
  induction d with
  | zero => simp [cost,len,Tight]
  | pair a b ia ib =>
    have ha := envelope h.1 0
    have hb := envelope h.2 0
    rw [Tight,← ia h.1,← ib h.2,cost,len]
    omega
  | cut used r a ir ia =>
    obtain ⟨hr,ha,_⟩ := h
    have rr := envelope hr 0
    have aa := envelope ha 0
    rw [Tight,← ir hr,← ia ha]
    cases used <;> simp [cost,len] <;> omega

private theorem cap {d : Tr} (h : d.Good) : d.cost 0 + 1 ≤ 2^d.len := by
  have m := (envelope h 0).2
  have z : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [bound] at m
  omega

private theorem pow_gt {n m : Nat} (h : n < m) : 2^n < 2^m := by
  have a : 2^(n+1) ≤ 2^m := Nat.pow_le_pow_right (by omega) h
  have b : 1 ≤ 2^n := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_succ] at a
  omega

private theorem sum_lt {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    2^n + 2^m ≤ 2^(n+m) := by
  have a : 2^(n+1) ≤ 2^(n+m) := Nat.pow_le_pow_right (by omega) (by omega)
  have b : 2^(m+1) ≤ 2^(n+m) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_succ] at a b
  omega

theorem peak_iff (d : Tr) (h : d.Good) : d.cost 0 + 1 = 2^d.len ↔ d.Peak := by
  induction d with
  | zero => simp [cost,len,Peak]
  | pair a b ia ib =>
    have ha := cap h.1
    have hb := cap h.2
    rw [Peak,← ia h.1,← ib h.2,cost,len]
    by_cases ah : a.len = 0
    · rw [ah] at ha ⊢; simp; omega
    by_cases bh : b.len = 0
    · rw [bh] at hb ⊢; simp; omega
    have m := sum_lt (n := a.len) (m := b.len) (by omega) (by omega)
    omega
  | cut used r a ir ia =>
    obtain ⟨hr,ha,hu⟩ := h
    have rr := cap hr
    have aa := cap ha
    cases used with
    | true =>
      have le := hu rfl
      rw [Peak,← ir hr,← ia ha]
      simp [cost,len]
      rw [show 1 + r.len = r.len+1 by omega,Nat.pow_succ]
      by_cases eq : a.len = r.len
      · rw [eq] at aa ⊢; omega
      have := pow_gt (n := a.len) (m := r.len) (by omega)
      omega
    | false =>
      simp [Peak,cost,len]
      rw [show 1 + r.len + a.len = (r.len+a.len)+1 by omega,Nat.pow_succ]
      have h1 : 2^a.len ≤ 2^(r.len+a.len) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2^r.len ≤ 2^(r.len+a.len) := Nat.pow_le_pow_right (by omega) (by omega)
      by_cases er : r.len = 0
      · by_cases ea : a.len = 0
        · simp [er,ea] at rr aa ⊢; omega
        have := pow_gt (n := r.len) (m := r.len+a.len) (by omega)
        omega
      have := pow_gt (n := a.len) (m := r.len+a.len) (by omega)
      omega

end Tr

theorem typed_hierarchy {Γ t A} (ht : Has Γ t A) :
    ∃ d, Eval t [] d ∧ Longest t d.len ∧
      (∀ u, Beta t u → ∃ e, Eval u [] e ∧ ∀ k, e.cost k < d.cost k) ∧
      (∀ k, d.len ≤ d.cost k ∧ d.cost k ≤ Tr.bound k d.len) ∧
      (d.cost 0 = d.len ↔ d.Tight) ∧ (d.cost 0 + 1 = 2^d.len ↔ d.Peak) := by
  obtain ⟨d,hd⟩ := total ht
  refine ⟨d,hd,hd.longest syntaxLaws,?_,Tr.envelope hd.good,d.tight_iff hd.good,d.peak_iff hd.good⟩
  intro u g
  obtain ⟨w,hw,_,p⟩ := hd.descend syntaxLaws g
  exact ⟨w,hw,p⟩

theorem optimal (k) : Ranking k (Tr.cost 0) ∧
    ∀ f, Ranking k f → ∀ t d, Eval t [] d → d.cost k ≤ f (d.view k) :=
  ⟨counted_ranks syntaxLaws k,fun _ r _ _ h => pointwise_min syntaxLaws r h⟩

theorem sharp (n k) :
    Has arity (ids n) .base ∧ Longest (ids n) n ∧
    Eval (ids n) [] (towerTrace n) ∧ (towerTrace n).cost k = Tr.bound k n ∧
    ∀ f, Ranking k f → Tr.bound k n ≤ f ((towerTrace n).view k) := by
  obtain ⟨ht,h,l,_⟩ := identity_family n
  refine ⟨ht,by simpa only [l] using h.longest syntaxLaws,h,identity_price k n,?_⟩
  intro f g
  exact Nat.le_trans (Nat.le_of_eq (identity_price k n).symm) (pointwise_min syntaxLaws g h)

end FrontierResearch
