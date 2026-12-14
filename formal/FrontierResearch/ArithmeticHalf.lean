import FrontierResearch.ArithmeticShape

namespace FrontierResearch.Arithmetic

private theorem cap {t s d} (h : Eval t s d) : d.cost 0+1 ≤ 2^d.len := by
  have e := (Tr.envelope h.good 0).2
  have : 1 ≤ 2^d.len := Nat.one_le_pow _ _ (by omega)
  simp [Tr.bound] at e; omega

private theorem pow {i j : Nat} (h : i ≤ j) : 2^i ≤ 2^j :=
  Nat.pow_le_pow_right (by omega) h

private theorem short {t s d} (h : Eval t s d) (l : d.len ≤ 3) :
    2^d.len ≤ 2*(d.cost 0+1) := by
  have x := (Tr.envelope h.good 0).1
  rcases (show d.len = 0 ∨ d.len = 1 ∨ d.len = 2 ∨ d.len = 3 by omega)
    with z|z|z|z <;> rw [z] at x ⊢ <;> omega

private theorem jump {d t s m p} (h : Eval t s d) (l : d.len = m+4)
    (lo : 15*2^m ≤ p) (hi : p ≤ 16*2^m) (e : p = d.cost 0+2) : False := by
  have g := h.isolated
  have := Nat.two_pow_pos m
  unfold Tr.Isolated at g
  simp only [l,Nat.pow_succ] at g
  omega

private theorem cut {b u s r a m c} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (hc : c = 15 ∨ c = 16) (l : (Tr.cut (occurs 0 b) r a).len = m+5)
    (lo : c*2^m ≤ (Tr.cut (occurs 0 b) r a).cost 0+1)
    (hi : (Tr.cut (occurs 0 b) r a).cost 0+1 ≤ 16*2^m) :
    occurs 0 b = true ∧ m+2 ≤ a.len ∧ 3*2^m ≤ a.cost 0+1 ∧ c*2^a.len ≤ 32*(a.cost 0+1) := by
  have h : 15*2^m ≤ (Tr.cut (occurs 0 b) r a).cost 0+1 := by
    rcases hc with rfl|rfl <;> omega
  have cr := cap hr
  have ca := cap ha
  have pos := Nat.two_pow_pos m
  cases bit : occurs 0 b with
  | false =>
    simp [bit,Tr.len,Tr.cost] at l h hi
    by_cases x : r.len = m+4
    · rw [show a.len = 0 by omega] at ca
      exact False.elim (jump hr x h hi (by omega))
    by_cases y : a.len = m+4
    · rw [show r.len = 0 by omega] at cr
      exact False.elim (jump ha y h hi (by omega))
    have i := pow (show r.len ≤ m+3 by omega)
    have j := pow (show a.len ≤ m+3 by omega)
    have z : 2^a.len ≤ 2^(m+2) ∨ 2^r.len ≤ 2^(m+2) := by
      by_cases k : a.len ≤ m+2
      · exact .inl (pow k)
      · exact .inr (pow (by omega))
    simp only [Nat.pow_succ] at i j z; omega
  | true =>
    simp [bit,Tr.len,Tr.cost] at l h hi lo
    have g := hr.isolated
    unfold Tr.Isolated at g
    have lr : r.len = m+4 := by omega
    simp only [lr,Nat.pow_succ] at g
    have le := (argument_le syntaxLaws.toLaws hr ha bit).1
    have bnd : m+2 ≤ a.len := by
      apply Classical.byContradiction; intro j
      have i := pow (show a.len ≤ m+1 by omega)
      rw [Nat.pow_succ] at i; omega
    refine ⟨rfl,bnd,by omega,?_⟩
    by_cases e : a.len = r.len
    · have := price_used hr ha bit e 0
      simp only [e,lr,Nat.pow_succ]
      rcases hc with rfl|rfl <;> omega
    by_cases y : a.len = m+2
    · simp only [y,Nat.pow_succ]; rcases hc with rfl|rfl <;> omega
    have z : a.len = m+3 := by omega
    have := one_step hr ha bit (by omega)
    simp only [z,Nat.pow_succ]
    rcases hc with rfl|rfl <;> omega

private def At (c : Nat) (d : Tr) := c*2^d.len ≤ 32*(d.cost 0+1)

private theorem midApp {f u d v a c} (hc : c = 15 ∨ c = 16) (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (big : At c d) : At c v ∧ At c a := by
  have weak : ∀ {t s w}, Eval t s w → w.len ≤ 3 → At c w := by
    intro t s w h l
    have := short h l
    unfold At; rcases hc with rfl|rfl <;> omega
  obtain ⟨_,_,e,g,_,cost⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
  rw [e.unique x,g.unique y] at cost
  have le := cost (v.mass+a.mass+d.mass)
  rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at le
  unfold At at big ⊢
  by_cases z : 2^d.len < 2*(d.cost 0+1)
  · have := above_app h x y z
    rcases hc with rfl|rfl <;> omega
  obtain ⟨i,j⟩ := price_app h x y
  by_cases r : d.len = v.len
  · exact ⟨by rwa [← r,← i r 0],weak y (by omega)⟩
  by_cases s : d.len = a.len
  · exact ⟨weak x (by omega),by rwa [← s,← j s 0]⟩
  by_cases l : d.len ≤ 4
  · exact ⟨weak x (by omega),weak y (by omega)⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 5 ≤ d.len by omega)
  rw [Nat.add_comm] at hm
  simp only [hm,Nat.pow_succ] at big z
  have lo : c*2^m ≤ d.cost 0+1 := by rcases hc with rfl|rfl <;> omega
  have hi : d.cost 0+1 ≤ 16*2^m := by omega
  have low : 15*2^m ≤ d.cost 0+1 := by rcases hc with rfl|rfl <;> omega
  have left : v.len ≤ m+3 := by
    by_cases f : v.len = m+4
    · exact False.elim (jump x f low hi (by have := (one_app h x y).1 (by omega); omega))
    omega
  rcases heads f with hn|⟨b,rfl⟩|⟨b,w,t,rfl⟩
  · have right : a.len ≤ m+4 := by omega
    obtain ⟨hg,p⟩ := neutral_extend (s := []) hn x y
    rw [h.unique (.app hg)] at hm hi low
    rw [(Tr.snoc_eq p a).2.2] at hm
    rw [(Tr.snoc_eq p a).2.1] at hi low
    have cv := cap x
    have ca := cap y
    by_cases e : a.len = m+4
    · have z := (Tr.envelope x.good 0).1
      rw [show v.len = 1 by omega] at cv z
      exact False.elim (jump y e low hi (by omega))
    have u := pow left
    have v' := pow (show a.len ≤ m+3 by omega)
    have z : 2^a.len ≤ 2^(m+2) ∨ 2^v.len ≤ 2^(m+2) := by
      by_cases k : a.len ≤ m+2
      · exact .inl (pow k)
      · exact .inr (pow (by omega))
    simp only [Nat.pow_succ] at u v' z
    have := Nat.two_pow_pos m
    omega
  · cases h with
    | app h =>
      cases h with
      | cut hr ha =>
        obtain ⟨_,l,_,p⟩ := cut hr ha hc hm lo hi
        rw [ha.unique y] at *
        exact ⟨weak x (by omega),p⟩
  · rw [← apps_snoc] at h
    obtain ⟨r,k,hr,hk,rfl⟩ := split_redex h
    obtain ⟨q,t',hq,ht,rfl⟩ := split_redex x
    rw [ht.unique hk] at *
    obtain ⟨bit,l',p,_⟩ := cut (eval_iff.mp hr) hk hc hm lo hi
    have ll := (argument_le syntaxLaws.toLaws (eval_iff.mp hq) hk bit).1
    simp [Tr.len,bit] at le left hm
    have same := price_used (eval_iff.mp hq) hk bit (by omega) 0
    refine ⟨?_,weak y (by omega)⟩
    have w := pow (show (Tr.cut (occurs 0 b) q k).len ≤ m+3 by simp [Tr.len,bit]; omega)
    simp only [Nat.pow_succ] at w
    simp [Tr.cost]
    rcases hc with rfl|rfl <;> omega

/-- Both boundary thresholds pass down through actual subterm occurrences. -/
theorem mid_used {b u s r a c} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (bit : occurs 0 b = true) (hc : c = 15 ∨ c = 16)
    (lo : c*2^r.len ≤ 32*(r.cost 0+1)) : c*2^a.len ≤ 32*(a.cost 0+1) :=
  through_used (R := fun x y => At c y → At c x) (fun _ => id)
    (fun f g z => f (g z)) (fun h x y => ⟨fun z => (midApp hc h x y z).1,
      fun z => (midApp hc h x y z).2⟩) hr ha bit lo

theorem half_app {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (b : 2^d.len ≤ 2*(d.cost 0+1)) :
    2^v.len ≤ 2*(v.cost 0+1) ∧ 2^a.len ≤ 2*(a.cost 0+1) := by
  have z := midApp (c := 16) (.inr rfl) h x y (by unfold At; omega)
  unfold At at z; omega

end FrontierResearch.Arithmetic
