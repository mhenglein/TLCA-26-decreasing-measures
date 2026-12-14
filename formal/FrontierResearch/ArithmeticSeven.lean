import FrontierResearch.ArithmeticHalf

namespace FrontierResearch.Arithmetic

open Bounds

-- At 7/16 a surviving subterm is short, stays at the same ratio,
-- or lies at or above half. This skips the 15/32 endpoint.
private def Safe (d : Tr) :=
  d.len ≤ 4 ∨ 2^d.len ≤ 2*(d.cost 0+1) ∨ 16*(d.cost 0+1) = 7*2^d.len

private theorem cut {b u s r a m} (hr : Eval (inst b u) s r) (ha : Eval u [] a)
    (l : (Tr.cut (occurs 0 b) r a).len = m+5)
    (c : (Tr.cut (occurs 0 b) r a).cost 0+1 = 14*2^m) :
    occurs 0 b = true ∧ m+1 ≤ a.len ∧ 2*2^m ≤ a.cost 0+1 ∧ Safe a := by
  have ca := cap ha
  have pos := Nat.two_pow_pos m
  have ir := hr.isolated
  unfold Tr.Isolated at ir
  simp [Tr.cost] at c
  cases bit : occurs 0 b with
  | false =>
    simp [bit,Tr.len] at l
    exact (split_gap (m := m) (p := r.cost 0+a.cost 0+2) hr ha
      (.inr ⟨by omega,rfl⟩) (by omega) (by omega)).elim
  | true =>
    simp [bit,Tr.len] at l
    have lr : r.len = m+4 := by omega
    simp only [lr,Nat.pow_succ] at ir
    have le := (argument_le syntaxLaws.toLaws hr ha bit).1
    have bnd : m+1 ≤ a.len := by
      by_cases j : a.len ≤ m
      · have := pow j; omega
      omega
    refine ⟨rfl,bnd,by omega,?_⟩
    by_cases e : a.len = r.len
    · have := price_used hr ha bit e 0
      right; right; simp only [e,lr,Nat.pow_succ]; omega
    by_cases y : a.len = m+3
    · have := one_step hr ha bit (by omega)
      right; left; simp only [y,Nat.pow_succ]; omega
    have q := pow (show a.len ≤ m+2 by omega)
    simp only [Nat.pow_succ] at q; exact .inr (.inl (by omega))

private theorem safeApp {f u d v a} (h : Eval (.app f u) [] d)
    (x : Eval f [] v) (y : Eval u [] a) (z : Safe d) : Safe v ∧ Safe a := by
  obtain ⟨_,_,e,g,_,cost⟩ := (inverse_pair syntaxLaws.toLaws _).1 h
  rw [e.unique x,g.unique y] at cost
  have le := cost (v.mass+a.mass+d.mass)
  rw [v.stable (by omega),a.stable (by omega),d.stable (by omega)] at le
  by_cases short : d.len ≤ 4
  · exact ⟨.inl (by omega),.inl (by omega)⟩
  rcases z with s|big|ratio
  · contradiction
  · have b := half_app h x y big
    exact ⟨.inr (.inl b.1),.inr (.inl b.2)⟩
  obtain ⟨i,j⟩ := price_app h x y
  by_cases r : d.len = v.len
  · rw [r,i r 0] at ratio
    exact ⟨.inr (.inr ratio),.inl (by omega)⟩
  by_cases s : d.len = a.len
  · rw [s,j s 0] at ratio
    exact ⟨.inl (by omega),.inr (.inr ratio)⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 5 ≤ d.len by omega)
  rw [Nat.add_comm] at hm
  simp only [hm,Nat.pow_succ] at ratio
  have pos := Nat.two_pow_pos m
  have left : v.len ≤ m+3 := by
    by_cases e : v.len = m+4
    · have g := x.isolated
      have q := (one_app h x y).1 (by omega)
      simp only [Tr.Isolated,e,Nat.pow_succ] at g; omega
    omega
  rcases heads f with hn|⟨b,rfl⟩|⟨b,w,t,rfl⟩
  · obtain ⟨hg,p⟩ := neutral_extend (s := []) hn x y
    rw [h.unique (.app hg),(Tr.snoc_eq p a).2.2] at hm r s
    rw [h.unique (.app hg),(Tr.snoc_eq p a).2.1] at ratio
    exact (split_gap (m := m) (p := v.cost 0+a.cost 0+1) x y
      (.inl ⟨hm,by omega,by omega,rfl⟩) (by omega) (by omega)).elim
  · cases h with
    | app h =>
      cases h with
      | cut hr ha =>
        obtain ⟨_,l,_,p⟩ := cut hr ha hm (by omega)
        rw [ha.unique y] at *
        exact ⟨.inl (by omega),p⟩
  · rw [← apps_snoc] at h
    obtain ⟨r,k,hr,hk,rfl⟩ := split_redex h
    obtain ⟨q,t',hq,ht,rfl⟩ := split_redex x
    rw [ht.unique hk] at *
    obtain ⟨bit,l,p,_⟩ := cut (eval_iff.mp hr) hk hm (by omega)
    have ll := argument_le syntaxLaws.toLaws (eval_iff.mp hq) hk bit
    have cl := ll.2 0
    have w := pow left
    simp only [Nat.pow_succ] at w
    have := ll.1
    simp [Tr.len,bit] at le hm
    refine ⟨.inr (.inl ?_),.inl (by omega)⟩
    simp [Tr.cost]; omega

theorem seven_used {b u s r a} (hr : Eval (inst b u) s r)
    (ha : Eval u [] a) (bit : occurs 0 b = true)
    (h : 16*(r.cost 0+1) = 7*2^r.len) :
    a.len ≤ 4 ∨ 2^a.len ≤ 2*(a.cost 0+1) ∨ 16*(a.cost 0+1) = 7*2^a.len :=
  through_used (R := fun x y => Safe y → Safe x) (fun _ => id)
    (fun f g z => f (g z)) (fun e x y => ⟨fun z => (safeApp e x y z).1,
      fun z => (safeApp e x y z).2⟩) hr ha bit (.inr (.inr h))

end FrontierResearch.Arithmetic
