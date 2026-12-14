import FrontierResearch.ArithmeticHalf

open FrontierResearch FrontierResearch.Arithmetic FrontierResearch.Arithmetic.Bounds

-- Equality under the general budget, including k = 0 and k = m.
example (m k : Nat) (hk : k ≤ m) :
    ∃ d e : Tr, d.Good ∧ e.Good ∧ d.len ≤ m ∧ e.len ≤ m ∧ d.len+e.len = m+k ∧
      (d.cost 0+1)+(e.cost 0+1) = 2^m+2^k := by
  obtain ⟨_,h,l,c⟩ := identity_family m
  obtain ⟨_,g,r,b⟩ := identity_family k
  exact ⟨_,_,h.good,g.good,by omega,by omega,by omega,by omega⟩

-- The two short-child ceilings are attained, with neither child of length m+1.
example (m : Nat) (hm : 2 ≤ m) :
    ∃ d e : Tr, d.Good ∧ e.Good ∧ d.len ≤ m ∧ e.len ≤ m ∧ Split m (2^m+3) d e := by
  obtain ⟨_,h,l,c⟩ := identity_family m
  obtain ⟨_,g,r,b⟩ := identity_family 2
  exact ⟨_,_,h.good,g.good,by omega,by omega,.inl ⟨by omega,by omega,by omega,by omega⟩⟩

example (m : Nat) (hm : 1 ≤ m) :
    ∃ d e : Tr, d.Good ∧ e.Good ∧ d.len ≤ m ∧ e.len ≤ m ∧ Split m (2^m+2) d e := by
  obtain ⟨_,h,l,c⟩ := identity_family m
  obtain ⟨_,g,r,b⟩ := identity_family 1
  exact ⟨_,_,h.good,g.good,by omega,by omega,.inr ⟨by omega,by omega⟩⟩

-- At m = 0 the only nontrivial neutral split has lengths 1 and 1.
example : Split 0 3 (towerTrace 1) (towerTrace 1) := by
  exact .inl ⟨rfl,by decide,by decide,rfl⟩

-- A zero neutral child would allow an unchanged maximum at length m+2.
example : ¬ Split 1 8 (towerTrace 3) .zero := by
  simp [Split,towerTrace,Tr.len,Tr.cost]

-- Every price allowed by split_above occurs in a typed neutral application.
-- For length m+3 take exponent m or m+1 to hit 3·2^m+1 or 4·2^m+1.
example (m i : Nat) (hi : i ≤ m) :
    ∃ d e, Split m (2^m+2^i+1) d e ∧ Profiles.Real arity (.pair d e) := by
  obtain ⟨d,⟨t,A,ht,h⟩,l,c⟩ := Upper.witness arity m i hi
  obtain ⟨hu,g,_,_⟩ := identity_family 1
  let X := Ty.arr A (.arr .base .base)
  have f : Has (extend X arity) (.var 0) X := .var
  refine ⟨d,.pair (towerTrace 1) .zero,.inl ⟨?_,by omega,by decide,?_⟩,
    _,_,.lam (.app (.app f (ht.weaken X)) (hu.weaken X)),
    .lam (.app (.app (.cons (h.renaming Nat.succ) (.cons (g.renaming Nat.succ) .var))))⟩
  · change d.len+1 = m+2
    omega
  · change 2^m+2^i+1 = d.cost 0+1+1
    omega

-- The strict lower bound of split_above matters. A neutral split at
-- length five can give P = 2^3+1, with child prices 6 and 4.
example : ∃ d t, Eval t [] d ∧ Split 3 9 d (towerTrace 2) ∧
    ¬ ∃ i : Nat, i ≤ 3 ∧ 9 = 2^3+2^i+1 := by
  obtain ⟨d,⟨t,_,_,h⟩,l,c⟩ := Upper.witness (fun _ => .base) 2 1 (by decide)
  obtain ⟨_,_,r,b⟩ := identity_family 2
  refine ⟨d,t,h,.inl ⟨by omega,by omega,by omega,by omega⟩,?_⟩
  rintro ⟨i,_,eq⟩
  have := Nat.two_pow_pos i
  omega

-- Good alone would give a false interval exclusion. A used cut adds
-- shifted prices 8 and 5 at equal child lengths, impossible for Eval.
example : ∃ d : Tr, d.Good ∧ Split 3 14 d .zero ∧ ¬ ∃ t s, Eval t s d := by
  let d := Tr.cut true (towerTrace 3) (.cut true (towerTrace 2) .zero)
  have parts : Split 3 14 d .zero := .inr ⟨rfl,rfl⟩
  refine ⟨d,by simp [d,towerTrace,Tr.Good,Tr.len],parts,?_⟩
  rintro ⟨t,s,h⟩
  exact split_gap (m := 0) h (Eval.var (i := 0)) parts (by decide) (by decide)
