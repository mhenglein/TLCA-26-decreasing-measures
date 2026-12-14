import FrontierResearch.ArithmeticBand

namespace FrontierResearch.Arithmetic

/-- A multiplier works at every type, on every input. The variable is
    used, so a further cut can add one to the factor. -/
private def Mult (n p : Nat) :=
  ∃ b : T, occurs 0 b = true ∧ (∀ i, occurs (i+1) b = false) ∧ (∀ Γ, Has Γ b (Γ 0)) ∧
    ∀ {t d}, Eval t [] d → ∃ e, Eval (inst b t) [] e ∧
      e.len = d.len+n ∧ e.cost 0+1 = p*(d.cost 0+1)

private theorem one : Mult 0 1 := by
  refine ⟨.var 0,rfl,fun i => by simp [occurs],fun _ => .var,?_⟩
  intro t d h
  exact ⟨_,h,rfl,by simp⟩

private theorem succ {n p} (h : Mult n p) : Mult (n+1) (p+1) := by
  obtain ⟨b,bit,closed,ty,ev⟩ := h
  refine ⟨.app (.lam b) (.var 0),by simp [occurs],fun i => by simp [occurs,closed],?_,?_⟩
  · intro Γ
    exact .app (.lam (ty (extend (Γ 0) Γ))) .var
  intro t d g
  obtain ⟨e,z,l,c⟩ := ev g
  have same : sub (liftSub (extend t T.var)) b = b := by
    conv => rhs; rw [← sub_id b]
    apply sub_ext
    intro i q
    cases i with
    | zero => rfl
    | succ i => simp [closed] at q
  simp only [inst,sub,same,extend]
  have r := Eval.app (Eval.cut z g)
  rw [bit] at r
  refine ⟨_,r,by simp [Tr.len]; omega,?_⟩
  simp [Tr.cost,Nat.add_mul]
  omega

private theorem mul {m p n q} (x : Mult m p) (y : Mult n q) : Mult (m+n) (p*q) := by
  obtain ⟨b,bit,closed,ty,ev⟩ := x
  obtain ⟨a,hit,shut,hy,f⟩ := y
  refine ⟨inst b a,occ_inst.mpr (.inr ⟨bit,hit⟩),?_,?_,?_⟩
  · intro i
    exact Bool.eq_false_iff.mpr (fun z => by simpa [closed,shut] using occ_inst.mp z)
  · intro Γ
    apply (ty (extend (Γ 0) Γ)).replace
    intro i
    cases i with
    | zero => exact hy Γ
    | succ => exact .var
  intro t d g
  obtain ⟨u,r,lu,cu⟩ := f g
  obtain ⟨v,e,lv,cv⟩ := ev r
  have same : sub (liftSub (extend t T.var)) b = b := by
    conv => rhs; rw [← sub_id b]
    apply sub_ext
    intro i z
    cases i with
    | zero => rfl
    | succ i => simp [closed] at z
  rw [inst,sub_inst,same]
  exact ⟨_,e,by omega,by rw [cv,cu,Nat.mul_assoc]⟩

/-- A sufficient arithmetic grammar. Its converse is not assumed. -/
inductive Product : Nat → Nat → Prop where
  | unit : Product 0 1
  | inc {n p} : Product n p → Product (n+1) (p+1)
  | mul {m p n q} : Product m p → Product n q → Product (m+n) (p*q)

private theorem model {n p} (h : Product n p) : Mult n p := by
  induction h with
  | unit => exact one
  | inc _ ih => exact succ ih
  | mul _ _ i j => exact mul i j

/-- Soundness for arbitrary lengths. P is shifted by one. -/
theorem product_sound {n w} (h : Product n (w+1)) : Spectrum.test n w = true := by
  obtain ⟨b,_,_,ty,ev⟩ := model h
  let Γ := fun _ : Nat => Ty.base
  obtain ⟨e,f,l,c⟩ := ev (Eval.var (i := 0))
  have g : Has Γ (inst b (.var 0)) .base := by
    apply (ty Γ).replace
    intro i; cases i <;> exact .var
  exact (Spectrum.test_iff Γ n w).mpr ⟨_,⟨_,_,g,f⟩,by simpa [Tr.len] using l,
    by simpa [Tr.cost] using c⟩

theorem powers (k : Nat) : Product k (2^k) := by
  induction k with
  | zero => exact .unit
  | succ k ih =>
    rw [Nat.pow_succ]
    exact ih.mul (.inc .unit)

theorem product_band {m p} (pat : Pattern m p) (hi : p ≤ 4*2^m) :
    Product (m+3) p := by
  obtain ⟨i,e⟩ := pat
  have le : i ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have three : Product 2 3 := .inc (.inc .unit)
  have q := powers (m-i)
  have f : 2^(m-i)*2^i = 2^m := by rw [← Nat.pow_add,Nat.sub_add_cancel le]
  rcases e with e|e
  · have g := ((three.mul q).inc).mul (powers i)
    rw [Nat.add_mul,Nat.mul_assoc,f,Nat.one_mul,show 2+(m-i)+1+i = m+3 by omega] at g
    exact e.symm ▸ g
  · have g := three.mul (q.inc.mul (powers i))
    rw [Nat.add_mul,f,Nat.one_mul,Nat.mul_add,show 2+(m-i+1+i) = m+3 by omega] at g
    exact e.symm ▸ g

/-- In this band, membership, the product grammar and the two shapes coincide. -/
theorem band_iff (m w : Nat) (lo : 3*2^m < w+1) (hi : w+1 ≤ 4*2^m) :
    Spectrum.test (m+3) w = true ↔ Pattern m (w+1) := by
  constructor
  · intro z
    obtain ⟨d,⟨_,_,_,e⟩,l,c⟩ := (Spectrum.test_iff (fun _ => .base) _ _).mp z
    rw [← c] at lo hi ⊢
    exact band e m l lo hi
  · exact fun pat => product_sound (product_band pat hi)

/-- Input n = m+3 and the original unshifted count w. Valid for the
    band in band_test. The comparisons include both possible bit lengths. -/
def bandTest (m w : Nat) : Bool :=
  let x := w+1 - 3*2^m
  x == 2^x.log2 || x == 3*2^(x.log2-1)

private theorem bits {x : Nat} :
    (x = 2^x.log2 ∨ x = 3*2^(x.log2-1)) ↔
    ∃ i : Nat, x = 2^i ∨ x = 3*2^i := by
  constructor
  · rintro (e|e)
    · exact ⟨_,.inl e⟩
    · exact ⟨_,.inr e⟩
  · rintro ⟨i,e⟩
    have : 1 ≤ 2^i := Nat.one_le_pow _ _ (by omega)
    rcases e with e|e
    · have eq : x.log2 = i := (Nat.log2_eq_iff (by omega)).mpr (by rw [Nat.pow_succ]; omega)
      exact .inl (by rw [eq,e])
    · have eq : x.log2 = i+1 := (Nat.log2_eq_iff (by omega)).mpr
        (by simp only [Nat.pow_succ]; omega)
      exact .inr (by rw [eq,Nat.add_sub_cancel,e])

/-- Agreement with C014, without invoking its fallback in bandTest. -/
theorem band_test (m w : Nat) (lo : 3*2^m < w+1) (hi : w+1 ≤ 4*2^m) :
    bandTest m w = Spectrum.test (m+3) w := by
  apply Bool.eq_iff_iff.mpr
  rw [band_iff m w lo hi]
  simp only [bandTest,Bool.or_eq_true,beq_iff_eq,bits,Pattern]
  exact exists_congr fun i => by omega

end FrontierResearch.Arithmetic
