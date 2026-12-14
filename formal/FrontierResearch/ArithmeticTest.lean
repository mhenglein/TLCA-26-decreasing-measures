import FrontierResearch.ArithmeticDense
import FrontierResearch.ArithmeticFive

namespace FrontierResearch.Arithmetic

private theorem out {n w} (h : w < n ∨ 2^n ≤ w) : Spectrum.test n w = false := by
  rw [Spectrum.test,if_pos h]

private theorem upper {n w} (pos : 0 < n) (lo : 2^(n-1) ≤ w) (hi : w < 2^n) :
    ((w+1-2^(n-1)) == 2^(w+1-2^(n-1)).log2) = Spectrum.test n w := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ] at hi
    simp only [Nat.add_sub_cancel] at lo ⊢
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,Spectrum.test_iff (fun _ => .base)]
    constructor
    · intro z
      have h : (w+1-2^k).log2 ≤ k :=
        (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      obtain ⟨d,g,l,c⟩ := Upper.witness (fun _ => .base) k _ h
      exact ⟨d,g,l,by omega⟩
    · rintro ⟨_,⟨_,_,_,e⟩,l,c⟩
      obtain ⟨i,_,hz⟩ := Upper.band e k l (by omega)
      have : w+1-2^k = 2^i := by omega
      have eq : (w+1-2^k).log2 = i := (Nat.log2_eq_iff (by omega)).mpr
        (by rw [Nat.pow_succ]; omega)
      rw [eq,this]

/-- A syntax-free filter. None defers the query and makes no claim. -/
def quick (n w : Nat) : Option Bool :=
  if w < n then some false
  else if (w+1).log2 ≤ n/2 then some true
  else if w < first n then some true
  else if 2^n ≤ w then some false
  else if 0 < n ∧ 2^(n-1) ≤ w then
    let x := w+1-2^(n-1)
    some (x == 2^x.log2)
  else if 3 ≤ n ∧ 3*2^(n-3) ≤ w then some (bandTest (n-3) w)
  else if 4 ≤ n ∧ 5*2^(n-4) ≤ w then some (fiveTest (n-4) w)
  else none

/-- Every arithmetic answer agrees with C014. -/
theorem quick_sound {n w v} (h : quick n w = some v) : Spectrum.test n w = v := by
  unfold quick at h
  split at h
  · rename_i x
    exact (out (.inl x)).trans (Option.some.inj h)
  split at h
  · rename_i x
    exact (product_sound (binary (by omega) x)).trans (Option.some.inj h)
  split at h
  · rename_i x
    exact (product_sound (dense (by omega) x)).trans (Option.some.inj h)
  split at h
  · rename_i x
    exact (out (.inr x)).trans (Option.some.inj h)
  split at h
  · rename_i x
    exact (upper x.1 x.2 (by omega)).symm.trans (Option.some.inj h)
  split at h
  · rename_i x
    have e : 2^(n-1) = 4*2^(n-3) := by
      rw [show n-1 = n-3+2 by omega,Nat.pow_succ,Nat.pow_succ]; omega
    have z := band_test (n-3) w (by omega) (by omega)
    rw [show n-3+3 = n by omega] at z
    exact z.symm.trans (Option.some.inj h)
  split at h
  · rename_i x
    have e : 3*2^(n-3) = 6*2^(n-4) := by
      rw [show n-3 = n-4+1 by omega,Nat.pow_succ]; omega
    have z := five_test (n-4) w (by omega) (by omega)
    rw [show n-4+4 = n by omega] at z
    exact z.symm.trans (Option.some.inj h)
  contradiction

/-- Outside this strip no fallback can be requested. -/
theorem residual {n w} (h : quick n w = none) :
    8 ≤ n ∧ n ≤ w ∧ first n ≤ w ∧ w < 5*2^(n-4) := by
  unfold quick at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  have b : 8 ≤ n := by
    by_cases a : n < 8
    · have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [first] at * <;> omega
    · omega
  omega

end FrontierResearch.Arithmetic
