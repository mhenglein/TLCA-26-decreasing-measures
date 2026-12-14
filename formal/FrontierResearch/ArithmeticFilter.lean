import FrontierResearch.ArithmeticBelow

namespace FrontierResearch.Arithmetic

/-- A fixed number of arithmetic tests. None defers to the original
    algorithm and makes no mathematical claim. -/
def filter? (n w : Nat) : Option Bool :=
  match quick n w with
  | some b => some b
  | none =>
    if w < initial n then some true
    else if w+1 = 2^(n-2) then some true
    else if 2^(n-2) ≤ w then some (quarterTest (n-2) w)
    else if 63*2^n ≤ 256*(w+1) then
      some (256*(w+1) == 63*2^n || 1024*(w+1) == 255*2^n)
    else none

theorem filter_sound {n w v} (h : filter? n w = some v) : Spectrum.test n w = v := by
  unfold filter? at h
  cases g : quick n w with
  | some b => rw [g] at h; exact (quick_sound g).trans (Option.some.inj h)
  | none =>
    obtain ⟨s,l,_,u⟩ := residual g
    rw [g] at h
    dsimp only at h
    split at h
    · rename_i k
      exact ((attains_iff n w).mp (interval s (by omega) k)).trans (Option.some.inj h)
    split at h
    · rename_i k
      have a : Product n (w+1) := k.symm ▸ endpoint (n := n) (by omega)
      exact (product_sound a).trans (Option.some.inj h)
    split at h
    · have e : 2^(n-2) = 4*2^(n-4) := by
        rw [show n-2=n-4+2 by omega,Nat.pow_succ,Nat.pow_succ]; omega
      have z := quarter_test (n-2) w (by omega) (by omega) (by omega)
      rw [show n-2+2=n by omega] at z
      exact z.symm.trans (Option.some.inj h)
    split at h
    · rename_i low
      have eq : 2^n = 4*2^(n-2) := by
        conv => lhs; rw [show n=n-2+2 by omega,Nat.pow_succ,Nat.pow_succ]
        omega
      refine Eq.trans ?_ (Option.some.inj h)
      apply Bool.eq_iff_iff.mpr
      rw [below_iff n w low (by omega),Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
    contradiction

/-- A precise upper bound on the remaining work, in W coordinates. -/
theorem undecided {n w} (h : filter? n w = none) :
    10 ≤ n ∧ initial n ≤ w ∧ 256*(w+1) < 63*2^n := by
  unfold filter? at h
  cases g : quick n w with
  | some b => rw [g] at h; contradiction
  | none =>
    have s := (residual g).1
    rw [g] at h
    dsimp only at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    by_cases y : n = 8
    · subst n; have : initial 8 = 70 := rfl; omega
    by_cases y : n = 9
    · subst n; have : initial 9 = 126 := rfl; omega
    omega

/-- Include equality at one quarter. Below length five this boundary
    falls outside the envelope. -/
theorem product_closed (n w : Nat) (lo : 2^n ≤ 4*(w+1)) :
    Spectrum.test n w = true ↔ Product n (w+1) := by
  by_cases a : 2^n < 4*(w+1)
  · exact product_iff _ _ a
  refine ⟨?_,product_sound⟩
  intro yes
  obtain ⟨d,⟨_,_,_,e⟩,l,c⟩ := (Spectrum.test_iff (fun _ => .base) _ _).mp yes
  have := (Tr.envelope e.good 0).1
  have size : 5 ≤ n := by
    by_cases s : n < 5
    · rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega with
        rfl|rfl|rfl|rfl|rfl <;> omega
    omega
  have eq : 2^n = 4*2^(n-2) := by
    conv => lhs; rw [show n=n-2+2 by omega,Nat.pow_succ,Nat.pow_succ]
    omega
  rw [show w+1=2^(n-2) by omega]
  exact endpoint size

/-- Exact increment and multiplication criterion, including both
    accessible ratios in the narrow band below one quarter. -/
theorem product_region (n w : Nat) (lo : 63*2^n ≤ 256*(w+1)) :
    Spectrum.test n w = true ↔ Product n (w+1) := by
  by_cases h : 2^n ≤ 4*(w+1)
  · exact product_closed n w h
  exact ⟨fun y => below_build (below_product y lo (by omega)),product_sound⟩

/-- An infinite family of negative answers outside the earlier gap. -/
theorem scaled_gap (k : Nat) : filter? (k+6) (29*2^k-1) = some false := by
  have p := Nat.two_pow_pos k
  cases h : filter? (k+6) (29*2^k-1) with
  | none =>
    have u := (undecided h).2.2
    simp only [Nat.pow_succ] at u
    omega
  | some b =>
    cases b with
    | false => rfl
    | true =>
      have f := filter_sound h
      have l : 3*2^(k+3) < 29*2^k-1+1 := by simp only [Nat.pow_succ]; omega
      have u : 29*2^k-1+1 ≤ 4*2^(k+3) := by simp only [Nat.pow_succ]; omega
      obtain ⟨i,e⟩ := (band_iff (k+3) _ l u).mp f
      simp only [Nat.pow_succ] at e
      have le : ∀ x y : Nat, x ≤ y → 2^x ≤ 2^y :=
        fun _ _ t => Nat.pow_le_pow_right (by decide) t
      by_cases s : i ≤ k
      · have := le _ _ s; omega
      by_cases y : i = k+1
      · rw [y,Nat.pow_succ] at e; omega
      by_cases z : i = k+2
      · rw [z,Nat.pow_succ,Nat.pow_succ] at e; omega
      have := le (k+3) i (by omega)
      simp only [Nat.pow_succ] at this; omega

/-- Exact decider with the arithmetic tests first. The fallback is lazy. -/
def test (n w : Nat) : Bool :=
  match filter? n w with
  | some v => v
  | none => Spectrum.test n w

theorem test_eq (n w : Nat) : test n w = Spectrum.test n w := by
  unfold test
  cases h : filter? n w with
  | none => rfl
  | some v => exact (filter_sound h).symm

/-- Compute a row with exactly the same order and entries as C014. -/
def row (n : Nat) :=
  (List.range (2^n)).filter (fun w => decide (n ≤ w) && test n w)

theorem row_eq (n : Nat) : row n = Spectrum.spectrum n := by
  simp only [row,Spectrum.spectrum,test_eq]

theorem closed_iff (n w : Nat) :
    test n w = true ↔ ∃ t A, (∀ Γ, Has Γ t A) ∧ (∀ i, occurs i t = false) ∧
      Longest t n ∧ Wrappers.WValue t w := by
  rw [test_eq,Spectrum.closed_pair_iff]

theorem six : Spectrum.spectrum 6 =
    [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,29,31,32,33,35,39,47,63] := by
  rw [← row_eq]
  decide

theorem seven : Spectrum.spectrum 7 =
    [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,
     35,36,37,38,39,40,41,43,44,47,48,49,50,51,53,55,59,63,64,65,67,71,79,95,127] := by
  rw [← row_eq]
  decide

theorem eight : Spectrum.spectrum 8 =
    [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,
     30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,
     52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,71,72,73,74,
     75,77,79,80,81,83,84,87,89,95,96,97,98,99,101,103,107,111,119,127,128,129,
     131,135,143,159,191,255] := by
  rw [← row_eq]
  decide

set_option maxRecDepth 4096 in
theorem nine : Spectrum.spectrum 9 = List.range' 9 117 ++
    [127,128,129,130,131,132,133,134,135,136,137,139,143,144,145,146,
     147,149,151,152,155,159,160,161,163,164,167,169,175,179,191,192,
     193,194,195,197,199,203,207,215,223,239,255,256,257,259,263,271,
     287,319,383,511] := by
  rw [← row_eq]
  decide

end FrontierResearch.Arithmetic
