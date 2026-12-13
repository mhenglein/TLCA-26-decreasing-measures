import FrontierResearch.Amplify

namespace FrontierResearch.Probe

def nodes : T → Nat
  | .var _ => 1
  | .lam b => nodes b + 1
  | .app t u => nodes t + nodes u + 1

theorem nodes_ren (ρ t) : nodes (ren ρ t) = nodes t := by
  induction t generalizing ρ <;> simp_all [nodes,ren]

theorem nodes_sub {s : Nat} (hs : 1 ≤ s) {σ} (h : ∀ i, nodes (σ i) ≤ s) (t : T) :
    nodes (sub σ t) ≤ s * nodes t := by
  induction t generalizing σ with
  | var i => simpa [sub,nodes] using h i
  | lam b ib =>
    have f : ∀ i, nodes (liftSub σ i) ≤ s := by
      intro i; cases i with
      | zero => exact hs
      | succ i => simpa [liftSub,extend,nodes_ren] using h i
    have := ib f
    rw [sub,nodes,nodes,Nat.mul_add,Nat.mul_one]
    omega
  | app f u i j =>
    have := i h
    have := j h
    simp only [sub,nodes,Nat.mul_add,Nat.mul_one]; omega

theorem hot_size (h) : nodes (hot h) = 8*h + 8 := by
  have aux : ∀ t, nodes (apps t (args h)) = nodes t + 8*h + 6 := by
    induction h with
    | zero => intro t; simp [args,apps,nodes,I]
    | succ h ih =>
      intro t
      rw [args,apps,ih]; simp [nodes,D]; omega
  rw [hot,nodes,aux,nodes]; omega

theorem probe_size (t h j) :
    nodes (probe t h j) ≤ (8*h+8)*nodes t + 8 := by
  have b : ∀ i, nodes (assign h j i) ≤ 8*h+8 := by
    intro i; unfold assign; split
    · exact Nat.le_of_eq (hot_size h)
    · simp [nodes,cold,I]
  have := nodes_sub (by omega) b t
  simp only [probe,nodes,D]; omega

def exp2 : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => 2^(exp2 k x)

theorem exp_mono {x y} (h : x ≤ y) (k) : exp2 k x ≤ exp2 k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right (by omega) ih

theorem exp_tower (k n) : exp2 k (tower n) = tower (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [exp2,ih,Nat.add_succ,tower]

private theorem double (n : Nat) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n => rw [Nat.pow_succ]; omega

private theorem grow (n : Nat) : tower n < tower (n+1) := by
  rw [tower]
  have h := double (tower n)
  have hp : 0 < 2^(tower n) := Nat.pow_pos (by decide)
  omega

theorem mono {a b} (h : a ≤ b) : tower a ≤ tower b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (grow _))

theorem linear_floor (b) : 16*b+512 ≤ tower (b+5) := by
  induction b with
  | zero => exact Nat.le_trans (show 512 ≤ tower 4 by decide) (mono (by decide))
  | succ b ih =>
    have h := double (tower (b+5))
    rw [show b+1+5 = b+5+1 by omega,tower]
    omega

theorem square_bound (b) : tower b * tower b ≤ tower (b+2) := by
  have h := Nat.le_of_lt (grow b)
  have hh := Nat.mul_le_mul h h
  rw [tower,← Nat.pow_add] at hh
  have hp := double (tower b)
  exact Nat.le_trans hh (Nat.pow_le_pow_right (by omega)
    (show tower b + tower b ≤ tower (b+1) by rw [tower]; omega))

def height (n k c : Nat) := n+2*k+c+16

/-- The constant 16 keeps even the smallest probes away from the cut-off. -/
theorem dominates {t n L} (s : nodes t ≤ n) (l : L ≤ tower n) (k c j) :
    exp2 k (nodes (probe t (height n k c) j) + (L+1) + c) <
      tower (height n k c + 1) := by
  let b := n+k+c+5
  have floor : 16*(n+k+c)+512 ≤ tower b := linear_floor _
  have lm : L ≤ tower b := Nat.le_trans l (mono (by unfold b; omega))
  have small := probe_size t (height n k c) j
  have hh : 8*height n k c + 8 + 2 ≤ tower b := by unfold height; omega
  have sh : nodes t ≤ tower b := by omega
  have m1 := Nat.mul_le_mul_left (8*height n k c+8) sh
  have m2 := Nat.mul_le_mul_right (tower b) hh
  rw [Nat.add_mul,Nat.two_mul] at m2
  have first : nodes (probe t (height n k c) j) + (L+1) + c ≤ tower b * tower b := by omega
  have e := exp_mono (Nat.le_trans first (square_bound b)) k
  rw [exp_tower] at e
  exact Nat.lt_of_le_of_lt (Nat.le_trans e (mono (show b+2+k ≤ height n k c by
    unfold b height; omega))) (grow _)

def Limited (R : T → Nat) (k c : Nat) :=
  ∀ {t L Γ X}, Has Γ t X → Longest t L → R t ≤ exp2 k (nodes t + L + c)

/-- A source length bound and a raw size bound suffice. No bound on the
    value of the rank of the activated probe is required in the proof. -/
theorem compare_rank {R k c} (strict : StrictRank R) (lim : Limited R k c)
    {t n} (ht : Has atoms t .base) (s : nodes t ≤ n)
    (l : ∀ L, Longest t L → L ≤ tower n) :
    ∃ i m, Path t (.var i) m ∧ ∀ j, i ≠ j →
      R (probe t (height n k c) j) < R (probe t (height n k c) i) := by
  apply separated strict ht
  intro j L h eq
  have a := lim (probe_type ht atoms _ _) eq
  have b := dominates s (l L h) k c j
  omega

end FrontierResearch.Probe
