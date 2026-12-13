import FrontierResearch.Compact

namespace FrontierResearch.Finite

open FrontierResearch

def stackNodes : List T → Nat
  | [] => 0
  | u :: s => Probe.nodes u + stackNodes s

private theorem nodes_pos (t : T) : 1 ≤ Probe.nodes t := by
  induction t <;> simp [Probe.nodes] <;> omega

def work (t : T) (s : List T) : Nat := Probe.nodes t + stackNodes s

def evalFuel : Nat → T → List T → Option Tr
  | fuel, .var i, [] => some .zero
  | fuel, .var i, u :: s =>
      match evalFuel fuel u [], evalFuel fuel (.var i) s with
      | some a, some q => some (.pair a q)
      | _, _ => none
  | fuel, .lam b, [] => evalFuel fuel b []
  | 0, .lam b, u :: s => none
  | fuel+1, .lam b, u :: s =>
      match evalFuel fuel (inst b u) s, evalFuel (fuel+1) u [] with
      | some r, some a => some (.cut (occurs 0 b) r a)
      | _, _ => none
  | fuel, .app t u, s => evalFuel fuel t (u :: s)
termination_by fuel t s => (fuel, work t s)
decreasing_by
  · apply Prod.Lex.right
    simp [work, stackNodes, Probe.nodes]
    have h := nodes_pos u
    omega
  · apply Prod.Lex.right
    simp [work, stackNodes, Probe.nodes]
    have h := nodes_pos u
    omega
  · apply Prod.Lex.right
    simp [work, stackNodes, Probe.nodes]
    try omega
  · apply Prod.Lex.left
    simp [work, stackNodes, Probe.nodes]
    try omega
  · apply Prod.Lex.right
    simp [work, stackNodes, Probe.nodes]
    omega
  · apply Prod.Lex.right
    simp [work, stackNodes, Probe.nodes]
    have h := nodes_pos u
    omega

theorem evalFuel_of_eval {t s d} (h : Eval t s d) {fuel : Nat}
    (hf : d.cost 0 ≤ fuel) : evalFuel fuel t s = some d := by
  induction h generalizing fuel with
  | var => simp [evalFuel]
  | @cons i u s a d hu hs iu is =>
    have ha : a.cost 0 ≤ fuel := by
      simp [Tr.cost] at hf
      omega
    have hd : d.cost 0 ≤ fuel := by
      simp [Tr.cost] at hf
      omega
    simp [evalFuel, iu ha, is hd]
  | lam hb ih => simpa [evalFuel] using ih hf
  | app ht ih => simpa [evalFuel] using ih hf
  | @cut b u s r a hb hu ihb ihu =>
    cases fuel with
    | zero => simp [Tr.cost] at hf
    | succ fuel =>
      have hr : r.cost 0 ≤ fuel := by
        simp [Tr.cost] at hf
        omega
      have ha : a.cost 0 ≤ fuel + 1 := by
        simp [Tr.cost] at hf
        omega
      simp [evalFuel, hb, ihb hr, ihu ha]

theorem eval_of_evalFuel (fuel : Nat) (t : T) (s : List T) (d : Tr)
    (h : evalFuel fuel t s = some d) : Eval t s d := by
  let C : Nat × Nat → Prop := fun p =>
    ∀ (fuel : Nat) (t : T) (s : List T) (d : Tr),
      p = (fuel, work t s) → evalFuel fuel t s = some d → Eval t s d
  let F : (p : Nat × Nat) →
      ((q : Nat × Nat) → WellFoundedRelation.rel q p → C q) → C p :=
    fun p ih => by
      intro fuel t s d hp hd
      subst p
      cases t with
      | var i =>
        cases s with
        | nil =>
          simp [evalFuel] at hd
          cases hd
          exact .var
        | cons u s =>
          cases q : evalFuel fuel u [] with
          | none => simp [evalFuel, q] at hd
          | some a =>
            cases r : evalFuel fuel (.var i) s with
            | none => simp [evalFuel, q, r] at hd
            | some e =>
              simp [evalFuel, q, r] at hd
              cases hd
              have hq : WellFoundedRelation.rel
                  (fuel, work u []) (fuel, work (.var i) (u :: s)) := by
                apply Prod.Lex.right
                change work u [] < work (.var i) (u :: s)
                simp [work, stackNodes, Probe.nodes]
                have h := nodes_pos u
                omega
              have hr : WellFoundedRelation.rel
                  (fuel, work (.var i) s) (fuel, work (.var i) (u :: s)) := by
                apply Prod.Lex.right
                change work (.var i) s < work (.var i) (u :: s)
                simp [work, stackNodes, Probe.nodes]
                have h := nodes_pos u
                omega
              exact .cons
                ((ih _ hq) fuel u [] a rfl q)
                ((ih _ hr) fuel (.var i) s e rfl r)
      | lam b =>
        cases s with
        | nil =>
          have hr : WellFoundedRelation.rel
              (fuel, work b []) (fuel, work (.lam b) []) := by
            apply Prod.Lex.right
            change work b [] < work (.lam b) []
            simp [work, stackNodes, Probe.nodes]
          exact .lam ((ih _ hr) fuel b [] d rfl (by simpa [evalFuel] using hd))
        | cons u s =>
          cases fuel with
          | zero => simp [evalFuel] at hd
          | succ fuel =>
            cases q : evalFuel fuel (inst b u) s with
            | none => simp [evalFuel, q] at hd
            | some r =>
              cases a : evalFuel (fuel + 1) u [] with
              | none => simp [evalFuel, q, a] at hd
              | some e =>
                simp [evalFuel, q, a] at hd
                cases hd
                have hq : WellFoundedRelation.rel
                    (fuel, work (inst b u) s)
                    (fuel + 1, work (.lam b) (u :: s)) := by
                  apply Prod.Lex.left
                  exact Nat.lt_succ_self _
                have ha : WellFoundedRelation.rel
                    (fuel + 1, work u [])
                    (fuel + 1, work (.lam b) (u :: s)) := by
                  apply Prod.Lex.right
                  change work u [] < work (.lam b) (u :: s)
                  simp [work, stackNodes, Probe.nodes]
                  have h := nodes_pos u
                  omega
                exact .cut ((ih _ hq) fuel (inst b u) s r rfl q)
                  ((ih _ ha) (fuel + 1) u [] e rfl a)
      | app t u =>
        have hr : WellFoundedRelation.rel
            (fuel, work t (u :: s)) (fuel, work (.app t u) s) := by
          apply Prod.Lex.right
          change work t (u :: s) < work (.app t u) s
          simp [work, stackNodes, Probe.nodes]
          have h := nodes_pos u
          omega
        exact .app ((ih _ hr) fuel t (u :: s) d rfl
          (by simpa [evalFuel] using hd))
  let go : (p : Nat × Nat) → C p :=
    WellFounded.fix (WellFoundedRelation.wf (α := Nat × Nat)) F
  exact go (fuel, work t s) fuel t s d rfl h

theorem evalFuel_iff {fuel : Nat} {t : T} {s : List T} {d : Tr}
    (hf : d.cost 0 ≤ fuel) :
    evalFuel fuel t s = some d ↔ Eval t s d := by
  constructor
  · exact eval_of_evalFuel fuel t s d
  · exact fun h => evalFuel_of_eval h hf
end FrontierResearch.Finite
