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
  | _, .var _, [] => some .zero
  | fuel, .var i, u :: s =>
      match evalFuel fuel u [], evalFuel fuel (.var i) s with
      | some a, some q => some (.pair a q)
      | _, _ => none
  | fuel, .lam b, [] => evalFuel fuel b []
  | 0, .lam _, _ :: _ => none
  | fuel+1, .lam b, u :: s =>
      match evalFuel fuel (inst b u) s, evalFuel (fuel+1) u [] with
      | some r, some a => some (.cut (occurs 0 b) r a)
      | _, _ => none
  | fuel, .app t u, s => evalFuel fuel t (u :: s)
termination_by fuel t s => (fuel, work t s)
decreasing_by
  · apply Prod.Lex.right
    simp [work, stackNodes, Probe.nodes]
    have _h := nodes_pos u
    omega
  · apply Prod.Lex.right
    simp [work, stackNodes, Probe.nodes]
    have _h := nodes_pos u
    omega
  · apply Prod.Lex.right
    simp [work, stackNodes, Probe.nodes]
    try omega
  · apply Prod.Lex.left
    exact Nat.lt_succ_self _
  · apply Prod.Lex.right
    simp [work, stackNodes, Probe.nodes]
    omega
  · apply Prod.Lex.right
    simp [work, stackNodes, Probe.nodes]
    have _h := nodes_pos u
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
      simp [evalFuel, ihb hr, ihu ha]

theorem eval_of_evalFuel (fuel : Nat) (t : T) (s : List T) (d : Tr)
    (h : evalFuel fuel t s = some d) : Eval t s d := by
  fun_induction evalFuel fuel t s generalizing d
  · cases h; exact .var
  · rename_i right left ih ig
    cases h
    exact .cons (ih _ left) (ig _ right)
  · contradiction
  · rename_i ih; exact .lam (ih _ h)
  · contradiction
  · rename_i right left ih ig
    cases h
    exact .cut (ih _ left) (ig _ right)
  · contradiction
  · rename_i ih; exact .app (ih _ h)

theorem evalFuel_iff {fuel : Nat} {t : T} {s : List T} {d : Tr}
    (hf : d.cost 0 ≤ fuel) :
    evalFuel fuel t s = some d ↔ Eval t s d := by
  constructor
  · exact eval_of_evalFuel fuel t s d
  · exact fun h => evalFuel_of_eval h hf

end FrontierResearch.Finite
