/- De Bruijn syntax. Indices outside a term are free. -/
namespace FrontierResearch

inductive Ty where
  | base
  | arr (a b : Ty)
  deriving DecidableEq, Repr

inductive T where
  | var (x : Nat)
  | lam (b : T)
  | app (t u : T)
  deriving DecidableEq, Repr

def extend {α} (x : α) (s : Nat → α) : Nat → α
  | 0 => x
  | i+1 => s i

inductive Has : (Nat → Ty) → T → Ty → Prop where
  | var {Γ i} : Has Γ (.var i) (Γ i)
  | lam {Γ b A B} : Has (extend A Γ) b B → Has Γ (.lam b) (.arr A B)
  | app {Γ t u A B} : Has Γ t (.arr A B) → Has Γ u A → Has Γ (.app t u) B

def up (ρ : Nat → Nat) := extend 0 (fun i => ρ i + 1)

def ren (ρ : Nat → Nat) : T → T
  | .var i => .var (ρ i)
  | .lam b => .lam (ren (up ρ) b)
  | .app t u => .app (ren ρ t) (ren ρ u)

def liftSub (σ : Nat → T) := extend (.var 0) (fun i => ren Nat.succ (σ i))

def sub (σ : Nat → T) : T → T
  | .var i => σ i
  | .lam b => .lam (sub (liftSub σ) b)
  | .app t u => .app (sub σ t) (sub σ u)

def inst (b a : T) := sub (extend a T.var) b

def occurs (x : Nat) : T → Bool
  | .var i => x == i
  | .lam b => occurs (x+1) b
  | .app t u => occurs x t || occurs x u

inductive Beta : T → T → Prop where
  | root {b a} : Beta (.app (.lam b) a) (inst b a)
  | lam {b b'} : Beta b b' → Beta (.lam b) (.lam b')
  | left {t t' u} : Beta t t' → Beta (.app t u) (.app t' u)
  | right {t u u'} : Beta u u' → Beta (.app t u) (.app t u')

def apps (t : T) : List T → T
  | [] => t
  | a :: s => apps (.app t a) s

inductive Tr where
  | zero
  | pair (a b : Tr)
  | cut (used : Bool) (r a : Tr)
  deriving DecidableEq, Repr

/- The stack contains the remaining arguments, in application order.
   Lambda nodes without an argument are transparent in the cost trace. -/
inductive Eval : T → List T → Tr → Prop where
  | var {i} : Eval (.var i) [] .zero
  | cons {i u s a d} : Eval u [] a → Eval (.var i) s d →
      Eval (.var i) (u :: s) (.pair a d)
  | lam {b d} : Eval b [] d → Eval (.lam b) [] d
  | cut {b u s r a} : Eval (inst b u) s r → Eval u [] a →
      Eval (.lam b) (u :: s) (.cut (occurs 0 b) r a)
  | app {t u s d} : Eval t (u :: s) d → Eval (.app t u) s d

namespace Tr

def len : Tr → Nat
  | .zero => 0
  | .pair a d => a.len + d.len
  | .cut used r a => 1 + r.len + if used then 0 else a.len

def cost (k : Nat) : Tr → Nat
  | .zero => 0
  | .pair a d => a.cost k + d.cost k
  | .cut used r a => 1 + r.cost (k-1) + if used && k != 0 then 0 else a.cost (k-1)

end Tr
end FrontierResearch
