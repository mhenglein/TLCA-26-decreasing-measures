import FrontierResearch.Basis

namespace FrontierResearch.Paint

/-- A bit per source position. Off positions keep their shape for pulling
    demands back through substitution. -/
inductive D where
  | var (flag : Bool) (i : Nat)
  | lam (flag : Bool) (b : D)
  | app (flag : Bool) (f u : D)
  deriving DecidableEq, Repr

namespace D

def raw : D → T
  | .var _ i => .var i
  | .lam _ b => .lam b.raw
  | .app _ f u => .app f.raw u.raw

def marks : D → Nat
  | .var k _ => k.toNat
  | .lam k b => k.toNat + b.marks
  | .app k f u => k.toNat + f.marks + u.marks

def off : D → D
  | .var _ i => .var false i
  | .lam _ b => .lam false b.off
  | .app _ f u => .app false f.off u.off

def live (x : Nat) : D → Bool
  | .var k i => k && (x == i)
  | .lam _ b => b.live (x+1)
  | .app _ f u => f.live x || u.live x

def ren (ρ : Nat → Nat) : D → D
  | .var k i => .var k (ρ i)
  | .lam k b => .lam k (b.ren (up ρ))
  | .app k f u => .app k (f.ren ρ) (u.ren ρ)

def lift (σ : Nat → D) := extend (.var true 0) (fun i => (σ i).ren Nat.succ)

def sub (σ : Nat → D) : D → D
  | .var k i => if k then σ i else (σ i).off
  | .lam k b => .lam k (b.sub (lift σ))
  | .app k f u => .app k (f.sub σ) (u.sub σ)

def inst (b u : D) := b.sub (extend u (.var true))

end D

/-- Only a marked application can meet a marked lambda at a contraction.
    The numbers are longest length and unpruned cost, in that order. -/
inductive Run : D → List (Bool × D) → Nat → Nat → Prop where
  | var {k i} : Run (.var k i) [] 0 0
  | cons {k i c u s l a n w} : Run u [] l a → Run (.var k i) s n w →
      Run (.var k i) ((c,u) :: s) (l+n) (a+w)
  | lam {k b n w} : Run b [] n w → Run (.lam k b) [] n w
  | cut {b u s n w l a} : Run (b.inst u) s n w → Run u [] l a →
      Run (.lam true b) ((true,u) :: s) (1+n+if b.live 0 then 0 else l) (1+w+a)
  | app {c f u s n w} : Run f ((c,u) :: s) n w → Run (.app c f u) s n w

end FrontierResearch.Paint
