import FrontierResearch.Support

namespace FrontierResearch

inductive Neutral : T → Prop where
  | var {i} : Neutral (.var i)
  | app {t u} : Neutral t → Neutral (.app t u)

theorem apps_snoc (t s a) : apps t (s ++ [a]) = .app (apps t s) a := by
  induction s generalizing t with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem heads (t : T) : Neutral t ∨ (∃ b, t = .lam b) ∨
    ∃ b u s, t = apps (.app (.lam b) u) s := by
  induction t with
  | var => exact .inl .var
  | lam b => exact .inr (.inl ⟨b,rfl⟩)
  | app f a ih _ =>
    rcases ih with h | ⟨b,rfl⟩ | ⟨b,u,s,rfl⟩
    · exact .inl (.app h)
    · exact .inr (.inr ⟨b,a,[],rfl⟩)
    · exact .inr (.inr ⟨b,u,s ++ [a],(apps_snoc _ _ _).symm⟩)

theorem Eval.redex {b u s r a} (hr : Eval (apps (inst b u) s) [] r)
    (ha : Eval u [] a) :
    Eval (apps (.app (.lam b) u) s) [] (.cut (occurs 0 b) r a) :=
  eval_iff.mpr (.app (.cut (eval_iff.mp hr) ha))

theorem split_redex {b u s d} (h : Eval (apps (.app (.lam b) u) s) [] d) :
    ∃ r a, Eval (apps (inst b u) s) [] r ∧ Eval u [] a ∧
    d = .cut (occurs 0 b) r a := by
  cases eval_iff.mp h with
  | app g =>
    cases g with
    | cut hr ha => exact ⟨_,_,eval_iff.mpr hr,ha,rfl⟩

/- Appending an argument at a neutral head appends to the right spine. -/
def Tr.snoc (d a : Tr) : Tr :=
  match d with
  | .pair x y => .pair x (y.snoc a)
  | _ => .pair a .zero

def Tr.plain : Tr → Prop
  | .zero => True
  | .pair _ d => d.plain
  | .cut .. => False

theorem neutral_extend {t s d a v} (hn : Neutral t) (h : Eval t s d)
    (ha : Eval a [] v) : Eval t (s ++ [a]) (d.snoc v) ∧ d.plain := by
  induction hn generalizing s d with
  | var =>
    induction s generalizing d with
    | nil => cases h; exact ⟨.cons ha .var, trivial⟩
    | cons u s ih =>
      cases h with
      | cons hu hs =>
        have r := ih hs
        exact ⟨.cons hu r.1,r.2⟩
  | app _ ih =>
    cases h with
    | app g => exact ⟨.app (ih g).1,(ih g).2⟩

theorem neutral_split {t s d a} (hn : Neutral t) (h : Eval t (s ++ [a]) d) :
    ∃ e v, Eval t s e ∧ Eval a [] v ∧ d = e.snoc v ∧ e.plain := by
  induction hn generalizing s d with
  | var =>
    induction s generalizing d with
    | nil =>
      cases h with
      | cons hu hs => cases hs; exact ⟨_,_,.var,hu,rfl,trivial⟩
    | cons u s ih =>
      cases h with
      | cons hu hs =>
        obtain ⟨e,v,he,hv,rfl,p⟩ := ih hs
        exact ⟨_,_,.cons hu he,hv,rfl,p⟩
  | @app t u hn ih =>
    cases h with
    | app g =>
      obtain ⟨e,v,he,hv,rfl,p⟩ := ih (s := u :: s) g
      exact ⟨_,_,.app he,hv,rfl,p⟩

theorem Tr.snoc_eq {d : Tr} (p : d.plain) (a : Tr) :
    (d.snoc a).mass = 1 + d.mass + a.mass ∧
    (∀ k, (d.snoc a).cost k = d.cost k + a.cost k) ∧
    (d.snoc a).len = d.len + a.len := by
  induction d with
  | zero => simp [snoc,mass,cost,len]
  | pair x y _ ih =>
    obtain ⟨m,c,l⟩ := ih p
    simp [snoc,mass,cost,len,m,c,l,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  | cut => contradiction

end FrontierResearch
