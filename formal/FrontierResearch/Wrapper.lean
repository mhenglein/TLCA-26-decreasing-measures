import FrontierResearch.Basis

namespace FrontierResearch.Wrappers

inductive M where
  | var (i : Nat)
  | lam (b : M)
  | app (f a : M)
  | save (b a : M)

def pureT : T → M
  | .var i => .var i
  | .lam b => .lam (pureT b)
  | .app t u => .app (pureT t) (pureT u)

def count : M → Nat
  | .var _ => 0
  | .lam b => count b
  | .app t u => count t + count u
  | .save t u => count t + (count u + 1)

def memory (t : M) : List M → M
  | [] => t
  | u :: l => memory (.save t u) l

def blocked : M → Prop
  | .var _ | .app _ _ => True
  | .lam _ => False
  | .save t _ => blocked t

/-- No redex, including through a memory and within a saved copy. -/
def Normal : M → Prop
  | .var _ => True
  | .lam b => Normal b
  | .app t u => blocked t ∧ Normal t ∧ Normal u
  | .save t u => Normal t ∧ Normal u

/-- The compatible closure of a subset of FSCD Definition 1. Only the
    abstraction body and the supplied argument must be wrapper-free. -/
inductive Step : M → M → Prop where
  | cut {b u : T} {l} :
      Step (.app (memory (.lam (pureT b)) l) (pureT u))
        (memory (.save (pureT (inst b u)) (pureT u)) l)
  | left {t t' u} : Step t t' → Step (.app t u) (.app t' u)
  | right {t u u'} : Step u u' → Step (.app t u) (.app t u')
  | lam {b b'} : Step b b' → Step (.lam b) (.lam b')
  | body {t t' u} : Step t t' → Step (.save t u) (.save t' u)
  | saved {t u u'} : Step u u' → Step (.save t u) (.save t u')

inductive Steps : M → M → Prop where
  | nil {t} : Steps t t
  | cons {t u v} : Step t u → Steps u v → Steps t v

theorem Steps.trans {t u v} (h : Steps t u) (g : Steps u v) : Steps t v := by
  induction h with
  | nil => exact g
  | cons s _ ih => exact .cons s (ih g)

theorem Steps.map {t u} (h : Steps t u) (f : M → M)
    (hf : ∀ {a b}, Step a b → Step (f a) (f b)) : Steps (f t) (f u) := by
  induction h with
  | nil => exact .nil
  | cons s _ ih => exact .cons (hf s) ih

/-- An outer context on the left spine. The numeric index counts existing
    normal wrappers, including their payloads. -/
inductive Frames : List T → (M → M) → Nat → Prop where
  | nil : Frames [] id 0
  | arg {s f n u} : Frames s f n → Frames (u :: s) (fun t => f (.app t (pureT u))) n
  | save {s f n a} : Normal a → Frames s f n →
      Frames s (fun t => f (.save t a)) (n + (count a + 1))

theorem Frames.map {s f n} (h : Frames s f n) {t u} (g : Step t u) :
    Step (f t) (f u) := by
  induction h generalizing t u with
  | nil => exact g
  | arg _ ih => exact ih (.left g)
  | save _ _ ih => exact ih (.body g)

theorem Frames.finish {f n} (h : Frames [] f n) {t} (g : Normal t) :
    Normal (f t) ∧ count (f t) = count t + n := by
  generalize eq : ([] : List T) = s at h
  induction h generalizing t with
  | nil => exact ⟨g,rfl⟩
  | arg => contradiction
  | @save _ f n a ha h ih =>
    obtain ⟨hn,e⟩ := ih (t := .save t a) ⟨g,ha⟩ eq
    exact ⟨hn,by rw [e,count]; omega⟩

/-- Leading memory, with normal contents. -/
inductive Store : List M → Nat → Prop where
  | nil : Store [] 0
  | cons {l n a} : Normal a → Store l n → Store (a :: l) (n+(count a+1))

theorem Store.apply {l m} (h : Store l m) {s f n} (g : Frames s f n) :
    Frames s (fun t => f (memory t l)) (n+m) := by
  induction h with
  | nil => exact g
  | @cons _ _ a ha _ ih =>
    rw [← Nat.add_assoc]; exact .save ha ih

theorem Store.neutral {l m} (h : Store l m) {t} (g : Normal t) (b : blocked t) :
    Normal (memory t l) ∧ count (memory t l) = count t + m ∧ blocked (memory t l) := by
  have f := (h.apply .nil).finish g
  refine ⟨f.1,by simpa using f.2,?_⟩
  clear f
  induction h generalizing t with
  | nil => exact b
  | cons ha _ ih => exact ih (t := .save t _) ⟨g,ha⟩ b

theorem Frames.peel {s u f n} (h : Frames (u::s) f n) :
    ∃ g j l m, Frames s g j ∧ Store l m ∧ n = j+m ∧
      ∀ t, f t = g (.app (memory t l) (pureT u)) := by
  generalize eq : u::s = z at h
  induction h with
  | nil => contradiction
  | arg h =>
    cases eq
    exact ⟨_,_,[],0,h,.nil,rfl,fun _ => rfl⟩
  | @save _ _ _ a ha _ ih =>
    obtain ⟨g,j,l,m,fg,sl,hn,e⟩ := ih eq
    exact ⟨_,_,_,_,fg,.cons ha sl,by omega,fun t => e (.save t a)⟩

def Ends (t : M) (n : Nat) := ∃ v, Steps t v ∧ Normal v ∧ count v = n

theorem Ends.pre {t u n} (h : Ends u n) (g : Steps t u) : Ends t n := by
  obtain ⟨v,p,nv,e⟩ := h
  exact ⟨_,g.trans p,nv,e⟩

theorem Ends.change {t n m} (h : Ends t n) (eq : m = n) : Ends t m := eq.symm ▸ h

def Done (t : T) (s : List T) (d : Tr) :=
  ∀ {f n}, Frames s f n → Ends (f (pureT t)) (d.cost 0 + n)

def DoneVar (s : List T) (d : Tr) :=
  ∀ {f n y}, Frames s f n → Normal y → blocked y →
    Ends (f y) (d.cost 0 + n + count y)

theorem build {t s d} (h : Eval t s d) :
    Done t s d ∧ (∀ i, t = .var i → DoneVar s d) := by
  induction h with
  | var =>
    have v : DoneVar [] .zero := by
      intro f n y g a _
      have z := g.finish a
      exact ⟨_,.nil,z.1,by rw [z.2,Tr.cost]; omega⟩
    exact ⟨fun g => v g trivial trivial,fun _ _ => v⟩
  | @cons i u s a d _ _ ia id =>
    have v : DoneVar (u::s) (.pair a d) := by
      intro f n y g ny by'
      obtain ⟨p,j,l,m,fp,sl,rfl,e⟩ := g.peel
      obtain ⟨w,sw,nw,ew⟩ := ia.1 .nil
      obtain ⟨nz,cz,bz⟩ := sl.neutral ny by'
      have cont := id.2 i rfl (y := .app (memory y l) w) fp ⟨bz,nz,nw⟩ trivial
      rw [e]
      have move := sw.map (fun v => p (.app (memory y l) v)) (fun h => fp.map (.right h))
      rw [count,cz,ew] at cont
      apply (cont.pre move).change
      simp only [Tr.cost]; omega
    refine ⟨?_,fun _ _ => v⟩
    intro f n g
    exact v (y := .var i) g trivial trivial
  | lam _ ib =>
    refine ⟨?_,by intro i eq; contradiction⟩
    intro f n g
    obtain ⟨w,sw,nw,ew⟩ := ib.1 .nil
    have z := g.finish (t := .lam w) nw
    exact ⟨_,sw.map (fun t => f (.lam t)) (fun h => g.map (.lam h)),z.1,
      by rw [z.2,count,ew]; rfl⟩
  | app _ it => exact ⟨fun g => it.1 (.arg g),by intro i eq; contradiction⟩
  | @cut b u s r a _ _ ir ia =>
    refine ⟨?_,by intro i eq; contradiction⟩
    intro f n g
    obtain ⟨p,j,l,m,fp,sl,rfl,e⟩ := g.peel
    obtain ⟨w,sw,nw,ew⟩ := ia.1 .nil
    have fm := sl.apply fp
    have cont := ir.1 (.save nw fm)
    have move := sw.map (fun v => p (memory (.save (pureT (inst b u)) v) l))
      (fun h => fm.map (.saved h))
    rw [e]
    rw [ew] at cont
    apply (cont.pre (.cons (fp.map (.cut (b := b) (u := u) (l := l))) move)).change
    simp [Tr.cost]; omega

theorem normal_form {t d} (h : Eval t [] d) : Ends (pureT t) (d.cost 0) :=
  (build h).1 .nil

end FrontierResearch.Wrappers
