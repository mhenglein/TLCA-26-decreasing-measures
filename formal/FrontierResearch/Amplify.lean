import FrontierResearch.Comparison

namespace FrontierResearch.Probe

def I := T.lam (.var 0)
def D := T.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def cold := T.lam I

def args : Nat → List T
  | 0 => [I,I]
  | n+1 => D :: args n

def hot (n) := T.lam (apps (.var 0) (args n))

def A : Nat → Ty
  | 0 => .arr .base .base
  | n+1 => .arr (A n) (A n)

theorem type_I (Γ X) : Has Γ I (.arr X X) := .lam .var

theorem type_D (Γ n) : Has Γ D (A (n+2)) :=
  .lam (.lam (.app .var (.app .var .var)))

theorem type_args {Γ t n} (h : Has Γ t (A (n+2))) : Has Γ (apps t (args n)) (A 0) := by
  induction n generalizing t with
  | zero => exact .app (.app h (type_I Γ _)) (type_I Γ _)
  | succ n ih => exact ih (.app h (type_D Γ n))

theorem type_hot (Γ n) : Has Γ (hot n) (.arr (A (n+2)) (A 0)) :=
  .lam (type_args (n := n) .var)

theorem type_cold (Γ n) : Has Γ cold (.arr (A (n+2)) (A 0)) :=
  .lam (type_I _ _)

theorem quiet_I : Eval I [] .zero := .lam .var

theorem quiet_D : ∃ d, Eval D [] d ∧ d.len = 0 :=
  ⟨_,.lam (.lam (.app (.cons (.app (.cons .var .var)) .var))),rfl⟩

theorem quiet_hot (n) : ∃ d, Eval (hot n) [] d ∧ d.len = 0 := by
  suffices h : ∃ d, Eval (.var 0) (args n) d ∧ d.len = 0 by
    obtain ⟨d,hd,l⟩ := h
    exact ⟨_,.lam (eval_iff.mpr hd),l⟩
  induction n with
  | zero => exact ⟨_,.cons quiet_I (.cons quiet_I .var),rfl⟩
  | succ n ih =>
    obtain ⟨d,hd,l⟩ := ih
    obtain ⟨v,hv,q⟩ := quiet_D
    exact ⟨_,.cons hv hd,by simp [Tr.len,q,l]⟩

theorem cold_length : Longest (.app cold D) 1 := by
  obtain ⟨v,hv,q⟩ := quiet_D
  have h : Eval (.app cold D) [] (.cut false .zero v) := .app (.cut quiet_I hv)
  simpa [Tr.len,q] using h.longest syntaxLaws

def Reach (t u : T) := ∃ n, Path t u n

theorem Reach.thenR {t u v} (p : Reach t u) (q : Reach u v) : Reach t v := by
  obtain ⟨_,p⟩ := p; obtain ⟨_,q⟩ := q
  exact ⟨_,p.join q⟩

theorem Reach.arg {t u} (p : Reach t u) (v) : Reach (.app v t) (.app v u) := by
  obtain ⟨_,p⟩ := p; exact ⟨_,p.map (T.app v) (fun g => .right g)⟩

theorem Reach.more {t u} (p : Reach t u) (s) : Reach (apps t s) (apps u s) := by
  obtain ⟨_,p⟩ := p; exact ⟨_,p.map (fun z => apps z s) (fun g => g.spine s)⟩

def iter (f : T) : Nat → T → T
  | 0, x => x
  | n+1, x => .app f (iter f n x)

theorem iter_add (f m n x) : iter f (m+n) x = iter f m (iter f n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add,iter,ih,iter]

theorem twice (f x) : Reach (.app (.app D f) x) (.app f (.app f x)) := by
  have h : inst (.app (ren Nat.succ f) (.app (ren Nat.succ f) (.var 0))) x =
      T.app f (.app f x) := by
    change T.app (inst (ren Nat.succ f) x) (.app (inst (ren Nat.succ f) x) x) = _
    rw [cancel_inst]
  rw [← h]
  exact ⟨_,.cons (.left .root) (.cons .root .nil)⟩

theorem squares (f x n) : Reach (.app (iter D n f) x) (iter f (2^n) x) := by
  induction n generalizing x with
  | zero => exact ⟨_,.nil⟩
  | succ n ih =>
    rw [iter,Nat.pow_succ,Nat.mul_two,iter_add]
    exact (twice _ _).thenR (((ih x).arg _).thenR (ih _))

def tower : Nat → Nat
  | 0 => 1
  | n+1 => 2^(tower n)

theorem cascade (n m) :
    Reach (apps (iter D (tower m) D) (args n)) (iter I (tower (m+n+2)) I) := by
  induction n generalizing m with
  | zero =>
    have a := (squares D I (tower m)).more [I]
    exact a.thenR (squares I I (2^tower m))
  | succ n ih =>
    rw [show m+(n+1)+2 = (m+1)+n+2 by omega]
    exact ((squares D D (tower m)).more (args n)).thenR (ih (m+1))

theorem activated (n) :
    ∃ v m, Path (.app (hot n) D) v m ∧ tower (n+1) ≤ m := by
  have hs : (args n).map (sub (extend D T.var)) = args n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [args,List.map_cons,ih]; rfl
  have step : Beta (.app (hot n) D) (apps D (args n)) := by
    have g : Beta (.app (hot n) D) (inst (apps (.var 0) (args n)) D) := .root
    rw [inst,sub_apps,hs] at g; exact g
  have h : Reach (apps D (args n)) (iter I (tower (n+1)) I) := by
    cases n with
    | zero => exact squares I I 1
    | succ n =>
      have r : Reach (apps D (args (n+1))) (apps (iter D (tower 0) D) (args n)) :=
        ⟨_,.nil⟩
      rw [show n+1+1 = 0+n+2 by omega]
      exact r.thenR (cascade n 0)
  have ids : ∀ k, Path (iter I k I) I k := by
    intro k; induction k with
    | zero => exact .nil
    | succ k ih => exact .cons .root ih
  obtain ⟨m,hm⟩ := h
  exact ⟨I,_,.cons step (hm.join (ids _)),by omega⟩


def assign (n j i : Nat) := if i = j then hot n else cold

def probe (t : T) (n j : Nat) := T.app (sub (assign n j) t) D

theorem passive_assign (n j) : Passive atoms (assign n j) := by
  intro i
  refine .inr ⟨rfl,?_⟩
  unfold assign
  split
  · exact quiet_hot _
  · exact ⟨_,.lam quiet_I,rfl⟩

def expand (S : Ty) : Ty → Ty
  | .base => S
  | .arr A B => .arr (expand S A) (expand S B)

theorem expand_type {Γ t X} (h : Has Γ t X) (S) :
    Has (expand S ∘ Γ) t (expand S X) := by
  induction h with
  | var => exact .var
  | app _ _ ih ia => exact .app ih ia
  | @lam Γ b A B _ ih =>
    have e : expand S ∘ extend A Γ = extend (expand S A) (expand S ∘ Γ) := by
      funext i; cases i <;> rfl
    rw [e] at ih
    exact .lam ih

theorem probe_type {t} (ht : Has atoms t .base) (Γ n j) :
    Has Γ (probe t n j) (A 0) := by
  have h := expand_type ht (.arr (A (n+2)) (A 0))
  apply Has.app _ (type_D Γ n)
  apply h.replace
  intro i
  unfold assign; split
  · exact type_hot _ _
  · exact type_cold _ _

/-- An activation gap with all work from the Boolean program held fixed.
    i is the unique returned variable (uniqueness is not needed here). -/
theorem gap {t} (ht : Has atoms t .base) (n : Nat) :
    ∃ i m L H, Path t (.var i) m ∧ Longest t L ∧
      Longest (probe t n i) (L+H) ∧ tower (n+1) ≤ H ∧
      ∀ j, i ≠ j → Longest (probe t n j) (L+1) := by
  obtain ⟨i,m,L,hp,hl,f⟩ := selector ht
  obtain ⟨w,hw⟩ := total (Has.app (type_hot atoms n) (type_D atoms n))
  obtain ⟨_,_,hs,lb⟩ := activated n
  have ll := hw.longest syntaxLaws
  refine ⟨i,m,L,w.len,hp,hl,?_,Nat.le_trans lb (ll.2 _ ⟨_,hs⟩),?_⟩
  · apply f (passive_assign n i)
    · simpa [assign] using ll
    · simp only [assign]; exact ⟨_,hw⟩
  · intro j hj
    apply f (passive_assign n j)
    · simpa [assign,hj] using cold_length
    · simp only [assign,if_neg hj]; exact total (.app (type_cold atoms 0) (type_D atoms 0))

def StrictRank (R : T → Nat) :=
  ∀ {t u Γ X}, Has Γ t X → Beta t u → R u < R t

theorem lower {R} (r : StrictRank R) {t Γ X m} (h : Has Γ t X) (p : Runs t m) :
    m ≤ R t := by
  obtain ⟨u,hp⟩ := p
  induction hp with
  | nil => exact Nat.zero_le _
  | cons b _ ih =>
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (h.preserve b)) (r h b))

theorem separated {R} (r : StrictRank R) {t} (ht : Has atoms t .base) (n : Nat)
    (small : ∀ j L, Longest t L → Longest (probe t n j) (L+1) →
      R (probe t n j) ≤ L + tower (n+1) - 1) :
    ∃ i m, Path t (.var i) m ∧ ∀ j, i ≠ j → R (probe t n j) < R (probe t n i) := by
  obtain ⟨i,m,L,H,p,hl,high,b,low⟩ := gap ht n
  have right := lower r (probe_type ht atoms n i) high.1
  have pos : 0 < tower (n+1) := Nat.pow_pos (by decide)
  refine ⟨i,m,p,?_⟩
  intro j ne
  have left := small j L hl (low j ne)
  omega

end FrontierResearch.Probe
