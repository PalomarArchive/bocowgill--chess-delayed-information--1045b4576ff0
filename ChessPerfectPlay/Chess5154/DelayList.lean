module

public import ChessPerfectPlay.Chess5154.DelayRefute

@[expose] public section

/-!
# Eliminating all lists of a given length by a short repertoire of replies
-/

namespace Chess.Delay

namespace Lists

open Chess.Delay.Geometry

/-- The opponent's first move may be specified. None gives no information. -/
def Can (p : Position) (r : Option Ply) : List Ply → Prop
  | [] => True
  | m :: ms => ∀ a, (r = none ∨ r = some a) → IsLegalPly p a →
    IsLegalPly (applyPly p a) m ∧ Fixed ms (applyPly (applyPly p a) m)

variable {p : Position} {r : Option Ply} {m a : Ply} {s t : State}
    {ms us xs : List Ply} {z : Square}

theorem unknown : Can p none ms ↔ Fixed ms p := by
  cases ms <;> simp [Can,Fixed]

theorem given : Can p (some a) (m::ms) ↔ (IsLegalPly p a →
    IsLegalPly (applyPly p a) m ∧ Fixed ms (applyPly (applyPly p a) m)) := by
  simp [Can]

abbrev Sample := State × Square

def observation (s : State) (r : Option Ply) : List Ply → List Ply → Option Sample
  | [],[a] => if (r.isNone || decide (r = some a)) && s.legal a then some (s.go a,a.dst) else none
  | u::us,a::as => if (r.isNone || decide (r = some a)) && s.legal a then
      observation ((s.go a).go u) none us as else none
  | _,_ => none

theorem atSample (ok : s.Ok) (plan : Can s.pos r (us ++ m :: ms))
    (test : observation s r us xs = some (t,z)) : t.Ok ∧ IsLegalPly t.pos m := by
  induction us generalizing s r xs with
  | nil =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      cases xs with
      | cons => contradiction
      | nil =>
        rw [observation] at test
        split at test
        next good =>
          simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,
            ok.legal] at good
          cases test
          rw [State.pos_go]
          exact ⟨ok.go _,(plan a good.1 good.2).1⟩
        contradiction
  | cons u us ih =>
    cases xs with
    | nil => contradiction
    | cons a rest =>
      rw [observation] at test
      split at test
      next good =>
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,
          ok.legal] at good
        apply ih ((ok.go a).go u) _ test
        rw [unknown,State.pos_go,State.pos_go]
        exact (plan a good.1 good.2).2
      contradiction

def collect (s : State) (r : Option Ply) (us : List Ply) :
    List (List Ply) → Option (List Sample)
  | [] => some []
  | x :: xs => do
    let t ← observation s r us x
    let ts ← collect s r us xs
    return t :: ts

theorem observations {rows : List (List Ply)} {qs : List Sample} (ok : s.Ok)
    (plan : Can s.pos r (us ++ m :: ms)) (b : collect s r us rows = some qs) :
    ∀ q ∈ qs, q.1.Ok ∧ IsLegalPly q.1.pos m := by
  induction rows generalizing qs with
  | nil => simp [collect] at b; simp [b]
  | cons x xs ih =>
    rw [collect] at b
    cases e : observation s r us x with
    | none => simp [e] at b
    | some v =>
      cases t : collect s r us xs with
      | none => simp [e,t] at b
      | some vs =>
        simp [e,t] at b
        subst qs
        intro q h
        rcases List.mem_cons.mp h with rfl|rest
        · exact atSample ok plan e
        exact ih t _ rest

/-- Test the two most restrictive samples first using check geometry. -/
def verify (samples : List Sample) (f : Ply → Bool) :=
  match samples with
  | [] => false
  | (u,_)::[] => u.moves.all f
  | (u,x)::(v,y)::others =>
    (common u v (findKing u) x y).all fun a ↦
      !(u.legal a && v.legal a && others.all (fun q ↦ q.1.legal a)) || f a

theorem tested {qs : List Sample} {f : Ply → Bool} (b : verify qs f)
    (h : ∀ q ∈ qs, q.1.Ok ∧ IsLegalPly q.1.pos m) : f m := by
  match qs with
  | [] => contradiction
  | [(u,_)] =>
    obtain ⟨ok,leg⟩ := h _ List.mem_cons_self
    exact List.all_eq_true.mp b _ ((ok.moves m).mpr leg)
  | (u,x)::(v,y)::others =>
    obtain ⟨l,left⟩ := h _ List.mem_cons_self
    obtain ⟨r,right⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have rest : (others.all (fun q ↦ q.1.legal m)) = true := by
      apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨ok,leg⟩ := h q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
      exact (ok.legal _).mpr leg
    rw [verify,List.all_eq_true] at b
    simpa only [(l.legal _).mpr left,(r.legal _).mpr right,rest,Bool.and_true,
      Bool.not_true,Bool.false_or] using b _ (included l r _ _ _ left right)


inductive Cut where
  | see (rows : List (List Ply)) (children : List (Ply × Cut))

def pull (s : State) (r : Option Ply) (us : List Ply)
    (rows : List (List Ply)) (f : Ply → Bool) :=
  (collect s r us rows).any fun qs ↦ verify qs f

def certified (s : State) (r : Option Ply) (targets : List (List Ply)) :
    ℕ → List Ply → Cut → Bool
  | 0,us,_ => decide (us ∈ targets)
  | n+1,us,.see rows links =>
    pull s r us rows fun m ↦ links.any fun e ↦
      decide (m = e.1) && certified s r targets n (us ++ [m]) e.2

def Limit (s : State) (r : Option Ply) (targets : List (List Ply)) (us : List Ply) (n : ℕ) :=
  ∀ ms, ms.length = n → Can s.pos r (us ++ ms) → us ++ ms ∈ targets

variable {n : ℕ} {targets rows : List (List Ply)} {script : Cut}

theorem passes {f : Ply → Bool} (ok : s.Ok) (yes : pull s r us rows f)
    (plan : Can s.pos r (us ++ m::ms)) : f m := by
  obtain ⟨_,t,b⟩ := (Option.any_eq_true ..).mp yes
  exact tested b (observations ok plan t)

theorem restrict (ok : s.Ok) (h : certified s r targets n us script) :
    Limit s r targets us n := by
  intro ts len plan
  induction ts generalizing us script n with
  | nil =>
    rw [←len] at h
    simpa [certified] using h
  | cons m ts ih =>
    cases script with
    | see rows links =>
      rw [←len,List.length_cons,certified] at h
      have member := passes ok h plan
      simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at member
      obtain ⟨e,_,_,test⟩ := member
      have p : Can s.pos r ((us++[m]) ++ ts) := by simpa using plan
      simpa using ih test rfl p

inductive Branches (s : State) (r : Option Ply) (targets : List (List Ply)) (k : ℕ) :
    List ℕ → Prop
  | nil : Branches s r targets k []
  | cons {v vs} (head : Limit s r targets [Raid.decode v] k)
      (tail : Branches s r targets k vs) : Branches s r targets k (v::vs)

theorem choose {vs : List ℕ} (bs : Branches s r targets n vs)
    (hm : m ∈ vs.map Raid.decode) : Limit s r targets [m] n := by
  induction bs with
  | nil => simp at hm
  | cons h _ ih =>
    rcases List.mem_cons.mp hm with rfl|tail
    · exact h
    exact ih tail

theorem finish {vs : List ℕ} (ok : s.Ok)
    (yes : pull s r [] rows (fun m ↦ decide (m ∈ vs.map Raid.decode)))
    (bs : Branches s r targets n vs) : Limit s r targets [] (n+1) := by
  rintro (_|⟨m,ts⟩) len plan
  · contradiction
  have how := choose bs (of_decide_eq_true (passes ok yes plan))
  exact how ts (Nat.succ.inj len) plan

theorem noneWork {p : Position} (limit : Limit (State.start p) none [] [] n) :
    ¬ ∃ ms : List Ply, ms.length = n ∧ Fixed ms p := by
  rintro ⟨ms,len,plan⟩
  exact List.not_mem_nil (limit ms len (unknown.mpr plan))

def cut (rows : List (List ℕ)) (entries : List (ℕ × Cut)) :=
  Cut.see (rows.map (List.map Raid.decode)) (entries.map fun (m,q) ↦ (Raid.decode m,q))

end Lists

end Chess.Delay
