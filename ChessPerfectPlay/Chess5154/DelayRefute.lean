module

public import ChessPerfectPlay.Chess5154.DelayCheck
public import ChessPerfectPlay.Chess5154.DelayFork
public import ChessPerfectPlay.Chess5154.RaidCheck

@[expose] public section

/-!
# Proof-carrying pairs of legal threats from the initial position
-/

namespace Chess.Delay

open Chess.Delay.Geometry

variable {p : Position} {n k : ℕ} {s : State}

theorem Pairs.cut (ok : Pairs n p) (le : k ≤ n) : Pairs k p := by
  induction k generalizing p n with
  | zero => trivial
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro a b l r
      obtain ⟨m,⟨x,h⟩,y,j⟩ := ok a b l r
      exact ⟨m,⟨x,ih h (by omega)⟩,y,ih j (by omega)⟩

inductive Test where
  | ask (x y : Ply) (links : List (Ply × Bool × Test))

/-- After a reply m, follow the left or right challenge. -/
def descend (s : State) (x y m : Ply) (right : Bool) :=
  ((s.go (if right then y else x)).go m)

def keep (s : State) (x y : Ply) (accept : Ply → Bool) :=
  let l := s.go x
  let r := s.go y
  s.legal x && s.legal y &&
    (common l r (findKing l) x.dst y.dst).all fun m ↦
      !(l.legal m && r.legal m) || accept m

def inspect : ℕ → State → Test → Bool
  | 0,_,_ => false
  | k+1,t,.ask x y links =>
    keep t x y fun m ↦ links.any fun e ↦
      decide (m = e.1) && inspect k (descend t x y m e.2.1) e.2.2

def Both (n : ℕ) (p : Position) (x y m : Ply) :=
  (IsLegalPly (applyPly p x) m ∧ Pairs n (applyPly (applyPly p x) m)) ∧
  (IsLegalPly (applyPly p y) m ∧ Pairs n (applyPly (applyPly p y) m))

variable {x y m : Ply}

theorem getCommon {f : Ply → Bool} (ok : s.Ok) (test : keep s x y f)
    (pos : Pairs (n+1) s.pos) : ∃ m, Both n s.pos x y m ∧ f m := by
  simp only [keep,Bool.and_eq_true,ok.legal,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,(ok.go x).legal,(ok.go y).legal] at test
  obtain ⟨a,l,r⟩ := pos x y test.1.1 test.1.2
  have left : IsLegalPly (s.go x).pos a := by rw [State.pos_go]; exact l.1
  have right : IsLegalPly (s.go y).pos a := by rw [State.pos_go]; exact r.1
  refine ⟨a,⟨l,r⟩,?_⟩
  exact (test.2 a (included (ok.go x) (ok.go y) _ _ _ left right)).resolve_left
    (not_not.mpr ⟨left,right⟩)

theorem follows (h : Both n s.pos x y m) (right : Bool) :
    Pairs n (descend s x y m right).pos := by
  simp only [descend,State.pos_go]
  cases right
  · exact h.1.2
  exact h.2.2

theorem descendOk (ok : s.Ok) (x y m : Ply) (right : Bool) :
    (descend s x y m right).Ok := (ok.go _).go _

theorem refute {u : Test} (ok : s.Ok) (test : inspect n s u) : ¬Pairs n s.pos := by
  induction n generalizing s u with
  | zero => contradiction
  | succ n ih =>
    cases u with
    | ask x y links =>
      intro passed
      rw [inspect] at test
      obtain ⟨a,h,atA⟩ := getCommon ok test passed
      simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at atA
      obtain ⟨e,_,_,check⟩ := atA
      exact ih (descendOk ok x y a e.2.1) check (follows h _)

def test (x y : ℕ) (l : List (ℕ × Bool × Test)) : Test :=
  .ask (Raid.decode x) (Raid.decode y) (l.map fun (a,b,t) ↦ (Raid.decode a,b,t))

end Chess.Delay
