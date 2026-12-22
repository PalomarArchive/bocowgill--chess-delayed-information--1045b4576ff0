module

public import ChessPerfectPlay.Chess5154.DelayTempo

@[expose] public section

/-!
# Checking a three-move menu, with an optional list of survivors
-/

namespace Chess.Delay

namespace Tempo

/-- A common reply to both challenges on the next turn is still possible
after we meet x with m. This mentions no values. -/
def viable (p : Position) (m x : Ply) :=
  IsLegalPly (applyPly p x) m ∧ Pairs 1 (applyPly (applyPly p x) m)

abbrev Link := ℕ × Bool × Bool × Test

/-- Select one of three challenges to rule out an otherwise common reply. -/
def select (x y z : Ply) (e : Link) := if e.2.1 then z else if e.2.2.1 then y else x

def tag (s : State) (x y z : Ply) (holes : List Ply) (ls : List Link) (m : Ply) :=
  !(s.go z).legal m || decide (m ∈ holes) || ls.any fun e ↦
    decide (m = Raid.decode e.1) && inspect 1 ((s.go (select x y z e)).go m) e.2.2.2

def check (s : State) (x y z : Ply) (holes : List Ply) (ls : List Link) :=
  s.legal z && keep s x y (tag s x y z holes ls)

structure Gate (p : Position) (x y z : Ply) (holes : List Ply) : Prop where
  legal : ∀ a ∈ [x,y,z], IsLegalPly p a
  survives : ∀ m, (∀ a ∈ [x,y,z], viable p m a) → m ∈ holes

variable {s : State} {x y z m : Ply} {holes : List Ply} {ls : List Link}

theorem proof (ok : s.Ok) (h : check s x y z holes ls) : Gate s.pos x y z holes := by
  simp only [check,keep,Bool.and_eq_true,ok.legal] at h
  have lx := h.2.1.1
  have ly := h.2.1.2
  have lz := h.1
  refine ⟨by simp [lx,ly,lz],fun m pass ↦ ?_⟩
  have atMove {u : Ply} (mem : u ∈ [x,y,z]) : IsLegalPly (s.go u).pos m := by
    rw [State.pos_go]
    exact (pass u mem).1
  have left := atMove (u := x) (by simp)
  have right := atMove (u := y) (by simp)
  have third := atMove (u := z) (by simp)
  have hit := List.all_eq_true.mp h.2.2 m (Geometry.included (ok.go x) (ok.go y) _ _ _ left right)
  simp only [tag,((ok.go x).legal _).mpr left,((ok.go y).legal _).mpr right,
    ((ok.go z).legal _).mpr third,Bool.not_true,Bool.true_and,Bool.false_or,
    Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true] at hit
  rcases hit with good|⟨e,_,_,fail⟩
  · exact good
  have mem : select x y z e ∈ [x,y,z] := by unfold select; split_ifs <;> simp
  have yes := (pass _ mem).2
  have no := refute ((ok.go _).go _) fail
  rw [State.pos_go,State.pos_go] at no
  exact (no yes).elim

def pair (x : Ply) := ((State.start initialPosition).go e3).go x

theorem pair_ok (x : Ply) : (pair x).Ok := ((State.init _).go _).go _

theorem pair_at (x : Ply) : (pair x).pos = (after x).current := by
  simp only [pair,State.pos_go]; rfl

def menu (x : Ply) := [qh5,qf3,if x = e6 then qe2 else qg4]

def remain (x : Ply) := if x = e6 then [qe7,qf6] else []

def cover (x : Ply) (ls : List Link) :=
  check (pair x) qh5 qf3 (if x = e6 then qe2 else qg4) (remain x) ls

theorem cover_ok {u : Ply} (h : cover u ls) :
    Gate (after u).current qh5 qf3 (if u = e6 then qe2 else qg4) (remain u) := by
  rw [←pair_at]
  exact proof (pair_ok _) h

end Tempo

end Chess.Delay
