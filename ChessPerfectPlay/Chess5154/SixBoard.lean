module

public import ChessPerfectPlay.Chess5154.SmallMoves
public import ChessPerfectPlay.Chess5154.Timing

@[expose] public section

/-!
# The six cells in the main White oracle after 6.Ke2
-/

namespace Chess.Small.Six

open Exec Line

def route : List Ply := [
  move 1 2 1 3, move 2 4 1 3, move 2 2 1 3, move 3 4 3 3, move 4 2 4 3,
  move 5 4 5 3, move 3 1 5 3, move 4 4 5 3, move 4 1 3 1, move 3 5 4 4,
  move 5 1 4 1]

def main := replay start route

def b6 : Square := ⟨1,5⟩
def c6 : Square := ⟨2,5⟩
def e5 : Square := ⟨4,4⟩
def d5 : Square := ⟨3,4⟩
def f5 : Square := ⟨5,4⟩
def f3 : Square := ⟨5,2⟩

def cells : List Square := [b6,c6,⟨3,5⟩,⟨4,5⟩,⟨5,5⟩,e5]

def perch (f : Bool) : Square := ⟨if f then 5 else 4,1⟩

def base (f : Bool) : Board := fun s ↦
  if s = perch f then some ⟨.white,.king⟩ else
  match s.file.val,s.rank.val with
  | 1,1 => some ⟨.white,.rook⟩
  | 2,1 => some ⟨.white,.knight⟩
  | 3,1 => some ⟨.white,.queen⟩
  | 3,2 | 5,2 | 1,3 | 4,3 => some ⟨.white,.pawn⟩
  | 1,4 | 3,3 | 5,3 => some ⟨.black,.pawn⟩
  | _,_ => none

def bp (k : PieceKind) : Option Piece := some ⟨.black,k⟩
def wp : Option Piece := some ⟨.white,.pawn⟩

/-- Individual constraints. The rook has only two possible locations.
The knight and bishop constraints follow from their moves. -/
def room (x : Square) : PieceKind → Prop
  | .pawn => False
  | .knight => x = c6 ∨ x = e5
  | .bishop => x ∈ [b6,⟨3,5⟩,⟨5,5⟩,e5]
  | .rook => x = b6 ∨ x = c6
  | _ => True

instance (x : Square) (k : PieceKind) : Decidable (room x k) := by
  cases k <;> simp only [room] <;> infer_instance

def SameOutside (a b : Board) := ∀ s, s ∉ cells → b s = a s

def Officers (b : Board) :=
  ∀ x ∈ cells, ∀ v, b x = some v → v.color = .black ∧ room x v.kind

/-- Besides the individual masks, retain just three constraints on pairs. -/
structure Packed (b : Board) : Prop where
  officers : Officers b
  hole : ∀ x ∈ cells, ∀ y ∈ cells, b x = none → b y = none → x = y
  queen : ∀ x ∈ cells, ∀ y ∈ cells, b x = bp .queen → b y = bp .queen → x = y
  rook : b c6 = bp .rook → b b6 = none

structure Core (f : Bool) (p : Position) : Prop where
  turn : p.turn = .black
  outer : SameOutside (base f) p.board
  inner : Packed p.board

def test (f : Bool) (p : Position) : Bool :=
  let b := p.board
  decide (p.turn = .black) &&
    (squares.all fun x ↦ decide (x ∉ cells → b x = base f x)) &&
    (cells.all fun x ↦ (b x).all fun v ↦ decide (v.color = .black ∧ room x v.kind)) &&
    (cells.all fun x ↦ cells.all fun y ↦
      decide (b x = none → b y = none → x = y)) &&
    (cells.all fun x ↦ cells.all fun y ↦
      decide (b x = bp .queen → b y = bp .queen → x = y)) &&
    decide (b c6 = bp .rook → b b6 = none)

set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

theorem start_core : Core false main := by
  have t : test false main = true := by decide +kernel
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,mem_squares,
    true_implies,Option.all_eq_true] at t
  exact ⟨t.1.1.1.1.1,t.1.1.1.1.2,t.1.1.1.2,t.1.1.2,t.1.2,t.2⟩

theorem reach : Path gardner start main :=
  path (r := gardner.rect) (b := true) (p := start) (xs := route) (by decide +kernel)

theorem bare (f : Bool) {x : Square} (hx : x ∈ cells) : base f x = none := by
  simp [cells] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> cases f <;> decide

/-- Remove occupants from a board. Slider visibility can only increase. -/
def Sub (a b : Board) := ∀ x, b x = none → a x = none

theorem strip {a b : Board} (blank : ∀ x ∈ cells, a x = none) (outer : SameOutside a b) :
    Sub a b := by
  intro x h
  by_cases e : x ∈ cells
  · exact blank x e
  exact (outer x e).symm.trans h

theorem sight {a b : Board} {v : Piece} {x y : Square}
    (sub : Sub a b) (attack : PieceAttacks b v x y) : PieceAttacks a v x y := by
  have clear (p : PathClear b x y) : PathClear a x y := fun i h ↦ sub i (p i h)
  cases e : v.kind <;> simp only [PieceAttacks,e] at attack ⊢
  all_goals first | exact attack | exact ⟨attack.1,attack.2.1,clear attack.2.2⟩

def swap (a : Board) (x y : Square) (v : Piece) : Board := fun s ↦
  if s = y then some v else if s = x then none else a s

theorem board_eq {p : Position} {m : Ply} {v : Piece} (h : gardner.legal p m)
    (src : p.board m.src = some v) (plain : m.promotion = none) :
    (applyPly p m).board = swap p.board m.src m.dst v := by
  obtain ⟨w,e,t⟩ := normal (a := gardner.rect) (b := true) h
  obtain rfl := Option.some.inj (e.symm.trans src)
  change applyBoard p m = _
  funext s
  simp [t,swap,movedPiece,plain]

end Chess.Small.Six
