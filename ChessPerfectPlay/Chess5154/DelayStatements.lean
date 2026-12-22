module

public import ChessPerfectPlay.Chess5154.DelayUniform
public import ChessPerfectPlay.Chess5154.DelayLists

@[expose] public section

namespace Chess.DelayedInformation

/-- A list of response moves chosen before any of the opponent's moves.
The test concerns board legality. A position without an opponent move
ends the test, while a played opponent move with no legal answer fails it. -/
def fixed (ms : List Ply) (p : Position) : Prop :=
  List.rec (motive := fun _ ↦ Position → Prop) (fun _ ↦ True)
    (fun m _ rest q ↦ ∀ a, IsLegalPly q a →
      IsLegalPly (applyPly q a) m ∧ rest (applyPly (applyPly q a) m)) ms p

/-- Choose a response before the next opposing move, observing both moves
before choosing the subsequent response. -/
def lag (n : Nat) (p : Position) : Prop :=
  Nat.rec (motive := fun _ ↦ Position → Prop) (fun _ ↦ True)
    (fun _ rest q ↦ ∃ m, ∀ a, IsLegalPly q a →
      IsLegalPly (applyPly q a) m ∧ rest (applyPly (applyPly q a) m)) n p

/-- Three responses with only one binary observation, made after the first
opposing move. The first response is committed before that observation. -/
def oneBitThree (p : Position) : Prop :=
  ∃ m : Ply, ∃ sense : Ply → Bool, ∃ follow : Bool → List Ply,
    (∀ b, (follow b).length = 2) ∧
    ∀ a, IsLegalPly p a →
      IsLegalPly (applyPly p a) m ∧ fixed (follow (sense a)) (applyPly (applyPly p a) m)

/-- A zero-based board coordinate, reduced modulo eight. -/
def index (n : Nat) : BoardIndex := ⟨n % 8, Nat.mod_lt n (Nat.succ_pos 7)⟩

/-- A ply without promotion, from (file, rank) to (file, rank), in zero-based coordinates. -/
def move (f r g s : Nat) : Ply := ⟨⟨index f,index r⟩,⟨index g,index s⟩,none⟩

/-- The White opening ply a2–a3. -/
def a3 : Ply := move 0 1 0 2
/-- The White opening ply e2–e3. -/
def e3 : Ply := move 4 1 4 2
/-- The White opening ply e2–e4. -/
def e4 : Ply := move 4 1 4 3
/-- The Black opening ply e7–e6. -/
def e6 : Ply := move 4 6 4 5
/-- The Black queen ply d8–e7. -/
def qe7 : Ply := move 3 7 4 6
/-- The Black king ply e8–d8. -/
def kd8 : Ply := move 4 7 3 7

/-- The three candidate White queen plies Qh5, Qe2 and Qf3. -/
def candidates : List Ply := [move 3 0 7 4, move 3 0 4 1, move 3 0 5 2]

/-- The played history after 1.e3. -/
noncomputable def firstWhite : Game := Game.initial.play e3
/-- The played history after 1.e3 and Black’s first reply. -/
noncomputable def after (x : Ply) : Game := firstWhite.play x

/-- The Black policy may observe 1.e3 before its first reply. It must choose
one second move for every legal White second move, and on each such history
one third move for every possible White third move. Its third-move choice
can depend on White's second move. After this there are no restrictions. -/
def laggedBlack (b : Strategy) : Prop :=
  ∃ x, IsLegalPly firstWhite.current x ∧ b firstWhite = .play x ∧
    ∃ m, ∀ a, IsLegalPly (after x).current a →
      b ((after x).play a) = .play m ∧ IsLegalPly ((after x).play a).current m ∧
      ∃ z, ∀ u, IsLegalPly (((after x).play a).play m).current u →
        let g := (((after x).play a).play m).play u
        b g = .play z ∧ IsLegalPly g.current z

end Chess.DelayedInformation
