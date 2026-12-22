module

public import ChessPerfectPlay.Chess5154.Delay

@[expose] public section

/-!
# One observation in the first three rounds
-/

namespace Chess.Delay

open Line

def a3 := move 0 1 0 2
def afterA3 := Exec.play initialPosition a3

def black : Plan where
  first := move 4 6 4 5
  sense a := decide (a.src = ⟨1,0⟩ ∨ a.src = ⟨4,1⟩)
  follow b := if b then [move 3 7 4 6, move 4 7 3 7]
              else [move 1 7 2 5, move 6 7 4 6]

def white : Plan where
  first := move 4 1 4 2
  sense a := decide (a.src = ⟨1,7⟩ ∨ a.src = ⟨4,6⟩)
  follow b := if b then [move 3 0 4 1, move 4 0 3 0]
              else [move 1 0 2 2, move 6 0 4 1]

def blackStart := State.start initialPosition
def whiteStart := State.start afterA3

theorem canPlay : IsLegalPly initialPosition a3 :=
  (Exec.legal_iff ..).mp (by decide +kernel)

theorem afterA3_eq : afterA3 = applyPly initialPosition a3 := Exec.play_eq ..

end Chess.Delay
