module

public import ChessPerfectPlay.Chess5154.DelayUnique

@[expose] public section

/-!
# Two fixed moves in either seat
-/

namespace Chess.Delay

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option Elab.async false

theorem fixedBlack : Fixed [e6,qe7] initialPosition :=
  (State.tested (State.init initialPosition)).mp (by decide +kernel)

theorem fixedWhite : Fixed [e3,Line.move 3 0 4 1] (applyPly initialPosition a3) := by
  rw [←afterA3_eq]
  exact (State.tested (State.init afterA3)).mp (by decide +kernel)

end Chess.Delay
