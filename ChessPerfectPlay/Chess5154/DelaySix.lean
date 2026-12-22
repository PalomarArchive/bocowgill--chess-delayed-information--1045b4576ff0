module

public import ChessPerfectPlay.Chess5154.DelayLight

@[expose] public section

/-!
# Checking the six fixed offers against every first and second response
-/

namespace Chess.Delay

namespace Tempo

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option Elab.async false

private theorem c0 : scan (Line.move 0 6 0 4) := by decide +kernel
private theorem c1 : scan (Line.move 0 6 0 5) := by decide +kernel
private theorem c2 : scan (Line.move 1 6 1 4) := by decide +kernel
private theorem c3 : scan (Line.move 1 6 1 5) := by decide +kernel
private theorem c4 : scan (Line.move 1 7 0 5) := by decide +kernel
private theorem c5 : scan (Line.move 1 7 2 5) := by decide +kernel
private theorem c6 : scan (Line.move 2 6 2 4) := by decide +kernel
private theorem c7 : scan (Line.move 2 6 2 5) := by decide +kernel
private theorem c8 : scan (Line.move 3 6 3 4) := by decide +kernel
private theorem c9 : scan (Line.move 3 6 3 5) := by decide +kernel
private theorem c10 : scan (Line.move 4 6 4 4) := by decide +kernel
private theorem c11 : scan (Line.move 4 6 4 5) := by decide +kernel
private theorem c12 : scan (Line.move 5 6 5 4) := by decide +kernel
private theorem c13 : scan (Line.move 5 6 5 5) := by decide +kernel
private theorem c14 : scan (Line.move 6 6 6 4) := by decide +kernel
private theorem c15 : scan (Line.move 6 6 6 5) := by decide +kernel
private theorem c16 : scan (Line.move 6 7 5 5) := by decide +kernel
private theorem c17 : scan (Line.move 6 7 7 5) := by decide +kernel
private theorem c18 : scan (Line.move 7 6 7 4) := by decide +kernel
private theorem c19 : scan (Line.move 7 6 7 5) := by decide +kernel

theorem checked : Opening.black.all scan := by
  simp only [Opening.black,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,trivial⟩

theorem allMoves (x : Ply) (legal : x ∈ Opening.black) :
    Doors (after x).current ∧ ∀ m, Common (after x).current m →
      m ∈ escape x ∨ Trouble (after x).current m :=
  scan_sound (List.all_eq_true.mp checked x legal)

end Tempo

end Chess.Delay
