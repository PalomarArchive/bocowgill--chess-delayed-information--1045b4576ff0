module

public import ChessPerfectPlay.Chess5154.DelayBoth
public import ChessPerfectPlay.Chess5154.DelayTwo
public import ChessPerfectPlay.Chess5154.DelayFixedRoot
public import ChessPerfectPlay.Chess5154.DelayFixedA2A3
public import ChessPerfectPlay.Chess5154.DelayFixedA2A4
public import ChessPerfectPlay.Chess5154.DelayFixedB1A3
public import ChessPerfectPlay.Chess5154.DelayFixedB1C3
public import ChessPerfectPlay.Chess5154.DelayFixedB2B3
public import ChessPerfectPlay.Chess5154.DelayFixedB2B4
public import ChessPerfectPlay.Chess5154.DelayFixedC2C3
public import ChessPerfectPlay.Chess5154.DelayFixedC2C4
public import ChessPerfectPlay.Chess5154.DelayFixedD2D3
public import ChessPerfectPlay.Chess5154.DelayFixedD2D4
public import ChessPerfectPlay.Chess5154.DelayFixedE2E3
public import ChessPerfectPlay.Chess5154.DelayFixedE2E4
public import ChessPerfectPlay.Chess5154.DelayFixedF2F3
public import ChessPerfectPlay.Chess5154.DelayFixedF2F4
public import ChessPerfectPlay.Chess5154.DelayFixedG1F3
public import ChessPerfectPlay.Chess5154.DelayFixedG1H3
public import ChessPerfectPlay.Chess5154.DelayFixedG2G3
public import ChessPerfectPlay.Chess5154.DelayFixedG2G4
public import ChessPerfectPlay.Chess5154.DelayFixedH2H3
public import ChessPerfectPlay.Chess5154.DelayFixedH2H4

@[expose] public section

/-!
# The sharp two-move bound on a fixed list
-/

namespace Chess.Delay

private theorem erase (a : Ply) (h : Lists.Limit (State.start (Exec.play initialPosition a))
    none [] [] 3) : ¬∃ ms : List Ply, ms.length = 3 ∧ Fixed ms (applyPly initialPosition a) := by
  rw [←Exec.play_eq]
  exact Lists.noneWork h

theorem whiteFixed (a : Ply) (leg : IsLegalPly initialPosition a) :
    ¬∃ ms : List Ply, ms.length = 3 ∧ Fixed ms (applyPly initialPosition a) := by
  have legal := (Opening.first_iff _).mp leg
  simp only [Opening.white,List.mem_cons,List.not_mem_nil,or_false] at legal
  rcases legal with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact erase _ FixedA2A3.bounded
  · exact erase _ FixedA2A4.bounded
  · exact erase _ FixedB1A3.bounded
  · exact erase _ FixedB1C3.bounded
  · exact erase _ FixedB2B3.bounded
  · exact erase _ FixedB2B4.bounded
  · exact erase _ FixedC2C3.bounded
  · exact erase _ FixedC2C4.bounded
  · exact erase _ FixedD2D3.bounded
  · exact erase _ FixedD2D4.bounded
  · exact erase _ FixedE2E3.bounded
  · exact erase _ FixedE2E4.bounded
  · exact erase _ FixedF2F3.bounded
  · exact erase _ FixedF2F4.bounded
  · exact erase _ FixedG1F3.bounded
  · exact erase _ FixedG1H3.bounded
  · exact erase _ FixedG2G3.bounded
  · exact erase _ FixedG2G4.bounded
  · exact erase _ FixedH2H3.bounded
  · exact erase _ FixedH2H4.bounded

theorem maximum (p : Position) (no : ¬∃ ms : List Ply, ms.length = 3 ∧ Fixed ms p)
    {ms : List Ply} (ok : Fixed ms p) : ms.length ≤ 2 := by
  by_contra! too
  exact no ⟨ms.take 3,by rw [List.length_take]; omega,ok.cut 3⟩

theorem rigid :
    (∃ ms : List Ply, ms.length = 2 ∧ Fixed ms initialPosition) ∧
    (∀ ms : List Ply, Fixed ms initialPosition → ms.length ≤ 2) ∧
    (∃ a, IsLegalPly initialPosition a ∧
      ∃ ms : List Ply, ms.length = 2 ∧ Fixed ms (applyPly initialPosition a)) ∧
    ∀ a, IsLegalPly initialPosition a →
      ∀ ms : List Ply, Fixed ms (applyPly initialPosition a) → ms.length ≤ 2 :=
  ⟨⟨_,rfl,fixedBlack⟩,fun _ ↦ maximum _ noFixed,⟨a3,canPlay,_,rfl,fixedWhite⟩,
   fun _ leg _ ↦ maximum _ (whiteFixed _ leg)⟩

end Chess.Delay
