module

public import ChessPerfectPlay.Chess5154.DelayUnique
public import ChessPerfectPlay.Chess5154.DelayTestRoot
public import ChessPerfectPlay.Chess5154.DelaySacrifice
public import ChessPerfectPlay.Chess5154.DelayTestA2A3
public import ChessPerfectPlay.Chess5154.DelayTestA2A4
public import ChessPerfectPlay.Chess5154.DelayTestB1A3
public import ChessPerfectPlay.Chess5154.DelayTestB1C3
public import ChessPerfectPlay.Chess5154.DelayTestB2B3
public import ChessPerfectPlay.Chess5154.DelayTestB2B4
public import ChessPerfectPlay.Chess5154.DelayTestC2C3
public import ChessPerfectPlay.Chess5154.DelayTestC2C4
public import ChessPerfectPlay.Chess5154.DelayTestD2D3
public import ChessPerfectPlay.Chess5154.DelayTestD2D4
public import ChessPerfectPlay.Chess5154.DelayTestE2E4
public import ChessPerfectPlay.Chess5154.DelayTestF2F3
public import ChessPerfectPlay.Chess5154.DelayTestF2F4
public import ChessPerfectPlay.Chess5154.DelayTestG1F3
public import ChessPerfectPlay.Chess5154.DelayTestG1H3
public import ChessPerfectPlay.Chess5154.DelayTestG2G3
public import ChessPerfectPlay.Chess5154.DelayTestG2G4
public import ChessPerfectPlay.Chess5154.DelayTestH2H3
public import ChessPerfectPlay.Chess5154.DelayTestH2H4

@[expose] public section

/-!
# Sharp three-round delays on both sides and the first forced split in a win
-/

namespace Chess.Delay

open Comparison

theorem fourBlocked : ¬Pairs 4 initialPosition := ProofRoot.noStart

private theorem branch (m : Ply) (no : ¬Pairs 4 ((State.start initialPosition).go m).pos) :
    m = e3 ∨ ¬Pairs 4 (applyPly initialPosition m) := by
  rw [State.pos_go] at no
  exact .inr no

theorem regular (a : Ply) (leg : IsLegalPly initialPosition a) :
    a = e3 ∨ ¬Pairs 4 (applyPly initialPosition a) := by
  have legal := (Opening.first_iff _).mp leg
  simp only [Opening.white,List.mem_cons,List.not_mem_nil,or_false] at legal
  rcases legal with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch _ ProofA2A3.noStart
  · exact branch _ ProofA2A4.noStart
  · exact branch _ ProofB1A3.noStart
  · exact branch _ ProofB1C3.noStart
  · exact branch _ ProofB2B3.noStart
  · exact branch _ ProofB2B4.noStart
  · exact branch _ ProofC2C3.noStart
  · exact branch _ ProofC2C4.noStart
  · exact branch _ ProofD2D3.noStart
  · exact branch _ ProofD2D4.noStart
  · exact .inl rfl
  · exact branch _ ProofE2E4.noStart
  · exact branch _ ProofF2F3.noStart
  · exact branch _ ProofF2F4.noStart
  · exact branch _ ProofG1F3.noStart
  · exact branch _ ProofG1H3.noStart
  · exact branch _ ProofG2G3.noStart
  · exact branch _ ProofG2G4.noStart
  · exact branch _ ProofH2H3.noStart
  · exact branch _ ProofH2H4.noStart

theorem fourWhite (a : Ply) (leg : IsLegalPly initialPosition a) :
    ¬Lag 4 (applyPly initialPosition a) := by
  rcases regular _ leg with rfl|bad
  · exact Third.fourBound
  exact fun h ↦ bad h.pairs

theorem fiveWhite (a : Ply) (leg : IsLegalPly initialPosition a) :
    ¬Pairs 5 (applyPly initialPosition a) := by
  rcases regular _ leg with rfl|bad
  · exact Third.fiveBound
  exact fun h ↦ bad (h.cut (by decide))

theorem both :
    (Lag 3 initialPosition ∧ ¬Lag 4 initialPosition) ∧
    (∃ a, IsLegalPly initialPosition a ∧ Lag 3 (applyPly initialPosition a)) ∧
    ∀ a, IsLegalPly initialPosition a → ¬Lag 4 (applyPly initialPosition a) :=
  ⟨⟨lagBlack,fun h ↦ fourBlocked h.pairs⟩,⟨a3,canPlay,lagWhite⟩,fourWhite⟩

theorem blackFork (w : Wins .black) : Early .black .initial 4 :=
  split (WinsFrom.initial.mpr w) (by decide) fourBlocked

theorem whiteFork (w : Wins .white) :
    ∃ a, Keeps .white .initial a ∧ Early .white (Game.initial.play a) 5 := by
  obtain ⟨a,leg,v⟩ := (WinsFrom.initial.mpr w).choose rfl
  exact ⟨a,⟨leg,v⟩,split v (by change Color.black ≠ Color.white; decide) (fiveWhite _ leg.2)⟩

theorem whitePrice (w : Wins .white) :
    (∃ a, Keeps .white .initial a ∧ Early .white (Game.initial.play a) 4) ∨
    WinsFrom .white (Third.after Third.h5 Third.f7) ∨
    WinsFrom .white (Third.after Third.g4 Third.e6) := by
  obtain ⟨a,leg,v⟩ := (WinsFrom.initial.mpr w).choose rfl
  rcases regular _ leg.2 with rfl|bad
  · exact (Third.queen v).imp_left fun h ↦ ⟨e3,⟨leg,v⟩,h⟩
  exact .inl ⟨a,⟨leg,v⟩,split v (by change Color.black ≠ Color.white; decide) bad⟩

end Chess.Delay
