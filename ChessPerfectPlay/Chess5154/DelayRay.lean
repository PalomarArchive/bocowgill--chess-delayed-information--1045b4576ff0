module

public import ChessPerfectPlay.Chess5154.DelayVision
public import ChessPerfectPlay.Chess5154.DelayMenu

@[expose] public section

/-!
# A uniform queen choice against every proper response alphabet
-/

namespace Chess.Delay

namespace Tempo

open Line
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option Elab.async false

/-- The Black attack would have to fail even with a reset clock. -/
def Risk (p : Position) := Threat .black (p.atClock 0)

theorem protection {p : Position} (h : ¬Risk p) : Exec.Protected .black p := by
  apply Exec.Protected.zero
  rw [←Threat.cut_same .black (SamePosition.atClock p 0)]
  have le : (p.atClock 0).halfmoveClock ≤ 100 := by change 0 ≤ 100; decide
  have bound := mt (Threat.cut_iff .black le).mpr h
  change ¬0 < _ at bound
  omega

/-- The side to move may insert z before passing the board across. -/
def bridge (p q : Position) (z : Ply) :=
  let a := p.atClock 0
  let b := Exec.play a z
  decide (a.turn = .white) && Exec.legal a z && opposite b q

theorem bridge_no {p q : Position} {z : Ply} (test : bridge p q z)
    (first : Risk p) : ¬ Risk q := by
  simp only [bridge,Bool.and_eq_true,decide_eq_true_eq,Exec.legal_iff,Exec.play_eq] at test
  obtain ⟨⟨turn,l⟩,mirror⟩ := test
  have step : Threat .black (applyPly (p.atClock 0) z) := by
    cases first with
    | mate _ bad => exact (bad.2 ⟨z,l⟩).elim
    | attack t => rw [turn] at t; contradiction
    | defend _ _ _ _ rest => exact rest z l
  have fresh := step.lower (SamePosition.atClock _ 0).symm (Nat.zero_le _)
  intro other
  exact Threat.exclusive other ((Mirror.reverse fresh).lower (matching_same mirror) le_rfl)

def grid (i j : Ply) := (run .initial [e3,e6,i,Mirror.mv j]).current

def transit (i k : Ply) : Ply := ⟨i.dst,k.dst,none⟩

def joinTest (i j k : Ply) :=
  decide (i = k) || bridge (grid i j) (grid j k) (transit i k)

theorem paths : (slides.all fun i ↦ slides.all fun j ↦ slides.all (joinTest i j)) := by
  decide +kernel

theorem allowed :
    (slides.all fun i ↦ slides.all fun j ↦ valid initialPosition [e3,e6,i,Mirror.mv j]) := by
  decide +kernel

variable {i j k : Ply}

theorem adjacent (hi : i ∈ slides) (hj : j ∈ slides) (hk : k ∈ slides)
    (one : Risk (grid i j)) (two : Risk (grid j k)) : i = k := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp paths _ hi) _ hj) _ hk
  simp only [joinTest,Bool.or_eq_true,decide_eq_true_eq] at test
  exact test.resolve_right fun h ↦ bridge_no h one two

/-- For any designated White slide i, one can arrange that its reflected
move is the only potentially winning Black queen reply. The choice of
White slide a is made before knowing the actual response. -/
theorem shield (hi : i ∈ slides) :
    ∃ a ∈ slides, ∀ k ∈ slides, k ≠ i → ¬Risk (grid a k) := by
  by_cases yes : ∃ j ∈ slides, Risk (grid i j)
  · obtain ⟨j,hj,one⟩ := yes
    exact ⟨j,hj,fun k hk ne two ↦ ne (adjacent hi hj hk one two).symm⟩
  exact ⟨i,hi,fun k hk _ two ↦ yes ⟨_,hk,two⟩⟩

/-- If every White choice still permits a Black queen win, the whole
relation is the graph of an involution. -/
theorem involution (total : ∀ i ∈ slides, ∃ j ∈ slides, Risk (grid i j)) :
    ∀ i ∈ slides, ∃! j, j ∈ slides ∧ Risk (grid i j) ∧ Risk (grid j i) := by
  intro i hi
  obtain ⟨j,hj,a⟩ := total _ hi
  obtain ⟨k,hk,b⟩ := total _ hj
  cases adjacent hi hj hk a b
  exact ⟨j,⟨hj,a,b⟩,fun t h ↦ (adjacent hj hi h.1 b h.2.1).symm⟩

end Tempo

end Chess.Delay
