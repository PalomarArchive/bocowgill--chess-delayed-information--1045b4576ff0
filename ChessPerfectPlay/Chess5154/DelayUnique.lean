module

public import ChessPerfectPlay.Chess5154.DelayKnownE2E3
public import ChessPerfectPlay.Chess5154.DelayKnownE2E4
public import ChessPerfectPlay.Chess5154.DelayBlack
public import ChessPerfectPlay.Chess5154.DelayWhite
public import ChessPerfectPlay.Chess5154.Opening

@[expose] public section

/-!
# Exactly one three-move Black plan after an opening of the e-pawn
-/

namespace Chess.Delay

open Chess.Delay.Lists Line

def e3 := move 4 1 4 2
def e4 := move 4 1 4 3
def e6 := move 4 6 4 5
def qe7 := move 3 7 4 6
def kd8 := move 4 7 3 7
def script := [e6,qe7,kd8]

def EOpen (a : Ply) := a = e3 ∨ a = e4

theorem one (a : Ply) (e : EOpen a) : IsLegalPly initialPosition a := by
  rcases e with rfl|rfl <;> apply (Exec.legal_iff ..).mp <;> decide +kernel

theorem sense (a : Ply) (e : EOpen a) : black.sense a = true := by
  rcases e with rfl|rfl <;> decide +kernel

theorem three (a : Ply) (e : EOpen a) :
    Can initialPosition (some a) script := by
  have h := BlackProof.sound a (one a e)
  rw [sense a e] at h
  exact given.mpr (fun _ ↦ h)

theorem unique (a : Ply) (e : EOpen a) (ms : List Ply) (len : ms.length = 3) :
    Can initialPosition (some a) ms ↔ ms = script := by
  refine ⟨fun ok ↦ ?_,fun eq ↦ eq.symm ▸ three a e⟩
  apply List.mem_singleton.mp
  rcases e with rfl|rfl
  · exact KnownE2E3.bounded ms len ok
  exact KnownE2E4.bounded ms len ok

theorem lagBlack : Lag 3 initialPosition := Plan.lag BlackProof.sound (fun z ↦ by cases z <;> rfl)
theorem lagWhite : Lag 3 (applyPly initialPosition a3) :=
  afterA3_eq ▸ Plan.lag WhiteProof.sound (fun z ↦ by cases z <;> rfl)

/-- The French defense is forced here only by a reporting constraint.
Black has to supply all three future moves in advance. -/
theorem firstForced {a m : Ply} {ms : List Ply} (e : EOpen a) (len : ms.length = 2)
    (legal : IsLegalPly (applyPly initialPosition a) m)
    (rest : Fixed ms (applyPly (applyPly initialPosition a) m)) :
    m = e6 ∧ ms = [qe7,kd8] := by
  have h := (unique a e (m::ms) (by simp [len])).mp (given.mpr fun _ ↦ ⟨legal,rest⟩)
  exact List.cons.inj h

def c3 := move 2 1 2 2
def qa4 := move 3 0 0 3
def d7 := move 0 3 3 6

theorem diagonal :
    Line.valid initialPosition [c3,e6,qa4,qe7,d7] ∧
    Exec.legal (Line.run .initial [c3,e6,qa4,qe7,d7]).current kd8 = false := by
  decide +kernel

theorem impossible : ¬ Fixed script initialPosition := by
  intro h
  have ok := diagonal.1
  simp only [Line.valid,Bool.and_eq_true,Exec.legal_iff,Exec.play_eq] at ok
  have after := (h c3 ok.1).2
  have atD := (after qa4 ok.2.2.1).2
  have last := (atD d7 ok.2.2.2.2.1).1
  have bad := diagonal.2
  simp only [Line.run_cons,Line.run_nil,Game.play,Game.initial,← Bool.not_eq_true,
    Exec.legal_iff] at bad
  exact bad last

theorem noFixed : ¬∃ ms : List Ply, ms.length = 3 ∧ Fixed ms initialPosition := by
  rintro ⟨ms,len,all⟩
  have useE : Can initialPosition (some e3) ms := by
    cases ms with
    | nil => trivial
    | cons m ms => exact fun a _ ↦ all a
  cases (unique e3 (.inl rfl) ms len).mp useE
  exact impossible all

end Chess.Delay
