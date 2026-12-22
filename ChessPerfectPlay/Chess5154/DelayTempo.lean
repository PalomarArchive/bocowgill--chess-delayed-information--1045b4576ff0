module

public import ChessPerfectPlay.Chess5154.DelayUnique
public import ChessPerfectPlay.Chess5154.DelayJoin

@[expose] public section

/-!
# A queen detour forbids two common winning moves
-/

namespace Chess.Delay

namespace Tempo

open Line Comparison
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option Elab.async false

def qe2 := move 3 0 4 1
def qf3 := move 3 0 5 2
def qg4 := move 3 0 6 3
def qh5 := move 3 0 7 4
def qf6 := move 3 7 5 5

noncomputable def after (x : Ply) := (Game.initial.play e3).play x

def opposite (p q : Position) := matching (Mirror.pos (p.atClock 0)) (q.atClock 0)

/-- Even identical clocks and histories are unnecessary. For a win,
the attacker would have to win also against fresh draw counters. -/
theorem conflict {c : Color} {g h : Game} (r : Reachable g) (s : Reachable h)
    (t : opposite g.current h.current) (a : WinsFrom c g) (b : WinsFrom c h) : False :=
  (restart s b).exclusive ((Mirror.reverse (restart r a)).lower (matching_same t) le_rfl)

/-- One way of reaching the direct board uses two queen moves. -/
def detour (x y m : Ply) :=
  let first := run .initial [e3,e6,x,m]
  let second := run .initial [e3,e6,y,m]
  let z := move y.dst.file y.dst.rank x.dst.file x.dst.rank
  Exec.legal second.current z && opposite first.current (step second z).current

theorem shortE : detour qe2 qf3 qe7 := by decide +kernel
theorem shortF : detour qf3 qe2 qf6 := by decide +kernel

variable {x y m : Ply}

theorem forbid (r : Reachable (after e6)) (w : WinsFrom .black (after e6))
    (l : IsLegalPly (after e6).current x) (j : IsLegalPly (after e6).current y)
    (test : detour x y m) (left : Keeps .black ((after e6).play x) m)
    (right : Keeps .black ((after e6).play y) m) : False := by
  simp only [detour,Bool.and_eq_true,run_cons,run_nil,step_eq,Exec.legal_iff] at test
  have lr := (r.play (Shadow.can_play w l)).play left.1
  have jr := (r.play (Shadow.can_play w j)).play right.1
  exact conflict lr (jr.play (Shadow.can_play right.2 test.1)) test.2 left.2
    (right.2.reply (by change Color.white ≠ Color.black; decide) test.1)

theorem threats : IsLegalPly (after e6).current qe2 ∧ IsLegalPly (after e6).current qf3 := by
  have h : valid initialPosition [e3,e6,qe2] ∧ valid initialPosition [e3,e6,qf3] := by
    decide +kernel
  simp only [valid,Bool.and_eq_true,Exec.legal_iff,Exec.play_eq] at h
  exact ⟨h.1.2.2.1,h.2.2.2.1⟩

theorem neither (r : Reachable (after e6)) (w : WinsFrom .black (after e6))
    (mem : m ∈ [qe7,qf6])
    (left : Keeps .black ((after e6).play qe2) m)
    (right : Keeps .black ((after e6).play qf3) m) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact forbid r w threats.1 threats.2 shortE left right
  exact forbid r w threats.2 threats.1 shortF right left

end Tempo

end Chess.Delay
