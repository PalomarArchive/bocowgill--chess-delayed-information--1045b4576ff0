module

public import ChessPerfectPlay.Chess5154.DelayQueen

@[expose] public section

/-!
# If a White win needs no early fork, Black can collect the queen on move three
-/

namespace Chess.Delay

open Comparison ProofE2E3 Raid

namespace Third

/-- A pair of consecutive moves in the actual game, retaining its history. -/
noncomputable def both (g : Game) (x m : Ply) := (g.play x).play m

noncomputable def start := Game.initial.play e3

noncomputable def setup (m y : Ply) := (both start (decode 3372) m).play y

noncomputable def landed (m y r : Ply) := (setup m y).play r

def h5 := Line.move 3 0 7 4
def g4 := Line.move 3 0 6 3
def f7 := Line.move 7 4 5 6
def e6 := Line.move 6 3 4 5
def queenOut := Line.move 3 7 7 3
def queenUp := Line.move 3 7 5 5

theorem startAt : start.current = sStart.pos := position.symm

theorem extend {g : Game} {x m : Ply} {c : Color} {n : ℕ}
    (win : WinsFrom c g) (turn : g.current.turn ≠ c)
    (leg : IsLegalPly g.current x) (ok : Keeps c (g.play x) m)
    (inner : Early c (both g x m) n) : Early c g (n+1) := by
  obtain ⟨u,y,z,path,lt,bad⟩ := inner
  have trail := (Pursuit.stay (c := c) (g := g)).answer win turn leg
  refine ⟨u,y,z,(trail.play ok.1 (fun _ ↦ ok.2)).join path,?_,bad⟩
  change _ < g.previous.length + 1 + 1 + 2*n at lt
  omega

def BothChecks (m r : Ply) :=
  WinsFrom .white (landed m queenOut r) ∧ WinsFrom .white (landed m queenUp r)

theorem second {g : State} {m r : Ply}
    (whereAt : (both start (decode 3372) m).current = g.pos)
    (b : Bound g 2 (decode 3807) (decode 3821) [r])
    (win : WinsFrom .white start) (ok : Keeps .white (start.play (decode 3372)) m) :
    Early .white start 4 ∨ BothChecks m r := by
  have h := boundRisk b whereAt ok.2 (by change Color.black ≠ Color.white; decide)
  rcases h with soon|⟨z,mem,l,t⟩
  · have leg : IsLegalPly start.current (decode 3372) := by rw [startAt]; exact gateStart.right
    exact .inl (extend win (by change Color.black ≠ Color.white; decide) leg ok soon)
  cases List.mem_singleton.mp mem
  exact .inr ⟨l.2,t.2⟩

theorem risk (win : WinsFrom .white start) :
    Early .white start 4 ∨ BothChecks h5 f7 ∨ BothChecks g4 e6 := by
  have w := boundRisk gateStart startAt win (by change Color.black ≠ Color.white; decide)
  rcases w with soon|⟨m,mem,_,sel⟩
  · exact .inl soon
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · have atH : (both start (decode 3372) (decode 231)).current = sH5.pos := by
      change applyPly (applyPly start.current _) _ = _
      simp only [startAt,sH5,via,descend,State.pos_go,ite_true]
    exact (second atH gateH5 win sel).imp_right Or.inl
  have atG : (both start (decode 3372) (decode 222)).current = sG4.pos := by
    change applyPly (applyPly start.current _) _ = _
    simp only [startAt,sG4,via,descend,State.pos_go,ite_true]
  exact (second atG gateG4 win sel).imp_right Or.inr

/-- Against the queen on f6 there is a recapture by Black's queen
keeping castling rights on both wings. -/
def line (m r : Ply) := [e3,decode 3372,m,queenUp,r]

theorem atLine (m r : Ply) : Line.run .initial (line m r) = landed m queenUp r := by
  simp only [line,Line.run_cons,Line.run_nil]
  rfl

def took (m r : Ply) :=
  let g := Line.run .initial (line m r)
  let t := Line.step g ⟨queenUp.dst,r.dst,none⟩
  let size (p : Position) (c : Color) := (Exec.squares.filter fun x ↦
    (p.board x).any fun v ↦ decide (v.color = c)).length
  Line.valid initialPosition (line m r) && Exec.legal g.current ⟨queenUp.dst,r.dst,none⟩ &&
  decide (g.current.turn = .black ∧ t.current.turn = .white ∧
    t.current.castlingRights = .initial ∧ size t.current .white = 15 ∧ size t.current .black = 15) &&
  (Exec.squares.all fun z ↦ decide (t.current.board z ≠ some ⟨.white,.queen⟩)) &&
  decide (t.current.board r.dst = some ⟨.black,.queen⟩)

theorem material : took h5 f7 ∧ took g4 e6 := by decide +kernel

noncomputable def after (m r : Ply) := (landed m queenUp r).play ⟨queenUp.dst,r.dst,none⟩

theorem collect {m r : Ply} (w : BothChecks m r) (test : took m r) : WinsFrom .white (after m r) := by
  simp only [took,atLine,Bool.and_eq_true,decide_eq_true_eq,Exec.legal_iff] at test
  exact w.2.reply (by rw [test.1.1.2.1]; decide) test.1.1.1.2

theorem queen (win : WinsFrom .white start) :
    Early .white start 4 ∨ WinsFrom .white (after h5 f7) ∨ WinsFrom .white (after g4 e6) :=
  (risk win).imp_right (Or.imp (fun w ↦ collect w material.1) (fun w ↦ collect w material.2))

end Third

end Chess.Delay
