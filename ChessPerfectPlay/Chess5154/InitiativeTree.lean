module

public import ChessPerfectPlay.Chess5154.Collision

@[expose] public section

/-!
# Following every winning choice from the initial game

An edge keeps the attacker's win. Every legal opponent reply is
such an edge. The two colors are treated together.
-/

namespace Chess.Comparison

open Mirror Initiative

variable {c : Color} {g h u : Game} {p q : Position} {m : Ply}

inductive Pursuit (c : Color) (g : Game) : Game → Prop
  | stay : Pursuit c g g
  | play {h : Game} {m : Ply} (before : Pursuit c g h) (leg : IsLegalAction h (.play m))
      (preserve : h.current.turn = c → WinsFrom c (h.play m)) : Pursuit c g (h.play m)

theorem Pursuit.join (s : Pursuit c g h) (t : Pursuit c h u) : Pursuit c g u := by
  induction t with
  | stay => exact s
  | play _ l w ih => exact ih.play l w

theorem Pursuit.reach (s : Pursuit c g h) (r : Reachable g) : Reachable h := by
  induction s with
  | stay => exact r
  | play _ l _ ih => exact ih.play l

theorem Pursuit.wins (s : Pursuit c g h) (a : WinsFrom c g) : WinsFrom c h := by
  induction s with
  | stay => exact a
  | @play t m _ l w ih =>
    by_cases turn : t.current.turn = c
    · exact w turn
    exact ih.reply turn l.2

theorem Pursuit.length (s : Pursuit c g h) : g.previous.length ≤ h.previous.length := by
  induction s with
  | stay => exact le_rfl
  | play _ _ _ ih => exact Nat.le_succ_of_le ih

theorem Pursuit.strict (s : Pursuit c g h) (ne : h ≠ g) :
    g.previous.length < h.previous.length := by
  cases s with
  | stay => contradiction
  | play old _ _ => exact Nat.lt_succ_of_le old.length

theorem Pursuit.answer (s : Pursuit c g h) (w : WinsFrom c h) (d : h.current.turn ≠ c)
    (l : IsLegalPly h.current m) : Pursuit c g (h.play m) :=
  s.play ⟨w.live fun mat ↦ mat.2 ⟨_,l⟩,l⟩ fun eq ↦ (d eq).elim

/-- Relax the continuation to an empty past and a fresh clock. -/
theorem restart (r : Reachable g) (w : WinsFrom c g) : Threat c (g.current.atClock 0) := by
  have race := ((History.wins_iff c r).mp w).1
  exact (History.Race.lower race (SamePosition.atClock _ 0).symm
    (Nat.zero_le _)).threat (fun _ ↦ by change 0 < 100; decide)

/-- Virtual positions may have a target only if a legal move can
produce the fields used here. No earlier history is assumed. -/
def Flag (p : Position) :=
  p.enPassantTarget = none ∨ ∃ x a, IsLegalPly x a ∧
    p = (applyPly x a).atClock p.halfmoveClock

theorem Flag.after (l : IsLegalPly p m) : Flag (applyPly p m) :=
  .inr ⟨p,m,l,rfl⟩

theorem Flag.actual (r : Reachable g) : Flag g.current := by
  cases r with
  | initial => exact .inl rfl
  | play _ leg => exact Flag.after leg.2

theorem Flag.clock (ok : Flag p) (n : ℕ) : Flag (p.atClock n) := by
  rcases ok with empty|⟨x,a,leg,eq⟩
  · exact .inl empty
  exact .inr ⟨_,_,leg,congrArg (fun v ↦ v.atClock n) eq⟩

theorem Flag.mirror (ok : Flag p) : Flag (pos p) := by
  rcases ok with empty|⟨x,a,leg,eq⟩
  · exact .inl (by simp [pos,empty])
  exact .inr ⟨_,_,Mirror.legal.mpr leg,by rw [Mirror.next]; exact congrArg pos eq⟩

/-- q gives the opponent the move on the same pieces. The real
winner c gets at least its real castling rights as defender in q.
The opponent gets at most its own rights from the real board. -/
structure OtherTurn (c : Color) (p q : Position) : Prop where
  compare : Covers c p (pos q)
  turn : q.turn = c.other
  safe : ¬InCheck p.board c
  flag : Flag q

theorem OtherTurn.of_game (t : h.current.turn = c)
    (r : Reachable h) (a : Covers c p h.current) : OtherTurn c p (pos h.current) := by
  have safe := Royal.last_safe r
  rw [t] at safe
  refine ⟨by rw [pos_pos]; exact a,congrArg Color.other t,?_,(Flag.actual r).mirror⟩
  intro check
  rw [a.board] at check
  exact safe ((Mirror.inCheck (c := c.other)).mp (by simpa using check))

theorem OtherTurn.clock (a : OtherTurn c p q) (k : ℕ) :
    OtherTurn c p (q.atClock k) :=
  ⟨⟨a.compare.board,a.compare.left,a.compare.right⟩,a.turn,a.safe,a.flag.clock k⟩

def Rival (c : Color) (p : Position) :=
  ∃ q, OtherTurn c p q ∧ Threat c.other q

theorem rival_of_game (r : Reachable h) (w : WinsFrom c h) (t : h.current.turn = c)
    (eq : Covers c p h.current) : Rival c p :=
  ⟨_,(OtherTurn.of_game t r eq).clock 0,Mirror.reverse (restart r w)⟩

theorem OtherTurn.loan (c : Color) (safe : ¬InCheck p.board c) (k : ℕ) :
    OtherTurn c p (toMove p c.other k) := by
  refine ⟨⟨?_,?_,?_⟩,rfl,safe,.inl rfl⟩
  · exact (board_board _).symm
  · simp only [castling,rights_rights]; exact Sub.refl _ _
  exact Sub.refl _ _

end Chess.Comparison
