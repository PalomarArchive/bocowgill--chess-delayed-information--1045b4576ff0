module

public import ChessPerfectPlay.Chess5154.DelayConflict
public import ChessPerfectPlay.Chess5154.DelaySeat

@[expose] public section

/-!
# Real winning strategies must distinguish destinations by move three
-/

namespace Chess.Delay

namespace Tempo

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option Elab.async false

variable {g : Game} {s : Strategy} {x m a b : Ply}

structure Distinguishes (s : Strategy) (g : Game) (a b : Ply) : Prop where
  reached : Reachable g
  turn : g.current.turn = .white
  wouldWin : Force s g
  same : observes g.current a b
  left : IsLegalAction g (.play a)
  right : IsLegalAction g (.play b)
  differs : s (g.play a) ≠ s (g.play b)

theorem responds (reach : Reachable g) (turn : g.current.turn = .white) (h : Force s g)
    (legal : Doors g.current)
    (queen : ∀ a ∈ slides, g.current.board a.src = some ⟨.white,.queen⟩) :
    (∃ a ∈ slides, ∃ b ∈ slides, Distinguishes s g a b) ∨
    ∃ m, Shares g m ∧ ∀ a ∈ slides, s (g.play a) = .play m ∧ Force s ((g.play a).play m) := by
  by_cases diff : ∃ a ∈ slides, ∃ b ∈ slides, s (g.play a) ≠ s (g.play b)
  · obtain ⟨u,hu,v,hv,d⟩ := diff
    have same := List.all_eq_true.mp (List.all_eq_true.mp design.1 u hu) v hv
    exact .inl ⟨u,hu,v,hv,reach,turn,h,by simp [observes,queen u hu,same],
      Shadow.can_play h.win (legal _ hu),Shadow.can_play h.win (legal _ hv),d⟩
  have qa : qe2 ∈ slides := by simp [slides]
  obtain ⟨m,eq,_⟩ := h.next turn (legal _ qa)
  have shared (a : Ply) (ha : a ∈ slides) :
      s (g.play a) = .play m ∧ Keeps .black (g.play a) m ∧ Force s ((g.play a).play m) := by
    obtain ⟨u,used,kept⟩ := h.next turn (legal _ ha)
    have same : s (g.play a) = s (g.play qe2) :=
      Classical.byContradiction fun e ↦ diff ⟨_,ha,_,qa,e⟩
    cases Action.play.inj (used.symm.trans (same.trans eq))
    exact ⟨used,kept⟩
  exact .inr ⟨m,fun a ha ↦ (shared a ha).2.1,fun a ha ↦ ⟨(shared a ha).1,(shared a ha).2.2⟩⟩

/-- Every winning Black player must tell two queen slides apart, or
must tell apart a pair from a fixed six-entry catalogue one move later.
In the latter case there is no single legal reply. The actual Black
player may see all other information and face no subsequent restriction. -/
theorem lightSquares (h : Force s .initial) :
    ∃ x ∈ Opening.black, s (Game.initial.play e3) = .play x ∧
      ((∃ a ∈ slides, ∃ b ∈ slides, Distinguishes s (after x) a b) ∨
      ∃ m, Shares (after x) m ∧ ∃ e ∈ offers,
        s ((after x).play e.q) = .play m ∧
        let t := (((after x).play e.q).play m)
        Cross t.current e.a e.b ∧ Distinguishes s t e.a e.b) := by
  obtain ⟨x,legal,acts,r,w⟩ := h.ePawn
  have ok := (allMoves x legal).1
  refine ⟨x,legal,acts,?_⟩
  rcases responds r rfl w ok (marked x legal) with early|⟨u,all,next⟩
  · exact .inl early
  obtain ⟨e,mem,test⟩ := six legal r w.win all
  have data := offered mem
  obtain ⟨selected,win⟩ := next _ data.1
  have here := (r.play (Shadow.can_play w.win (ok _ data.1))).play (all _ data.1).1
  have pattern := data.2.2.2
  have queen := test.queen
  refine .inr ⟨u,all,e,mem,selected,test,here,rfl,win,?_,
    Shadow.can_play win.win test.left,Shadow.can_play win.win test.right,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true queen,pattern⟩
  intro eq
  obtain ⟨d,left,l,_⟩ := win.next rfl test.left
  obtain ⟨f,right,j,_⟩ := win.next rfl test.right
  cases Action.play.inj (left.symm.trans (eq.trans right))
  exact test.clash ⟨_,l.1.2,j.1.2⟩

/-- Distinguishing here concerns the reaction to a particular last move.
The rule has no constraints at all on positions later in the game. -/
def BlindToLightQueen (s : Strategy) :=
  ∀ g : Game, Reachable g → g.current.turn = .white →
    (g.previous.length = 2 ∨ g.previous.length = 4) →
    ∀ a b : Ply, observes g.current a b →
    IsLegalAction g (.play a) → IsLegalAction g (.play b) →
    s (g.play a) = s (g.play b)

theorem notBlind (h : Force s .initial) : ¬BlindToLightQueen s := by
  intro equal
  obtain ⟨x,_,_,⟨a,_,b,_,d⟩|⟨m,_,e,_,_,_,d⟩⟩ := lightSquares h
  · exact d.differs (equal _ d.reached d.turn (.inl rfl) _ _ d.same d.left d.right)
  exact d.differs (equal _ d.reached d.turn (.inr rfl) _ _ d.same d.left d.right)

end Tempo

end Chess.Delay
