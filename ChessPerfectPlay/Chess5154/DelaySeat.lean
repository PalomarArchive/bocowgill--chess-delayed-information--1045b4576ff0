module

public import ChessPerfectPlay.Chess5154.DelayLight

@[expose] public section

/-!
# Following a single hypothetical Black winning strategy from the frozen game
-/

namespace Chess.Delay

namespace Tempo

/-- Keep one strategy fixed even when White deviates. -/
def Force (s : Strategy) (g : Game) :=
  IsLegalStrategy .black s ∧
  ∀ w, IsLegalStrategy .white w → ResultsIn w s g (.win .black)

variable {s : Strategy} {g : Game} {m : Ply}

theorem Force.win (h : Force s g) : WinsFrom .black g := by
  refine ⟨s,h.1,fun w b hw _ eq ↦ ?_⟩
  change b = s at eq
  exact eq.symm ▸ h.2 w hw

theorem Force.respond (h : Force s g) (turn : g.current.turn = .black) :
    ∃ m, s g = .play m ∧ IsLegalAction g (.play m) ∧ Force s (g.play m) := by
  obtain ⟨_,leg,_⟩ := h.win.choose turn
  obtain ⟨m,sel,ok⟩ := (h.2 fallback (fallback_legal _)).chosen leg.1
  simp only [selectedAction,turn] at sel
  refine ⟨m,sel,⟨leg.1,ok⟩,h.1,fun w hw ↦ ?_⟩
  exact Prefix.step (h.2 w hw) (by simp only [selectedAction,turn,sel]) ok

theorem Force.follow (h : Force s g) (turn : g.current.turn = .white)
    (l : IsLegalPly g.current m) : Force s (g.play m) := by
  classical
  have act := Shadow.can_play h.win l
  refine ⟨h.1,fun w hw ↦ ?_⟩
  have start := h.2 (WinsFrom.change w g (.play m)) (WinsFrom.legal_change hw act)
  have step := Prefix.step start (by simp [selectedAction,turn,WinsFrom.change]) l
  apply step.agree
  intro t ht
  have ne : t ≠ g := by
    change g.previous.length + 1 ≤ _ at ht
    rintro rfl
    omega
  simp [selectedAction,WinsFrom.change,ne]

theorem Force.next (h : Force s g) (turn : g.current.turn = .white)
    (l : IsLegalPly g.current m) :
    ∃ z, s (g.play m) = .play z ∧ Keeps .black (g.play m) z ∧ Force s ((g.play m).play z) := by
  obtain ⟨z,v,a,u⟩ := (h.follow turn l).respond (by change g.current.turn.other = _; rw [turn]; rfl)
  exact ⟨z,v,⟨a,u.win⟩,u⟩

theorem Force.ePawn (h : Force s .initial) :
    ∃ x ∈ Opening.black, s (Game.initial.play e3) = .play x ∧
      Reachable (after x) ∧ Force s (after x) := by
  have first := one e3 (.inl rfl)
  obtain ⟨x,v,a,w⟩ := h.next rfl first
  have start := Reachable.initial.play (Shadow.can_play h.win first)
  exact ⟨x,(Opening.reply_iff ((Opening.first_iff _).mp first) x).mp a.1.2,v,
    start.play a.1,w⟩

theorem Force.initial : Wins .black ↔ ∃ s, Force s .initial := by
  rw [←WinsFrom.initial]
  constructor
  · rintro ⟨s,leg,h⟩
    exact ⟨s,leg,fun w hw ↦ h w s hw leg rfl⟩
  rintro ⟨s,h⟩
  exact h.win

end Tempo

end Chess.Delay
