module

public import ChessPerfectPlay.Chess5154.DelayTestE2E3

@[expose] public section

/-!
# One exceptional opening and two possible early queen sacrifices
-/

namespace Chess.Delay

open Comparison ProofE2E3

namespace Third

variable {n k : ℕ} {s : State} {l r m : Ply}

theorem removes (g : Bound s n l r [m]) (le : n ≤ k)
    (dead : ¬Pairs k (descend s l r m false).pos) : ¬Pairs (k+1) s.pos := by
  intro ok
  obtain ⟨a,mem,h⟩ := g.best le ok
  cases List.mem_singleton.mp mem
  exact dead (follows h _)

theorem fourH : ¬Pairs 4 sH5.pos := removes gateH5 (by decide) noSacH5
theorem fourG : ¬Pairs 4 sG4.pos := removes gateG4 (by decide) noSacG4

theorem five : ¬Pairs 5 sStart.pos := by
  intro full
  obtain ⟨u,mem,h⟩ := gateStart.best (by decide) full
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact fourH (follows h true)
  exact fourG (follows h true)

theorem barred (g : Bound s n l r [m]) (ok : s.Ok) (a : Ply)
    (clash : s.legal a && !(s.go a).legal m) : ¬Lag (n+1) s.pos := by
  intro h
  obtain ⟨v,mem,always⟩ := g.must h
  cases List.mem_singleton.mp mem
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,ok.legal,
    (ok.go a).legal,State.pos_go] at clash
  exact clash.2 (always a clash.1).1

theorem threeH : ¬Lag 3 sH5.pos :=
  barred gateH5 okH5 (Line.move 6 6 6 5) (by decide +kernel)

theorem threeG : ¬Lag 3 sG4.pos :=
  barred gateG4 okG4 (Line.move 5 6 5 4) (by decide +kernel)

theorem four : ¬Lag 4 sStart.pos := by
  intro full
  obtain ⟨u,mem,h⟩ := gateStart.must full
  have after := (h _ gateStart.right).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · apply threeH
    simpa only [sH5,via,descend,State.pos_go,ite_true] using after
  · apply threeG
    simpa only [sG4,via,descend,State.pos_go,ite_true] using after

def e3 := Line.move 4 1 4 2

theorem position : sStart.pos = applyPly initialPosition e3 :=
  State.pos_go ..

theorem fourBound : ¬Lag 4 (applyPly initialPosition e3) := position ▸ four
theorem fiveBound : ¬Pairs 5 (applyPly initialPosition e3) := position ▸ five

end Third

end Chess.Delay
