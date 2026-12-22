module

public import ChessPerfectPlay.Chess5154.CutPlan

@[expose] public section

/-!
# History-sensitive checkpoints

The first alternative can record an exact prefix with a special event.
One proof gives both a strategy against arbitrary play and a necessary
condition for a win in the precise reduced game.
-/

namespace Chess

open Cover Threat

inductive Visited (T : Game → Prop) : Game → Prop
  | now {g} (here : T g) : Visited T g
  | later {g m} (was : Visited T g) (legal : IsLegalAction g (.play m)) : Visited T (g.play m)

structure Checkpoint (d : Color) (I T : Game → Prop) : Prop where
  first : I .initial
  own : ∀ {g}, I g → g.current.turn = d → ∃ m, IsLegalPly g.current m ∧
    (Live g → I (g.play m) ∨ T (g.play m))
  other : ∀ {g m}, I g → g.current.turn = d.other → IsLegalAction g (.play m) →
    I (g.play m) ∨ T (g.play m)

namespace Checkpoint

variable {d : Color} {I T : Game → Prop} (plan : Checkpoint d I T)

include plan

theorem force : ForcesEnd d fun t o ↦ o = .win d.other → Visited T t := by
  apply EndRegion.sound (I := fun g ↦ I g ∨ Visited T g)
  constructor
  · exact .inl plan.first
  · intro g o hi res win
    rcases hi with h | done
    · cases res with
      | checkmate hm =>
        have ht := congrArg Color.other (Outcome.win.inj win)
        rw [Color.other_other,Color.other_other] at ht
        obtain ⟨m,hl,_⟩ := plan.own h ht
        exact (hm.2 ⟨_,hl⟩).elim
      | _ => cases win
    exact done
  · intro g hi live turn
    rcases hi with h | done
    · obtain ⟨m,hl,next⟩ := plan.own h turn
      exact ⟨.play m,⟨live,hl⟩,(next live).imp_right Visited.now⟩
    obtain ⟨m,hl⟩ := live.hasMove
    exact ⟨.play m,⟨live,hl⟩,Or.inr (done.later ⟨live,hl⟩)⟩
  intro g a hi turn ha
  cases a with
  | claimDraw => exact fun win ↦ by cases win
  | play m =>
    rcases hi with h | done
    · exact (plan.other h (Color.other_of_ne turn.symm).symm ha).imp_right Visited.now
    exact Or.inr (done.later ha)

private theorem seek {g : Game} (reach : Reachable g) (h : Fresh d.other g) (hi : I g) :
    ∃ t, Reachable t ∧ Fresh d.other t ∧ T t := by
  have advance : ∃ m, IsLegalAction g (.play m) ∧ Fresh d.other (g.play m) ∧
      (I (g.play m) ∨ T (g.play m)) := by
    by_cases ht : g.current.turn = d
    · obtain ⟨m,hl,next⟩ := plan.own hi ht
      have live := live_of_fresh h ⟨_,hl⟩
      exact ⟨_,⟨live,hl⟩,(h.reply (ht.trans_ne (Ne.symm (apart _))) hl).1,next live⟩
    have turn := (Color.other_of_ne (Ne.symm ht)).symm
    obtain ⟨m,hl,tree,clock,step⟩ := h.tree.choose_attack h.clock turn
    have leg : IsLegalAction g (.play m) := ⟨live_of_fresh h ⟨_,hl⟩,hl⟩
    exact ⟨_,leg,h.extend tree clock step,plan.other hi turn leg⟩
  obtain ⟨m,hl,fresh,next|done⟩ := advance
  · have smaller := fresh.earlier _ List.mem_cons_self
    exact seek (reach.play hl) fresh next
  exact ⟨_,reach.play hl,fresh,done⟩
termination_by rank d.other g.current
decreasing_by exact smaller

theorem necessary (win : Wins d.other) : ∃ t, Reachable t ∧ Fresh d.other t ∧ T t :=
  plan.seek .initial ⟨(wins_iff _).mp win,Nat.zero_le _,fun _ hp ↦ (List.not_mem_nil hp).elim⟩
    plan.first

end Checkpoint
end Chess
