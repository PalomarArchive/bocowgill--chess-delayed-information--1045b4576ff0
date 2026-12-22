module

public import ChessPerfectPlay.Chess5154.Checkpoint
public import ChessPerfectPlay.Chess5154.Attrition
public import ChessPerfectPlay.Chess5154.Reset

@[expose] public section

/-!
# Paying a specified number of captures before resuming a defense

A raid ends exactly on the last required capture. The optional postcondition
can restrict all positions handed to a later strategy. An earlier mate
of the raiding army is excluded by the legal-move obligations. A prior
draw or a win by the raider needs no handoff.
-/

namespace Chess

open Cover Roster

namespace Raid

instance (c : Color) (x y : Square) : Decidable (PawnAttacks c x y) := by
  unfold PawnAttacks
  cases c <;> simp only <;> infer_instance

instance (p : Position) (pc : Piece) (m : Ply) : Decidable (IsEnPassant p pc m) := by
  unfold IsEnPassant
  infer_instance

def hit (p : Position) (m : Ply) : Bool :=
  (p.board m.dst).isSome || (p.board m.src).any fun pc ↦ decide (IsEnPassant p pc m)

@[simp] theorem hit_iff (p : Position) (m : Ply) : hit p m = true ↔ IsCapture p m := by
  simp [hit, IsCapture, Option.any_eq_true, Option.isSome_iff_ne_none]

end Raid

/-- The indices give the remaining captures and remaining plies. -/
inductive Raid (d : Color) (Q : Position → Prop) : ℕ → ℕ → Position → Prop
  | done {n p} (goal : Q p) : Raid d Q 0 n p
  | own {k n p m} (positive : 0 < k) (turn : p.turn = d) (legal : IsLegalPly p m)
      (next : Raid d Q (k - (Raid.hit p m).toNat) n (applyPly p m)) : Raid d Q k (n+1) p
  | other {k n p} (positive : 0 < k) (turn : p.turn = d.other)
      (next : ∀ m, IsLegalPly p m → Raid d Q k n (applyPly p m)) : Raid d Q k (n+1) p

namespace Raid

variable {d : Color} {Q : Position → Prop} {k n : ℕ}

def Running (d : Color) (Q : Position → Prop) (k n : ℕ) (g : Game) : Prop :=
  ∃ t r, 0 < t ∧ Raid d Q t r g.current ∧ g.previous.length + r ≤ n ∧
    count d.other g.current.board + k = 16 + t

def Gate (d : Color) (Q : Position → Prop) (k n : ℕ) (g : Game) : Prop :=
  g.previous.length ≤ n ∧ count d.other g.current.board + k = 16 ∧
  g.current.turn = d.other ∧ g.current.halfmoveClock = 0 ∧ Q g.current

theorem checkpoint (plan : Raid d Q k n initialPosition) (pos : 0 < k) :
    Checkpoint d (Running d Q k n) (Gate d Q k n) := by
  constructor
  · exact ⟨k,n,pos,plan,by simp [Game.initial],by
      change count d.other initialBoard + k = _
      rw [Roster.initial]⟩
  · rintro g ⟨t,r,ht,path,len,pay⟩ turn
    cases path with
    | done => omega
    | other _ h => exact (apart d (h.symm.trans turn)).elim
    | @own _ _ _ m _ _ hl next =>
      refine ⟨m,hl,fun _ ↦ ?_⟩
      cases cap : hit g.current m with
      | false =>
        have eq := untouched d.other hl (by simp [← hit_iff, cap])
        simp only [cap,Bool.toNat_false,Nat.sub_zero] at next
        exact .inl ⟨_,_,ht,next,by simp only [Game.play,List.length_cons]; omega,
          by simp only [Game.play,eq,pay]⟩
      | true =>
        have capture := (hit_iff ..).mp cap
        have eq := captured hl capture
        rw [turn] at eq
        simp only [cap,Bool.toNat_true] at next
        by_cases enough : t = 1
        · subst t
          have finish : Q (applyPly g.current m) := by
            cases next with
            | done h => exact h
            | own h => omega
            | other h => omega
          exact .inr ⟨by simp only [Game.play,List.length_cons]; omega,
            by simp only [Game.play]; omega,congrArg Color.other turn,clock_zero (.inr capture),finish⟩
        exact .inl ⟨t-1,_,by omega,next,by simp only [Game.play,List.length_cons]; omega,
          by simp only [Game.play]; omega⟩
  · rintro g m ⟨t,r,ht,path,len,pay⟩ turn hl
    cases path with
    | done => omega
    | own _ h => exact (apart d (turn.symm.trans h)).elim
    | other _ _ next =>
      have eq := moving hl.2
      rw [turn] at eq
      exact .inl ⟨_,_,ht,next m hl.2,by simp only [Game.play,List.length_cons]; omega,
        by simp only [Game.play,eq,pay]⟩

theorem attrition (plan : Raid d Q k n initialPosition) (pos : 0 < k) : Attrition d k := by
  obtain ⟨s,leg,run⟩ := (plan.checkpoint pos).force
  refine ⟨_,leg,fun w b hw hb atSeat ↦ ?_⟩
  obtain ⟨t,o,path,passed⟩ := run w b hw hb atSeat
  refine ⟨_,_,path,fun win ↦ ?_⟩
  suffices ∀ g, Visited (Gate d Q k n) g → count d.other g.current.board + k ≤ 16 from
    this t (passed win)
  intro g h
  induction h with
  | now gate => exact gate.2.1.le
  | later _ hl ih => exact (Nat.add_le_add_right (nonincreasing _ hl.2) _).trans ih

theorem necessary (plan : Raid d Q k n initialPosition) (pos : 0 < k)
    (win : Wins d.other) : ∃ g, Reachable g ∧ Gate d Q k n g ∧ WinsFrom d.other g := by
  obtain ⟨g,r,h,gate⟩ := (plan.checkpoint pos).necessary win
  exact ⟨g,r,gate,(wins_after_reset r gate.2.2.2.1).mpr h.tree⟩

end Raid
end Chess
