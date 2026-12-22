module

public import ChessPerfectPlay.Chess5154.SixMove

@[expose] public section

/-!
# All external attacks land on eleven defended squares
-/

namespace Chess.Small.Six

open Exec

def rim : List Square :=
  [⟨3,2⟩,f3,⟨2,3⟩,f5,d5,⟨2,4⟩,⟨4,3⟩,⟨1,3⟩,⟨2,2⟩,⟨2,1⟩,⟨1,2⟩]

def points : PieceKind → ℕ
  | .pawn => 1
  | .knight | .bishop => 3
  | .rook => 5
  | .queen => 9
  | .king => 0

def paid (v : Option Piece) := v.elim 0 fun u ↦ points u.kind

def enters (f : Bool) (y : Square) :=
  (base f y).all fun v ↦ decide (v.color = .white ∧ v.kind ≠ .king)

def sentry (f : Bool) (y : Square) :=
  squares.any fun s ↦ decide (base f s = wp ∧ PawnAttacks .white s y)

/-- A queen is required on the two squares on which the e-pawn
must take. A knight on f3 must have vacated e5. -/
def tags (f : Bool) (x y : Square) (k : PieceKind) :=
  decide (y ∈ rim ∧ k ≠ .king ∧ paid (base f y) + 2 ≤ points k ∧
    (y = d5 ∨ y = f5 → k = .queen) ∧ (y = f3 → x = e5))

def census (f : Bool) :=
  cells.all fun x ↦ kinds.all fun k ↦
    if room x k then squares.all fun y ↦
      if gardner.rect.on y ∧ y ∉ cells ∧ enters f y ∧
          PieceAttacks (base f) ⟨.black,k⟩ x y then
        (k == .king && sentry f y) || tags f x y k
      else true
    else true

set_option maxHeartbeats 45000000
set_option maxRecDepth 25000

theorem measured (f : Bool) : census f = true := by cases f <;> decide +kernel

variable {p : Position} {m : Ply} {f : Bool} {k : PieceKind}

theorem Play.allowed (h : Play f p m k) : enters f m.dst = true := by
  obtain ⟨_,_,⟨_,_,_,_,e,_⟩,_⟩ := (show Legal gardner.rect true p m from h.legal)
  unfold DestinationAllowed at e
  rw [h.dst,h.core.turn] at e
  unfold enters
  cases v : base f m.dst with
  | none => rfl
  | some t => simp only [v] at e; exact decide_eq_true e

theorem Play.noKing (h : Play f p m k) (eq : k = .king) (protectedBy : sentry f m.dst) :
    False := by
  subst k
  simp only [sentry,List.any_eq_true,decide_eq_true_eq] at protectedBy
  obtain ⟨x,_,pawn,att⟩ := protectedBy
  have out : x ∉ cells := by
    intro i
    rw [bare f i] at pawn
    cases pawn
  have diff : x ≠ m.dst := by
    have e := att.1
    intro bad
    simp [fileDistance,bad] at e
  have src : x ≠ m.src := fun b ↦ out (b.symm ▸ h.within)
  have check : InCheck (applyPly p m).board .black := by
    rw [h.effect]
    exact ⟨m.dst,by simp [swap],x,⟨.white,.pawn⟩,
      by simp [swap,diff,src,h.core.outer x out,pawn,wp],rfl,att⟩
  have safe := (gardner.effect h.legal).2.2.2
  rw [h.core.turn] at safe
  exact safe check

theorem Play.exit (h : Play f p m k) (out : m.dst ∉ cells) :
    m.dst ∈ rim ∧ k ≠ .king ∧ paid (p.board m.dst) + 2 ≤ points k ∧
    (m.dst = d5 ∨ m.dst = f5 → k = .queen) ∧ (m.dst = f3 → m.src = e5) := by
  have s := List.all_eq_true.mp (measured f) _ h.within
  have test := List.all_eq_true.mp s _ (listed k)
  rw [ite_eq_left h.kind] at test
  have eval := List.all_eq_true.mp test m.dst (mem_squares _)
  have hit := sight (strip (fun _ ↦ bare f) h.core.outer) h.hit
  rw [ite_eq_left ⟨(gardner.effect h.legal).2.1,out,h.allowed,hit⟩] at eval
  rcases Bool.or_eq_true_iff.mp eval with one|ok
  · obtain ⟨eq,prot⟩ := Bool.and_eq_true_iff.mp one
    exact (h.noKing (eq_of_beq eq) prot).elim
  rw [h.dst]
  exact of_decide_eq_true ok

end Chess.Small.Six
