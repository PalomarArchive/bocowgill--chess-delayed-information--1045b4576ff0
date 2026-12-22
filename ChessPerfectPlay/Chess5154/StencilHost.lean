module

public import ChessPerfectPlay.Chess5154.StencilStep

@[expose] public section

/-!
# Accounting for every legal opponent move
-/

namespace Chess.Small.Stencil

def prepared (G : Grid) (v : Piece) (x : Square) :=
  decide ((v.kind = .pawn → x.rank.val ≠ home v.color) ∧
    (v.kind = .king → some ⟨v.color,.rook⟩ ∉ G (rookHome v.color .kingside) ∧
      some ⟨v.color,.rook⟩ ∉ G (rookHome v.color .queenside)))

def ahead (c : Color) (x y : Square) :=
  match c with
  | .white => decide (x.rank.val + 1 = y.rank.val)
  | .black => decide (y.rank.val + 1 = x.rank.val)

def plausible (G : Grid) (v : Piece) (x y : Square) :=
  if v.kind = .pawn then
    ahead v.color x y &&
      (decide (x.file = y.file ∧ none ∈ G y) ||
        (decide (fileDistance x y = 1) &&
          (G y).any fun o ↦ o.any fun w ↦ decide (w.color = v.color.other ∧ w.kind ≠ .king)))
  else hit (sparse G) v x y && (G y).any (landing v.color)

variable {r : Rules} {G H : Grid} {p : Position} {m : Ply} {v : Piece} {x y : Square}

theorem Fits.restrict (h : Fits G p.board)
    (col : v.color = p.turn) (ready : prepared G v m.src)
    (off : p.enPassantTarget = none) (ne : m.src ≠ m.dst) (dst : DestinationAllowed p m)
    (mo : PieceMovement p v m) :
    plausible G v m.src m.dst ∧ castleSide? v m = none := by
  obtain ⟨pawn,king⟩ := of_decide_eq_true ready
  by_cases k : v.kind = .pawn
  · refine ⟨?_,by simp [castleSide?,k]⟩
    rw [plausible,ite_eq_left k,Bool.and_eq_true,Bool.or_eq_true]
    rw [PieceMovement,k] at mo
    simp only at mo
    rcases mo with single|double|take|ep
    · obtain ⟨file,empty,forward⟩ := single
      have yes := h m.dst
      rw [empty] at yes
      refine ⟨?_,.inl (decide_eq_true ⟨file,yes⟩)⟩
      cases t : v.color <;> simp [ahead,t] at forward ⊢ <;> assumption
    · have start := double.2.2.2
      specialize pawn k
      cases t : v.color <;> simp [t,home] at pawn start <;> simp [start.1] at pawn
    · obtain ⟨⟨file,forward⟩,w,atW,them,non⟩ := take
      have yes := h m.dst
      rw [atW] at yes
      refine ⟨?_,.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true file,
        List.any_eq_true.mpr ⟨_,yes,?_⟩⟩)⟩
      · cases t : v.color <;> simp [ahead,t] at forward ⊢ <;> assumption
      simp [them,non]
    · simp [IsEnPassant,off] at ep
  have no : ¬ IsCastling p v m := by
    rintro ⟨s,pc,_,_,_,rook,_⟩
    have eq : v.kind = .king := by rw [pc]
    have occ := h (rookHome p.turn s)
    rw [rook,←col] at occ
    cases s
    · exact (king eq).1 occ
    exact (king eq).2 occ
  have hit : PieceAttacks p.board v m.src m.dst := by
    cases e : v.kind <;> simp only [PieceAttacks,PieceMovement,e] at mo ⊢
    all_goals first | exact ⟨ne,mo.resolve_right no⟩ | exact ⟨ne,mo⟩ | exact mo | exact (k e).elim
  refine ⟨?_,?_⟩
  · rw [plausible,ite_eq_right k,Bool.and_eq_true,hit_iff,col]
    exact ⟨change h.possible hit,List.any_eq_true.mpr
      ⟨_,h _,(lands p m).mpr dst⟩⟩
  cases eq : castleSide? v m with
  | none => rfl
  | some side =>
    obtain ⟨_,first,last,_⟩ := Progress.castle_info eq mo
    have kind : v.kind = .king := by
      by_contra bad
      simp [castleSide?,bad] at eq
    rw [PieceAttacks,kind,first,last] at hit
    have too : ∀ c s, ¬fileDistance (kingHome c) (castleKingDestination c s) ≤ 1 := by
      intro c s
      cases c <;> cases s <;> decide
    exact (too _ _ hit.2.1).elim

def ordinary (R : Rect) (v : Piece) (y : Square) :=
  decide (v.kind = .pawn → y.rank.val ≠ R.last v.color)

theorem after (pr : Profile r) (leg : r.legal p m) (on : p.board m.src = some v)
    (col : v.color = p.turn) (ready : prepared G v m.src)
    (off : p.enPassantTarget = none) (normal : ordinary r.rect v m.dst)
    (castle : castleSide? v m = none) :
    (applyPly p m).board = update p.board v m ∧
    (applyPly p m).enPassantTarget = none := by
  refine effect on off castle ?_ (of_decide_eq_true ready).1
  by_cases pawn : v.kind = .pawn
  · apply pr.pawn leg
    · rw [on]
      cases v
      simp_all only
    rw [←col]
    exact of_decide_eq_true normal pawn
  obtain ⟨w,atW,_,_,_,none,_⟩ := (r.effect leg).2.2.1
  rw [on] at atW
  cases Option.some.inj atW
  exact none pawn

/-- A definitely present, surviving defender attacks the new king
square even on the densest board allowed *after* the move. -/
def forbidden (G : Grid) (v : Piece) (x y : Square) :=
  decide (v.kind = .king) && Exec.squares.any fun z ↦
    (G z).any fun o ↦ o.any fun u ↦
      decide (u.color = v.color.other ∧ z ≠ x ∧ z ≠ y ∧ G z = [some u]) &&
      hit (dense (put G v x y)) u z y

theorem Fits.allowed (h : Fits G p.board) (leg : r.legal p m)
    (col : v.color = p.turn) (eq : (applyPly p m).board = update p.board v m) :
    ¬forbidden G v m.src m.dst := by
  intro bad
  simp only [forbidden,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,Option.any_eq_true,
    hit_iff] at bad
  obtain ⟨k,z,_,o,_,u,_,⟨them,a,b,there⟩,t⟩ := bad
  apply (r.effect leg).2.2.2
  change InCheck (applyPly p m).board p.turn
  refine ⟨m.dst,?_,z,u,?_,them.trans (congrArg Color.other col),change (h.move eq).sure t⟩
  · rw [eq,update,ite_eq_left rfl]
    cases v
    simp_all only
  rw [eq,update,ite_eq_right b,ite_eq_right a]
  exact h.exact there

end Chess.Small.Stencil
