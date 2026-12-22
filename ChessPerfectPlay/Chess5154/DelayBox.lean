module

public import ChessPerfectPlay.Chess5154.Delay
public import ChessPerfectPlay.Chess5154.StencilHost

@[expose] public section

/-!
# All ordinary replies from an uncertain chessboard
-/

namespace Chess.Delay

open Chess.Small Chess.Small.Stencil

namespace Box

/-- A possible double advance. We even omit the intermediate clearance
test. Landing on an occupied square is still excluded for a pawn push. -/
def double (G : Grid) (v : Piece) (x y : Square) :=
  decide (v.kind = .pawn ∧ x.file = y.file ∧ none ∈ G y ∧
    x.rank.val = home v.color ∧ y.rank.val = if v.color = .white then 3 else 4)

def may (G : Grid) (v : Piece) (x y : Square) :=
  decide (x ≠ y) && (double G v x y || plausible G v x y)

variable {G H : Grid} {p : Position} {v : Piece} {m : Ply} {c : Color}

/-- The observed turn is the opponent's. There is no en passant
target because the last move was an officer or single pawn move. -/
theorem possible (fit : Fits G p.board) (off : p.enPassantTarget = none)
    (col : v.color = p.turn) (ne : m.src ≠ m.dst)
    (dst : DestinationAllowed p m) (mo : PieceMovement p v m) (plain : castleSide? v m = none) :
    may G v m.src m.dst := by
  rw [may,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  refine ⟨ne,?_⟩
  by_cases pawn : v.kind = .pawn
  · rw [PieceMovement,pawn] at mo
    simp only at mo
    rcases mo with single|dbl|take|ep
    · right
      rw [plausible,ite_eq_left pawn,Bool.and_eq_true,Bool.or_eq_true]
      obtain ⟨file,empty,fwd⟩ := single
      have yes := fit m.dst
      rw [empty] at yes
      refine ⟨?_,.inl (decide_eq_true ⟨file,yes⟩)⟩
      cases t : v.color <;> simp [ahead,t] at fwd ⊢ <;> assumption
    · left
      obtain ⟨file,empty,_,ranks⟩ := dbl
      have yes := fit m.dst
      rw [empty] at yes
      refine decide_eq_true ⟨pawn,file,yes,?_⟩
      cases t : v.color <;> simp [home,t,Fin.ext_iff] at ranks ⊢ <;> exact ranks
    · right
      rw [plausible,ite_eq_left pawn,Bool.and_eq_true,Bool.or_eq_true]
      obtain ⟨⟨file,fwd⟩,w,on,them,non⟩ := take
      have yes := fit m.dst
      rw [on] at yes
      refine ⟨?_,.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true file,
        List.any_eq_true.mpr ⟨_,yes,?_⟩⟩)⟩
      · cases t : v.color <;> simp [ahead,t] at fwd ⊢ <;> assumption
      simp [them,non]
    · simp [IsEnPassant,off] at ep
  have no : ¬IsCastling p v m := by
    rintro ⟨s,u,x,y,_⟩
    cases s <;> cases t : p.turn <;>
      simp [castleSide?,u,x,y,t,castleKingDestination] at plain
  have hit : PieceAttacks p.board v m.src m.dst := by
    cases e : v.kind <;> simp only [PieceAttacks,PieceMovement,e] at mo ⊢
    all_goals first | exact ⟨ne,mo.resolve_right no⟩ | exact ⟨ne,mo⟩ | exact mo | exact (pawn e).elim
  right
  rw [plausible,ite_eq_right pawn,Bool.and_eq_true,hit_iff,col]
  exact ⟨change fit.possible hit,List.any_eq_true.mpr ⟨_,fit _,(lands p m).mpr dst⟩⟩

/-- Only two coordinates change. All coordinates at which inclusion
fails must be among these two. -/
def missing (G H : Grid) :=
  Exec.squares.filter fun x ↦ !(G x).all fun a ↦ decide (a ∈ H x)

def accommodates (G H : Grid) (v : Piece) (x y : Square) :=
  decide (none ∈ H x ∧ some v ∈ H y) && (missing G H).all fun z ↦ decide (z = x ∨ z = y)

theorem normal_covered (fit : Fits G p.board) (off : p.enPassantTarget = none)
    (on : p.board m.src = some v) (plain : castleSide? v m = none)
    (ok : accommodates G H v m.src m.dst) (pr : m.promotion = none) :
    Fits H (applyPly p m).board := by
  simp only [accommodates,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  intro z
  change applyBoard p m z ∈ H z
  simp only [applyBoard,on,plain,IsEnPassant,off,reduceCtorEq,false_and,and_false,ite_false,movedPiece,pr]
  split_ifs with eq eq
  · subst z; exact ok.1.2
  · subst z; exact ok.1.1
  have miss : z ∉ missing G H := fun bad ↦ (ok.2 z bad).elim (by assumption) (by assumption)
  simp only [missing,List.mem_filter,Exec.mem_squares,true_and,Bool.not_eq_true',
    Bool.not_eq_false,List.all_eq_true,decide_eq_true_eq] at miss
  exact miss _ (fit _)


def shifted (G : Grid) (c : Color) (s : CastleSide) :=
  put (put G ⟨c,.rook⟩ (rookHome c s) (castleRookDestination c s))
    ⟨c,.king⟩ (kingHome c) (castleKingDestination c s)

def castle (G : Grid) (c : Color) (out : List Grid) (s : CastleSide) :=
  !(hit (sparse G) ⟨c,.rook⟩ (kingHome c) (rookHome c s)) ||
    out.any (sub (shifted G c s))

variable {out : List Grid}

theorem castled {s : CastleSide} (fit : Fits G p.board) (on : p.board m.src = some v)
    (mo : PieceMovement p v m) (hc : castleSide? v m = some s)
    (pr : ValidPromotion v m) (ok : castle G v.color out s) :
    ∃ H ∈ out, Fits H (applyPly p m).board := by
  obtain ⟨king,x,y,_⟩ := Progress.castle_info hc mo
  have check : hit (sparse G) ⟨v.color,.rook⟩ (kingHome v.color) (rookHome v.color s) := by
    rw [hit_iff]
    refine change fit.possible ?_
    refine ⟨?_,?_,?_⟩
    · cases v.color <;> cases s <;> decide
    · cases v.color <;> cases s <;> decide
    simp only [PieceMovement,king] at mo
    rcases mo with short|⟨t,pc,_,dst,_,_,path,_⟩
    · rw [x,y] at short
      have clear : ∀ c s, ¬fileDistance (kingHome c) (castleKingDestination c s) ≤ 1 := by
        intro c s; cases c <;> cases s <;> decide
      exact (clear _ _ short.1).elim
    · have eq : v.color = p.turn := congrArg Piece.color pc
      rw [←eq] at dst path
      have inj : ∀ c, Function.Injective (castleKingDestination c) := by
        intro c a b; cases c <;> cases a <;> cases b <;> decide
      cases inj _ (dst.symm.trans y)
      rwa [x] at path
  simp only [castle,check,Bool.not_true,Bool.false_or,List.any_eq_true] at ok
  obtain ⟨H,mem,good⟩ := ok
  refine ⟨_,mem,Fits.extend ?_ good⟩
  have no : m.promotion = none := by simpa [ValidPromotion,king] using pr
  have pc : Piece.mk v.color .king = v := by cases v; simp_all only
  intro z
  change applyBoard p m z ∈ _
  simp only [applyBoard,on,hc,movedPiece,no,shifted,put,←x,←y,pc]
  split_ifs <;> first | exact List.mem_singleton_self _ | exact fit z

/-- Universal quantification is over possible pieces and destinations,
including an overestimate of enemy moves. The output may depend on them.
For pawns a promotion would require another transition rule, so reject. -/
def transition (G : Grid) (out : List Grid) (v : Piece) (x y : Square) :=
  !may G v x y ||
    (ordinary orthodox.rect v y && out.any fun H ↦ accommodates G H v x y)

def advances (G : Grid) (c : Color) (out : List Grid) :=
  castle G c out .kingside && castle G c out .queenside &&
  Exec.squares.all fun x ↦ (G x).all fun o ↦ o.all fun v ↦
    decide (v.color ≠ c) || Exec.squares.all (transition G out v x)

theorem next (fit : Fits G p.board) (off : p.enPassantTarget = none)
    (turn : p.turn = c) (ok : advances G c out) (leg : IsLegalPly p m) :
    ∃ H ∈ out, Fits H (applyPly p m).board := by
  obtain ⟨v,on,col,ne,dst,pr,mo⟩ := leg.1
  rw [advances,Bool.and_eq_true,Bool.and_eq_true] at ok
  cases a : castleSide? v m with
  | some s =>
    apply castled fit on mo a pr
    rw [col,turn]
    cases s
    · exact ok.1.1
    · exact ok.1.2
  | none =>
    have present := fit m.src
    rw [on] at present
    have all := ok.2
    simp only [List.all_eq_true,Exec.mem_squares,forall_const,Option.all_eq_true,
      Bool.or_eq_true,decide_eq_true_eq] at all
    have good := (all _ _ present _ rfl).resolve_left (not_not.mpr (col.trans turn)) m.dst
    rw [transition,possible fit off col ne dst mo a,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,List.any_eq_true] at good
    obtain ⟨normal,H,mem,useH⟩ := good
    refine ⟨_,mem,normal_covered fit off on a useH ?_⟩
    by_cases pawn : v.kind = .pawn
    · have endRank := of_decide_eq_true normal pawn
      apply long.pawn (p := p) leg
      · rw [on,←col]; cases v; simp_all only
      · rwa [←col]
    simpa [ValidPromotion,pawn] using pr

end Box

end Chess.Delay
