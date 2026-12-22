module

public import ChessPerfectPlay.Chess5154.Stencil

@[expose] public section

/-!
# Uniform moves over diagrams with unknown pieces
-/

namespace Chess.Small.Stencil

/-- Two facts needed beyond the abstract rectangle interface. -/
structure Profile (r : Rules) : Prop where
  pawn : ∀ {p m}, r.legal p m → p.board m.src = some ⟨p.turn,.pawn⟩ →
    m.dst.rank.val ≠ r.rect.last p.turn → m.promotion = none
  officer : ∀ {p m v}, r.rect.on m.src → r.rect.on m.dst →
    p.board m.src = some v → v.color = p.turn → v.kind ≠ .pawn →
    m.src ≠ m.dst → DestinationAllowed p m → m.promotion = none →
    PieceAttacks p.board v m.src m.dst → ¬InCheck (applyBoard p m) p.turn → r.legal p m

private theorem attack {p : Position} {v : Piece} {m : Ply} (no : v.kind ≠ .pawn)
    (hit : PieceAttacks p.board v m.src m.dst) : PieceMovement p v m := by
  cases h : v.kind <;> simp only [PieceAttacks,PieceMovement,h] at hit no ⊢
  all_goals first | exact .inl hit.2 | exact hit.2 | exact hit | exact (no rfl).elim

theorem short (rr : Rect) (b : Bool) : Profile (mini rr b) where
  pawn := by
    rintro p m ⟨_,_,⟨v,src,_,_,_,pro,_⟩,_⟩ eq last
    cases Option.some.inj (src.symm.trans eq)
    change m.dst.rank.val ≠ rr.last p.turn at last
    simpa [Promotion,last] using pro
  officer := by
    intro p m v x y on col no ne dst pr hit safe
    exact ⟨x,y,⟨v,on,col,ne,dst,by simp [Promotion,no,pr],by simpa [Motion,no] using hit⟩,safe⟩

theorem long : Profile orthodox where
  pawn := by
    rintro p m ⟨⟨v,src,_,_,_,pro,_⟩,_⟩ eq last
    cases Option.some.inj (src.symm.trans eq)
    have no : ¬(match p.turn with
      | .white => m.dst.rank = 7
      | .black => m.dst.rank = 0) := by
      intro reaches
      apply last
      cases t : p.turn <;> simp only [t] at reaches <;> simp [orthodox,Rect.last,reaches]
    unfold ValidPromotion at pro
    dsimp only at pro
    rw [ite_eq_right (fun h ↦ no h.2)] at pro
    exact pro
  officer := by
    intro p m v _ _ on col no ne dst pr hit safe
    exact ⟨⟨v,on,col,ne,dst,by simp [ValidPromotion,no,pr],attack no hit⟩,safe⟩

def landing (c : Color) (o : Option Piece) :=
  o.all fun v ↦ decide (v.color = c.other ∧ v.kind ≠ .king)

theorem lands (p : Position) (m : Ply) :
    landing p.turn (p.board m.dst) = true ↔ DestinationAllowed p m := by
  unfold DestinationAllowed
  cases p.board m.dst <;> simp [landing]

variable {r : Rules} {G H : Grid} {p : Position} {m : Ply} {v : Piece} {c : Color}

def update (b : Board) (v : Piece) (m : Ply) : Board :=
  fun s ↦ if s = m.dst then some v else if s = m.src then none else b s

def home (c : Color) : ℕ := if c = .black then 6 else 1

theorem effect (on : p.board m.src = some v) (off : p.enPassantTarget = none)
    (ord : castleSide? v m = none) (pr : m.promotion = none)
    (never : v.kind = .pawn → m.src.rank.val ≠ home v.color) :
    (applyPly p m).board = update p.board v m ∧
    (applyPly p m).enPassantTarget = none := by
  constructor
  · change applyBoard p m = _
    unfold update
    simp [applyBoard,on,ord,pr,IsEnPassant,off,movedPiece]
  change nextEnPassantTarget p m = _
  have no : ¬(v.kind = .pawn ∧ IsPawnDoubleAdvance p.board v.color m.src m.dst) := by
    rintro ⟨k,_,_,_,a⟩
    specialize never k
    cases t : v.color <;> simp [t,home] at never a <;> simp [a.1] at never
  simp [nextEnPassantTarget,on,no]

/-- The moving piece and its two squares are explicit. The rest
of the board can be uncertain. We allow captures on any square
whose possible occupants all give permission. -/
def play (R : Rect) (c : Color) (G : Grid) (m : Ply) (H : Grid) :=
  decide (R.on m.src ∧ R.on m.dst ∧ m.src ≠ m.dst ∧ m.promotion = none) &&
  ((G m.src).any fun o ↦ o.any fun v ↦
    decide (G m.src = [some v] ∧ v.color = c ∧ v.kind ≠ .pawn ∧ castleSide? v m = none) &&
    (G m.dst).all (landing c) && hit (dense G) v m.src m.dst &&
    sub (put G v m.src m.dst) H)

theorem Fits.play (rule : Profile r) (h : Fits G p.board) (off : p.enPassantTarget = none)
    (turn : p.turn = c) (ok : Stencil.play r.rect c G m H) (secure : Stencil.safe H c) :
    r.legal p m ∧ Fits H (applyPly p m).board ∧ (applyPly p m).enPassantTarget = none := by
  simp only [Stencil.play,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.all_eq_true,Option.any_eq_true,hit_iff] at ok
  obtain ⟨⟨x,y,ne,pr⟩,o,_,w,_,⟨⟨⟨⟨single,col,no,ord⟩,land⟩,hit⟩,s⟩⟩ := ok
  have atX := h.exact single
  obtain ⟨eq,next⟩ := effect atX off ord pr (fun bad ↦ (no bad).elim)
  have final := (h.move eq).extend s
  refine ⟨rule.officer x y atX (col.trans turn.symm) no ne ?_ pr
    (change h.sure hit) ?_,final,next⟩
  · apply (lands _ _).mp
    rw [turn]
    exact land _ (h _)
  rw [turn]
  exact final.safe secure

end Chess.Small.Stencil
