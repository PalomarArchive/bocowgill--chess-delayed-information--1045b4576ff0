module

public import ChessPerfectPlay.Chess5154.ReturnCheck

@[expose] public section

/-!
# Local uncertainty on the board
-/

namespace Chess.Small.Stencil

open Exec

/-- Each square gets a list of possible occupants. There need be no
independence assumption on the actual positions represented. Soundness
requires the checks on every member of the larger product set. -/
abbrev Grid := Square → List (Option Piece)

def Fits (G : Grid) (b : Board) : Prop := ∀ x, b x ∈ G x

def fits (G : Grid) (b : Board) :=
  squares.all fun x ↦ decide (b x ∈ G x)

@[simp] theorem fits_iff {G : Grid} {b : Board} : fits G b = true ↔ Fits G b := by
  simp [fits,Fits]

def put (G : Grid) (v : Piece) (x y : Square) : Grid :=
  fun s ↦ if s = y then [some v] else if s = x then [none] else G s

def sub (G H : Grid) := squares.all fun s ↦ (G s).all fun o ↦ decide (o ∈ H s)

def mobile (G : Grid) (v : Piece) (x y : Square) :=
  decide (none ∈ G x ∧ some v ∈ G y)

def dummy : Option Piece := some ⟨.white,.pawn⟩

/-- Maximal and minimal sets of occupied squares. Only their effect
on free paths is used. A forced-empty square has no possible piece. -/
def dense (G : Grid) : Board := fun x ↦ if G x = [none] then none else dummy
def sparse (G : Grid) : Board := fun x ↦ if none ∈ G x then none else dummy

instance (a b s : ℕ) : Decidable (StrictlyBetween a b s) := by
  unfold StrictlyBetween; infer_instance

instance (x y s : Square) : Decidable (OnOpenSegment x y s) := by
  unfold OnOpenSegment; infer_instance

instance (b : Board) (x y : Square) : Decidable (PathClear b x y) :=
  decidable_of_iff ((squares.all fun s ↦
    decide (OnOpenSegment x y s → b s = none)) = true) (by simp [PathClear,imp_iff_not_or])

instance (c : Color) (x y : Square) : Decidable (PawnAttacks c x y) := by
  unfold PawnAttacks
  cases c <;> simp only <;> infer_instance

instance (b : Board) (v : Piece) (x y : Square) :
    Decidable (PieceAttacks b v x y) := by
  unfold PieceAttacks
  cases v.kind <;> simp only <;> infer_instance

def hit (b : Board) (v : Piece) (x y : Square) := decide (PieceAttacks b v x y)

@[simp] theorem hit_iff {b : Board} {v : Piece} {x y : Square} :
    hit b v x y = true ↔ PieceAttacks b v x y := decide_eq_true_iff

variable {G H : Grid} {a b : Board} {v : Piece} {x y : Square} {c : Color}

theorem change (empty : ∀ s, a s = none → b s = none)
    (h : PieceAttacks a v x y) : PieceAttacks b v x y := by
  have free : PathClear a x y → PathClear b x y := fun k z t ↦ empty z (k z t)
  cases e : v.kind <;> simp only [PieceAttacks,e] at h ⊢
  all_goals first | exact h | exact ⟨h.1,h.2.1,free h.2.2⟩

theorem Fits.exact (h : Fits G b) {o : Option Piece} (one : G x = [o]) : b x = o :=
  List.mem_singleton.mp (one ▸ h x)

theorem Fits.extend (h : Fits G b) (s : sub G H) : Fits H b := by
  simp only [sub,List.all_eq_true,mem_squares,decide_eq_true_eq,forall_const] at s
  exact fun x ↦ s x _ (h x)

theorem Fits.sure (h : Fits G b) : ∀ s, dense G s = none → b s = none := by
  intro s e
  exact h.exact (by simpa [dense,dummy] using e)

theorem Fits.possible (h : Fits G b) : ∀ s, b s = none → sparse G s = none := by
  intro s e
  have i := h s
  rw [e] at i
  simp [sparse,i]

theorem Fits.move (h : Fits G b) (update : a =
    fun s ↦ if s = y then some v else if s = x then none else b s) :
    Fits (put G v x y) a := by
  intro s
  simp only [update]
  unfold put
  split_ifs <;> first | exact h _ | exact List.mem_singleton_self _

theorem Fits.stay (h : Fits G b) (update : a =
    fun s ↦ if s = y then some v else if s = x then none else b s)
    (ok : mobile G v x y) : Fits G a := by
  obtain ⟨u,w⟩ := of_decide_eq_true ok
  intro s
  simp only [update]
  split_ifs with eq eq
  · subst s; exact w
  · subst s; exact u
  exact h s

/-- A conservative test for king safety. This can reject a safe board.
It cannot accept a board in which the protected color is in check. -/
def safe (G : Grid) (c : Color) :=
  squares.all fun y ↦ !(decide (some ⟨c,.king⟩ ∈ G y)) ||
    squares.all fun x ↦ (G x).all fun o ↦ o.all fun v ↦
      decide (v.color ≠ c.other) || !hit (sparse G) v x y

theorem Fits.safe (h : Fits G b) (ok : safe G c) : ¬ InCheck b c := by
  rintro ⟨z,k,w,p,src,col,attack⟩
  simp only [Stencil.safe,List.all_eq_true,Option.all_eq_true,mem_squares,forall_const,
    Bool.or_eq_true,← Bool.not_eq_true,Bool.not_eq_true',decide_eq_true_eq,hit_iff] at ok
  have zy := h z
  have wx := h w
  rw [k] at zy
  rw [src] at wx
  exact (((ok z).resolve_left (not_not.mpr zy) w _ wx p rfl).resolve_left
    (not_not.mpr col)) (change h.possible attack)

end Chess.Small.Stencil
