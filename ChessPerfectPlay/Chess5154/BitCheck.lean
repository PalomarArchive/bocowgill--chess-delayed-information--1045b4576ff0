module

public import ChessPerfectPlay.Chess5154.BitLines
public import ChessPerfectPlay.Chess5154.BitState

@[expose] public section

/-!
# Testing checks by looking outward from the attacked square

Leapers and pawns require just a membership test. The remaining candidates
are the aligned enemy sliders. A bitwise intersection with the occupied
squares decides the open-path condition for each such candidate.
-/

namespace Chess.Bits

variable {a : Atlas} {b : Board}

def empty (a : Atlas) (x y : Square) := !nonempty (a occupied &&& path x y)

theorem clear (ok : Fits a b) (x y : Square) :
    empty a x y = true ↔ PathClear b x y := by
  unfold Fits at ok
  rw [empty,Bool.not_eq_true', ← Bool.not_eq_true, nonempty_iff]
  simp only [has_and,
    Bool.and_eq_true,has_path,ok,occupied, Option.isSome_iff_ne_none,PathClear]
  grind

def threatens (a : Atlas) (c : Color) (y : Square) :=
  nonempty ((a (on c .knight) &&& jump y) ||| (a (on c .pawn) &&& pawn c.other y) |||
    (a (on c .king) &&& royal y)) ||
  (list ((a (slide c .rook) &&& straight y) ||| (a (slide c .bishop) &&& diagonal y))).any
    fun x ↦ empty a x y

private theorem matching (b : Board) (c : Color) (x y : Square) :
    ((b x = some ⟨c,.knight⟩ ∧ leap y x) ∨
     (b x = some ⟨c,.pawn⟩ ∧ PawnAttacks c.other y x) ∨
     (b x = some ⟨c,.king⟩ ∧ near y x) ∨
     ((((b x = some ⟨c,.rook⟩ ∨ b x = some ⟨c,.queen⟩) ∧ ray y x) ∨
       ((b x = some ⟨c,.bishop⟩ ∨ b x = some ⟨c,.queen⟩) ∧ slope y x)) ∧
       PathClear b x y)) ↔
    ∃ pc, b x = some pc ∧ pc.color = c ∧ PieceAttacks b pc x y := by
  rw [leap_flip, ← pawn_flip, near_flip, ray_flip, slope_flip]
  constructor
  · rintro (⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨⟨e|e,ne,dir⟩|⟨e|e,ne,dir⟩,cl⟩)
    · exact ⟨_,e,rfl,h⟩
    · exact ⟨_,e,rfl,h⟩
    · exact ⟨_,e,rfl,h⟩
    · exact ⟨_,e,rfl,ne,dir,cl⟩
    · exact ⟨_,e,rfl,ne,dir.imp_right Or.inl,cl⟩
    · exact ⟨_,e,rfl,ne,dir,cl⟩
    · exact ⟨_,e,rfl,ne,Or.inr (Or.inr dir),cl⟩
  rintro ⟨⟨d,k⟩,e,rfl,attack⟩
  cases k with
  | knight => exact Or.inl ⟨e,attack⟩
  | pawn => exact Or.inr (Or.inl ⟨e,attack⟩)
  | king => exact Or.inr (Or.inr (Or.inl ⟨e,attack⟩))
  | rook => exact Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨.inl e,attack.1,attack.2.1⟩,attack.2.2⟩))
  | bishop => exact Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨.inl e,attack.1,attack.2.1⟩,attack.2.2⟩))
  | queen =>
    refine Or.inr (Or.inr (Or.inr ⟨?_,attack.2.2⟩))
    rcases attack.2.1 with f|r|t
    · exact .inl ⟨.inr e,attack.1,.inl f⟩
    · exact .inl ⟨.inr e,attack.1,.inr r⟩
    · exact .inr ⟨.inr e,attack.1,t⟩

theorem threatens_iff (ok : Fits a b) (c : Color) (y : Square) :
    threatens a c y = true ↔ IsAttackedBy b c y := by
  have eq : ∀ f x, has (a f) x = f (b x) := ok
  simp only [threatens,Bool.or_eq_true,nonempty_iff,List.any_eq_true,mem_list,has_or,
    has_and,Bool.and_eq_true,eq,on,slide,decide_eq_true_eq,has_straight,has_diagonal,
    has_royal,has_jump,has_pawn,clear ok,IsAttackedBy,← matching]
  rw [← exists_or]
  simp only [or_assoc]

def alarm (a : Atlas) (c : Color) : Bool :=
  (list (a (on c .king))).any (threatens a c.other)

theorem alarm_iff (ok : Fits a b) (c : Color) : alarm a c = true ↔ InCheck b c := by
  have eq : ∀ f x, has (a f) x = f (b x) := ok
  simp only [alarm,List.any_eq_true,mem_list,eq,on,decide_eq_true_eq,
    threatens_iff ok,InCheck]

end Chess.Bits
