module

public import ChessPerfectPlay.Chess5154.SixGuard

@[expose] public section

/-!
# One reply per landing square or else a change of king square
-/

namespace Chess.Small.Six

open Exec

def reduced (y : Square) : Zone := fun x k ↦
  room x k ∧ (y = d5 ∨ y = f5 → k ≠ .queen) ∧ (y = f3 → x ≠ e5)

instance (y x : Square) (k : PieceKind) : Decidable (reduced y x k) := by
  unfold reduced; infer_instance

def fromCell (f : Bool) (s : Square) : Square :=
  match s.file.val,s.rank.val with
  | 5,2 => perch f
  | 3,4 | 5,4 => ⟨4,3⟩
  | 2,4 => ⟨1,3⟩
  | 2,3 | 4,3 => ⟨3,2⟩
  | 1,3 | 2,1 | 1,2 => ⟨1,1⟩
  | _,_ => ⟨3,1⟩

def collect (f : Bool) (s : Square) : Ply := ⟨fromCell f s,s,none⟩
def idle (f : Bool) : Ply := ⟨perch f,perch (!f),none⟩
def answer (f : Bool) (s : Square) := if s ∈ cells then idle f else collect f s

set_option maxHeartbeats 18000000
set_option maxRecDepth 25000

theorem examinations (f : Bool) :
    moveTest room f (perch f) (perch (!f)) = true ∧
    (rim.all fun y ↦ moveTest (reduced y) f (fromCell f y) y) = true := by
  cases f <;> decide +kernel

variable {f : Bool} {p : Position} {m : Ply} {k : PieceKind}

theorem Play.withdrawn (h : Play f p m k) (out : m.dst ∉ cells) :
    FitsIn (reduced m.dst) (applyPly p m).board := by
  obtain ⟨_,_,_,highest,knight⟩ := h.exit out
  intro x hx v src
  have ne : x ≠ m.dst := fun e ↦ out (e ▸ hx)
  have diff : x ≠ m.src := by
    intro eq
    simp [h.effect,swap,eq,h.diff] at src
  have old : p.board x = some v := by simpa [h.effect,swap,ne,diff] using src
  obtain ⟨col,yes⟩ := h.core.inner.officers x hx v old
  refine ⟨col,yes,?_,fun eq t ↦ diff (t.trans (knight eq).symm)⟩
  intro dest kv
  have oldQueen : p.board x = bp .queen := by rw [old]; simp [bp,←col,←kv]
  have mover : p.board m.src = bp .queen := by rw [h.src,highest dest]
  exact diff (h.core.inner.queen _ hx _ h.within oldQueen mover)

theorem Play.back (h : Play f p m k) : (applyPly p m).turn = .white :=
  congrArg Color.other h.core.turn

theorem Play.paid (h : Play f p m k) (out : m.dst ∉ cells) :
    gardner.legal (applyPly p m) (collect f m.dst) ∧
    paid (p.board m.dst) + 2 ≤ paid ((applyPly p m).board m.dst) := by
  obtain ⟨land,notK,high,_⟩ := h.exit out
  have dst : (applyPly p m).board m.dst = bp k := by simp [h.effect,swap,bp]
  refine ⟨guard (List.all_eq_true.mp (examinations f).2 _ land) h.back ?_
    (h.withdrawn out) (.inr ⟨_,dst,notK⟩),by rw [dst]; exact high⟩
  intro i hi ne
  have diff : i ≠ m.src := fun e ↦ hi (e.symm ▸ h.within)
  simp [h.effect,swap,ne,diff,h.core.outer _ hi]

theorem wait {q : Position} (turn : q.turn = .white) (inside : Packed q.board)
    (outer : SameOutside (base f) q.board) :
    gardner.legal q (idle f) ∧ Core (!f) (applyPly q (idle f)) := by
  have a : perch f ∉ cells := by cases f <;> decide
  have b : perch (!f) ∉ cells := by cases f <;> decide
  have src : base f (perch f) = some ⟨.white,.king⟩ := by cases f <;> decide
  have dst : base f (perch (!f)) = none := by cases f <;> decide
  have leg : gardner.legal q (idle f) :=
    guard (examinations f).1 turn (fun i hi _ ↦ outer i hi) inside.officers
      (.inl ⟨(outer _ b).trans dst,by simp [src]⟩)
  have eq := board_eq leg ((outer _ a).trans src) rfl
  let r := (applyPly q (idle f)).board
  have fix (i) (hi : i ∈ cells) : r i = q.board i := by
    have sa : i ≠ (idle f).src := fun e ↦ a (show (idle f).src ∈ cells from e ▸ hi)
    have sb : i ≠ (idle f).dst := fun e ↦ b (show (idle f).dst ∈ cells from e ▸ hi)
    simp [r,eq,swap,sa,sb]
  refine ⟨leg,congrArg Color.other turn,?_,?_⟩
  · intro i hi
    have flip : ∀ z, swap (base f) (idle f).src (idle f).dst ⟨.white,.king⟩ z =
        base (!f) z := by
      have v : (squares.all fun z ↦
          decide (swap (base f) (idle f).src (idle f).dst ⟨.white,.king⟩ z = base (!f) z)) =
          true := by cases f <;> decide +kernel
      simpa using v
    rw [eq,← flip i]
    simp [swap,outer _ hi]
  constructor
  · exact fun i hi v e ↦ inside.officers i hi v ((fix i hi).symm.trans e)
  · exact fun i hi j hj s t ↦ inside.hole i hi j hj
      ((fix i hi).symm.trans s) ((fix j hj).symm.trans t)
  · exact fun i hi j hj s t ↦ inside.queen i hi j hj
      ((fix i hi).symm.trans s) ((fix j hj).symm.trans t)
  · exact fun e ↦ (fix b6 (by decide)).trans (inside.rook ((fix c6 (by decide)).symm.trans e))

end Chess.Small.Six
