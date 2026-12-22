module

public import ChessPerfectPlay.Chess5154.SixBoard

@[expose] public section

/-!
# Why the rook cannot leave the first two files while the pieces shuffle
-/

namespace Chess.Small.Six

open Exec

scoped instance (a b s : ℕ) : Decidable (StrictlyBetween a b s) := by
  unfold StrictlyBetween; infer_instance

scoped instance (x y s : Square) : Decidable (OnOpenSegment x y s) := by
  unfold OnOpenSegment; infer_instance

scoped instance (b : Board) (x y : Square) : Decidable (PathClear b x y) :=
  decidable_of_iff ((squares.all fun s ↦
    decide (OnOpenSegment x y s → b s = none)) = true) (by simp [PathClear,imp_iff_not_or])

scoped instance (c : Color) (x y : Square) : Decidable (PawnAttacks c x y) := by
  unfold PawnAttacks
  cases c <;> simp only <;> infer_instance

scoped instance (b : Board) (v : Piece) (x y : Square) :
    Decidable (PieceAttacks b v x y) := by
  unfold PieceAttacks
  cases v.kind <;> simp only <;> infer_instance

def kinds : List PieceKind := [.pawn,.knight,.bishop,.rook,.queen,.king]

theorem listed (k : PieceKind) : k ∈ kinds := by cases k <;> decide

def fill (y : Square) : Board := fun z ↦
  if z ∈ cells ∧ z ≠ y then bp .knight else none

set_option maxHeartbeats 2200000

/-- Strip everything except the five occupied sites. In particular, no
long sideways move can cross another site to reach the vacant one. -/
theorem shape {x y : Square} {k : PieceKind} (hx : x ∈ cells) (hy : y ∈ cells)
    (neq : x ≠ y) (legal : room x k)
    (lock : x = c6 → k = .rook → y = b6)
    (hit : PieceAttacks (fill y) ⟨.black,k⟩ x y) :
    room y k ∧ (y = b6 → x = c6) ∧ (y = c6 → k = .rook → x = b6) := by
  have t : (cells.all fun i ↦ cells.all fun j ↦ kinds.all fun a ↦
      decide (i ≠ j → room i a → (i = c6 → a = .rook → j = b6) →
        PieceAttacks (fill j) ⟨.black,a⟩ i j →
        room j a ∧ (j = b6 → i = c6) ∧ (j = c6 → a = .rook → i = b6))) = true :=
    by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at t
  exact t x hx y hy k (listed k) neq legal lock hit

theorem stayed {b : Board} {x y : Square} {k : PieceKind}
    (h : Packed b) (hx : x ∈ cells) (hy : y ∈ cells) (ne : x ≠ y)
    (source : b x = bp k) (empty : b y = none)
    (hit : PieceAttacks b ⟨.black,k⟩ x y) :
    Packed (swap b x y ⟨.black,k⟩) := by
  have sub : Sub (fill y) b := by
    intro z hz
    unfold fill
    split
    next he => exact (he.2 (h.hole z he.1 y hy hz empty)).elim
    rfl
  have lock (e : x = c6) (t : k = .rook) : y = b6 := by
    subst x k
    exact h.hole _ hy _ (by decide) empty (h.rook source)
  have geom := shape hx hy ne (k := k) (h.officers _ hx _ source).2 lock (sight sub hit)
  let a := swap b x y ⟨.black,k⟩
  have hole (i) (hi : i ∈ cells) (e : a i = none) : i = x := by
    by_cases dst : i = y
    · simp [dst,a,swap] at e
    by_contra n
    simp [a,swap,dst,n] at e
    exact dst (h.hole i hi y hy e empty)
  have queen (i) (hi : i ∈ cells) (e : a i = bp .queen) :
      i ≠ x ∧ b (if i = y then x else i) = bp .queen := by
    by_cases dst : i = y
    · subst i
      simp [a,swap,bp] at e
      exact ⟨ne.symm,by simpa [e] using source⟩
    by_cases n : i = x
    · simp [n,a,swap,ne,bp] at e
    exact ⟨n,by simpa [a,swap,n,dst] using e⟩
  constructor
  · intro i hi v src
    by_cases dst : i = y
    · subst i
      simp [swap] at src
      subst v
      exact ⟨rfl,geom.1⟩
    by_cases n : i = x
    · simp [n,swap,ne] at src
    exact h.officers i hi v (by simpa [swap,dst,n] using src)
  · intro i hi j hj ei ej
    exact (hole i hi ei).trans (hole j hj ej).symm
  · intro i hi j hj ei ej
    obtain ⟨ni,oldi⟩ := queen i hi ei
    obtain ⟨nj,oldj⟩ := queen j hj ej
    have eq := h.queen _ (by split <;> assumption) _ (by split <;> assumption) oldi oldj
    split_ifs at eq <;> grind
  · intro e
    by_cases dst : c6 = y
    · subst y
      simp [swap,bp] at e
      have fromB := geom.2.2 rfl e
      simp [swap,fromB,show b6 ≠ c6 by decide]
    have away : c6 ≠ x := fun h ↦ by simp [swap,dst,h.symm,bp] at e
    have before := h.rook (by simpa [swap,dst,away] using e)
    have nb : b6 ≠ y := fun h ↦ away (geom.2.1 h.symm).symm
    simp [swap,nb,before]

end Chess.Small.Six
