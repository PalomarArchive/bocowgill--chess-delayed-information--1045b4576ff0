module

public import ChessPerfectPlay.Chess5154.BitPatterns

@[expose] public section

/-!
# Open lines

Intersect two rook maps or two bishop maps and retain the squares
strictly between the endpoint indices. A pair of distinct, collinear
endpoints has no spurious common squares on either map.
-/

namespace Chess.Bits

def inside (x y : Square) : ℕ :=
  (2^max (index x) (index y) - 1) &&& except (2^(min (index x) (index y)+1) - 1)

theorem has_inside (x y z : Square) :
    has (inside x y) z = true ↔ StrictlyBetween (index x) (index y) (index z) := by
  rw [inside, has_and, has_except]
  simp only [has, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  unfold StrictlyBetween
  omega

def route (x y : Square) :=
  if x.file = y.file ∨ x.rank = y.rank then straight x &&& straight y
  else if fileDistance x y = rankDistance x y then diagonal x &&& diagonal y
  else 0

def path (x y : Square) : ℕ := inside x y &&& route x y

private theorem neq (x y : Square) : x ≠ y ↔ x.file ≠ y.file ∨ x.rank ≠ y.rank := by
  cases x; cases y
  simp only [ne_eq, Square.mk.injEq]
  tauto

set_option maxHeartbeats 4000000 in
theorem has_path (x y z : Square) : has (path x y) z = true ↔ OnOpenSegment x y z := by
  rw [path,has_and,Bool.and_eq_true, has_inside,route]
  have zero : has 0 z = false := by simp [has]
  split_ifs <;> simp only [has_and,Bool.and_eq_true,has_straight,has_diagonal,
    ray,slope,neq,zero,Bool.false_eq_true,and_false]
  all_goals
    simp only [OnOpenSegment,index,fileDistance,rankDistance,Nat.dist,StrictlyBetween,
      ne_eq,Fin.ext_iff] at *
  · omega
  · omega
  · tauto

theorem leap_flip (x y : Square) : leap x y ↔ leap y x := by
  simp only [leap,fileDistance,rankDistance,Nat.dist]
  omega

theorem near_flip (x y : Square) : near x y ↔ near y x := by
  simp only [near,neq,fileDistance,rankDistance,Nat.dist,ne_eq,Fin.ext_iff]
  omega

theorem pawn_flip (c : Color) (x y : Square) :
    PawnAttacks c x y ↔ PawnAttacks c.other y x := by
  cases c <;> simp only [PawnAttacks,Color.other,fileDistance,Nat.dist] <;> omega

theorem ray_flip (x y : Square) : ray x y ↔ ray y x := by simp [ray,eq_comm]

theorem slope_flip (x y : Square) : slope x y ↔ slope y x := by
  simp only [slope,neq,fileDistance,rankDistance,Nat.dist,ne_eq,Fin.ext_iff]
  omega

end Chess.Bits
