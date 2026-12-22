module

public import ChessPerfectPlay.Chess5154.Delay

@[expose] public section

/-!
# Where can a common answer to two legal moves land?
-/

namespace Chess.Delay

open Bits

namespace Geometry

variable {b : Board} {s t : State} {p : Position} {m : Ply} {v : Piece} {k z : Square}

/-- Lines of attack. Use the same six kernel-checked bit tables. -/
def strikes (a : Atlas) (v : Piece) (x y : Square) :=
  match v.kind with
  | .king => has (royal x) y
  | .knight => has (jump x) y
  | .pawn => has (pawn v.color x) y
  | .bishop => has (diagonal x) y && empty a x y
  | .rook => has (straight x) y && empty a x y
  | .queen => (has (straight x) y || has (diagonal x) y) && empty a x y

theorem strikes_iff {a : Atlas} (ok : Fits a b) (u : Piece) (x y : Square) :
    strikes a u x y = true ↔ PieceAttacks b u x y := by
  cases h : u.kind <;> simp [strikes,PieceAttacks,h,clear ok,ray,Bits.slope,leap,near]
  all_goals tauto

/-- Either a checked king moves or the destination captures or interposes.
The hypotheses explicitly exclude the two complications of castling by
another king on a raw board and indirect removal by en passant. -/
theorem target (leg : IsLegalPly p m) (king : p.board k = some ⟨p.turn,.king⟩)
    (castle : p.board (kingHome p.turn) = some ⟨p.turn,.king⟩ → kingHome p.turn = k)
    (off : p.enPassantTarget = none) (src : p.board z = some v) (other : v.color = p.turn.other)
    (hit : PieceAttacks p.board v z k) (fixed : m.src ≠ k) :
    m.dst = z ∨ OnOpenSegment z k m.dst := by
  by_contra! bad
  obtain ⟨pc,on,turn,_,free,_,motion⟩ := leg.1
  have plain : castleSide? pc m = none := by
    cases e : castleSide? pc m with
    | none => rfl
    | some side =>
      obtain ⟨kind,start,_⟩ := Progress.castle_info e motion
      rw [turn] at start
      rw [start] at on
      exact (fixed (start.trans (castle (by rw [on]; cases pc; simp_all only)))).elim
  have toK : k ≠ m.dst := by
    rintro rfl
    simp [DestinationAllowed,king] at free
  have fromZ : z ≠ m.src := by
    rintro rfl
    cases Option.some.inj (src.symm.trans on)
    exact Cover.apart _ (other.symm.trans turn)
  have stays (x : Square) (a : x ≠ m.dst) (b : x ≠ m.src) : applyBoard p m x = p.board x := by
    simp [applyBoard,on,plain,IsEnPassant,off,a,b]
  apply leg.2
  refine ⟨k,(stays _ toK fixed.symm).trans king,z,v,(stays _ bad.1.symm fromZ).trans src,
    other,?_⟩
  have path : PathClear p.board z k → PathClear (applyBoard p m) z k := by
    intro h x hx
    have toX : x ≠ m.dst := by rintro rfl; exact bad.2 hx
    have fromX : x ≠ m.src := by
      rintro rfl
      rw [h _ hx] at on
      cases on
    exact (stays _ toX fromX).trans (h _ hx)
  cases u : v.kind <;> simp only [PieceAttacks,u] at hit ⊢
  all_goals first | exact hit | exact ⟨hit.1,hit.2.1,path hit.2.2⟩

def point (z : Square) := 2^index z

theorem point_iff (z x : Square) : has (point z) x = true ↔ x = z := by
  simp [point,has,Nat.testBit_two_pow,inj.eq_iff,eq_comm]

def alert (s : State) (k z : Square) :=
  let p := s.pos
  (p.board z).any fun v ↦
    decide (v.color = p.turn.other ∧ p.board k = some ⟨p.turn,.king⟩ ∧
      (p.board (kingHome p.turn) = some ⟨p.turn,.king⟩ → kingHome p.turn = k) ∧
      p.enPassantTarget = none) && strikes s.atlas v z k

def evasion (s : State) (k z : Square) :=
  if alert s k z then point z ||| path z k else full

theorem evasions (ok : s.Ok) (leg : IsLegalPly s.pos m) (ne : m.src ≠ k) :
    has (evasion s k z) m.dst = true := by
  rw [evasion]
  split
  · rename_i e
    simp only [alert,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,strikes_iff ok] at e
    obtain ⟨v,atV,⟨other,king,unique,off⟩,hit⟩ := e
    rw [has_or,Bool.or_eq_true,point_iff,has_path]
    exact target leg king unique off atV other hit ne
  rw [has,full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact bound _


def unowned (s : State) := except (s.atlas (owned s.pos.turn))

theorem available (ok : s.Ok) (leg : IsLegalPly s.pos m) :
    has (unowned s) m.dst = true := by
  obtain ⟨pc,src,turn,_,allow,_⟩ := leg.1
  have free : owned s.pos.turn (s.pos.board m.dst) = false := by
    unfold DestinationAllowed at allow
    cases e : s.pos.board m.dst with
    | none => rfl
    | some u =>
      rw [e] at allow
      simp [owned,allow.1,Cover.apart]
  rw [unowned,has_except,ok _ _,free]
  rfl

def findKing (s : State) : Square :=
  cell (s.atlas (on s.pos.turn .king)).log2

/-- A move legal in both positions. Even with incorrect hints
k,x,y this list is an upper bound. When the block and capture squares
are incompatible, only one source need be considered. -/
def common (s t : State) (k x y : Square) : List Ply :=
  let free := unowned s &&& unowned t
  let block := evasion s k x &&& evasion t k y &&& free
  let army := if nonempty block then s.atlas (owned s.pos.turn) else point k
  (list army).flatMap fun u ↦
    match s.pos.board u with
    | none => []
    | some pc =>
      let reach := if u = k then free else block
      (list (targets pc u &&& reach)).flatMap fun z ↦
        (Exec.requests pc z).map fun pr ↦ ⟨u,z,pr⟩

theorem included (l : s.Ok) (r : t.Ok) (k x y : Square) (p : IsLegalPly s.pos m)
    (q : IsLegalPly t.pos m) : m ∈ common s t k x y := by
  have free := Bool.and_eq_true_iff.mpr ⟨available l p,available r q⟩
  rw [←has_and] at free
  let block := evasion s k x &&& evasion t k y &&& (unowned s &&& unowned t)
  have bound (ne : m.src ≠ k) : has block m.dst = true := by
    unfold block
    rw [has_and,has_and,evasions (z := x) l p ne,
      evasions (z := y) r q ne,free]
    rfl
  obtain ⟨pc,atX,turn,ne,_,pr,shape⟩ := p.1
  simp only [common,List.mem_flatMap,mem_list]
  refine ⟨m.src,?_,?_⟩
  · split
    · rw [l _ _,atX]
      simp [owned,turn]
    · rename_i h
      rw [point_iff]
      exact Classical.byContradiction fun n ↦ h ((nonempty_iff _).mpr ⟨_,bound n⟩)
  rw [atX]
  simp only [List.mem_flatMap,mem_list,List.mem_map]
  refine ⟨m.dst,?_,_,Exec.request_mem pr,rfl⟩
  rw [has_and,destination shape ne turn,Bool.true_and]
  split
  · exact free
  · exact bound (by assumption)

end Geometry

end Chess.Delay
