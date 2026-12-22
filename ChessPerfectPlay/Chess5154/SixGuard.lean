module

public import ChessPerfectPlay.Chess5154.SixExit

@[expose] public section

/-!
# Verifying a response uniformly over hidden officers
-/

namespace Chess.Small.Six

open Exec

abbrev Zone := Square → PieceKind → Prop

def FitsIn (A : Zone) (b : Board) :=
  ∀ x ∈ cells, ∀ u, b x = some u → u.color = .black ∧ A x u.kind

def noRay (A : Zone) [∀ s k, Decidable (A s k)] (b : Board) :=
  !inCheck b .white && (squares.all fun z ↦ if b z = some ⟨.white,.king⟩ then
    cells.all fun x ↦ kinds.all fun k ↦ decide (A x k → ¬ PieceAttacks b ⟨.black,k⟩ x z)
    else true)

variable {A : Zone} [∀ s k, Decidable (A s k)]
  {p : Position} {a b : Board} {m : Ply} {f : Bool} {x y : Square} {v : Piece}

theorem hidden_safe (test : noRay A a = true) (bareA : ∀ s ∈ cells, a s = none)
    (out : SameOutside a b) (inside : FitsIn A b) : ¬InCheck b .white := by
  have sub := strip bareA out
  obtain ⟨normal,guard⟩ := Bool.and_eq_true_iff.mp test
  simp only [Bool.not_eq_true',← Bool.not_eq_true,inCheck_iff] at normal
  rintro ⟨z,e,u,⟨c,k⟩,src,col,atk⟩
  have he : c = .black := col
  subst c
  have oz : z ∉ cells := by
    intro i
    exact absurd (inside z i _ e).1 (by decide)
  have king := (out z oz).symm.trans e
  have hit := sight sub atk
  by_cases i : u ∈ cells
  · have g := List.all_eq_true.mp guard z (mem_squares _)
    rw [ite_eq_left king] at g
    have t := List.all_eq_true.mp (List.all_eq_true.mp g u i) k (listed _)
    exact of_decide_eq_true t (inside _ i _ src).2 hit
  exact normal ⟨z,king,u,_,(out u i).symm.trans src,rfl,hit⟩

/-- The destination of an outside capture is the only square besides the
six cells where input occupancy need not match the standing diagram. -/
def moveTest (A : Zone) [∀ s k, Decidable (A s k)] (f : Bool) (x y : Square) :=
  (base f x).any fun u ↦
    decide (gardner.rect.on x ∧ gardner.rect.on y ∧ x ≠ y ∧ x ∉ cells ∧ y ∉ cells ∧
      u.color = .white ∧ castleSide? u ⟨x,y,none⟩ = none ∧
      (u.kind = .pawn → y.rank.val ≠ gardner.rect.top) ∧
      PieceAttacks (base f) u x y) &&
    (cells.all fun i ↦ decide (¬ OnOpenSegment x y i)) &&
    noRay A (swap (base f) x y u)

def Border (a : Board) (y : Square) (b : Board) :=
  ∀ s, s ∉ cells → s ≠ y → b s = a s

theorem border_hit (out : Border a y b) (openLine : ∀ i ∈ cells, ¬OnOpenSegment x y i)
    (hit : PieceAttacks a v x y) : PieceAttacks b v x y := by
  have clear (h : PathClear a x y) : PathClear b x y := by
    intro z hz
    have free : z ∉ cells := fun h ↦ openLine _ h hz
    have diff : z ≠ y := by
      rintro rfl
      unfold OnOpenSegment StrictlyBetween at hz
      simp at hz
      omega
    rw [out z free diff,h _ hz]
  cases tag : v.kind <;> simp only [PieceAttacks,tag] at hit ⊢
  all_goals first | exact hit | exact ⟨hit.1,hit.2.1,clear hit.2.2⟩

def Available (b : Board) (y : Square) (old : Option Piece) :=
  (b y = none ∧ ∀ v, old = some v → v.kind ≠ .pawn) ∨
    ∃ k, b y = bp k ∧ k ≠ .king

theorem guard (test : moveTest A f x y = true) (turn : p.turn = .white)
    (out : Border (base f) y p.board) (hidden : FitsIn A p.board)
    (vacant : Available p.board y (base f x)) :
    gardner.legal p ⟨x,y,none⟩ := by
  simp only [moveTest,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at test
  obtain ⟨v,man,⟨⟨start,finish,diff,ox,oy,col,nc,np,h⟩,seg⟩,shield⟩ := test
  let m : Ply := ⟨x,y,none⟩
  have src := (out _ ox diff).trans man
  have hit := border_hit out seg h
  have ep : ¬IsEnPassant p v m := by
    intro e
    rcases vacant with a|⟨k,atK,_⟩
    · exact a.2 _ man e.1
    have empty : p.board y = none := e.2.2.2.1
    rw [atK] at empty
    cases empty
  have eq : applyBoard p m = swap p.board x y v := by
    have castle : castleSide? v m = none := nc
    have source : p.board m.src = some v := src
    funext z
    simp [applyBoard,source,castle,ep,movedPiece,swap,m]
  refine ⟨start,finish,⟨v,src,col.trans turn.symm,diff,?_,?_,?_⟩,?_⟩
  · rcases vacant with free|⟨k,t,w⟩
    · simp [DestinationAllowed,free.1]
    simp [DestinationAllowed,t,bp,turn,Color.other,w]
  · simp only [Promotion,col,Rect.last,ite_true]
    split
    · next v => exact (np v.1 v.2).elim
    trivial
  · unfold Motion
    split
    next pawn =>
      rcases vacant with free|⟨k,t,w⟩
      · exact (free.2 _ man pawn).elim
      simp only [PieceAttacks,pawn] at hit
      exact .inr ⟨hit,⟨.black,k⟩,t,by rw [col]; rfl,w⟩
    exact hit
  change ¬InCheck (applyBoard p m) p.turn
  rw [eq,turn]
  apply hidden_safe shield
  · intro i hi
    simp [swap,show i ≠ y from fun e ↦ oy (e ▸ hi),
      show i ≠ x from fun e ↦ ox (e ▸ hi),bare f hi]
  · intro i hi
    by_cases d : i = y
    · simp [swap,d]
    simp [swap,d,out _ hi d]
  intro i hi w hv
  have sy : i ≠ y := fun e ↦ oy (e ▸ hi)
  have sx : i ≠ x := fun e ↦ ox (e ▸ hi)
  exact hidden i hi w (by simpa [swap,sy,sx] using hv)

end Chess.Small.Six
