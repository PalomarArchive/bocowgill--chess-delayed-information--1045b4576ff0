module

public import ChessPerfectPlay.Chess5154.BitCheck

@[expose] public section

/-!
# Bitboard move testing

For pawns and kings the general pseudo-legal test handles the special
rules. Sliders use bitboard paths. The final king check uses every
king of the appropriate color and needs no uniqueness assumption.
-/

namespace Chess.Bits

variable {a : Atlas} {p : Position}

instance (p : Position) (m : Ply) : Decidable (DestinationAllowed p m) := by
  unfold DestinationAllowed
  cases p.board m.dst <;> simp only <;> infer_instance

def slideTest (a : Atlas) (p : Position) (m : Ply) (pc : Piece) (ok : Bool) :=
  ok && decide (pc.color = p.turn ∧ m.src ≠ m.dst ∧ DestinationAllowed p m) &&
    Exec.promotionOK pc m && empty a m.src m.dst

def pseudo (a : Atlas) (p : Position) (m : Ply) : Bool :=
  match p.board m.src with
  | none => false
  | some pc =>
    match pc.kind with
    | .rook => slideTest a p m pc (has (straight m.src) m.dst)
    | .bishop => slideTest a p m pc (has (diagonal m.src) m.dst)
    | .queen => slideTest a p m pc (has (straight m.src ||| diagonal m.src) m.dst)
    | _ => Exec.pseudo p m

theorem pseudo_iff (ok : Fits a p.board) (m : Ply) :
    pseudo a p m = true ↔ IsPseudoLegal p m := by
  unfold pseudo
  cases e : p.board m.src with
  | none => simp [IsPseudoLegal,e]
  | some pc =>
    simp only
    cases k : pc.kind <;> try exact Exec.pseudo_iff ..
    all_goals
      simp [slideTest,clear ok, IsPseudoLegal,e,PieceMovement,k,ray,slope]
      tauto

def legal (a : Atlas) (p : Position) (m : Ply) : Bool :=
  pseudo a p m && !alarm (change p a m) p.turn

theorem legal_iff (ok : Fits a p.board) (m : Ply) :
    legal a p m = true ↔ IsLegalPly p m := by
  rw [legal,Bool.and_eq_true,pseudo_iff ok,Bool.not_eq_true',← Bool.not_eq_true,
    alarm_iff (after ok m)]
  rfl

def forward (c : Color) (x : Square) : ℕ :=
  match c with
  | .white => 2^(index x+8) ||| (if x.rank = 1 then 2^(index x+16) else 0)
  | .black => 2^(index x-8) ||| (if x.rank = 6 then 2^(index x-16) else 0)

def targets (pc : Piece) (x : Square) :=
  match pc.kind with
  | .pawn => forward pc.color x ||| pawn pc.color x
  | .knight => jump x
  | .bishop => diagonal x
  | .rook => straight x
  | .queen => straight x ||| diagonal x
  | .king => royal x |||
    if x = kingHome pc.color then
      2^index (castleKingDestination pc.color .kingside) |||
      2^index (castleKingDestination pc.color .queenside)
    else 0

theorem advance {b : Board} {c : Color} {x y : Square}
    (h : IsPawnAdvance b c x y ∨ IsPawnDoubleAdvance b c x y) :
    has (forward c x) y = true := by
  cases c <;> simp only [forward,has_or,Bool.or_eq_true]
  all_goals
    simp only [IsPawnAdvance,IsPawnDoubleAdvance,Fin.ext_iff] at h
    split_ifs <;> simp only [has, Nat.testBit_two_pow, Nat.zero_testBit,
      Bool.false_eq_true,decide_eq_true_eq,index,Fin.ext_iff] at * <;> omega

theorem destination {m : Ply} {pc : Piece} (h : PieceMovement p pc m)
    (ne : m.src ≠ m.dst) (turn : pc.color = p.turn) : has (targets pc m.src) m.dst = true := by
  unfold targets
  cases e : pc.kind <;> simp only [PieceMovement,e] at h
  case pawn =>
    rw [has_or,Bool.or_eq_true,has_pawn]
    rcases h with a|b|c|d
    · exact .inl (advance (.inl a))
    · exact .inl (advance (.inr b))
    · exact .inr c.1
    · exact .inr d.2.1
  case knight => exact (has_jump ..).mpr h
  case bishop => exact (has_diagonal ..).mpr ⟨ne,h.1⟩
  case rook => exact (has_straight ..).mpr ⟨ne,h.1⟩
  case queen =>
    rw [has_or, Bool.or_eq_true,has_straight,has_diagonal]
    rcases h.1 with f|r|d
    · exact .inl ⟨ne,.inl f⟩
    · exact .inl ⟨ne,.inr r⟩
    · exact .inr ⟨ne,d⟩
  case king =>
    rw [has_or,Bool.or_eq_true,has_royal]
    rcases h with adj|⟨s,_,home,dst,_⟩
    · exact .inl ⟨ne,adj⟩
    right
    rw [turn,home,dst,ite_eq_left rfl,has_or]
    cases s <;> simp [has,Nat.testBit_two_pow]

def proposals (a : Atlas) (p : Position) : List Ply :=
  let army := a (owned p.turn)
  (list army).flatMap fun x ↦
    match p.board x with
    | none => []
    | some pc =>
      (list (targets pc x &&& except army)).flatMap fun y ↦
        (Exec.requests pc y).map fun z ↦ ⟨x,y,z⟩

theorem proposed (ok : Fits a p.board) {m : Ply} (leg : IsPseudoLegal p m) :
    m ∈ proposals a p := by
  obtain ⟨pc,src,turn,ne,allow,prom,movement⟩ := leg
  have free : owned p.turn (p.board m.dst) = false := by
    unfold DestinationAllowed at allow
    cases e : p.board m.dst with
    | none => rfl
    | some u =>
      rw [e] at allow
      have apart : p.turn.other ≠ p.turn := by cases p.turn <;> decide
      simp [owned,allow.1,apart]
  refine List.mem_flatMap.mpr ⟨m.src,(mem_list ..).mpr ?_,?_⟩
  · rw [ok,src]
    simp [owned,turn]
  simp only [src]
  refine List.mem_flatMap.mpr ⟨m.dst,(mem_list ..).mpr ?_,?_⟩
  · rw [has_and,has_except,ok,free,destination movement ne turn]
    rfl
  exact List.mem_map.mpr ⟨_,Exec.request_mem prom,rfl⟩

def moves (a : Atlas) (p : Position) : List Ply := (proposals a p).filter (legal a p)

theorem mem_moves (ok : Fits a p.board) (m : Ply) :
    m ∈ moves a p ↔ IsLegalPly p m := by
  rw [moves,List.mem_filter, legal_iff ok, and_iff_right_iff_imp]
  exact fun h ↦ proposed ok h.1

end Chess.Bits
