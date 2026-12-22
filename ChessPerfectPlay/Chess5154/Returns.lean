module

public import ChessPerfectPlay.Chess5154.SmallScript
public import ChessPerfectPlay.Chess5154.Pack
public import ChessPerfectPlay.Chess5154.SixCore

@[expose] public section

/-!
# A safety certificate can return to its start set, terminate or switch plans
-/

namespace Chess.Small.Loop

/-- The two positions agree on every field except the halfmove clock.
Only used for board safety. Draw claims and game value must not in
general be transported in this way. -/
def idTag (p : Position) : ℕ := Pack.position (p.atClock 0)

def Timeless (r : Rules) : Prop :=
  ∀ p n m, r.legal (p.atClock n) m ↔ r.legal p m

theorem small (s : Rect) (b : Bool) : Timeless (mini s b) := by
  intro p n m
  rfl

theorem standard : Timeless orthodox := by
  intro p n m
  rfl

variable {r : Rules} {d : Color} {p q : Position} {m : Ply} {I : Position → Prop}

theorem same (eq : idTag p = idTag q) : p.atClock 0 = q.atClock 0 := Pack.injective eq

theorem turn (eq : idTag p = idTag q) : p.turn = q.turn :=
  by have t := congrArg Position.turn (same eq); exact t

theorem board (eq : idTag p = idTag q) : p.board = q.board :=
  by have t := congrArg Position.board (same eq); exact t

theorem acts (free : Timeless r) (eq : idTag p = idTag q) (a : Ply) :
    r.legal p a ↔ r.legal q a := by
  rw [←free p 0 a,same eq,free]

theorem follow (eq : idTag p = idTag q) (a : Ply) :
    idTag (applyPly p a) = idTag (applyPly q a) := by
  have aux (u : Position) : idTag (applyPly u a) = idTag (applyPly (u.atClock 0) a) := rfl
  rw [aux p,aux q,same eq]

theorem equivalent (free : Timeless r) (eq : idTag p = idTag q) (h : Holds r d q) :
    Holds r d p := by
  let P := fun y ↦ ∃ z, idTag y = idTag z ∧ Holds r d z
  have lock : Lock r d P := by
    have safe := Six.allSafe r d
    constructor
    · rintro y ⟨z,c,v⟩ t loss
      have bad : Mated r z := by
        rw [Mated,←turn c,←board c]
        exact ⟨loss.1,fun ⟨a,u⟩ ↦ loss.2 ⟨a,(acts free c a).mpr u⟩⟩
      exact safe.safe v ((turn c).symm.trans t) bad
    · rintro y ⟨z,c,v⟩ t ⟨a,u⟩
      obtain ⟨b,l,k⟩ := safe.stay v ((turn c).symm.trans t) ⟨a,(acts free c a).mp u⟩
      exact ⟨b,(acts free c b).mpr l,_,follow c b,k⟩
    · rintro y a ⟨z,c,v⟩ t u
      exact ⟨_,follow c a,safe.all v ((turn c).symm.trans_ne t) ((acts free c a).mp u)⟩
  exact lock.holds ⟨q,eq,h⟩

/-- A finite tree with two types of justified leaves.
An opposing position with no legal move has an empty family of children. -/
inductive Exit (r : Rules) (d : Color) (I : Position → Prop) : Position → Prop
  | back {p : Position} : I p → Exit r d I p
  | safe {p : Position} : Holds r d p → Exit r d I p
  | play {p : Position} {m : Ply} : p.turn = d → r.legal p m → Exit r d I (applyPly p m) → Exit r d I p
  | all {p : Position} : p.turn ≠ d → (∀ m, r.legal p m → Exit r d I (applyPly p m)) → Exit r d I p

def Closed (r : Rules) (d : Color) (I : Position → Prop) : Prop :=
  ∀ p, I p → p.turn ≠ d ∧ ∀ m, r.legal p m → Exit r d I (applyPly p m)

theorem lock (h : Closed r d I) : Lock r d (Exit r d I) := by
  have safe := Six.allSafe r d
  constructor
  · intro p v t loss
    cases v with
    | back i => exact (h _ i).1 t
    | safe a => exact safe.safe a t loss
    | play _ leg => exact loss.2 ⟨_,leg⟩
    | all o => exact o t
  · intro p v t l
    cases v with
    | back i => exact ((h _ i).1 t).elim
    | safe a =>
      obtain ⟨_,leg,next⟩ := safe.stay a t l
      exact ⟨_,leg,.safe next⟩
    | play _ leg next => exact ⟨_,leg,next⟩
    | all o => exact (o t).elim
  · intro p m v o leg
    cases v with
    | back i => exact (h _ i).2 _ leg
    | safe a => exact .safe (safe.all a o leg)
    | play t => exact (o t).elim
    | all _ rest => exact rest _ leg

theorem Closed.holds (h : Closed r d I) (x : I p) : Holds r d p :=
  (lock h).holds (.back x)

end Chess.Small.Loop
