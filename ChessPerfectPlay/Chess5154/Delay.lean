module

public import ChessPerfectPlay.Chess5154.BitMove
public import ChessPerfectPlay.Chess5154.Timing

@[expose] public section

/-!
# A move declared before seeing the opponent's reply
-/

namespace Chess.Delay

/-- Play is tested only on the board. A missing opponent move ends the test.
    If they deliver mate, no announcement was valid against that move. -/
def Lag : ℕ → Position → Prop
  | 0,_ => True
  | n+1,p => ∃ m, ∀ a, IsLegalPly p a →
    IsLegalPly (applyPly p a) m ∧ Lag n (applyPly (applyPly p a) m)

/-- No feedback at all. The list is chosen before the first adversary ply. -/
def Fixed : List Ply → Position → Prop
  | [],_ => True
  | m :: ms,p => ∀ a, IsLegalPly p a →
    IsLegalPly (applyPly p a) m ∧ Fixed ms (applyPly (applyPly p a) m)

variable {p : Position} {ms : List Ply} {n k : ℕ}

theorem Lag.cut (ok : Lag n p) (le : k ≤ n) : Lag k p := by
  induction k generalizing p n with
  | zero => trivial
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨m,h⟩ := ok
      exact ⟨m,fun a ha ↦ ⟨(h a ha).1,ih (h a ha).2 (by omega)⟩⟩

theorem Fixed.lag (ok : Fixed ms p) : Lag ms.length p := by
  induction ms generalizing p with
  | nil => trivial
  | cons m ms ih =>
    exact ⟨m,fun a ha ↦ ⟨(ok a ha).1,ih (ok a ha).2⟩⟩

theorem Fixed.cut (ok : Fixed ms p) (k : ℕ) : Fixed (ms.take k) p := by
  induction ms generalizing p k with
  | nil => simpa only [List.take_nil] using ok
  | cons m ms ih =>
    cases k with
    | zero => trivial
    | succ k => exact fun a ha ↦ ⟨(ok a ha).1,ih (ok a ha).2 k⟩

structure Plan where
  first : Ply
  sense : Ply → Bool
  follow : Bool → List Ply

def Plan.Sound (s : Plan) (p : Position) :=
  ∀ a, IsLegalPly p a → IsLegalPly (applyPly p a) s.first ∧
    Fixed (s.follow (s.sense a)) (applyPly (applyPly p a) s.first)

theorem Plan.lag {s : Plan} (ok : s.Sound p) (len : ∀ z, (s.follow z).length = n) :
    Lag (n+1) p := by
  refine ⟨s.first,fun a ha ↦ ⟨(ok a ha).1,?_⟩⟩
  simpa only [len] using (ok a ha).2.lag

structure State where
  pos : Position
  atlas : Bits.Atlas

namespace State

def start (p : Position) : State := ⟨p, Bits.build p.board⟩
def Ok (s : State) : Prop := Bits.Fits s.atlas s.pos.board
def go (s : State) (m : Ply) := State.mk (Exec.play s.pos m) (Bits.change s.pos s.atlas m)
def legal (s : State) := Bits.legal s.atlas s.pos
def moves (s : State) := Bits.moves s.atlas s.pos

variable {s : State}

theorem init (p : Position) : (start p).Ok := Bits.known _

@[simp] theorem pos_go (s : State) (m : Ply) : (s.go m).pos = applyPly s.pos m :=
  Exec.play_eq ..

theorem Ok.go (h : s.Ok) (m : Ply) : (s.go m).Ok := by
  simp only [Ok,State.go,Exec.play_eq]
  exact Bits.progress h m

theorem Ok.legal (h : s.Ok) (m : Ply) : s.legal m = true ↔ IsLegalPly s.pos m :=
  Bits.legal_iff h m

theorem Ok.moves (h : s.Ok) (m : Ply) : m ∈ s.moves ↔ IsLegalPly s.pos m :=
  Bits.mem_moves h m

def test : List Ply → State → Bool
  | [],_ => true
  | m :: ms,t => t.moves.all fun a ↦
    (t.go a).legal m && test ms ((t.go a).go m)

theorem tested (h : s.Ok) : test ms s = true ↔ Fixed ms s.pos := by
  induction ms generalizing s with
  | nil => simp [test,Fixed]
  | cons m ms ih =>
    simp only [test,Fixed,List.all_eq_true,h.moves,Bool.and_eq_true]
    exact forall_congr' fun a ↦ forall_congr' fun _ ↦ by
      rw [(h.go a).legal,ih ((h.go a).go m),pos_go,pos_go,pos_go]

def branch (u : Plan) (s : State) (a : Ply) :=
  let v := s.go a
  v.legal u.first && test (u.follow (u.sense a)) (v.go u.first)

theorem branches (u : Plan) (h : s.Ok) (r : s.moves.all (branch u s)) :
    u.Sound s.pos := by
  intro a leg
  have ha := List.all_eq_true.mp r a ((h.moves a).mpr leg)
  rw [branch,Bool.and_eq_true,(h.go a).legal,tested ((h.go a).go _),pos_go,pos_go,pos_go] at ha
  exact ha

end State

end Chess.Delay
