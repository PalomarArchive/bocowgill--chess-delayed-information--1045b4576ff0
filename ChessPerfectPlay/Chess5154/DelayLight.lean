module

public import ChessPerfectPlay.Chess5154.DelayTempo

@[expose] public section

/-!
# Six pairs of queen moves, all on light squares
-/

namespace Chess.Delay

namespace Tempo

open Line
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option Elab.async false

def qg5 := move 3 7 6 4
def qh4 := move 3 7 7 3

def slides := [qe2,qf3,qg4,qh5]
def escape (x : Ply) := if x = e6 then [qe7,qf6,qg5,qh4] else []

theorem shortG : detour qg4 qh5 qg5 := by decide +kernel
theorem shortH : detour qh5 qg4 qh4 := by decide +kernel

/-- q is a second move by White. a and b are alternative third moves. -/
structure Offer where
  q : Ply
  a : Ply
  b : Ply

def offers : List Offer := [
  ⟨qh5,move 7 4 5 4,move 7 4 5 6⟩,
  ⟨qf3,move 5 2 3 4,move 5 2 5 6⟩,
  ⟨qf3,move 5 2 2 5,move 5 2 5 6⟩,
  ⟨qg4,move 6 3 0 3,move 6 3 3 6⟩,
  ⟨qg4,move 6 3 0 3,move 6 3 6 5⟩,
  ⟨qg4,move 6 3 0 3,move 6 3 2 7⟩]

def light (s : Square) : Prop := (s.file.val + s.rank.val) % 2 = 1
instance (s : Square) : Decidable (light s) := by unfold light; infer_instance

def like (a b : Ply) :=
  decide (a.src = b.src ∧ light a.src ∧ light a.dst ∧ light b.dst ∧
    a.promotion = none ∧ b.promotion = none)

theorem design :
    (slides.all fun a ↦ slides.all fun b ↦ like a b) ∧
    (offers.all fun e ↦ decide (e.q ∈ slides ∧ e.a.src = e.q.dst ∧ e.a ≠ e.b) &&
      like e.a e.b) := by decide +kernel

structure Cross (p : Position) (a b : Ply) : Prop where
  queen : p.board a.src = some ⟨.white,.queen⟩
  left : IsLegalPly p a
  right : IsLegalPly p b
  clash : ¬∃ m, IsLegalPly (applyPly p a) m ∧ IsLegalPly (applyPly p b) m

def observes (p : Position) (a b : Ply) :=
  decide (p.board a.src = some ⟨.white,.queen⟩) && like a b

def checks (s : State) (e : Offer) :=
  decide (s.pos.board e.a.src = some ⟨.white,.queen⟩) && keep s e.a e.b (fun _ ↦ false)

variable {s : State} {p : Position} {x m : Ply} {e : Offer}

theorem checks_sound (ok : s.Ok) (h : checks s e) : Cross s.pos e.a e.b := by
  simp only [checks,keep,Bool.and_eq_true,decide_eq_true_eq,ok.legal] at h
  refine ⟨h.1,h.2.1.1,h.2.1.2,?_⟩
  rintro ⟨m,l,r⟩
  rw [←State.pos_go] at l r
  have covered := Geometry.included (ok.go e.a) (ok.go e.b) (Geometry.findKing (s.go e.a)) e.a.dst e.b.dst l r
  have fail := List.all_eq_true.mp h.2.2 m covered
  simp [((ok.go e.a).legal _).mpr l,((ok.go e.b).legal _).mpr r] at fail

def state (x : Ply) := ((State.start initialPosition).go e3).go x

theorem ok_state (x : Ply) : (state x).Ok := ((State.init _).go _).go _

theorem state_at (x : Ply) : (state x).pos = (after x).current := by
  simp only [state,State.pos_go]; rfl

def found (s : State) (x m : Ply) :=
  !(s.go qg4).legal m || !(s.go qe2).legal m || decide (m ∈ escape x) ||
    offers.any fun e ↦ checks ((s.go e.q).go m) e

def scan (x : Ply) :=
  let s := state x
  (slides.all fun a ↦ s.legal a) && keep s qh5 qf3 (found s x)

def Doors (p : Position) :=
  ∀ a ∈ slides, IsLegalPly p a

def Common (p : Position) (m : Ply) :=
  ∀ a ∈ slides, IsLegalPly (applyPly p a) m

def Trouble (p : Position) (m : Ply) :=
  ∃ e ∈ offers, Cross (applyPly (applyPly p e.q) m) e.a e.b

theorem scan_sound (h : scan x) :
    Doors (after x).current ∧ ∀ m, Common (after x).current m →
      m ∈ escape x ∨ Trouble (after x).current m := by
  rw [←state_at]
  have ok := ok_state x
  simp only [scan,keep,Bool.and_eq_true,ok.legal,List.all_eq_true] at h
  refine ⟨h.1,fun m pass ↦ ?_⟩
  have test {u : Ply} (mem : u ∈ slides) : IsLegalPly ((state x).go u).pos m := by
    rw [State.pos_go]
    exact pass u mem
  have l := test (u := qh5) (by simp [slides])
  have r := test (u := qf3) (by simp [slides])
  have j := test (u := qg4) (by simp [slides])
  have k := test (u := qe2) (by simp [slides])
  have hit := h.2.2 m (Geometry.included (ok.go qh5) (ok.go qf3) _ _ _ l r)
  simp only [found,((ok.go qh5).legal _).mpr l,((ok.go qf3).legal _).mpr r,
    ((ok.go qg4).legal _).mpr j,((ok.go qe2).legal _).mpr k,
    Bool.not_true,Bool.true_and,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true] at hit
  rcases hit with good|⟨e,mem,fail⟩
  · exact .inl good
  have mode := checks_sound ((ok.go _).go _) fail
  rw [State.pos_go,State.pos_go] at mode
  exact .inr ⟨e,mem,mode⟩

end Tempo

end Chess.Delay
