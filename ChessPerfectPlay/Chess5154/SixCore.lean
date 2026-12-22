module

public import ChessPerfectPlay.Chess5154.SixResponse

@[expose] public section

/-!
# A conditional defense of the principal Gardner diagram with exact exit obligations
-/

namespace Chess.Small.Six

/-- Black's turn in the part still covered by the waiting rule.
The definition confines any outstanding proof obligation to actual
sequences against this rule from the stated starting point. -/
inductive Along : Bool → Position → Prop
  | main : Along false Six.main
  | stay {f p a} : Along f p → gardner.legal p a → a.dst ∈ cells →
      Along (!f) (applyPly (applyPly p a) (idle f))

variable {f : Bool} {p q : Position} {m : Ply}

/-- One rule covers all admissible arrangements. The second branch
compares the pieces just taken. It has no value conclusion. -/
theorem defend (h : Core f p) (ok : gardner.legal p m) :
    gardner.legal (applyPly p m) (answer f m.dst) ∧
    (if m.dst ∈ cells then
      Core (!f) (applyPly (applyPly p m) (idle f))
    else
      m.dst ∈ rim ∧ paid (p.board m.dst) + 2 ≤ paid ((applyPly p m).board m.dst)) := by
  obtain ⟨_,a⟩ := classify h ok
  unfold answer
  split
  next i =>
    have := a.internal i
    exact wait a.back this.1 this.2
  next o =>
    obtain ⟨leg,value⟩ := a.paid o
    exact ⟨leg,(a.exit o).1,value⟩

theorem Along.core (h : Along f p) : Core f p := by
  induction h with
  | main => exact start_core
  | stay _ ok within ih => exact (ite_eq_left within).mp (defend ih ok).2

theorem Along.path (h : Along f p) : Path gardner start p := by
  induction h with
  | main => exact reach
  | @stay f p a earlier ok within ih =>
    have leg := (defend earlier.core ok).1
    rw [answer,ite_eq_left within] at leg
    exact (ih.tail ⟨_,ok,rfl⟩).tail ⟨_,leg,rfl⟩

/-- A safety policy of one's own can be reused after any of its steps. -/
theorem reuse {r : Rules} {d : Color} {g : Position → Ply}
    (pol : PolicyOK r d g)
    (safe : ∀ u, Relation.ReflTransGen (Next r d g) p u → u.turn = d → ¬Mated r u)
    (step : Next r d g p q) : Holds r d q :=
  ⟨g,pol,fun u path ↦ safe u (path.head step)⟩

theorem allSafe (r : Rules) (d : Color) : Lock r d (Holds r d) := by
  constructor
  · rintro p ⟨_,_,safe⟩ turn
    exact safe p .refl turn
  · rintro p ⟨g,pol,safe⟩ turn moves
    have act := pol p turn moves
    exact ⟨_,act,reuse pol safe ⟨_,act,fun _ ↦ rfl,rfl⟩⟩
  rintro p m ⟨g,pol,safe⟩ other ok
  exact reuse pol safe ⟨_,ok,fun turn ↦ (other turn).elim,rfl⟩

/-- On leaving the six cells a defender may even improve on our
immediate recapture. None of these safety obligations is assumed. -/
def Exits : Prop :=
  ∀ {f p m}, Along f p → gardner.legal p m → m.dst ∉ cells →
    ∃ a, gardner.legal (applyPly p m) a ∧ Holds gardner .white (applyPly (applyPly p m) a)

def Region (p : Position) :=
  Holds gardner .white p ∨ (∃ f, Along f p) ∨
    ∃ f q m, Along f q ∧ gardner.legal q m ∧ p = applyPly q m

theorem gate (endpoints : Exits) : Lock gardner .white Region := by
  have saved := allSafe gardner .white
  constructor
  · rintro p (safe|⟨f,path⟩|⟨f,q,m,path,ok,rfl⟩) turn
    · exact saved.safe safe turn
    · rw [path.core.turn] at turn; contradiction
    exact fun loss ↦ loss.2 ⟨_,(defend path.core ok).1⟩
  · rintro p (safe|⟨f,path⟩|⟨f,q,m,path,ok,rfl⟩) turn moves
    · obtain ⟨_,leg,next⟩ := saved.stay safe turn moves
      exact ⟨_,leg,.inl next⟩
    · rw [path.core.turn] at turn; contradiction
    by_cases i : m.dst ∈ cells
    · have leg := (defend path.core ok).1
      rw [answer,ite_eq_left i] at leg
      exact ⟨_,leg,.inr (.inl ⟨_,.stay path ok i⟩)⟩
    obtain ⟨_,leg,next⟩ := endpoints path ok i
    exact ⟨_,leg,.inl next⟩
  rintro p a (safe|⟨_,path⟩|⟨_,q,m,path,ok,rfl⟩) turn act
  · exact .inl (saved.all safe turn act)
  · exact .inr (.inr ⟨_,_,_,path,act,rfl⟩)
  exact (turn (congrArg Color.other path.core.turn)).elim

theorem sufficient (all : Exits) : Holds gardner .white main :=
  (gate all).holds (.inr (.inl ⟨_,.main⟩))

/-- If White cannot hold then there is a real exit at which no legal
choice works, despite the available gain of at least two points. -/
theorem necessary (lose : ¬Holds gardner .white main) :
    ∃ f p m, Along f p ∧ Path gardner start p ∧ gardner.legal p m ∧
      m.dst ∈ rim ∧ gardner.legal (applyPly p m) (collect f m.dst) ∧
      paid (p.board m.dst) + 2 ≤ paid ((applyPly p m).board m.dst) ∧
      ∀ a, gardner.legal (applyPly p m) a →
        ¬Holds gardner .white (applyPly (applyPly p m) a) := by
  have no : ¬Exits := mt sufficient lose
  unfold Exits at no
  push Not at no
  obtain ⟨f,p,m,path,ok,out,no⟩ := no
  have fact := defend path.core ok
  rw [answer,ite_eq_right out,ite_eq_right out] at fact
  exact ⟨_,_,_,path,path.path,ok,fact.2.1,fact.1,fact.2.2,no⟩

end Chess.Small.Six
