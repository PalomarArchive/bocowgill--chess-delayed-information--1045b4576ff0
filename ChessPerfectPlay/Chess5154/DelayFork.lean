module

public import ChessPerfectPlay.Chess5154.Delay
public import ChessPerfectPlay.Chess5154.InitiativeTree
public import ChessPerfectPlay.Chess5154.Choice

@[expose] public section

/-!
# A pair of positions with disjoint winning replies
-/

namespace Chess.Delay

open Comparison

/-- Harder for the opponent than just preventing a single
preannounced strategy. The opponent shows any two legal moves,
offers the player the chance to pick one response covering both,
then gets to choose which of the two moves was actually played. -/
def Pairs : ℕ → Position → Prop
  | 0,_ => True
  | n+1,p => ∀ a b, IsLegalPly p a → IsLegalPly p b → ∃ m,
    (IsLegalPly (applyPly p a) m ∧ Pairs n (applyPly (applyPly p a) m)) ∧
    (IsLegalPly (applyPly p b) m ∧ Pairs n (applyPly (applyPly p b) m))

variable {g h : Game} {p : Position} {a b m : Ply} {c : Color} {n : ℕ}

theorem Lag.pairs (sol : Lag n p) : Pairs n p := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    obtain ⟨m,h⟩ := sol
    intro a b x y
    exact ⟨m,⟨(h a x).1,ih (h a x).2⟩,(h b y).1,ih (h b y).2⟩

def Keeps (c : Color) (g : Game) (m : Ply) :=
  IsLegalAction g (.play m) ∧ WinsFrom c (g.play m)

/-- No universal move for the two replies, even allowing an arbitrary
new winning strategy on each possible resulting history. A draw claim
cannot occur as part of a win. -/
structure Fork (c : Color) (g : Game) (a b : Ply) : Prop where
  turn : g.current.turn ≠ c
  win : WinsFrom c g
  left : IsLegalAction g (.play a)
  right : IsLegalAction g (.play b)
  ne : a ≠ b
  afterLeft : ∃ m, Keeps c (g.play a) m
  afterRight : ∃ m, Keeps c (g.play b) m
  disjoint : ¬∃ m, Keeps c (g.play a) m ∧ Keeps c (g.play b) m

def Early (c : Color) (g : Game) (n : ℕ) :=
  ∃ h a b, Pursuit c g h ∧ h.previous.length < g.previous.length + 2*n ∧ Fork c h a b

theorem someKept (w : WinsFrom c g) (other : g.current.turn ≠ c)
    (leg : IsLegalPly g.current a) : ∃ m, Keeps c (g.play a) m :=
  (w.reply other leg).choose (Color.other_of_ne other)

theorem split (w : WinsFrom c g) (other : g.current.turn ≠ c)
    (blocked : ¬Pairs n g.current) : Early c g n := by
  induction n generalizing g with
  | zero => exact (blocked trivial).elim
  | succ n ih =>
    rw [Pairs] at blocked
    push Not at blocked
    obtain ⟨a,b,al,bl,no⟩ := blocked
    have next {x m : Ply} (leg : IsLegalPly g.current x) (sel : Keeps c (g.play x) m)
        (stop : ¬Pairs n (applyPly (applyPly g.current x) m)) : Early c g (n+1) := by
      have turn : ((g.play x).play m).current.turn ≠ c := by
        change g.current.turn.other.other ≠ c
        rwa [Color.other_other]
      obtain ⟨u,y,z,trace,lt,t⟩ := ih sel.2 turn stop
      have prefix1 := (Pursuit.stay (c := c) (g := g)).answer w other leg
      refine ⟨_,_,_,(prefix1.play sel.1 (fun _ ↦ sel.2)).join trace,?_,t⟩
      change _ < g.previous.length+1+1+2*n at lt
      omega
    by_cases same : ∃ m, Keeps c (g.play a) m ∧ Keeps c (g.play b) m
    · obtain ⟨m,l,r⟩ := same
      by_cases yes : Pairs n (applyPly (applyPly g.current a) m)
      · exact next bl r (fun ok ↦ no m ⟨l.1.2,yes⟩ r.1.2 ok)
      exact next al l yes
    have one := someKept w other al
    have two := someKept w other bl
    have live := w.live (fun mate ↦ mate.2 ⟨_,al⟩)
    refine ⟨g,a,b,.stay,by omega,other,w,⟨live,al⟩,⟨live,bl⟩,?_,one,two,same⟩
    rintro rfl
    obtain ⟨m,l⟩ := one
    exact same ⟨m,l,l⟩

end Chess.Delay
