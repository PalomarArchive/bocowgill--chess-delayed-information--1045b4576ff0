module

public import ChessPerfectPlay.Chess5154.DelaySix

@[expose] public section

/-!
# A shared Black win faces one of six disjoint replies
-/

namespace Chess.Delay

namespace Tempo

open Line
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option Elab.async false

variable {g : Game} {m x : Ply} {e : Offer}

def Shares (g : Game) (m : Ply) := ∀ a ∈ slides, Keeps .black (g.play a) m

theorem known : ∀ a ∈ slides, initialPosition.board a.src = some ⟨.white,.queen⟩ := by
  simp only [slides,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem marked (x : Ply) (legal : x ∈ Opening.black) :
    ∀ a ∈ slides, (after x).current.board a.src = some ⟨.white,.queen⟩ := by
  have h : (Opening.black.all fun u ↦ slides.all fun a ↦
      decide ((state u).pos.board a.src = some ⟨.white,.queen⟩)) := by decide +kernel
  rw [←state_at]
  exact fun a ha ↦ of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x legal) a ha)

theorem offered (h : e ∈ offers) : e.q ∈ slides ∧ e.a.src = e.q.dst ∧ e.a ≠ e.b ∧ like e.a e.b := by
  have k := List.all_eq_true.mp design.2 e h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at k
  exact ⟨k.1.1,k.1.2.1,k.1.2.2,k.2⟩

theorem kill (r : Reachable (after x)) (w : WinsFrom .black (after x))
    (legal : Doors (after x).current) (v : Shares (after x) m)
    (mem : m ∈ escape x) : False := by
  rw [escape] at mem
  split at mem
  next eq =>
    subst x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have l := legal qg4 (by simp [slides])
    have j := legal qh5 (by simp [slides])
    have a := v qe2 (by simp [slides])
    have b := v qf3 (by simp [slides])
    have d := v qg4 (by simp [slides])
    have f := v qh5 (by simp [slides])
    rcases mem with rfl|rfl|rfl|rfl
    · exact neither r w (by simp) a b
    · exact neither r w (by simp) a b
    · exact forbid r w l j shortG d f
    exact forbid r w j l shortH f d
  contradiction

theorem six (legal : x ∈ Opening.black) (r : Reachable (after x)) (w : WinsFrom .black (after x))
    (v : Shares (after x) m) : Trouble (after x).current m := by
  have h := allMoves x legal
  exact (h.2 m fun a mem ↦ (v a mem).1.2).resolve_left (kill r w h.1 v)

theorem disjoint (w : WinsFrom .black g) (t : g.current.turn = .white)
    (mem : e ∈ offers) (test : Cross g.current e.a e.b) : Fork .black g e.a e.b := by
  have other : g.current.turn ≠ .black := by rw [t]; decide
  refine ⟨other,w,Shadow.can_play w test.left,Shadow.can_play w test.right,
    (offered mem).2.2.1,someKept w other test.left,someKept w other test.right,?_⟩
  rintro ⟨m,a,b⟩
  exact test.clash ⟨m,a.1.2,b.1.2⟩

/-- Each of the four slides allows at least one winning answer.
Any single move winning against all four induces a genuine binary fork
with no shared legal reply at the very next move. -/
theorem obstruction (legal : x ∈ Opening.black) (r : Reachable (after x))
    (w : WinsFrom .black (after x)) :
    (∀ a ∈ slides, IsLegalAction (after x) (.play a) ∧
      ∃ m, Keeps .black ((after x).play a) m) ∧
    ∀ m, Shares (after x) m → ∃ e ∈ offers,
      let h := (((after x).play e.q).play m)
      Cross h.current e.a e.b ∧ Fork .black h e.a e.b := by
  refine ⟨fun a mem ↦ ?_,fun m everyone ↦ ?_⟩
  · have l := (allMoves x legal).1 a mem
    exact ⟨Shadow.can_play w l,someKept w (by change Color.white ≠ Color.black; decide) l⟩
  obtain ⟨e,mem,h⟩ := six legal r w everyone
  exact ⟨e,mem,h,disjoint (everyone e.q (offered mem).1).2 rfl mem h⟩

end Tempo

end Chess.Delay
