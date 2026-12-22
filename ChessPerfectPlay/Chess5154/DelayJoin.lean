module

public import ChessPerfectPlay.Chess5154.DelayRefute

@[expose] public section

/-!
# Breaking large objections into separately checked branches
-/

namespace Chess.Delay

open Comparison

def via (s : State) (x y : Ply) (e : ℕ × Bool) :=
  descend s x y (Raid.decode e.1) e.2

/-- Every route supplied must have a checked continuation giving
a recursion of smaller depth. -/
inductive Routes (s : State) (n : ℕ) (x y : Ply) : List (ℕ × Bool) → Prop
  | nil : Routes s n x y []
  | cons {e tail} (no : ¬Pairs n (via s x y e).pos) (rest : Routes s n x y tail) :
      Routes s n x y (e::tail)

def escapes (entries : List (ℕ × Bool)) (holes : List Ply) (m : Ply) :=
  entries.any (fun e ↦ decide (m = Raid.decode e.1)) || decide (m ∈ holes)

/-- When attempting to answer x and y simultaneously, at most
the listed replies remain viable. Counts are in *subsequent* rounds. -/
structure Bound (s : State) (n : ℕ) (x y : Ply) (holes : List Ply) : Prop where
  left : IsLegalPly s.pos x
  right : IsLegalPly s.pos y
  every : ∀ m, Both n s.pos x y m → m ∈ holes

variable {s : State} {n d : ℕ} {x y m : Ply} {entries : List (ℕ × Bool)}
    {holes : List Ply} {c : Color} {g : Game}

theorem Routes.omit (routes : Routes s n x y entries)
    (both : Both n s.pos x y m) (hit : escapes entries holes m) : m ∈ holes := by
  induction routes with
  | nil => simpa [escapes] using hit
  | @cons e tail no _ ih =>
    simp only [escapes,List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with (rfl|rest)|atHole
    · exact (no (follows both e.2)).elim
    · exact ih (Bool.or_eq_true_iff.mpr (.inl rest))
    exact atHole

theorem certify (ok : s.Ok) (check : keep s x y (escapes entries holes))
    (routes : Routes s n x y entries) : Bound s n x y holes := by
  simp only [keep,Bool.and_eq_true,ok.legal] at check
  refine ⟨check.1.1,check.1.2,fun m both ↦ ?_⟩
  have left : IsLegalPly (s.go x).pos m := by rw [State.pos_go]; exact both.1.1
  have right : IsLegalPly (s.go y).pos m := by rw [State.pos_go]; exact both.2.1
  have step := List.all_eq_true.mp check.2 m (Geometry.included (ok.go x) (ok.go y) _ _ _ left right)
  apply routes.omit both
  simpa [((ok.go x).legal _).mpr left,((ok.go y).legal _).mpr right] using step

theorem Bound.best (b : Bound s n x y holes) (le : n ≤ d)
    (ok : Pairs (d+1) s.pos) : ∃ m ∈ holes, Both d s.pos x y m := by
  obtain ⟨m,left,right⟩ := ok x y b.left b.right
  exact ⟨m,b.every m ⟨⟨left.1,left.2.cut le⟩,right.1,right.2.cut le⟩,left,right⟩

theorem Bound.shut (b : Bound s n x y []) : ¬Pairs (n+1) s.pos := by
  intro passed
  obtain ⟨_,impossible,_⟩ := b.best le_rfl passed
  contradiction

theorem Bound.must (b : Bound s n x y holes) (ok : Lag (n+1) s.pos) :
    ∃ m ∈ holes, ∀ a, IsLegalPly s.pos a →
      IsLegalPly (applyPly s.pos a) m ∧ Lag n (applyPly (applyPly s.pos a) m) := by
  obtain ⟨m,h⟩ := ok
  exact ⟨m,b.every m ⟨⟨(h x b.left).1,(h x b.left).2.pairs⟩,
    (h y b.right).1,(h y b.right).2.pairs⟩,h⟩

theorem boundRisk (b : Bound s n x y holes) (e : g.current = s.pos)
    (w : WinsFrom c g) (t : g.current.turn ≠ c) :
    Early c g (n+1) ∨ ∃ m ∈ holes, Keeps c (g.play x) m ∧ Keeps c (g.play y) m := by
  have l : IsLegalPly g.current x := e.symm ▸ b.left
  have r : IsLegalPly g.current y := e.symm ▸ b.right
  by_cases same : ∃ m, Keeps c (g.play x) m ∧ Keeps c (g.play y) m
  · obtain ⟨m,a,h⟩ := same
    have next {i : Ply} (leg : IsLegalPly g.current i) (sel : Keeps c (g.play i) m)
        (bad : ¬Pairs n ((g.play i).play m).current) : Early c g (n+1) := by
      have turn : ((g.play i).play m).current.turn ≠ c := by
        change g.current.turn.other.other ≠ c
        rwa [Color.other_other]
      obtain ⟨u,i',j,tr,lt,z⟩ := split sel.2 turn bad
      have trail := (Pursuit.stay (c := c) (g := g)).answer w t leg
      refine ⟨_,_,_,(trail.play sel.1 (fun _ ↦ sel.2)).join tr,?_,z⟩
      change _ < g.previous.length+1+1+2*n at lt
      omega
    by_cases left : Pairs n ((g.play x).play m).current
    · by_cases right : Pairs n ((g.play y).play m).current
      · exact .inr ⟨m,b.every m (e ▸ (show Both n g.current x y m from
          ⟨⟨a.1.2,left⟩,h.1.2,right⟩)),a,h⟩
      exact .inl (next r h right)
    exact .inl (next l a left)
  have live := w.live (fun mate ↦ mate.2 ⟨_,l⟩)
  left
  refine ⟨g,x,y,.stay,by omega,t,w,⟨live,l⟩,⟨live,r⟩,?_,someKept w t l,someKept w t r,same⟩
  rintro rfl
  obtain ⟨m,a⟩ := someKept w t l
  exact same ⟨m,a,a⟩

end Chess.Delay
