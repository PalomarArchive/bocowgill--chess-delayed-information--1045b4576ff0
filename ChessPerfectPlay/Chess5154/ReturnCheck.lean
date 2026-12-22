module

public import ChessPerfectPlay.Chess5154.Returns

@[expose] public section

/-!
# Check guarded recurrence against every legal reply
-/

namespace Chess.Small.Loop

variable {r : Rules} {d : Color} {p q : Position} {m : Ply} {I : Position → Prop}
  {E : Generator r} {move : Position → Ply} {stop : Position → Bool} {n : ℕ}

def cycle (xs : List Position) (p : Position) : Prop :=
  idTag p ∈ xs.map idTag

def seen (xs : List Position) (p : Position) : Bool :=
  (xs.map idTag).contains (idTag p)

variable {xs : List Position}

theorem occurred (h : seen xs p) : cycle xs p := by
  simpa [seen,cycle] using h

theorem Exit.copy (free : Timeless r) (eq : idTag q = idTag p)
    (h : Exit r d (cycle xs) p) : Exit r d (cycle xs) q := by
  induction h generalizing q with
  | back i =>
    apply Exit.back
    rwa [cycle,eq]
  | safe t => exact .safe (equivalent free eq t)
  | play side leg _ ih =>
    exact .play ((turn eq).trans side) ((acts free eq _).mpr leg) (ih (follow eq _))
  | all side family ih =>
    exact .all ((turn eq).trans_ne side)
      fun a leg ↦ ih a ((acts free eq a).mp leg) (follow eq _)

/-- Fuel limits only the size of a proposed local derivation.
Reaching zero without a certified leaf or an immobile adversary fails. -/
def test (E : Generator r) (d : Color) (act : Position → Ply) (endAt : Position → Bool) :
    ℕ → Position → Bool
  | 0,p => endAt p || (decide (p.turn ≠ d) && (E.list p).isEmpty)
  | k+1,p =>
    if endAt p then true
    else if p.turn = d then
      E.ok p (act p) && test E d act endAt k (Exec.play p (act p))
    else (E.list p).all fun m ↦ test E d act endAt k (Exec.play p m)

theorem sound (leaf : ∀ p, stop p → Exit r d I p) (ok : test E d move stop n p) :
    Exit r d I p := by
  induction n generalizing p with
  | zero =>
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at ok
    rcases ok with fin|⟨side,nil⟩
    · exact leaf _ fin
    apply Exit.all side
    intro a leg
    have := (E.complete p a).mpr leg
    rw [nil] at this
    contradiction
  | succ n ih =>
    rw [test] at ok
    split at ok
    · exact leaf _ (by assumption)
    split at ok
    · simp only [Bool.and_eq_true,E.correct,Exec.play_eq] at ok
      exact .play (by assumption) ok.1 (ih ok.2)
    simp only [List.all_eq_true,E.complete,Exec.play_eq] at ok
    exact .all (by assumption) fun a leg ↦ ih (ok a leg)

def inspect (E : Generator r) (d : Color) (act : Position → Ply) (endAt : Position → Bool)
    (n : ℕ) (xs : List Position) :=
  xs.all fun p ↦ decide (p.turn ≠ d) &&
    (E.list p).all fun m ↦ test E d act endAt n (Exec.play p m)

theorem checks (free : Timeless r) (leaf : ∀ p, stop p → Exit r d (cycle xs) p)
    (ok : inspect E d move stop n xs) : Closed r d (cycle xs) := by
  simp only [inspect,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,E.complete,
    Exec.play_eq] at ok
  intro u member
  obtain ⟨v,i,eq⟩ := List.mem_map.mp member
  obtain ⟨side,valid⟩ := ok v i
  refine ⟨(turn eq.symm).trans_ne side,fun a leg ↦ ?_⟩
  exact Exit.copy free (follow eq.symm a) (sound leaf (valid a ((acts free eq a).mpr leg)))

theorem toSafety (leaf : ∀ p, stop p → Holds r d p)
    (ok : test E d move stop n p) : Holds r d p := by
  have h : Closed r d (fun _ ↦ False) := by intro s impossible; contradiction
  exact (lock h).holds (sound (fun u t ↦ .safe (leaf u t)) ok)

end Chess.Small.Loop
