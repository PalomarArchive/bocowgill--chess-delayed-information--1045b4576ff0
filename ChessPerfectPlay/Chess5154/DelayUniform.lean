module

public import ChessPerfectPlay.Chess5154.DelayRay

@[expose] public section

/-!
# A single full White strategy against a privately chosen Black plan
-/

namespace Chess.Delay

namespace Tempo

open Line
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option Elab.async false

variable {s : Strategy} {x m a k i : Ply}

/-- No notification of Black's move is needed. White plays this slide
on the second turn, with a legal fallback, and thereafter plays optimally. -/
def defend (a : Ply) := Prefix.script [e3,e6,a]

def Safe (w b : Strategy) :=
  ∃ o, ResultsIn w b .initial o ∧ o ≠ .win .black

theorem defend_legal (a : Ply) : IsLegalStrategy .white (defend a) :=
  Prefix.legal_script .white [e3,e6,a]

theorem continuation (leg : IsLegalStrategy .black s)
    (ha : a ∈ slides) (hk : k ∈ slides)
    (first : s (Game.initial.play e3) = .play e6)
    (next : s ((after e6).play a) = .play (Mirror.mv k))
    (clear : ¬Risk (grid a k)) : Safe (defend a) s := by
  obtain ⟨o,res⟩ := result_exists (defend_legal a) leg .initial .initial
  refine ⟨o,res,?_⟩
  rintro rfl
  have moves := List.all_eq_true.mp (List.all_eq_true.mp allowed _ ha) _ hk
  simp only [valid,Bool.and_eq_true,Exec.legal_iff,Exec.play_eq] at moves
  have left : selectedAction (defend a) s .initial = .play e3 :=
    Prefix.given (xs := [e3,e6,a]) (g := .initial) rfl moves.1
  have right : selectedAction (defend a) s (after e6) = .play a :=
    Prefix.given (xs := [e3,e6,a]) (g := after e6) rfl moves.2.2.1
  have p := Prefix.step res left moves.1
  have q := Prefix.step p first moves.2.1
  have u := Prefix.step q right moves.2.2.1
  have v := Prefix.step u next moves.2.2.2.1
  have safe := protection clear
  simp only [grid,run_cons,run_nil] at safe
  exact Exec.finish_defense v safe
    (Prefix.later (xs := [e3,e6,a]) (by change 3 ≤ 4; decide) rfl) rfl

/-- Only two conditions on Black. Play 1...e6, and after any of
the listed queen slides answer with a reflected member of the reply list.
The answer may depend arbitrarily on the realized slide. -/
def Answers (ask reply : List Ply) (b : Strategy) :=
  b (Game.initial.play e3) = .play e6 ∧
  ∀ a ∈ ask, ∃ k ∈ reply, b ((after e6).play a) = .play (Mirror.mv k)

theorem less (reply : List Ply) (small : ∀ k ∈ reply, k ∈ slides)
    (absent : i ∈ slides) (skip : i ∉ reply) :
    ∃ a ∈ i :: reply, IsLegalStrategy .white (defend a) ∧
    ∀ b, IsLegalStrategy .black b → Answers (i :: reply) reply b → Safe (defend a) b := by
  have good : ∃ a ∈ i :: reply, ∀ k ∈ reply, ¬Risk (grid a k) := by
    by_cases yes : ∃ j ∈ reply, Risk (grid i j)
    · obtain ⟨j,hj,one⟩ := yes
      refine ⟨j,List.mem_cons_of_mem _ hj,fun k hk two ↦ ?_⟩
      exact skip ((adjacent absent (small j hj) (small k hk) one two).symm ▸ hk)
    exact ⟨i,List.mem_cons_self,fun k hk two ↦ yes ⟨_,hk,two⟩⟩
  obtain ⟨a,mem,ok⟩ := good
  refine ⟨a,mem,defend_legal a,fun b leg h ↦ ?_⟩
  obtain ⟨k,hk,act⟩ := h.2 _ mem
  have ha : a ∈ slides := by
    rcases List.mem_cons.mp mem with rfl|m
    · exact absent
    exact small _ m
  exact continuation leg ha (small _ hk) h.1 act (ok k hk)

def questions := [qh5,qe2,qf3]
def replies := [qe2,qf3]

theorem twoReplies :
    ∃ a ∈ questions, IsLegalStrategy .white (defend a) ∧
    ∀ b, IsLegalStrategy .black b → Answers questions replies b → Safe (defend a) b :=
  less replies (by simp [replies,slides]) (i := qh5) (by simp [slides]) (by decide +kernel)

/-- The strategy may choose its first reply freely. After 1.e3 and
that reply, it uses the same second reply to three specific queen
moves. For each resulting board separately, *each pair* of White
third moves admits some common legal answer. We do not demand that
the actual strategy use that common answer. -/
def Delayed (b : Strategy) :=
  ∃ x ∈ Opening.black, b (Game.initial.play e3) = .play x ∧
    ∃ m, ∀ a ∈ menu x,
      b ((after x).play a) = .play m ∧ viable (after x).current m a

theorem eliminated (h : Delayed s) : Answers questions replies s := by
  obtain ⟨x,legal,first,m,all⟩ := h
  have valid := (queenGate x legal).survives m (fun a ha ↦ (all _ ha).2)
  rw [remain] at valid
  split at valid
  next eq =>
    subst x
    have same : ∀ a, a ∈ questions → a ∈ menu e6 := by
      simp [questions,menu]
    refine ⟨first,fun a mem ↦ ?_⟩
    have v := (all _ (same _ mem)).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
    rcases valid with rfl|rfl
    · exact ⟨qe2,by simp [replies],v⟩
    exact ⟨qf3,by simp [replies],v⟩
  contradiction

theorem uniform :
    ∃ a ∈ questions, IsLegalStrategy .white (defend a) ∧
    ∀ b, IsLegalStrategy .black b → Delayed b → Safe (defend a) b := by
  obtain ⟨a,ha,w,safe⟩ := twoReplies
  exact ⟨a,ha,w,fun b leg h ↦ safe b leg (eliminated h)⟩


/-- A genuine one-round information lag on Black's second and third
moves. Each announcement covers every legal board move. The third
announcement can depend on White's second move. -/
def LaggedPlayer (b : Strategy) :=
  ∃ x ∈ Opening.black, b (Game.initial.play e3) = .play x ∧
    ∃ m, ∀ a, IsLegalPly (after x).current a →
      b ((after x).play a) = .play m ∧ IsLegalPly ((after x).play a).current m ∧
      ∃ z, ∀ u, IsLegalPly (((after x).play a).play m).current u →
        let g := ((((after x).play a).play m).play u)
        b g = .play z ∧ IsLegalPly g.current z

theorem LaggedPlayer.weaker (h : LaggedPlayer s) : Delayed s := by
  obtain ⟨x,hx,f,m,always⟩ := h
  refine ⟨x,hx,f,m,fun a ha ↦ ?_⟩
  obtain ⟨eq,l,z,works⟩ := always a ((queenGate x hx).legal a ha)
  exact ⟨eq,l,fun u v left right ↦ ⟨z,⟨(works u left).2,trivial⟩,(works v right).2,trivial⟩⟩

def model := Prefix.script [e3,e6,qe2,qe7,qe2,kd8]

theorem modelLegal : IsLegalStrategy .black model :=
  Prefix.legal_script _ [e3,e6,qe2,qe7,qe2,kd8]

theorem modelFits : LaggedPlayer model := by
  have known : IsLegalPly (applyPly initialPosition e3) e6 ∧
      Fixed [qe7,kd8] (after e6).current :=
    Lists.given.mp (three e3 (.inl rfl)) (one e3 (.inl rfl))
  obtain ⟨leg,h⟩ := known
  refine ⟨e6,by decide +kernel,Prefix.given (xs := [e3,e6,qe2,qe7,qe2,kd8])
    (g := Game.initial.play e3) rfl leg,qe7,fun a l ↦ ?_⟩
  obtain ⟨two,next⟩ := h a l
  refine ⟨Prefix.given (xs := [e3,e6,qe2,qe7,qe2,kd8]) (g := (after e6).play a)
    rfl two,two,kd8,fun u ok ↦ ?_⟩
  have last := (next u ok).1
  exact ⟨Prefix.given (xs := [e3,e6,qe2,qe7,qe2,kd8])
    (g := ((((after e6).play a).play qe7).play u)) rfl last,last⟩

theorem nonvacuous :
    (∃ b, IsLegalStrategy .black b ∧ LaggedPlayer b) ∧
    ∃ a ∈ questions, IsLegalStrategy .white (defend a) ∧
    ∀ b, IsLegalStrategy .black b → LaggedPlayer b → Safe (defend a) b := by
  obtain ⟨a,h,w,safe⟩ := uniform
  exact ⟨⟨_,modelLegal,modelFits⟩,a,h,w,fun b hb f ↦ safe b hb f.weaker⟩


end Tempo

end Chess.Delay
