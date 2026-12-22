module

public import ChessPerfectPlay.Chess5154.DelayStatements

@[expose] public section

namespace Chess.DelayedInformation

private theorem fixed_eq (ms : List Ply) (p : Position) :
    fixed ms p ↔ Delay.Fixed ms p := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih =>
    change (∀ a, IsLegalPly p a → IsLegalPly (applyPly p a) m ∧
      fixed ms (applyPly (applyPly p a) m)) ↔
      (∀ a, IsLegalPly p a → IsLegalPly (applyPly p a) m ∧
      Delay.Fixed ms (applyPly (applyPly p a) m))
    simp only [ih]

private theorem lag_eq (n : Nat) (p : Position) :
    lag n p ↔ Delay.Lag n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change (∃ m, ∀ a, IsLegalPly p a → IsLegalPly (applyPly p a) m ∧
      lag n (applyPly (applyPly p a) m)) ↔
      (∃ m, ∀ a, IsLegalPly p a → IsLegalPly (applyPly p a) m ∧
      Delay.Lag n (applyPly (applyPly p a) m))
    simp only [ih]

theorem fixed_limits :
    (∃ ms : List Ply, ms.length = 2 ∧ fixed ms initialPosition) ∧
    (∀ ms : List Ply, fixed ms initialPosition → ms.length ≤ 2) ∧
    (∃ a, IsLegalPly initialPosition a ∧
      ∃ ms : List Ply, ms.length = 2 ∧ fixed ms (applyPly initialPosition a)) ∧
    ∀ a, IsLegalPly initialPosition a →
      ∀ ms : List Ply, fixed ms (applyPly initialPosition a) → ms.length ≤ 2 := by
  simpa only [fixed_eq] using Delay.rigid

theorem lag_limits :
    lag 3 initialPosition ∧ (∀ n, lag n initialPosition → n ≤ 3) ∧
    (∃ a, IsLegalPly initialPosition a ∧ lag 3 (applyPly initialPosition a)) ∧
    ∀ a, IsLegalPly initialPosition a →
      ∀ n, lag n (applyPly initialPosition a) → n ≤ 3 := by
  obtain ⟨⟨black,blackUpper⟩,white,whiteUpper⟩ := Delay.both
  refine ⟨(lag_eq ..).mpr black,?_,?_,?_⟩
  · intro n h
    by_contra! too
    exact blackUpper (Delay.Lag.cut ((lag_eq ..).mp h) (by omega))
  · simpa only [lag_eq] using white
  · intro a ha n h
    by_contra! too
    exact whiteUpper a ha (Delay.Lag.cut ((lag_eq ..).mp h) (by omega))

private theorem bitPlan {p : Position} (u : Delay.Plan) (h : u.Sound p)
    (lengths : ∀ b, (u.follow b).length = 2) : oneBitThree p := by
  refine ⟨u.first,u.sense,u.follow,lengths,fun a ha ↦ ?_⟩
  obtain ⟨first,rest⟩ := h a ha
  exact ⟨first,(fixed_eq ..).mpr rest⟩

theorem one_bit_plans :
    oneBitThree initialPosition ∧ IsLegalPly initialPosition a3 ∧
      oneBitThree (applyPly initialPosition a3) := by
  refine ⟨bitPlan Delay.black Delay.BlackProof.sound (fun b ↦ by cases b <;> rfl),
    Delay.canPlay,?_⟩
  change oneBitThree (applyPly initialPosition Delay.a3)
  rw [←Delay.afterA3_eq]
  exact bitPlan Delay.white Delay.WhiteProof.sound (fun b ↦ by cases b <;> rfl)

theorem unique_after_e_pawn (a m : Ply) (ms : List Ply)
    (h : a = e3 ∨ a = e4) (len : ms.length = 2) :
    (IsLegalPly (applyPly initialPosition a) m ∧
      fixed ms (applyPly (applyPly initialPosition a) m)) ↔
      m = e6 ∧ ms = [qe7,kd8] := by
  have ea : Delay.EOpen a := h
  have legal := Delay.one a ea
  have given := Delay.Lists.given (p := initialPosition) (a := a) (m := m) (ms := ms)
  have unique := Delay.unique a ea (m :: ms) (by simp [len])
  constructor
  · intro h'
    have can := given.mpr fun _ ↦ ⟨h'.1,(fixed_eq ..).mp h'.2⟩
    exact List.cons.inj (unique.mp can)
  · rintro ⟨rfl,rfl⟩
    have actual := Delay.three a ea
    have next := (Delay.Lists.given (p := initialPosition) (a := a)
      (m := Delay.e6) (ms := [Delay.qe7,Delay.kd8])).mp actual legal
    exact ⟨next.1,(fixed_eq ..).mpr next.2⟩

private theorem lagged_eq (b : Strategy) : laggedBlack b ↔ Delay.Tempo.LaggedPlayer b := by
  have first : Delay.e3 ∈ Opening.white :=
    (Opening.first_iff _).mp (Delay.one _ (.inl rfl))
  constructor
  · rintro ⟨x,hx,acts,m,all⟩
    exact ⟨x,(Opening.reply_iff first x).mp hx,acts,m,all⟩
  · rintro ⟨x,hx,acts,m,all⟩
    exact ⟨x,(Opening.reply_iff first x).mpr hx,acts,m,all⟩

theorem delayed_nonloss :
    (∃ b, IsLegalStrategy .black b ∧ laggedBlack b) ∧
    ∃ a ∈ candidates, ∃ w, IsLegalStrategy .white w ∧ w Game.initial = .play e3 ∧
      w (after e6) = .play a ∧
      ∀ b, IsLegalStrategy .black b → laggedBlack b →
        b firstWhite = .play e6 ∧ ∃ o, ResultsIn w b Game.initial o ∧ o ≠ .win .black := by
  obtain ⟨⟨b,hb,fit⟩,a,mem,legal,safe⟩ := Delay.Tempo.nonvacuous
  refine ⟨⟨b,hb,(lagged_eq b).mpr fit⟩,a,mem,Delay.Tempo.defend a,legal,?_,?_,?_⟩
  · exact Prefix.given (xs := [Delay.e3,Delay.e6,a]) (g := Game.initial) rfl
      (Delay.one _ (.inl rfl))
  · have moveLegal : IsLegalPly (after e6).current a := by
      have hx : Delay.e6 ∈ Opening.black := by decide +kernel
      apply (Delay.Tempo.queenGate _ hx).legal
      simp only [Delay.Tempo.questions,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> decide +kernel
    exact Prefix.given (xs := [Delay.e3,Delay.e6,a]) (g := after e6) rfl moveLegal
  · intro b' hb' delayed
    have fit' := (lagged_eq b').mp delayed
    have first := (Delay.Tempo.eliminated fit'.weaker).1
    exact ⟨first,safe b' hb' fit'⟩

end Chess.DelayedInformation
