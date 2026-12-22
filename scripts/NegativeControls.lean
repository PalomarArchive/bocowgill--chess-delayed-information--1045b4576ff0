module

import Solution

open Chess Chess.DelayedInformation

example : ¬lag 4 initialPosition := by
  intro h
  have bound := lag_limits.2.1 4 h
  omega

example (a : Ply) (h : IsLegalPly initialPosition a) :
    ¬lag 4 (applyPly initialPosition a) := by
  intro h'
  have bound := lag_limits.2.2.2 a h 4 h'
  omega

example : ¬fixed [e6,qe7,kd8] initialPosition := by
  intro h
  have bound := fixed_limits.2.1 _ h
  norm_num at bound

example : IsLegalPly (applyPly initialPosition e3) e6 ∧
    fixed [qe7,kd8] (applyPly (applyPly initialPosition e3) e6) :=
  (unique_after_e_pawn _ _ _ (.inl rfl) rfl).mpr ⟨rfl,rfl⟩

example : ¬(IsLegalPly (applyPly initialPosition e4) e6 ∧
    fixed [qe7,move 4 7 5 7] (applyPly (applyPly initialPosition e4) e6)) := by
  intro h
  have eq := (unique_after_e_pawn _ _ _ (.inr rfl) rfl).mp h
  have bad : [qe7,move 4 7 5 7] ≠ [qe7,kd8] := by decide +kernel
  exact bad eq.2

example : ∃ b, IsLegalStrategy .black b ∧ laggedBlack b := delayed_nonloss.1
