module

public import ChessPerfectPlay.Chess5154.Raid
public import ChessPerfectPlay.Chess5154.Opening

@[expose] public section

/-!
# Small scripts for forcing exchanges

A script gives a legal move, a short menu of immediate captures
after the reply, and continuations for exceptional replies.
The prover re-enumerates every legal reply. Neither a missing
reply nor an illegal finishing capture certifies anything.
-/

namespace Chess.Raid

open Exec

inductive Script where
  | go (move : Ply) (last : List Ply) (more : List (Ply × Script))

def check (d : Color) (q : Position → Bool) : ℕ → ℕ → Position → Script → Bool
  | 0,_,_,_ => false
  | n+1,k,p,.go m last more =>
    decide (0 < k ∧ p.turn = d) && legal p m &&
    let t := k - (hit p m).toNat
    let u := play p m
    if t = 0 then q u
    else decide (0 < n) && (moves u).all fun y ↦
      let v := play u y
      (decide (t = 1) && last.any fun z ↦ hit v z && legal v z && q (play v z)) ||
      more.any fun e ↦ decide (y = e.1) && check d q n t v e.2

variable {d : Color} {q : Position → Bool} {n k : ℕ} {p : Position} {s : Script}

theorem sound (hc : check d q n k p s = true) :
    Raid d (fun u ↦ q u = true) k (2*n-1) p := by
  induction n generalizing p k s with
  | zero => simp [check] at hc
  | succ n ih =>
    cases s with
    | go m last more =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, legal_iff, play_eq] at hc
      obtain ⟨⟨⟨pos,ht⟩,hl⟩,rest⟩ := hc
      rw [show 2*(n+1)-1 = 2*n+1 by omega]
      apply Raid.own pos ht hl
      split at rest
      next e =>
        rw [e]
        exact .done rest
      next e =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at rest
        obtain ⟨en,all⟩ := rest
        rw [show 2*n = 2*n-1+1 by omega]
        refine .other (Nat.pos_of_ne_zero e) (congrArg Color.other ht) ?_
        intro y hy
        have response := List.all_eq_true.mp all y ((mem_moves ..).mpr hy)
        simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
          List.any_eq_true,legal_iff,hit_iff] at response
        rcases response with ⟨et,z,_,⟨hitZ,legalZ⟩,goal⟩ | ⟨pair,_,_,next⟩
        · rw [et, show 2*n-1 = 2*n-2+1 by omega]
          have ht' : (applyPly (applyPly p m) y).turn = d :=
            (Color.other_other _).trans ht
          apply Raid.own (by decide) ht' legalZ
          simp only [(hit_iff ..).mpr hitZ, Bool.toNat_true, Nat.sub_self]
          exact .done goal
        exact ih next

def any (_ : Position) : Bool := true

theorem unconditional (hc : check d any n k p s = true) :
    Raid d (fun _ ↦ True) k (2*n-1) p := by
  simpa [any] using sound hc

/-- Two base-64 squares, with a1 = 0, h1 = 7 and a2 = 8.
Promotion moves can be written directly in a script. -/
def decode (x : ℕ) : Ply :=
  ⟨⟨Fin.ofNat 8 (x/64),Fin.ofNat 8 (x/512)⟩,
    ⟨Fin.ofNat 8 x,Fin.ofNat 8 (x/8)⟩,none⟩

/-- Move labels in a compact plan are interpreted using `decode`.
Invalid or spurious instructions cannot change the success theorem. -/
def step (x : ℕ) (last : List ℕ) (more : List (ℕ × Script)) : Script :=
  .go (decode x) (last.map decode) (more.map fun (y,s) ↦ (decode y,s))

end Chess.Raid
