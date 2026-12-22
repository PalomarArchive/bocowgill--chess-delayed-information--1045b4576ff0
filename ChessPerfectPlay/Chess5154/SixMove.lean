module

public import ChessPerfectPlay.Chess5154.SixStay

@[expose] public section

/-!
# Classifying every opposing move by its landing square
-/

namespace Chess.Small.Six

open Exec

variable {f : Bool} {p : Position} {m : Ply} {k : PieceKind} {x y : Square}

theorem outdoor (u : Officers p.board) (t : p.turn = .black)
    (hd : DestinationAllowed p m) (hy : m.dst ∈ cells) : p.board m.dst = none := by
  cases e : p.board m.dst with
  | none => rfl
  | some w =>
    have := (u _ hy w e).1
    simp [DestinationAllowed,e,this,t,Color.other] at hd

theorem target (h : Core f p) (hd : DestinationAllowed p m) :
    p.board m.dst = base f m.dst := by
  by_cases hy : m.dst ∈ cells
  · exact (outdoor h.inner.officers h.turn hd hy).trans (bare f hy).symm
  exact h.outer _ hy

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem fixedPawn (h : base f x = bp k) : k = .pawn := by
  have t : (squares.all fun s ↦ kinds.all fun j ↦
      decide (base f s = bp j → j = .pawn)) = true := by cases f <;> decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at t
  exact t x (mem_squares _) k (listed _) h

theorem blocked (h : base f x = bp .pawn) :
    ¬(y.rank.val + 1 = x.rank.val ∧
      (x.file = y.file ∧ base f y = none ∨
        fileDistance x y = 1 ∧ (base f y).any (fun v ↦ decide (v.color = .white)))) := by
  have t : (squares.all fun s ↦ if base f s = bp .pawn then
      squares.all fun t ↦ decide (¬(t.rank.val + 1 = s.rank.val ∧
        (s.file = t.file ∧ base f t = none ∨
         fileDistance s t = 1 ∧ (base f t).any (fun v ↦ decide (v.color = .white)))))
        else true) = true := by cases f <;> decide +kernel
  have v := List.all_eq_true.mp t x (mem_squares _)
  rw [ite_eq_left h] at v
  exact of_decide_eq_true (List.all_eq_true.mp v y (mem_squares _))

theorem mobile (h : Core f p) (src : p.board m.src = bp k)
    (hd : DestinationAllowed p m) (go : Motion p ⟨.black,k⟩ m) :
    m.src ∈ cells := by
  by_contra out
  have on := (h.outer _ out).symm.trans src
  obtain rfl := fixedPawn on
  have no := blocked (y := m.dst) on
  rw [← target h hd] at no
  apply no
  simp only [Motion,ite_true,IsPawnAdvance,IsPawnCapture,PawnAttacks,Color.other] at go
  rcases go with ⟨file,empty,rank⟩|⟨⟨dist,rank⟩,v,atV,col,_⟩
  · exact ⟨rank,.inl ⟨file,empty⟩⟩
  exact ⟨rank,.inr ⟨dist,by simp [atV,col]⟩⟩

structure Play (f : Bool) (p : Position) (m : Ply) (k : PieceKind) : Prop where
  core : Core f p
  legal : gardner.legal p m
  src : p.board m.src = bp k
  within : m.src ∈ cells
  kind : room m.src k
  diff : m.src ≠ m.dst
  dst : p.board m.dst = base f m.dst
  plain : m.promotion = none
  hit : PieceAttacks p.board ⟨.black,k⟩ m.src m.dst
  effect : (applyPly p m).board = swap p.board m.src m.dst ⟨.black,k⟩

theorem classify (h : Core f p) (leg : gardner.legal p m) : ∃ k, Play f p m k := by
  obtain ⟨_,_,⟨⟨c,k⟩,src,col,ne,hd,pr,go⟩,_⟩ :=
    (show Legal gardner.rect true p m from leg)
  have e : c = .black := col.trans h.turn
  subst c
  have hx := mobile h src hd go
  have v : room m.src k := (h.inner.officers _ hx _ src).2
  have np : k ≠ .pawn := fun e ↦ by subst k; exact v
  have plain : m.promotion = none := by simpa [Promotion,np] using pr
  exact ⟨k,h,leg,src,hx,v,ne,target h hd,plain,
    by simpa [Motion,np] using go,board_eq leg src plain⟩

theorem Play.internal (h : Play f p m k) (hy : m.dst ∈ cells) :
    Packed (applyPly p m).board ∧ SameOutside (base f) (applyPly p m).board := by
  rw [h.effect]
  refine ⟨stayed h.core.inner h.within hy h.diff h.src
    (h.dst.trans (bare f hy)) h.hit,?_⟩
  intro z out
  simp [swap,show z ≠ m.dst from fun e ↦ out (e.symm ▸ hy),
    show z ≠ m.src from fun e ↦ out (e.symm ▸ h.within),h.core.outer _ out]

end Chess.Small.Six
