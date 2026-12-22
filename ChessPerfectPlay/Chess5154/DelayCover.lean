module

public import ChessPerfectPlay.Chess5154.DelayPlan
public import ChessPerfectPlay.Chess5154.DelayBox

@[expose] public section

/-!
# Composition of finite covers without revealing their index to the player
-/

namespace Chess.Delay

open Chess.Small Chess.Small.Stencil

namespace Box

variable {G H : Grid} {p : Position} {m : Ply} {c : Color} {ms : List Ply}

def answers (G : Grid) (c : Color) (m : Ply) (H : Grid) :=
  play orthodox.rect c.other G m H && safe H c.other

/-- The opponent is allowed to double push. The promised officer
never uses en passant, even when the target is nonempty. -/
theorem respond (fit : Fits G p.board) (turn : p.turn = c.other)
    (ok : answers G c m H) :
    IsLegalPly p m ∧ Fits H (applyPly p m).board ∧ (applyPly p m).enPassantTarget = none := by
  simp only [answers,play,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.all_eq_true,Option.any_eq_true,hit_iff] at ok
  obtain ⟨⟨⟨x,y,ne,pr⟩,o,_,v,_,⟨⟨⟨⟨single,col,no,ord⟩,land⟩,hit⟩,s⟩⟩,secure⟩ := ok
  have src := fit.exact single
  have eq : (applyPly p m).board = update p.board v m := by
    change applyBoard p m = _
    simp [applyBoard,src,ord,pr,IsEnPassant,no,movedPiece]
    rfl
  have final := (fit.move eq).extend s
  refine ⟨long.officer x y src (col.trans turn.symm) no ne ?_ pr (change fit.sure hit) ?_,
    final,?_⟩
  · apply (lands _ _).mp
    rw [turn]
    exact land _ (fit _)
  · rw [turn]; exact final.safe secure
  change nextEnPassantTarget p m = _
  simp [nextEnPassantTarget,src,no]

def Before (c : Color) (G : Grid) (ms : List Ply) :=
  ∀ p : Position, p.turn = c → p.enPassantTarget = none → Fits G p.board → Fixed ms p

def AtMove (c : Color) (G : Grid) (m : Ply) (ms : List Ply) :=
  ∀ p : Position, p.turn = c.other → Fits G p.board →
    IsLegalPly p m ∧ Fixed ms (applyPly p m)

theorem answer (ok : answers G c m H) (next : Before c H ms) : AtMove c G m ms := by
  intro p turn fit
  obtain ⟨leg,t,off⟩ := respond fit turn ok
  exact ⟨leg,next _ (by change p.turn.other = _; rw [turn,Color.other_other]) off t⟩

theorem done (ok : answers G c m H) : AtMove c G m [] :=
  answer ok fun _ _ _ _ ↦ trivial

theorem span {out : List Grid} (ok : advances G c out)
    (routes : ∀ H ∈ out, AtMove c H m ms) : Before c G (m::ms) := by
  intro p turn off fit a leg
  obtain ⟨H,mem,t⟩ := next fit off turn ok leg
  exact routes H mem _ (congrArg Color.other turn) t

theorem single (ok : advances G c [H]) (route : AtMove c H m ms) : Before c G (m::ms) := by
  apply span ok
  simpa using route

def enters (p : Position) (a m : Ply) (c : Color) (G : Grid) :=
  let q := Exec.play p a
  let t := Exec.play q m
  Exec.legal q m && decide (t.turn = c ∧ t.enPassantTarget = none) && fits G t.board

theorem entry {a : Ply} {u : Plan} (ok : enters p a u.first c G)
    (tail : Before c G (u.follow (u.sense a))) :
    IsLegalPly (applyPly p a) u.first ∧
      Fixed (u.follow (u.sense a)) (applyPly (applyPly p a) u.first) := by
  simp only [enters,Exec.play_eq,Bool.and_eq_true,Exec.legal_iff,decide_eq_true_eq,
    fits_iff] at ok
  exact ⟨ok.1.1,tail _ ok.1.2.1 ok.1.2.2 ok.2⟩

abbrev Cell := List (Option Piece)

def diagram (rows : List (List Cell)) : Grid :=
  fun x ↦ (rows[x.rank.val]?.getD [])[x.file.val]?.getD []

def P : Option Piece := some ⟨.white,.pawn⟩
def B : Option Piece := some ⟨.white,.bishop⟩
def N : Option Piece := some ⟨.white,.knight⟩
def R : Option Piece := some ⟨.white,.rook⟩
def Q : Option Piece := some ⟨.white,.queen⟩
def K : Option Piece := some ⟨.white,.king⟩
def pB : Option Piece := some ⟨.black,.pawn⟩
def bB : Option Piece := some ⟨.black,.bishop⟩
def nB : Option Piece := some ⟨.black,.knight⟩
def rB : Option Piece := some ⟨.black,.rook⟩
def qB : Option Piece := some ⟨.black,.queen⟩
def kB : Option Piece := some ⟨.black,.king⟩
def blank : Option Piece := none


def starts (p : Position) (c : Color) (u : Plan) (roots : List (Bool × Grid)) :=
  (Exec.moves p).all fun a ↦ roots.any fun e ↦
    decide (u.sense a = e.1) && enters p a u.first c e.2

theorem cover {u : Plan} {roots : List (Bool × Grid)} (yes : starts p c u roots)
    (each : ∀ e ∈ roots, Before c e.2 (u.follow e.1)) : u.Sound p := by
  intro a leg
  simp only [starts,List.all_eq_true,Exec.mem_moves,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at yes
  obtain ⟨e,atE,sense,ok⟩ := yes a leg
  exact entry ok (by rw [sense]; exact each e atE)

end Box

end Chess.Delay
