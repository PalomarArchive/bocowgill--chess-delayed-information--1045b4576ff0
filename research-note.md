# Chess under delayed information

## Board legality and information

Write `L(p)` for the legal board plies in position `p` and `p[a,m]`
for the position after the opposing ply `a` and committed reply `m`.
The commitment tests begin with the opponent to move. For a list of
moves `M`, define

- `F([],p) = True`.
- `F(m :: M,p) = ∀ a ∈ L(p), m ∈ L(p[a]) ∧ F(M,p[a,m])`.
- `D(0,p) = True`.
- `D(n+1,p) = ∃ m, ∀ a ∈ L(p), m ∈ L(p[a]) ∧ D(n,p[a,m])`.

`F` quantifies over one list fixed initially. In `D`, each commitment
is made before the opposing ply, with the previous pair of plies
observed before the subsequent commitment. In both definitions an
opponent position with no legal ply terminates the obligation. A
legal opponent ply that leaves no legal reply makes the commitment
fail. These are board-legality predicates, independent of the current
history's automatic draws. The separate nonloss theorem uses the
played game and its outcome rules.

## Exact results

| Lean declaration | Content |
| --- | --- |
| `Chess.DelayedInformation.fixed_limits` | Black achieves a list of length 2 at the initial board, and every such list has length at most 2. White can attain 2 after an initial legal move, and the upper bound holds after every legal initial White move. |
| `Chess.DelayedInformation.lag_limits` | The analogous sharp bound in the one-round delayed model is 3 for both colors. |
| `Chess.DelayedInformation.one_bit_plans` | Black from the initial board and White after 1.a3 each have a fixed first commitment and a binary function of the first opposing move selecting a fixed two-move continuation. |
| `Chess.DelayedInformation.unique_after_e_pawn` | After either 1.e3 or 1.e4 has been observed, the sole legal Black three-move commitment is e6, Qe7, Kd8. |
| `Chess.DelayedInformation.delayed_nonloss` | The restricted set of legal Black strategies is inhabited, and one legal White strategy plays 1.e3 and one of Qh5, Qe2, Qf3 after 1...e6 and yields a finite outcome other than a Black win against every member of that set. Every member replies to 1.e3 with 1...e6. |

All targets are in [Challenge.lean](Challenge.lean), with completed
proofs in [DelayPublication.lean](ChessPerfectPlay/Chess5154/DelayPublication.lean).

The lower witnesses are explicit. For Black, the first reply e6 is
legal against every possible first White move. The second and third
moves may be Qe7 and Kd8 when the first White ply originated at b1 or
e2, and Nc6 and Ne7 otherwise. For White after 1.a3 the reflected
instructions start with e3, and the observation concerns b8 or e7.
Two fixed replies are available by using the queen step throughout.
The three-move lower witness and the impossibility of a fixed list
of length three give a sharp one-bit observation budget for this
particular scheme.

## Proof certificates for the upper bounds

An intersection of legal response sets along several legal adversarial
histories contains every possible fixed next instruction. Each member
of the intersection must appear in the certificate, with a further
certificate for the retained prefix. At depth three, the candidate
list must be in an explicitly specified set. In the 21 unknown-opener
cases the set is empty, and in the two e-pawn cases it is a singleton.
In particular, the sole e-pawn plan fails globally against the legal
line 1.c3 e6 2.Qa4 Qe7 3.Qxd7+, because the proposed Kd8 is illegal.
The bound for arbitrary list lengths follows by taking a prefix.

For delayed plans the proof uses a weaker pair-of-challenges property.
At a round with opposing moves `a,b`, there must exist a common legal
reply such that the weaker property continues at both successors.
Every legal delayed plan satisfies this property. A rejection certificate
selects two legal challenges, covers their common replies and supplies
one recursive obstruction for each possible reply. This suffices for
Black and for 19 of White's 20 possible initial moves. After 1.e3 the
pair test leaves Qh5 and Qg4 as exceptional candidates. After 1...e6
and either of those White moves, the next pair test leaves a single
candidate, which an additional legal Black move invalidates. The
proof rules out delay four for this last opening as well. The delay
bound for longer plans follows by truncation.

## From opening commitments to nonloss for the entire game

Black sees 1.e3 before choosing its first move `x`. After 1.e3 and `x`,
there must exist one second move `m` that is legal after every legal
White move `a`. For each possible `a`, there must exist one third
move `z(a)` that is legal after every subsequent legal White move `u`,
and the strategy must actually play those moves on the corresponding
histories. The third choice may use `a`. From Black's fourth move on,
all legal full-information continuations are allowed. White knows the
restriction but may face any legal strategy satisfying it.

First, use three legal queen slides after each possible `x`. They are
Qh5, Qf3 and Qg4, except that Qg4 is replaced by Qe2 after 1...e6.
For each proposed common Black reply to those three slides, the
existence of a delayed third commitment requires that every pair of
White third moves admit a common legal Black response. The certificate
excludes all common second replies except Qe7 and Qf6 after 1...e6.
This weaker condition is sufficient for the rest of the proof.

Next, let `P(i,j)` be the position after 1.e3 e6 followed by the
White queen slide `i` and the rank-reflected Black queen slide `j`,
where each slide is one of Qe2, Qf3, Qg4, Qh5. All 16 pairs are legal.
Let `R(i,j)` denote the `Threat .black` predicate at that board with a
reset half-move clock. A threat is a forcing tree ending in checkmate,
accounting for the 50-move claim rule at each defensive move but omitting
the past-position list. A history-aware forced Black win would imply this
board-level threat. If `i ≠ k`, White can insert the
legal queen move from `i` to `k`, reaching the reflected, color-swapped
board of `P(j,k)` with matched rights and effective en-passant rights.
A Black win at both original boards would therefore imply mutually
exclusive winning claims, via the rank reflection and clock comparison.
The 48 detour identities are checked in Lean. Consequently

```
R(i,j) ∧ R(j,k)  →  i = k.
```

The restricted reply alphabet is `{Qe2,Qf3}` in White-slide notation.
If the omitted Qh5 has no outgoing winning-risk edge into the reply
alphabet, choose Qh5. Otherwise choose one of its targets `j` in the
alphabet. Any subsequent edge from `j` to another member `k` of the
alphabet would require `k = Qh5`, impossible. Thus there exists one
queen slide with no Black winning risk against either permitted reply.
The strategy plays 1.e3, uses that slide after 1...e6, and then follows
a legal nonlosing continuation. The continuation existence proof
transfers the board-only protection to the actual game history. It
uses history comparisons, outcome existence and clock/reset lemmas.
The proof allows White wins as well as draws.

There is an explicit Black strategy meeting the restriction, namely
one whose first three moves are e6, Qe7, Kd8 after 1.e3 and which
has a legal fallback outside the constrained histories. The positive
existence claim rules out a vacuous victory against an empty class.
The proof of White's strategy is existential, including the continuation
choice. The existence argument leaves the identification of the safe queen slide
and an efficient algorithm for the remaining play open.

## Scope

The game definitions come from the pinned Formal Conjectures chess
model. The full-game result includes finite `ResultsIn`, legal moves,
checkmate, stalemate, dead positions, claimable threefold/50-move draws,
and automatic fivefold/75-move draws. Board geometry includes castling,
promotion and en passant. The model concerns game-theoretic play, with
competitive clocks, penalties, voluntary resignation and draw agreements
outside the formal action set. See [the rule audit](novelty-audit.md).
The bounds measure the number of universally legal commitments in the
specified opening information regimes. Strategy size, proof size and
mating horizons are distinct measures. Neither color's
unrestricted win or nonloss from the initial board is concluded.
