# Novelty and rule audit

Local source review, 2026-12-21. This audit identifies closely related
research and the exact claims suitable for a registry submission.
It supports a scoped novelty claim, subject to author and specialist
review. Publication priority for the information model itself would
be inappropriate.

## Closest chess antecedents

| Primary source | What was checked | Relation to this submission |
| --- | --- | --- |
| Dag Oskar Madsen, Glorfindel, Ambrona, Maxwell86, Noam D. Elkies and other discussants, [In the endgame KQ vs K, can you premove your way to checkmate?](https://chess.stackexchange.com/questions/15241/in-the-endgame-kq-vs-k-can-you-premove-your-way-to-checkmate), Aug–Sep 2016 | The question and first comments explicitly distinguish fixing the entire list from deciding each response before the opponent's current move. The answers exhibit concrete fixed mating plans in certain king-and-queen endgames. | Both commitment concepts are prior art. These endgame examples do not give the sharp universal-legality maxima at the standard initial array, the binary opening observation, or the restricted full-game nonloss theorem. |
| rpdejonge and respondent, [Is there any sequence of premoves that guarantees checkmate in this particular King + Queen vs King endgame?](https://chess.stackexchange.com/questions/41581/is-there-any-sequence-of-premoves-that-guarantees-checkmate-in-this-particular-k), 2023 | The question specifies one concrete KQK starting position. The answer argues against a fixed mating sequence for that position. | Related finite-position impossibility question. The claimed answer is background and is not used as a theorem. |
| Inertial Ignorance and D M, [Is it possible to force a checkmate with only premoves in king + rook vs king?](https://chess.stackexchange.com/questions/47257/is-it-possible-to-force-a-checkmate-with-only-premoves-in-king-rook-vs-king), Aug–Dec 2025 | The author requires universal move legality against an opponent who knows the plan, and clarifies the next-move delay model. The answer exhibits a restricted endgame plan and discusses obstacles for others. | Very close formulation of the adversarial legality requirement. No opening-array theorem or exact global KRK classification is imported. |
| Robert_New_Alekhine, [Premove Chess](https://www.chess.com/forum/view/chess960-chess-variants/premove-chess), Oct 29, 2015 | The thread proposes mandatory premoving on every turn, with forced resignation for an illegal commitment. | Earlier chess variant with delayed choice. The formal opponent class here must precommit a single legal response against all opposing moves on only two Black turns, after a freely chosen first reply to 1.e3. |
| Aswole, [Chuess](https://www.reddit.com/r/chess/comments/k6x46g), December 2020 | The creator's rules conceal the opponent's last move, permit a queue of up to three possible responses, random fallback, and limited peeks. | Earlier delayed-observation chess variant. It allows contingent or automatically substituted legal responses. The exact maxima here concern one irrevocable move instruction per response. |
| Chess.com, [What are pre-moves and how do they work?](https://support.chess.com/en/articles/8562432-what-are-pre-moves-and-how-do-they-work) | Official platform instructions describe choosing a move before the opponent moves and cancellation when illegal. | Practical pre-move interface with cancellation. The mathematical test universally requires the commitment to be legal. |
| PkT, [A game-theoretic chess puzzle — Proof verification](https://math.stackexchange.com/questions/3107055/a-game-theoretic-chess-puzzle-proof-verification), February 2019 | The puzzle restricts Black to 1...e5 and uses single- or double-step White e-pawn moves and role symmetry to seek White nonloss. | A closely related restricted-opponent argument. Here Black chooses its first reply, and the queen-slide restrictions are consequences of the two delayed commitments. The full history-aware conclusion is formalized. |

The 2016 first-move-versus-list distinction is especially important.
The submission should cite it directly. The prior endgame plans also
preclude a broad claim that three is the largest possible commitment
length at arbitrary chess positions.

## Mathematical literature

- Mingshuai Chen, Martin Fränzle, Yangjia Li, Peter N. Mosaad, and Naijun
  Zhan, *Indecision and delays are the parents of failure—taming them
  algorithmically by synthesizing delay-resilient control*, Acta Informatica
  (online 2020), [DOI 10.1007/s00236-020-00374-7](https://doi.org/10.1007/s00236-020-00374-7),
  [authors' full paper](https://publications.rwth-aachen.de/record/783310/files/783310.pdf).
  The paper models delayed control by two-player graph games and studies
  deciding and synthesizing delay-resilient strategies with safety objectives.
  This is direct background for the delayed legality property and its
  finite-state synthesis interpretation. The board-specific sharp horizons
  and restricted-opponent strategy-transfer claim are distinct targets.
- Martin Fränzle, Sarah Winter, and Martin Zimmermann, *Strategies Resilient
  to Delay: Games under Delayed Control vs. Delay Games*, EPTCS 390 (2023),
  pp. 220–235, [arXiv:2310.01010](https://arxiv.org/abs/2310.01010).
  The abstract and delay-control definitions distinguish delayed strategy
  information and lookahead games, providing reductions for sure winning
  strategies. This explains why the general delayed-game formalism is
  established. The present horizon is measured in chess commitments for
  a particular board. The full-game assertion is pure-strategy nonloss
  against a restricted class.
- Yehuda Levy, *Stochastic games with information lag*, Games and Economic
  Behavior 74(1), 243–256 (2012), [published record](https://eprints.gla.ac.uk/129893/),
  [author's discussion paper](https://ratio.huji.ac.il/files/dp499.pdf).
  The author studies conditions under which delayed action observation
  preserves a player's payoff guarantee in zero-sum stochastic games.
  The present problem has deterministic ply legality, a finite opening
  restriction and a full-history outcome. No value-preservation theorem
  from the stochastic model is assumed.
- Eran Shmaya, *The determinacy of infinite games with eventual perfect
  monitoring*, Proceedings of the American Mathematical Society 139
  (2011), [arXiv:0902.2254](https://arxiv.org/abs/0902.2254).
  Related determinacy theory for delayed/partial observation, with different
  monitoring and strategy assumptions. The chess theorem uses ordinary
  legal strategies and finite outcomes. The concrete legality horizons
  require additional board-specific arguments.
- Claude E. Shannon, *Programming a Computer for Playing Chess*,
  Philosophical Magazine 41 (1950), 256–275,
  [author's paper](https://fermatslibrary.com/s/programming-a-computer-for-playing-chess).
  The discussion of chess with passing is a classical antecedent to using
  extra tempo and symmetry. Here the queen detours are legal board moves
  between specifically related orthodox positions. No pass rule is assumed.

The theorem and its proof are self-contained in the included Lean source
closure. The sources above provide intellectual context, and all
mathematical premises are present in the Lean development. The novelty check used web searches on guaranteed legal premoves,
fixed sequences, initial/opening positions, games under delayed control,
chess with delayed observation, and symmetry in restricted openings, then
read primary papers and original chess discussions. The exact results
were not located in those sources. Unindexed literature, alternate
terminology, and undistributed proofs remain possible.

## Rules and statement fidelity

The [FIDE Laws of Chess, effective January 1, 2023](https://handbook.fide.com/chapter/e012023)
are the reference for the frozen chess model, especially Articles 3, 5,
9.2, 9.3 and 9.6. The actual definitions are in
[Frozen.lean](ChessPerfectPlay/Chess5154/Frozen.lean) and the extracted
[Challenge](Challenge.lean). Board plies use legal movement and king
safety. Repetition equivalence includes side to move, pieces, castling
rights and legal en passant. The full-game claim uses `Reachable`,
`IsLegalStrategy`, and finite `ResultsIn`, with automatic draw and
claimable draw rules and checkmate's priority. The board-legality horizon
uses `IsLegalPly` and deliberately omits those history-dependent stopping
rules. The full result imposes its additional restrictions on the Black
strategy's actions at specified opening histories. Competitive timing,
arbitration, draw agreements and resignations are excluded from the
formal action set.

The frozen reference was originally extracted from
[Formal Conjectures PR 5216](https://github.com/google-deepmind/formal-conjectures/pull/5216)
at the revisions recorded in [source-provenance.json](source-provenance.json)
and the package metadata. The previously published or prepared W007 packages
share the same rules and certain general history and movement lemmas. Their
results are independent registry targets. The present 200-module closure
reuses those proof sources, with per-file provenance, and adds two exact
presentation wrappers. The direct target is the restricted strategy result,
with no solution asserted for [Formal Conjectures issue 5154](https://github.com/google-deepmind/formal-conjectures/issues/5154).

## Recommended novelty wording

The proposed contribution is a family of exact universal-legality bounds
from the orthodox chess opening for fixed and delayed moves, a sharp
binary-observation witness, a uniqueness theorem after e-pawn openings,
and a formally checked nonloss theorem for a nonempty class of Black
strategies restricted on two opening turns. The latter uses a pair of
legal-offer constraints and a queen-detour symmetry argument to establish
one White strategy against the entire class, including unrestricted later
play. The information models, universal premove legality in chess, and
general symmetry methods have earlier antecedents. A claim to have solved
ordinary chess, found its value, or originated the delayed-information
model would exceed these results.
