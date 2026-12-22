# Chess under delayed information: sharp opening limits and a nonloss theorem

Bo Cowgill

How many moves can a chess player commit to before observing the
opponent's moves, while guaranteeing that every commitment is legal?
From the standard initial array, the exact maximum for Black is
**two fixed replies** or **three replies with a one-move information lag**.
The same maxima hold for White, after a freely chosen first move.
A single bit of feedback suffices for the third reply in each case.

| Opening observation | Black's plan | White's plan after 1.a3 |
| --- | --- | --- |
| No feedback | e6, Qe7 | e3, Qe2 |
| One bit, affirmative | e6, Qe7, Kd8 | e3, Qe2, Kd1 |
| One bit, negative | e6, Nc6, Ne7 | e3, Nc3, Ne2 |

The bit indicates whether the opponent's first move originates
from the queen's knight or the e-pawn. All the listed commitments
are legal against every sequence of legal opposing board moves
covered by the respective observation rule.

There is also a full-game result. White can play 1.e3 and guarantee
at least a draw against any legal Black strategy which, after its
freely chosen first reply, must precommit its second and third
moves before observing White's respective moves. The theorem
forces Black's first reply to be 1...e6. White has one strategy that
works against the entire opponent class, which is nonempty.
Ordinary chess rules apply throughout the subsequent continuation.

The legality limits count response moves with specified information
constraints. The nonloss result concerns the restricted opponent
class and includes history-dependent draw rules. The value of
unrestricted ordinary chess remains open.

- [Research note and proof outline](research-note.md)
- [Novelty and rule audit](novelty-audit.md)
- [Exact Lean statements](Challenge.lean)
- [Verification report](verification/REPORT.md)
- [Source provenance](source-provenance.json)

Codex was used to formalize and verify the result. A working paper
is in preparation.

## Reproduce

Install the toolchain specified by `lean-toolchain` and run

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake env lean scripts/Audit.lean
lake env lean scripts/NegativeControls.lean
python3 -B scripts/check-fidelity.py
python3 -B scripts/check-package.py
```

To independently replay chess-unit legality and the proof certificates,
install `requirements.txt` and run `python3 -B scripts/check-witness.py`.
Challenge contains five intentional theorem holes for Comparator.
Solution and its imported proof modules contain completed proofs.
For trusted local statement comparison and the three kernel checks,
run `bash scripts/verify-comparator.sh --local-exports`. The hosted
sandboxed verification is a separate step.

The source is distributed under Apache-2.0. See [NOTICE](NOTICE).
