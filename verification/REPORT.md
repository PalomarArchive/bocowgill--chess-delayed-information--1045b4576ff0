# Standalone verification report

Prepared 2026-12-21–22 for the standalone repository
`bocowgill/chess-delayed-information`. Bo Cowgill confirmed review of the
result and responsibility as author and maintainer, and authorized public
GitHub publication. Metadata is author-reviewed. Hosted Palomar preflight
and verification remain pending.

## Exact results

The five [Challenge statements](../Challenge.lean) are

- `Chess.DelayedInformation.fixed_limits` — exact maximum two fixed replies
  for each player under the opening convention.
- `Chess.DelayedInformation.lag_limits` — exact maximum three replies with
  the one-round delayed observation convention for each player.
- `Chess.DelayedInformation.one_bit_plans` — one binary observation after
  the first opponent move suffices for a three-response plan for each color.
- `Chess.DelayedInformation.unique_after_e_pawn` — Black's unique fixed
  three-reply plan after either observed 1.e3 or 1.e4 is e6, Qe7, Kd8.
- `Chess.DelayedInformation.delayed_nonloss` — the restricted Black strategy
  class is inhabited, every member replies to 1.e3 with 1...e6, and one legal
  White strategy beginning 1.e3 and then one of three candidate queen slides
  avoids a Black win against the entire class. Black has full information
  again from its fourth turn onwards. Results use the finite played game.

The statement and proof wrappers are in the two `DelayStatements` and
`DelayPublication` modules. The proof closure contains 200 pinned W007
modules. All public-target definitions are independently extracted into
Challenge. The original and new file hashes are bound by
[source-provenance.json](../source-provenance.json).

## Verification

| Check | Result | Evidence |
| --- | --- | --- |
| W007 and W008 snapshot integrity | PASS, 1,041 and 184 entries | [history integrity](history-integrity.txt) |
| Pinned source port and exact presentation extraction | PASS | [fidelity](fidelity.txt) |
| Proof dependency build, warnings treated as errors | PASS, 200 original modules plus pinned Mathlib | [port build](port-build.txt) |
| Standalone Solution, warnings treated as errors | PASS | [Solution build](solution-build.txt) |
| Complete module axiom audit | PASS, 202 modules, 17,779 constants, 9,945 theorem constants | [axiom audit](axioms.txt) |
| Independent board legality and sampled refutation certificate replay | PASS, 23 fixed-list and 21 lagged certificates, queen gate and reflection checks | [replay](witness.txt) |
| Lean regression and negative controls | PASS | [controls](negative-controls.txt) |
| Metadata schema and taxonomy codes | PASS | [metadata](metadata.txt) |
| Exact Comparator and independent kernel replay | PASS, Lean, con-ron, NanoDa | [Comparator](comparator.txt) |
| Final package, proof hashes and whitespace | PASS | [package check](package-check.txt) |

Each public theorem depends exactly on propext, Classical.choice and
Quot.sound. No solution declaration introduces an axiom or admitted proof.
Challenge contains five intentional theorem placeholders isolated from Solution.
The final [Challenge build](challenge-build.txt) has the five expected
placeholder warnings. It is 707 lines and 28,219 bytes (hard limits
1,000 lines and 100 KiB),
above the preferred 300 lines. The largest Lean file contains 1,677 lines.

The local trusted-source Comparator verified all five exact targets on
one pinned export. Con-ron accepted 19,108 declarations in verified mode
in 499 seconds. NanoDa and the Lean default kernel both accepted the same
solution export. Comparator concluded `Your solution is okay!`. The export
hashes are in the transcript. The full Comparator run took 3,806.98 seconds
(about 63 minutes 27 seconds). The local macOS run used trusted-source
exports with the Linux sandbox disabled. The outer `/usr/bin/time -lp`
returned exit code 1 only after the successful Comparator verdict, because
the sandbox denied `sysctl kern.clockrate`. The same timing failure is
reproducible with `/usr/bin/time -lp /usr/bin/true`. This affects timing
metadata, while the three acceptance messages and exact Comparator verdict
are recorded in full. Hosted Palomar verification remains a separate step.

The independent Python replay uses python-chess 1.11.2. It checks the positive
fixed and binary-observation plans against all covered opposing moves, and
replays the original fixed and lagged upper-bound certificates with full
legal-move intersections. There are 4,457 retained fixed-prefix branches and
17,340 pair-refutation nodes. For the three-queen-offer gate it computes all
354 common second-reply candidates across all 20 first Black replies.
Only Qe7 and Qf6 after 1...e6 survive the pairwise test for the third reply.
All 16 queen grids and their 48 nontrivial reflected detour identities pass.
The Lean proof establishes the exact formal consequences of these tests and
the whole-game argument. The Python checks corroborate the
board geometry and legal-reply coverage.

## Registry scope and resource checks

The pinned Lean 4.35.0 project and Mathlib toolchain match at Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The current observed
[Palomar minimum toolchain](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/toolchains.json)
is v4.35.0-rc2. The pinned release is outside the guaranteed render window,
with a best-effort renderer identified in the current
[renderer catalogue](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/verso-toolchains.json).
All source lines and file headers pass the local checks. The 200-module proof
closure has substantial computation in checked certificates. The local
four-worker port build completed in about 18 minutes. An observed large
Lean process used approximately 5 GB of resident memory. NanoDa and the
final Lean replay each used about 6 GB of resident memory in sampled local
observations. The proof export is about 75 MiB. The current
[standard profile](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/verification-profile.json)
and [hosted runner catalogue](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/execution-profiles.json)
allow 19,800 seconds of execution, with distinct memory budgets. The
Linux hosted resource profile and full preflight remain to be measured on
an authorized public commit. Local elapsed time and resident memory are
measurements on the development machine.

## Source and novelty

See [the primary-source audit](../novelty-audit.md) for the 2016 endgame
premove discussion, the earlier delayed chess variants, delayed-control
and information-lag literature, restricted-opening symmetry arguments,
and FIDE rules. The exact sharp opening bounds and nonloss theorem were
not located in the sources examined. Earlier sources already distinguish
fixed lists from delayed individual commitments. The unrestricted chess
value is outside the proven claim. The nonloss proof is existential,
leaving an efficient algorithm to identify the safe queen slide and
continuation open.

The proof inputs and complete package are sealed in
`verification/verified-proof.sha256` and `verification/final-package.sha256`.
