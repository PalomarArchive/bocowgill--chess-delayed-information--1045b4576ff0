#!/usr/bin/env python3
"""Extract the frozen game rules and the exact public presentation declarations."""
from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1]
modules = root / "ChessPerfectPlay/Chess5154"
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
frozen = (modules / "Frozen.lean").read_text()
license_header = frozen[:frozen.index("module")].rstrip()
board = frozen[frozen.index("namespace Chess\n"):frozen.index("/-- White has a strategy that guarantees")].rstrip()
definitions = (modules / "DelayStatements.lean").read_text()
definitions = definitions[definitions.index("namespace Chess.DelayedInformation"):definitions.index("\nend Chess.DelayedInformation")].rstrip()
proof = (modules / "DelayPublication.lean").read_text()
targets = ["fixed_limits", "lag_limits", "one_bit_plans", "unique_after_e_pawn", "delayed_nonloss"]
claims = []
for name in targets:
    match = re.search(r"^theorem " + name + r"\b[\s\S]*?(?= := by)", proof, re.M)
    assert match, name
    claims.append(match.group() + " := by\n  sorry")
header = """module

public import Mathlib

@[expose] public section

/-!
# How much can a chess player precommit?

The board-legality tests commit one response before seeing the next
opposing move, or commit an entire list before the opening test begins.
The test starts before each opposing move and ends if none exists.
Both players have exact maxima of two fixed responses and three
one-round delayed responses. For White there is a freely chosen legal
initial White move before the test. A single bit of information about
the first opposing move suffices for three responses.

The separate full-game theorem grants Black full information for its
first reply to 1.e3 and after its third move. Black's second and third
moves must each cover all legal opposing moves before that move is seen.
The theorem produces one legal White strategy avoiding a Black win
against every such legal opposing strategy, with a witness that the
opponent class is inhabited. ResultsIn uses the full history-aware rules.
-/"""
challenge = "\n\n".join([license_header, header, board, "end Chess", definitions, *claims, "end Chess.DelayedInformation"])+"\n"
config = {"challenge_module":"Challenge","solution_module":"Solution",
          "theorem_names":["Chess.DelayedInformation."+name for name in targets],
          "permitted_axioms":["propext","Quot.sound","Classical.choice"]}
encoded=json.dumps(config,indent=2)+"\n"
if args.check:
    assert (root/"Challenge.lean").read_text()==challenge
    assert (root/"comparator.json").read_text()==encoded
else:
    (root/"Challenge.lean").write_text(challenge)
    (root/"comparator.json").write_text(encoded)
assert len(challenge.splitlines())<=1000 and len(challenge.encode())<=100*1024
print(f"{len(targets)} exact targets, {len(challenge.splitlines())} lines, {len(challenge.encode())} bytes")
