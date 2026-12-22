#!/usr/bin/env python3
"""Independently replay the board-legality certificates with python-chess.

This script uses all legal moves for the intersections. The Lean proof
establishes their logical force, including the full-game conclusion.
"""
import ast
from itertools import product
from pathlib import Path
import re

import chess

assert __debug__
assert chess.__version__ == '1.11.2'
MODULES = Path(__file__).resolve().parents[1] / 'ChessPerfectPlay/Chess5154'


def decode(n):
    return chess.Move(n // 64, n % 64)


def move(uci):
    return chess.Move.from_uci(uci)


def go(board, ply):
    assert ply in board.legal_moves, (board.fen(), ply)
    result = board.copy(stack=False)
    result.push(ply)
    return result


def play(board, *moves):
    for ply in moves:
        board = go(board, move(ply) if isinstance(ply, str) else ply)
    return board


def common(boards):
    assert boards
    result = set(boards[0].legal_moves)
    for board in boards[1:]:
        result.intersection_update(board.legal_moves)
    return result


def fixed(board, moves):
    if not moves:
        return
    for a in board.legal_moves:
        fixed(go(go(board, a), moves[0]), moves[1:])


def recheck_fixed(file):
    source = file.read_text()
    start = chess.Board()
    first = re.search(r'def s := State.start \(Exec.play initialPosition \(Raid.decode (\d+)\)\)', source)
    if first:
        start = go(start, decode(int(first[1])))
    choice = re.search(r'def condition : Option Ply := some \(Raid.decode (\d+)\)', source)
    condition = decode(int(choice[1])) if choice else None
    allowed_text = re.search(r'def allowed : List \(List Ply\) := (.+)', source)[1]
    allowed = set()
    if allowed_text != '[]':
        allowed.add(tuple(decode(int(n)) for n in re.findall(r'Raid.decode (\d+)', allowed_text)))
    rows = {name: tuple(map(decode, ast.literal_eval(row))) for name, row in
            re.findall(r'def (l\d+) : List ℕ := (\[.*\])', source)}
    cuts = {}
    for name, refs, entries in re.findall(r'def (t\d+) := cut \[(.*?)\] \[(.*?)\]', source):
        cuts[name] = ([rows[r] for r in refs.split(',') if r],
                      {decode(int(m)): t for m, t in re.findall(r'\((\d+),(t\d+)\)', entries)})
    branches = {decode(int(m)): t for m, t in re.findall(
        r'theorem c\d+ : Limit s condition allowed \[\(Raid.decode (\d+)\)\] 2 :=\s*'
        r'restrict \(State.init _\) \(script := (t\d+)\)', source)}
    root_rows = re.search(r'\(rows := (.+)\)', source)
    assert root_rows, file
    root_moves = [decode(int(m)) for m in re.findall(r'\(\[(\d+)\] : List ℕ\).map Raid.decode',root_rows[1])]
    assert root_moves and (condition is None or root_moves == [condition])
    count = 0
    def visit(prefix, row_list, children):
        nonlocal count
        samples = []
        for row in row_list:
            assert len(row) == len(prefix) + 1
            assert condition is None or condition == row[0]
            board = start
            for a, m in zip(row, prefix):
                board = play(board, a, m)
            samples.append(go(board, row[-1]))
        for m in common(samples):
            count += 1
            extended = prefix + (m,)
            if len(extended) == 3:
                assert extended in allowed, (file, extended)
                continue
            rs, cs = cuts[children[m]]
            visit(extended, rs, cs)
    for m in common([go(start, a) for a in root_moves]):
        rs, cs = cuts[branches[m]]
        visit((m,), rs, cs)
    return count


root = chess.Board()
assert len(list(root.legal_moves)) == 20
fixed(root, list(map(move, ['e7e6', 'd8e7'])))
fixed(go(root, move('a2a3')), list(map(move, ['e2e3', 'd1e2'])))
for board, first, sensed, yes, no in [
    (root, 'e7e6', ['b1', 'e2'], ['d8e7', 'e8d8'], ['b8c6', 'g8e7']),
    (go(root, move('a2a3')), 'e2e3', ['b8', 'e7'], ['d1e2', 'e1d1'], ['b1c3', 'g1e2']),
]:
    for a in board.legal_moves:
        plan = yes if chess.square_name(a.from_square) in sensed else no
        fixed(play(board, a, first), list(map(move, plan)))
print('PASS both two-move plans and both one-bit three-move plans')
for opener in ['e2e3', 'e2e4']:
    fixed(play(root, opener, 'e7e6'), list(map(move, ['d8e7', 'e8d8'])))
print('PASS the two positive e-pawn uniqueness witnesses')
clash = play(root, 'c2c3', 'e7e6', 'd1a4', 'd8e7', 'a4d7')
assert move('e8d8') not in clash.legal_moves
print('PASS explicit diagonal counterexample to the unrestricted three-move list')
files = sorted(MODULES.glob('DelayFixed*.lean')) + sorted(MODULES.glob('DelayKnown*.lean'))
assert len(files) == 23
counts = sum(recheck_fixed(path) for path in files)
print(f'PASS all {len(files)} fixed-list certificates (full move intersections, {counts} retained branches)')

# Directly replay the pair challenges used by the delayed-nonloss proof.
after = play(root, 'e2e3')
shared = 0
survivors = []
for x in after.legal_moves:
    position = go(after, x)
    menu = ['d1h5', 'd1f3', 'd1e2' if x == move('e7e6') else 'd1g4']
    challenges = [go(position, move(a)) for a in menu]
    for m in common(challenges):
        shared += 1
        viable = True
        for challenge in challenges:
            turn = go(challenge, m)
            replies = [set(go(turn, a).legal_moves) for a in turn.legal_moves]
            if any(not (left & right) for left, right in product(replies, repeat=2)):
                viable = False
                break
        if viable:
            survivors.append((x.uci(), m.uci()))
assert sorted(survivors) == [('e7e6', 'd8e7'), ('e7e6', 'd8f6')], survivors
print(f'PASS three-queen-offer gate across all {len(list(after.legal_moves))} Black first replies, '
      f'{shared} common second replies, two survivors {sorted(survivors)}')

# The relation used for the full-game proof ignores the draw clock and
# requires matching boards, turn, castling and effective en-passant.
slides = ['d1e2', 'd1f3', 'd1g4', 'd1h5']
base = play(root, 'e2e3', 'e7e6')
boards = {(i, j): play(base, i, chess.Move(chess.square_mirror(move(j).from_square),
                                 chess.square_mirror(move(j).to_square)))
          for i, j in product(slides, repeat=2)}
checks = 0
for i, j, k in product(slides, repeat=3):
    if i == k:
        continue
    next_board = go(boards[i, j], chess.Move(move(i).to_square, move(k).to_square))
    reflected = boards[j, k].mirror()
    assert next_board.board_fen() == reflected.board_fen()
    assert next_board.turn == reflected.turn
    assert next_board.castling_rights == reflected.castling_rights
    assert next_board.has_legal_en_passant() == reflected.has_legal_en_passant() == False
    checks += 1
assert checks == 48
print(f'PASS {len(boards)} queen grids and {checks} reflected detour identities')


def recheck_lag(path):
    """Check all two-challenge refutations and the three exceptional gates."""
    source = path.read_text()
    initial = re.search(r'def sStart := .*?\.go \(Raid.decode (\d+)\)', source)
    states = {'sStart': go(root, decode(int(initial[1]))) if initial else root}
    for state, parent, x, y, reply, right in re.findall(
        r'def (s\w+) := via (s\w+) \(Raid.decode (\d+)\) \(Raid.decode (\d+)\) '
        r'\((\d+),(true|false)\)', source
    ):
        states[state] = play(states[parent], decode(int(y if right == 'true' else x)),
                             decode(int(reply)))
    trees = {}
    for name, x, y, entries in re.findall(r'def (n\d+) := test (\d+) (\d+) \[(.*?)\]', source):
        trees[name] = (decode(int(x)), decode(int(y)), {
            decode(int(m)): (right == 'true', child)
            for m, right, child in re.findall(r'\((\d+),(true|false),(n\d+)\)', entries)})
    visited = 0
    def inspect(board, depth, name):
        nonlocal visited
        assert depth > 0, (path, name, board.fen())
        x, y, entries = trees[name]
        boards = [go(board, x), go(board, y)]
        visited += 1
        for m in common(boards):
            assert m in entries, (path, name, board.fen(), m)
            right, child = entries[m]
            inspect(go(boards[right], m), depth - 1, child)
    no = {}
    gates = {}
    for theorem, depth, state, proof in re.findall(
        r'^theorem (no\w+) : ¬Pairs (\d+) (s\w+)\.pos :=\s*(.+)$', source, re.M
    ):
        no[theorem] = (int(depth), state, proof)
    for name, state, depth, x, y, holes, entries, route in re.findall(
        r'theorem (gate\w+) : Bound (s\w+) (\d+) \(Raid.decode (\d+)\) \(Raid.decode (\d+)\) '
        r'\[(.*?)\] :=\s*certify \w+ \(entries := \[(.*?)\]\) \(by decide \+kernel\)\s*(.+)', source
    ):
        allowed = {decode(int(m)) for m in re.findall(r'Raid.decode (\d+)', holes)}
        routes = [(decode(int(m)), right == 'true') for m, right in
                  re.findall(r'\((\d+),(true|false)\)', entries)]
        proofs = re.findall(r'\.cons (no\w+)', route)
        assert len(routes) == len(proofs), (path, name)
        gates[name] = (state, int(depth), decode(int(x)), decode(int(y)), allowed,
                       {m: (side, proof) for (m, side), proof in zip(routes, proofs)})
    checked = set()
    def check_no(name, board, depth):
        declared_depth, state, proof = no[name]
        assert declared_depth == depth and states[state].fen() == board.fen()
        if name in checked:
            return
        checked.add(name)
        refutation = re.search(r'refute \w+ \(u := (n\d+)\)', proof)
        if refutation:
            inspect(board, depth, refutation[1])
        else:
            gate = re.fullmatch(r'(gate\w+)\.shut', proof)
            assert gate, (path, name, proof)
            b, d, holes = check_gate(gate[1])
            assert b.fen() == board.fen() and d + 1 == depth and not holes
    def check_gate(name):
        state, depth, x, y, allowed, routes = gates[name]
        board = states[state]
        boards = [go(board, x), go(board, y)]
        for m in common(boards) - allowed:
            side, theorem = routes[m]
            check_no(theorem, go(boards[side], m), depth)
        return board, depth, allowed
    if path.name == 'DelayTestE2E3.lean':
        board, depth, holes = check_gate('gateStart')
        assert depth == 3 and holes == {move('d1h5'), move('d1g4')}
        for name, x, reply, prohibit in [
            ('gateH5', 'd1h5', 'h5f7', 'g7g6'),
            ('gateG4', 'd1g4', 'g4e6', 'f7f5'),
        ]:
            branch, remaining, permitted = check_gate(name)
            assert branch.fen() == play(board, 'e7e6', x).fen()
            assert remaining == 2 and permitted == {move(reply)}
            assert move(reply) not in go(branch, move(prohibit)).legal_moves
    else:
        check_no('noStart', states['sStart'], 4)
    return visited


lag_files = sorted(MODULES.glob('DelayTest*.lean'))
assert len(lag_files) == 21
lag_nodes = sum(recheck_lag(path) for path in lag_files)
print(f'PASS {len(lag_files)} delayed certificates ({lag_nodes} pair-refutation nodes) '
      'and the two exceptional e-pawn gates')
