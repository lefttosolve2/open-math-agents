# `3^19`: Row6 certificate generation attempts (2026-12-10)

The H1 survivors were closed by generating Row6 gap certificates
(`gen_row6.py z e A` from the Hargrave v6 archive) and verifying
`run ⟨z,2,2^A⟩ cert = true` in Lean.  Trying the same for the repeated
part `3^19` (which would give `P2.ABound 3 19 A` via
`Row6.abound_of_run`, closing all `a > A` given the finite chase to
`a ≤ 256`):

| A | cap | result |
|---|---|---|
| 64 | 3,000,000 | FAIL cap |
| 256 | 3,000,000 | FAIL cap |
| 1024 | 3,000,000 | FAIL cap (~145 s) |
| 4096 | 3,000,000 | FAIL cap (~149 s) |

The search explodes regardless of the gap parameter: with capacity
`c = 19` at the root, candidate enumeration (`sublists(rts) × (c+1) ×
b-range`) at each `adv` step is far larger than for `e=2` (compare
`(5,2)`: 265,010 nodes; `(139,2)`: 2,501; `(271,2)`: 1,591), and the
generator has no memoisation on states `(rts, c, n, d, L)`.

Conclusion: a `(3,19)` certificate needs a smarter search (state
memoisation / dominance pruning / capacity-aware candidate ordering),
not just a bigger cap.  Until then `3^19` exclusions continue via the
divisor-progression and seed-collision ledgers (see
`erdos1052-h2-3e19-*-2026-12-10.md` notes).

## Update: cap 30M and memoisation also fail

* Cap `30,000,000` at `A=256`: FAIL (~30 min wall under load).
* Memoised variant (`experiments/gen_row6_memo.py`, byte-identical
  output on `(139,2)`): **0 memo hits in 1.5M calls** at `(3,19)`
  (`maxL` already 202752 by 500k calls) — the search tree has no
  repeated states, so memoisation cannot help.  Any successful
  `(3,19)` search needs dominance pruning or a different
  candidate/branching strategy, not caching.
