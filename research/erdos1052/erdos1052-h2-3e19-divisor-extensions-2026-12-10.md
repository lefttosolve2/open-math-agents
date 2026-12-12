# `3^19`: divisor progressions extended (2026-12-10)

Continuation of `erdos1052-h2-3e19-divisor-progressions-2026-12-10.md`.
Replay pass 1 (122 records):

```text
python3 -B experiments/h2_fermat_partial_collisions.py \
  experiments/reports/h2_3e19_divisor_extensions.json
python3 -B experiments/h2_3e19_extend_divisors.py --help   # discovery
```

## Method

Same certificate shape as the earlier ledger: phase `t = v2(a)`, odd divisor
`d`, seed primes `q` with `2^(d·2^t) ≡ -1 (mod q)`, successor-cascade demand
collision against the fixed `3^19` row (capacity 19 at 3, else 1; at `t=2`
the seed 17 is included).  The only change is discovery strength:
successor factorisation uses complete GP factorisation with a 20 s timeout
where feasible, falling back to trial-division-extracted proved prime
powers.  Only proved edges are recorded, and every record is replayed by
the independent `verify()` before being written, so dropped cofactors can
only lose collisions, never create false ones.

## Pass 1 results (complete, verified)

122 new progressions: 73 at `t=0`, 47 at `t=2`, 2 at `t=14`.

* `t=0`: every covered prime divisor now reaches 997 except the unresolved
  list below.  New: 179 (separate verified record
  `reports/h2_3e19_d179.json`, found by factoring `Φ_358(2)` — it has no
  root `≤ 2·10^7`), 199, 211, 227, … 997 (73 primes, full list in the JSON).
  Collisions are mostly at the fixed-closure primes 5, 7, 11, 13, 23, 31.
* `t=2`: 47 new primes, including 107 and 127 (previously missing `≤ 397`)
  and the new range 401…967.
* `t=14`: `9·2^14 | a` excluded (collision at 5).  A `d=27` record also
  exists but is logically redundant given `d=9`.

Coverage after pass 1 plus the original ledger/ladder:

| phase | prime divisors `≤ 997` covered | still open |
|---|---|---|
| `t=0` | 118 of 167 (incl. 179; 223, 241 from pass 2) | 3, and 48 primes from 257 to 983 |
| `t=2` | 99 of 167 | 68 primes (37, 73, 89, …, 997) |
| `t=14` | `9 | a` excluded | other small divisors |

## Pass 2 (running)

`experiments/h2_3e19_extend_phi.py` (background, low priority alongside the
resumed H1 prefactor and the Row6 Lean build) retries every unresolved
`(t, d)` above: stronger cascades (120 s GP timeout, larger node cap), and
for targets with no small root it factors `Φ_{2a0}(2)` directly — any seed
root must divide it.  First results: `t=0, d=223` excluded via 23 and
`d=241` via 5 (`reports/h2_3e19_divisor_extensions2.json`, each record
verify()-replayed on write).  `d=257` timed out factoring `Φ_514(2)`.
Re-run the verifier above on `h2_3e19_divisor_extensions2.json` for the
current count; the pass appends incrementally.

## Boundary: `t=0`, `d=3` is unreachable by single-seed witnesses

For `3 | a` with `a` odd, a seed prime must divide `2^(3m)+1` for every odd
`m`.  But `gcd(2^3+1, 2^15+1, …) = 9`, so the only such prime is 3 itself:
no single-seed divisor witness for the progression `3 | a` (odd) exists.
The exact-`v3(a)=1` odd class therefore needs an `m`-dependent argument,
not a divisor progression.  (Consistently, only the `9 | a` progression was
found, by the earlier ledger.)

## Scope

These are still progressions, not a bound on `a`: at `t=0` the surviving
odd `a` are 1 (excluded finitely), products of the open primes above, and
numbers whose prime factors all exceed 997.  No claim is made for `d` or
`t` absent from the ledgers.  The `3^19` case remains open; this pass
shrinks the phase-0/phase-2 residue and opens phase 14 at `d=9`.
