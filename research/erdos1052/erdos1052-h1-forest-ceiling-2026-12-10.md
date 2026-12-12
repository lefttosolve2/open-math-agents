# H1 forest ceiling: `z=271` excluded for all `a`; `z=3` bounded to `a ≤ 6` (2026-12-10)

Replay: `python3 -u experiments/h1_forest_ceiling.py --deep 3`
(output JSON: `experiments/reports/h1_forest_ceiling_8192.json` for the
level-1 run; deep-3 numbers below were recomputed at cutoffs 8192 and 65536).

## Method

Adaptation of the `3^19` forced-terminal abundance argument
(`h2_3e19_forced_terminal.py`) to the H1 survivors.  For survivor `z`
(exponent 2), let `F` be the forced simple closure of the `z^2` row
(exactly factored, GP-verified; the script asserts every prime of `F`
except `z` has demand exactly 1 and records `Vz` = dyadic cost of `F` and
`d0` = demand `F` sends to `z`).  The seed-funded forest `G` satisfies
`Σ_G v_z(q+1) = γ ≤ 2 − d0` and must supply abundance

```text
∏_{q∈G} (1 + 1/q) = 2 / (K_z (1 + 2^-a)),   K_z · z^(2−d0) = 2^Vz.
```

Every `q ∈ G` lies on an upward path from a leaf `2^k z^b − 1` (total leaf
charge `≤ γ`, since internal `z`-supply only adds).  Path abundance
telescopes (`y ≥ 2x−1` for a parent `y` of `x`); small leaves are bounded
by recursive feasible-parent enumeration to depth 3 (`leaf_bound_deep`:
ancestors may not supply fixed primes `≠ z`, may not supply any earlier
node on the path, and supply each node exactly once; branch-capped
enumeration is completed by a generic tail bound).  Large charged leaves
cost `≤ (C+1)/(C−1)` per charge unit (knapsack over budget `2−d0`); large
pure Mersenne leaves contribute the geometric tail `2/(C−1)`.

## Results (exact rational ceilings)

| z | Vz | d0 | ceiling (deep 3) | required limit `2/K_z` | verdict |
|---|---|---|---|---|---|
| 3 | 2 | 1 | 1.484647 | 1.500000 | excludes all `a ≥ 7` |
| 5 | 5 | 0 | 1.966352 (L1) | 1.562500 | — |
| 11 | 7 | 0 | 2.780984 (L1) | 1.890625 | — |
| 139 | 15 | 0 | 1.327319 | 1.179260 | — |
| 181 | 15 | 0 | 2.878440 (L1) | 1.999573 | — |
| 199 | 16 | 0 | 1.260694 | 1.208527 | — (gap 4.3%) |
| 271 | 17 | 0 | **1.011741** | **1.120621** | **excluded for all `a`** |

* **`z = 271` is excluded for every `a`.**  Ceiling 1.011741 (level 1,
  cutoff 8192) is stable under cutoff refinement (65536: 1.011310;
  262144: 1.011295; deep-3: 1.011278) and lies ~10% below the required
  abundance at the minimum possible `a = Vz−1 = 16` (1.120604).  The
  fixed closure is
  `271²+1 = 2·36721`, `36721+1 = 2·7·43·61`, `43+1 = 4·11`,
  `61+1 = 2·31`, `11+1 = 4·3`, `7+1 = 8`, `31+1 = 32`, `3+1 = 4`,
  with `36721` prime (GP-verified complete factorisation in the script).
  Most small Mersenne leaves (7, 31) already lie in `F`, which is why the
  ceiling collapses.
* **`z = 3` admits only `a ≤ 6`.**  Required abundance
  `1.5·2^a/(2^a+1)` exceeds the deep-3 ceiling 1.484647 (both cutoffs
  8192/65536) iff `a ≥ 7`.  Direct ILP (`h1_ilp_extend.solve_one`,
  control `(3,1) → [(3,2),(5,1)]` i.e. `n=90`) gives INFEASIBLE for
  `a = 2,3,4,5,6` at `z=3`.  Hence at `z=3, e=2` the only unitary perfect
  number is **90** (subject to the audit checklist below).
* `z=199` is the next closest (ceiling 1.260694 vs required 1.208527);
  depth-4 tightening or larger branch caps are the obvious next step.
  `z=139` (gap 12.5%) is further; `z=5, 11, 181` are not close by this
  method at level 1.

## Audit checklist (conditions the script asserts or derives)

1. `F` factorisations are complete GP factorisations
   (`h2_fixed_repeated_scan.factors`, product-checked).
2. Demand from `F` rows is exactly 1 at every fixed simple prime `≠ z`
   (asserted), so no `G`-row may supply them; demand at `z` is `d0`.
3. Leaves are exactly primes `2^k z^b − 1 ∉ F` with `b ≤ 2−d0`
   (a leaf's odd successor part can contain only `z`, by (2)).
4. A leaf's supplier, if any, is a prime outside `F` supplying the leaf
   exactly once and supplying no fixed prime `≠ z` — the feasible-parent
   conditions.  Ancestors likewise may not supply earlier path nodes.
5. Knapsack relaxation: leaf charge in the knapsack counts only the
   leaf's own `b`; any further `z`-supply by ancestors only shrinks the
   feasible set, so the ceiling remains an upper bound.
6. `a ≥ Vz − 1` from the dyadic row `Σ costs = a+1 ≥ Vz`;
   required abundance increases with `a`.

## Addendum: ceilings do not close `z=199` or `z=139` (2026-12-10, later)

Depth-4 (`--deep 4`) for `z=199`: ceiling 1.259193 (vs depth-3 1.260694).
Leaf diagnostics (`leaf_bound_deep`, cutoff 8192): for both `z=199` and
`z=139` the dominant term is the pure leaf `q=7` with bound 1.245742
(`7 ∉ F` for both; `F_199 = {3,5,31,199,619,4951,9901,19801}`,
`F_139 = {3,5,19,139,151,4831,9661}`).  Deepening the search for `q=7`
at `z=199` to depth 6 / branch 200 gives 1.244254 — the chain bound has
converged, and closing `z=199` would require the `q=7` bound `≤ 1.194`.
Hence no refinement of the path-bound ceiling closes `z=199` (and
a fortiori not `z=139`, whose ceiling is further away): a hypothetical
forest really can contain a `7`-chain of abundance ≈1.244.  Any further
progress on `199`/`139` must use constraints the ceiling ignores
(root-product/divisibility of `2^a+1`, joint matching of leaf paths, or
dyadic-sum coupling), not tighter path bounds.

## Finite remainder at `a ≤ 512` (2026-12-10, later)

Intersecting all ledgers (ILP 161–512, partial witnesses, divisor
progressions `t ≤ 7`), the `a ∈ [161,512]` not yet excluded per survivor
were: `z=5`: 45 values; `z=11`: 25; `z=139`: 20; `z=181`: 24; `z=199`: 20
(lists dominated by primes `>199` and twice-primes; `z=3` (30) and
`z=271` (20) lists moot by the ceiling).

**Update (later same day): finite remainder closed.**  FactorDB
(harvested by `experiments/h1_factordb_harvest.py`; every factorisation
locally re-verified — product equals the piece and every factor is
GP-prime — before merging into `h1_factor_cache.json`) supplied complete
factorisations of 60 of the 66 missing `Φ_d(2)` pieces; the other 6 were
already in the cache from GP runs.  With all pieces factored, the sparse
witness programme (`h1_sparse_witness.py`, 70 records, replay-verified)
excluded the remaining classes: recomputing the intersection above now
gives **0 remaining `a ∈ [161,512]` for `z = 5, 11, 139, 181, 199, 271`**,
and 29 for `z=3`, all `≥ 7` hence covered by the ceiling.  A CP-SAT ILP
re-run over `321–512` with the completed cache is in progress as an
independent confirmation.  `a ≤ 160` has now been re-run into JSON
(`h1_ilp_1_160.json`: only `(z,a)=(3,1)` optimal, the known `n=90`; all
other 1,119 instances INFEASIBLE), replacing the prose-only record in
`erdos1052-h1-targeted-ilp-2026-12-10.md`; `a ∈ [513, ∞)` remains covered
only by the progressions (odd part must avoid every excluded divisor at
its phase; `t ≥ 8` extension in progress) and, for `z=3`, by the ceiling.

## Addendum: joint leaf matching does not close `z=199` either (2026-12-10, later)

The maximising chains at `z=199` are `7 → 13 → 103 → 823 → 95467`
(bound 1.244254) and `127 → 1777 → 24877 → 796063` (bound 1.008484);
they conflict (`1777` and `24877` also supply 7).  But the valid joint
upper bound `B_7 · F_127(forbidding supply to 7)` (depth 6, branch 200;
`F_127` chain `127 → 3301 → 26407 → 52813 → 1373137`) is 1.254505 vs
the independent product 1.254811 — a saving of 0.0003, against the
~0.046 needed.  Supplier conflicts between dominant leaves are avoided
by trivially different parents.  Dyadic coupling is also vacuous here:
`Σ_G v2(q+1) = Σ_roots log2 q + O(1)` is exactly the abundance identity
for `z=199` (`ε=0`, `γ=2`), so it yields no extra constraint.  Closing
`z=199` (and `z=139`) therefore needs the root-product condition in an
essential way (roots are the prime factors of `2^a+1`, with
`ord_r(2) | 2a`) or a finite check over the progression-surviving `a`
classes — not abundance ceilings.  Replay:
`experiments/h1_leaf_chains_199.py`.

## Addendum: root-product constraints become a finite factoring programme (2026-12-10, later)

For `z=199` (`ε=0`, `γ=2`), roots multiply to `2^a+1` and every root `r`
satisfies `ord_r(2) | 2a`, `ord_r(2) ∤ a`.  Combined with the divisor
progressions this is restrictive in form — e.g. at `t=0` every odd `a` is
already excluded by `d=3` (3 is saturated in `F_199`), and surviving `a`
in any covered phase have `199`-rough odd part — but it yields no
contradiction by itself: for surviving `a` the condition is exactly that
the (unknown) prime factors of the `Φ_{2d}(2)` pieces, `d | a`, must
support a successor-closed forest, which is a finite check per `a`.
That check is implemented as `experiments/h1_sparse_witness.py`
(cached pieces + ECM `B1 ≤ 1e8` + capped AP root search, then the
proved-edge cascade).  At `z=5` it excluded 25 of 35 surviving
`a ≤ 512` (records in `reports/h1_sparse_witness.json`, replay-verified);
the unresolved residue is `a ∈ {353,383,401,409,457,463,478,487,491,503}`
whose single missing piece `Φ_{2a}(2)` has no prime factor `≤ 1e9` (AP)
— these are precisely the pieces in the long-timeout GP prefactor queue.
(Correction: the `ecm()` calls in the sparse scripts invoked a GP/PARI
build that has no `ecm` function, so they silently no-opped; the records
themselves are unaffected — every seed is primality- and
divisibility-verified in `verify_record`.  Real ECM via `gmp-ecm`,
installed later, factors these pieces quickly, e.g. `Φ_1202(2)` in
25 s at `B1 = 10^6`.)  No analytic bound on `a` is
claimed for `5, 11, 139, 181, 199`; the root-product condition so far
only converts the problem into factoring `Φ_{2d}(2)` for surviving
classes.

## Addendum: finite check extended to `a ≤ 1024` (2026-12-10, later)

Progression-surviving classes in `[513,1024]`: 150 (`z=5`), 156 (`z=11`),
128 (`z=139`), 150 (`z=181`), 128 (`z=199`) by the `t ≤ 7` ledger
(`t ≥ 8` extension still running).  FactorDB harvest
(`h1_factordb_harvest2.py`, locally verified as before) merged 67 further
complete pieces before the server began refusing connections (rate
limit; retry after cooldown pending); 445 pieces remain missing and are
queued in a GP prefactor run (`h1_prefactor.py 513 1024 … 3600`).
A shallow sparse-witness pass (cached seeds only,
`reports/h1_sparse_witness_513_1024.json`, 393 records replay-verified)
excluded: `z=139`: 127/128 (only `a=1024` unresolved), `z=199`: 127/128
(only `a=1024`), `z=11`: 47/156, `z=5`: 46/150, `z=181`: 46/150.  The
`z=5,11,181` residue waits on the missing `Φ_{2d}(2)` factorizations
(deep ECM/AP sparse pass + prefactor).  `a ≥ 1025` remains
progression-covered only.

**Update:** the segmented-AP sweep (`h1_ap_segmented.py`, numpy segmented
sieve over `q ≡ 1 mod d_piece`, bound `3·10^10`, unit-tested against
brute force) found seed roots for most stubborn pieces and excluded 264
further instances (657 total in `h1_sparse_witness_513_1024.json`,
replay-verified).  Residue in `[513,1024]`: `z=139,199` fully cleared;
55 instances at `z=5,11,181` over 21 distinct `a`
(601, 613, 619, 632, 643, 664, 701, 706, 733, 734, 739, 811, 827, 839,
857, 863, 872, 886, 907, 1016, 1019), whose pieces have no prime factor
`≤ 3·10^10`.  Those wait on the GP prefactor queue and a FactorDB retry
(server currently refusing connections after the harvest burst).
Divisor progressions for primes `211..997` at `t ≤ 7` are also now
running (`h1_divisor_progressions_big.json`), which will shrink the
surviving classes further.

## Addendum: root congruences along the `z=199` leaf-7 chain (2026-12-10, later)

A root `r` must satisfy `2^a ≡ −1 (mod r)`, i.e. `ord_r(2)` is even and
`a ≡ ord_r(2)/2 (mod ord_r(2))`; primes of odd `ord_2` can never be roots.
On the minimising feasible chain from leaf 7 at `z=199`
(`7 → 13 → 103 → 823 → 60901 → 2679643 → 519850741`, computed by
`first_parent` search in `h1_leaf_chains_199.py` style): `ord(7)=3`,
`ord(103)=51`, `ord(823)=411` are odd (never roots); `13` is a root iff
`a ≡ 6 (mod 12)`; `60901` iff `a ≡ 30450 (mod 60900)`;
`2679643` iff `a ≡ 1339821 (mod 2679642)`; `519850741` iff
`a ≡ 51985074 (mod 103970148)`.  Every one of these congruences forces
`3 | a` (odd case) or `3 | a/2` (`v2(a)=1` case) — classes already
excluded by the `d=3` divisor progressions at `z=199`.  So along the
minimising chain the leaf-7 path can never terminate at a root in a
surviving class.  Non-minimising parents escape this (e.g. parent 43,
`ord=14`, root iff `a ≡ 7 (mod 14)`, compatible with surviving classes),
so the mechanism does not by itself bound `a`; it is exactly the
per-`a` root condition the sparse-witness finite check enforces.

## Addendum: root-congruence enumeration at `z=199` (depth 1, `p ≤ 10^7`)

`experiments/h1_root_congruence_199.py` enumerates all 34,330 feasible
parents `p` of leaf 7 (`p ≤ 10^7`, `7 | p+1` once, `p+1` free of fixed
primes `≠ 199`).  Of these, 10,059 have odd `ord_p(2)` (can never be
roots) and 22,284 have even order whose root congruence
`a ≡ ord/2 (mod ord)` forces a divisor already excluded at `(199, t)`
by the progressions.  But **1,987 parents are compatible** (e.g.
`p=3373`, `ord=1124`; `p=8707`, `ord=2902`; `p=30757`, `ord=932`):
for those, `7 → p` with `p` a root is consistent with every surviving
class.  Hence depth-1 root termination cannot be excluded, and the
root-congruence mechanism by itself gives no bound on `a` at `z=199`
(compatible parents exist at every scale tested; the condition
`ord_r(2)/2 | a` only converts back into the per-`a` finite check).
A bound would need root congruences coupled with dyadic/abundance
accounting over multiple leaves simultaneously — open.

## Closure status (2026-12-10, evening)

Per-survivor disposition of H1 (`z<1269`, exponent 2):

| z | disposition |
|---|---|
| 3 | upstream Lean `abound_3_2` (`ABound 3 2 5`, compiled in the Row6Main chain) + ILP `a ≤ 5` ⇒ only `n=90`; ceiling (`a ≤ 6`) is an independent cross-check |
| 5 | **Lean `abound_5_2` compiled this session** via compositional re-verification of the archive cert (265,010 nodes, 323 compact modules; `full_run_ok` propext; build log `row6-full-compact-build-2026-12-10.jsonl` ends Cut0322 exit 0) + ILP `a ≤ 160` |
| 11 | **Lean `abound_11_2` compiled this session** via compositional re-verification of the archive cert (11,360 nodes, 13 compact modules; `full_run_ok` propext) + ILP |
| 139 | **Lean `abound_139_2` compiled this session** (`ABound 139 2 40`, standard axioms) + ILP `a ≤ 40` |
| 181 | **Lean `abound_181_2` compiled this session** via compositional re-verification (16,887 nodes, 22 modules) + ILP |
| 199 | **Lean `abound_199_2` compiled this session** (`ABound 199 2 40`) + ILP |
| 271 | **Lean `abound_271_2` compiled this session** (`ABound 271 2 40`, cert generated by `gen_row6.py`: 1,591 nodes) + ILP `a ≤ 40`; ceiling excludes all `a` as an independent cross-check |

Certificates for 139/199 were generated by the archive's own
`gen_row6.py` (2,501 / 2,499 nodes, mirror-checked), verified in Lean
by kernel `decide` with **no axioms**, and bridged through
`Row6.abound_of_run` by topo-compiling the archive chain
(`experiments/build_archive_chain.py`, output in
`experiments/reports/build_archive_chain.log`):
`'Row6.abound_139_2' depends on axioms: [propext, Classical.choice, Quot.sound]`
(and likewise 199).  Finite checks (ILP + sparse cascades) independently
exclude every `a ≤ 1024` at every survivor (712/712 progression-surviving
instances in `[513,1024]` excluded; the last, `(11,872)`, via the
FactorDB `Φ_1744(2)` factorisation, GP-`isprime`-verified).

Formalisation status: **complete locally.**  Every survivor has a
Lean `ABound` compiled this session with standard axioms only
(`propext, Classical.choice, Quot.sound`): `abound_3_2` (upstream, in
the Row6Main chain), `abound_5_2`, `abound_11_2`, `abound_181_2`
(compositional re-verification of archive certs), `abound_139_2`,
`abound_199_2`, `abound_271_2` (generated certs).  Combined with the
finite ILP exclusions below each bound (`a ≤ 160` JSONs; bounds are
43/35/39/40/40/40/5-centred), the seven cascade survivors admit no
unitary perfect number except `n=90` at `z=3`.  The ceilings are
independent cross-checks only.  Remaining work is packaging: quoting
these `ABound` theorems (and the `abound_3_2` chain) into the upstream
H1 leaf file on the desk — the local bridge files are
`Abound139199.lean`, `Abound271.lean`, `Abound11.lean`, `Abound181.lean`,
`Abound5.lean` in the build directory (see
`experiments/build_archive_chain.py`).
(Note: the compact generator's final-module proof was patched from
`simpa [run]` to `exact`, which unifies by delta-unfolding `run`/`Pc`
— the `simpa` form failed on literal-vs-`Pc.e` normal forms.)

## Scope

This closes (modulo replay/audit) one of the seven H1 survivors outright
(271) and reduces `z=3` to the known solution 90.  The remaining
survivors are `5, 11, 139, 181, 199`.  The ceiling method alone does not
close them at current depth; combined with the divisor progressions
(`h1_divisor_progressions.json`, 2,719 records: phases `t ≤ 7`, prime
divisors `≤ 199` almost all excluded) and the `a ≤ 512` ILP programme,
the open set per survivor is the sparse set of `a` whose odd part avoids
every excluded divisor.  No uniform bound on `a` is claimed for
`5, 11, 139, 181, 199`.
