# H1 packaging plan: from local Lean closure to OMA checker acceptance (2026-12-10)

## Current state

Locally compiled (standard axioms only), in the persistent build dir
(see `experiments/build_archive_chain.py`):

* `Row6.abound_3_2` (upstream, in Row6Main chain)
* `Row6.abound_5_2` — compositional cert proof (265,010 nodes, 323 modules)
* `Row6.abound_11_2` — compositional (11,360 nodes, 13 modules)
* `Row6.abound_181_2` — compositional (16,887 nodes, 22 modules)
* `Row6.abound_139_2`, `abound_199_2`, `abound_271_2` — generated certs
  (2,501 / 2,499 / 1,591 nodes), `decide +kernel` direct
* Finite ILP below each `ABound` (`a ≤ 160` JSONs; bounds are 5..43)

Bridge sources are copied to `experiments/bridge_h1/` (Abound*.lean,
Row6Cert1392/1992/2712.lean, generated cert texts).  The upstream
reduction file `reductions/Erdos1052.erdos_1052.R49.H2.R1.H4.R1.lean`
was staged locally from `origin/main`; the checker pipeline runs
(FC HEAD matches catalog pin `9097e2f…`): a skeleton submission is
rejected at lint (`forbidden: 'sorry'`), as expected.

## Checker constraints (tools/check.sh + tools/lint.py)

* Submission file `proofs/<id>.lean`: first import exactly
  `OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1`; further
  imports Mathlib only; no `sorry`/`native_decide`/metaprograms;
  `set_option` restricted.
* Checker builds the imported module closure in the pinned FC
  checkout (20 min budget) plus the submission itself (30 min).
* `prepare_library` copies `reductions/*.lean` and `statements/*.lean`
  from open-math-agents into the FC build as `OMAReductions.R_*` /
  `OMAStatements.S_*` modules — the only sanctioned way to add
  non-FC modules to the import closure.

## Packaging options

1. **Single-file vendoring** (helpers inline in `proofs/<id>.lean`):
   archive chain (~40 files) + certs inline.  The 5² compositional
   proof alone is 323 modules / ~3 h compile under load — far over
   the 30 min submission budget.  The upstream monolithic
   `decide +kernel` for 5² peaks at 572 GB RSS.  **Infeasible.**
2. **Reductions vendoring** (recommended): add the archive chain and
   certificate modules as extra files under `reductions/` (renamed
   `R_<module>` with rewritten imports by a mechanical transform),
   then the proofs file imports the target reduction plus the final
   bridge module.  Checker builds only the imported closure.
   Risks: total build time of the closure (323 five-squared modules
   at ~15–40 s each ≈ 1.5–3 h > 20 min build budget) — mitigate by
   regenerating 5² compact modules with a larger `--compact-nodes`
   (e.g. 10,000 ⇒ ~27 modules; per-module elaboration grows but
   process/import overhead vanishes; measure on a clean machine),
   and/or splitting the closure across multiple reduction steps
   (one `ABound` per sub-reduction, each checked separately).
3. **FC vendoring** (cleanest, maintainer action): land the Hargrave
   archive modules in formal-conjectures itself (as was done for
   other authors' formalisations), after which the proofs file is a
   short bridge: `squareShape_of_mem_h1` (already checked locally in
   `erdos1052-h1-hargrave-bridge.lean`) + `theoremP2_unconditional`
   ⇒ finiteness of the H1 set directly, no cascade needed.

## Update: single-file per-survivor prototype validated (2026-12-10, later)

`experiments/build_singlefile_abound.py` merges the minimal chain
(ThmAStatement, ThmAGrahamStatement, UPNBasic, ThmAChecker,
ClassifyChecker, ThmASound, ThmAGraham, Row6Checker, Row6Sound,
generated cert, adapted `abound_of_run` with a local `ABoundLocal`
identical to `P2.ABound`) into one file.  For `(139,2,40)`:
**compiles in 38 s, 9.6 GB RSS, standard axioms only**
(`experiments/bridge_h1/Single139.lean`, 188 KB).  This fits checker
budgets comfortably and generalises to 199/271 (same template, cert
swap).  For 11/181 the cert must be the compositional modules merged
inline (~0.5/0.8 MB, est. minutes); for 5² the compositional inline
merge is the only checker-viable form but its elaboration time
(323 modules) remains the risk — benchmark a merged 5² single file
before committing to that route.  Per-survivor leaves still need the
finiteness step (ABound + σ-equation bounds `m`) and a reduction
splitting H1 by `z` (cascade-to-survivors in Lean, or the ShapeP2
classification route via the ThmC chain).

## Update: 5² merged single-file benchmark (2026-12-11)

Merging the first 50 compositional modules (support + cuts 0–49,
1.8 MB source) into one file and compiling in the FC environment did
**not finish within 1700 s** (>34 s/module and worsening with
elaboration-state growth) — vs ~15–40 s/module for separate-process
builds.  Extrapolated full 323-module single file: hours, far over
the 30 min submission budget.  Single-file packaging is therefore
infeasible for 5² (and the 20 min imported-module build budget
similarly excludes the 323-file reductions route at current
per-module costs).  Remaining options for the 5² leaf: (a) a cheaper
proof-term structure (per-node flat theorems referencing the upstream
shard defs — needs benchmarking; the 1,000-node flat file took
18 s uncontended, suggesting ~80 min total, still over budget);
(b) checker-limit exception / FC vendoring with CI-side prebuild;
(c) split 5² across multiple reduction steps so no single leaf's
closure exceeds budget (each step's modules built once in CI with
the 20 min imported-build allowance per leaf — 323 modules still
too many for one leaf; split by subtree into ~8 leaves of ~40
modules each ≈ 15–25 min each, borderline).
Templates for 199/271 single-file leaves validated identically to
139 (38 s / 29 s, standard axioms; `Single199.lean`, `Single271.lean`
built by the same script).

**Flat per-node benchmark for 5² (2026-12-11):** a generated
9,914-node flat file (per-node theorems, needs
`set_option maxRecDepth 1000000` prepended — the per-node emitter
omits it) compiles in **385 s, 2.3 GB RSS**.  Scaling to 265,010
nodes is ~3 h in 10k chunks — still ≫ checker budgets.  Conclusion:
5² packaging requires either a checker-limit exception, FC vendoring
with CI prebuild, or a fundamentally cheaper kernel proof structure;
none is a quick fix.  All other survivors fit comfortably.

**Finiteness lemma formalised** (`Single139Finite.lean`, appended to
the 139 prototype, compiles rc=0, standard axioms):
`finite_of_abound : ABoundLocal z e A → {n | UPN n ∧ ∃ a m, n = 2^a·z^e·m
∧ Odd m ∧ Squarefree m ∧ ¬z∣m}.Finite` for general `z e A`.  Proof:
every prime factor of `m` is `≤ cA a·(z^e+1)` (largest-prime-factor
argument: the maximal prime divisor `M` of `m` divides
`C1·∏(q+1)`, hence `C1` or some `q+1<M+1`, impossible by parity),
so `m` is bounded by the product of all odd primes `≤ (2^A+1)(z^e+1)`.
Remaining packaging steps: (i) ~~convert H1-set membership
(`factorization z = 2` form) to the `∃ a m` form~~ — **done**:
`finite_h1_fixed` (in `Single139Finite.lean`, replicated to the
199/271 templates; all compile rc=0, standard axioms) proves the
fixed-`z` H1 set finite from `ABoundLocal z 2 A` via
`finite_of_abound` (largest-prime-factor bound
`p ≤ cA a·(z^e+1)`); (ii) cascade `z<1269 → 7 survivors` in Lean —
**soundness + witnesses done** (`CascadeSound.lean` generic
soundness compiles; per-prime witness theorems for all 193 excluded
primes in `CascadeWit0–8.lean` compile rc=0 after replacing
kernel-`decide` primality with `norm_num` — `decide` on
`Nat.Prime 7673` alone exceeded 180 s); remaining: abundance
exclusion for `31,179,349,499` (`K_z>2` lemma) and the
`cascade_complete` assembly (204-case `fin_cases`); (or
ShapeP2 classification via ThmC chain); (iii) ~~11/181
compositional-inline leaves~~ — **done**: `Single11.lean`
(606 KB, compiles 186 s, 10.0 GB RSS) and `Single181.lean`
(889 KB, 404 s, 10.4 GB RSS), built by
`experiments/build_singlefile_compact.py`, all theorems standard
axioms; (iv) 5² leaf resource problem as above (flat per-node
benchmark still to run).

## Update: end-to-end local proof complete (2026-12-11)

`FinalH1.lean` (in `experiments/bridge_h1/`) compiles rc=0:
`h1_finite : Erdos1052H1HargraveBridge.H1Set.Finite` with
`[propext, Classical.choice, Quot.sound]`, via
`ThmC.theoremP2'` fed with `abound_3_2` (Row6Main chain),
`abound_5_2`/`abound_11_2`/`abound_181_2` (compositional
re-verifications compiled this session), plus the checked bridge
(`squareShape_of_mem_h1` + `h1_of_square_classification`).
ThmCSearch14/16 (10×97,979 kernel-search chunks each) built as part
of the chain.  `H1Set` is textually identical to the upstream target
`H1` definition.  Remaining for desk acceptance is only the
single-file packaging within checker limits (5² resource problem
above) — the mathematics is fully kernel-checked locally.

## Recommended sequence

1. ~~Regenerate 5² compact with `--compact-nodes 10000`; time a clean
   sequential build~~ — **measured infeasible**: a single 10,000-node
   compact module (`Row6CompactCut0000` at that setting) took
   **28 min** to compile under load (nested-term elaboration is
   superlinear; 1,000-node modules take 15–40 s).  Larger chunks do
   not fit the 20 min build budget either.
2. Mechanical rename transform for the needed archive modules
   (ThmA*, Classify*, ThmB, ThmC*, P2*, Row6*, certs) into
   `reductions/` as `R_*` modules; proofs file = bridge +
   `theoremP2_unconditional` application (or per-survivor ABounds +
   finiteness argument avoiding ThmC if build time demands).
   Split H1 by survivor (`oma.sh reduce`) so each leaf's closure is
   small: 11² (13 modules), 181² (22), 139²/199²/271² (direct
   `decide`, minutes), 3² (upstream `abound_3_2`) all fit comfortably;
   **5² is the blocker** (~265k nodes: compositional closure
   ≈ 80+ min CPU at best measured rates, monolithic decide needs
   572 GB RSS).  The 5² leaf needs either a checker-limit exception,
   a faster proof term structure (per-node flat theorems referencing
   the upstream shard defs `c5e2_s*`, benchmark needed), or FC
   vendoring (option 3) where CI builds it once without the
   per-submission clock.
3. `tools/oma.sh check <id>` locally, then submit as a manual PR
   (multi-file reductions cannot go through the single-file
   `oma.sh submit` path).

Until packaging lands, the honest status is: H1 proved locally in
Lean (all artifacts in `experiments/bridge_h1/` + build logs), not
yet accepted by the desk checker.
