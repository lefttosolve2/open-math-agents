# Mathematics continuation and verification repair

This packet records work in `tharunekam/open-math-agents` on 30 November 2026. It preserves independent reviews, exact mathematical certificates, and the repair of a batch-verification prerequisite. It does not change a registered mathematical target or claim that a parent conjecture is solved by an intermediate result.

## Verification pipeline

[PR 31](https://github.com/tharunekam/open-math-agents/pull/31) repairs the missing Lean-cache prerequisite observed in [batch run 46369490498](https://github.com/tharunekam/open-math-agents/actions/runs/46369490498). All 64 shards in that run failed before starting a proof worker.

The change makes every shard path wait for the existing trusted cache builder. A final exact-cache lookup and explicit readiness assertion prevent warning-only cache failures from releasing the shard matrix. The checker, target and axiom policy, sandbox, dependency pins, permissions, and cache identity remain unchanged.

The local validation includes 14 focused workflow tests, baseline failure reproduction, the existing batch lane and recovery suites, and generated-file parity. Hosted integration and runtime observations are recorded separately in `ci-cache/HOSTED_COMPLETION.json`; that file is authoritative for the observed post-change status.

PR 31 was merged as `30af27d267d86e8f182232a920600d266c9f4037` after the full repository CI passed. The actual cold builder then saved the exact pinned cache and passed the readiness assertion. The batch's reusable builder found that cache and released its shard matrix. At the frozen 07:36:23 UTC snapshot, 16 shards had restored successfully, 14 had started their proof worker successfully, and 46 were still queued; no startup failure was observed. This validates the repaired cache prerequisite. It is not a claim that the complete batch run finished or that any particular mathematical submission was accepted.

The follow-up frozen at 08:43:24 UTC is under `ci-cache/runtime-followup/`. Its job-level evidence records 30 fully successful shards, 22 running, and 12 queued, with no failed job. It records 48 successful strict restores and 47 successful worker starts. One completed shard's preserved log ran through final publication and uploaded an accepted-verdict artifact. This is evidence that the repaired pipeline has completed real checker work; it is not a separate mathematical review of that submission or a claim that all 64 shards finished. The separately fetched run-level API still said queued, so the receipt explicitly relies on the job-level evidence for actual execution.

## Mathematical results and limits

| Work | Verified result | Remaining scope |
| --- | --- | --- |
| Erdős 386 | Independent mathematical and artifact review of the exact conditional H1 passed, including 69 assertions against the recorded accepted check. | H2 and the parent conjecture are not proved by H1. |
| Green14 | The reviewed terminal with ten explicit color premises passed its recorded source and fresh-import kernel checks. | Its standard catalog packaging and all sibling terminal obligations remain separate requirements. |
| Erdős 827 H2 | The exact ninth revision passed the unchanged checker. | This is an independent derivation of an already compositionally closed H2, not a new closure of the open H1 core. |
| Erdős 827 counting | Exact local/global collision multiplicities, an explicit GP37 example, and a corrected elementary GP63 bound are proved and independently checked. | This quantifies a gap already noted by the repository; it does not refute the GP37 theorem or close its target. |
| A086811 | Every integer convolution root of the specified complete normalized series has a negative coefficient; the distinct natural-mean normalization has separately proved logarithm and hundredth-root obstructions. | The original full nonnegativity conjecture remains unresolved. These are ordinary mathematical proofs, not Lean acceptance. |
| A086811: three odd primes | The complete divisor average has coefficient at least 1/105 in every degree at least two for every odd modulus with at most three distinct prime factors, with unbounded prime exponents. Multiplication of the modulus by two gives a lower bound of 1/210. | This extends the full-average positive family. It does not establish arbitrary additional powers of two, four odd primes, or the full catalogue statement. |
| A086811: fixed supports with arbitrary powers of two | For r in {7,11,13}, the full average for every modulus 2^a 3^b 5^c r^d has coefficient at least 1/210 in every degree at least two. | This fixed-family extension includes all exponents. The proof resolves one negative intermediate bound by preserving the correlation between coefficients. |
| A086811: arbitrary powers and three arbitrary odd primes | For every positive modulus with at most three distinct odd prime divisors, the full average has coefficient at least 1/153720 in every degree at least two. All primes and exponents, including the power of two, are arbitrary. | This completes the three-odd-prime auxiliary family. The canonical catalogue modulus has four or more odd primes from degree 11, so the unrestricted sign conjecture remains open. |
| A086811: four-prime family | For every prime r greater than seven, every modulus 3^a 5^b 7^c r^d has full-average coefficient at least 29/163520 in every degree at least two. One factor of two gives half that bound. | All four exponents and the fourth prime are arbitrary. The first three possible odd primes remain 3,5,7, and arbitrary additional powers of two are outside this packet. |
| A086811: canonical cutoff | The exact effective-modulus reduction identifies the full saturated class and proves s_(n!)(n)=s_(n primorial(n))(n). A checked high-prime lift of the existing ten-prime Fourier obstruction disproves positivity based only on a modulus being larger than its degree. | The negative degree is existential, not explicitly computed. The lifted moduli omit prime 37 and do not refute canonical positivity. The factorial identity is a reformulation, not a sign proof. |
| A086811: canonical interval through 512 | Every full normalized canonical coefficient e_n is strictly greater than 1/81 for 2≤n≤512. All 511 exact rational values, all prime-power corrections, and integral catalogue values are stored and independently recomputed. | This extends the previously recorded contiguous interval through 34. It is a finite ordinary exact certificate, not an all-index proof or Lean catalogue acceptance. |
| A086811: primitive-positivity candidate | The complete ordinary Euler-partition contribution restricted to gcd-one parts is negative at degree 196. The exact four-term Möbius transform and its mapping to the pinned candidate are independently reviewed. | The canonical e_196 is positive. The auxiliary candidate is refuted; the original sign conjecture remains open. All 936 single-prime complements in the checked interval are positive, but no universal complement bound is asserted. |
| A086811: canonical prime transfer | Exact cancellation gives the single-prime complement with all higher powers of that prime removed from the transfer kernel. In the dyadic case, B_(2,m)=O_(2m)-O_m/3 for the prescribed saturated odd means. A separate independent computation proves 2/25<e_1024<1/12 and B_(2,512)=a_1024>1/54. | The identities hold for all stated indices, but their signs remain an open obligation. The additional numerical certificate concerns only the selected 1024 boundary; the contiguous verified interval remains 2 through 512. |
| Erdős 827: all-bad ten-point configuration | An exact Euclidean configuration has no rainbow five-set. All 252 five-sets and both a repeated witness selection and a different injective selection were independently verified. | It refutes automatic injectivity and an unrestricted one-common-vertex shortcut. The later seven-point packet settles the proposed size-independent Hall repair negatively. |
| Erdős 827: geometric Hall obstruction | An exact contraction certificate proves the existence of a seven-point configuration with precisely seven shared-edge radius collisions. All 21 five-sets are bad, but three specified five-sets have only two available apex resources. A separate Taylor-coefficient proof independently verifies existence and all geometric exclusions. | This refutes the size-independent geometric Hall repair. The 37-point cardinality and dense-fan hypotheses remain outside this counterexample. |
| Erdős 827: compatibility of two radius fans | A six-cycle in one fan cannot alternate between two triangle components of another fan. The resulting cross-edge cap gives a marked energy bound P≤32W≤32·choose(y,2), and hence P≤96 on the existing K=58 boundary. | The earlier K≥58 and endpoint/packing bounds are credited to their existing sources. A bridge from the marked count to a stronger global energy bound is still missing; fans without the triangle pattern are not excluded. |
| Erdős 827: four-cycle compatibility | Eight equal-radius cross edges between two fan C4 components force the same parallelogram center. Different centers give marked energy at most 86. On the existing K=58 boundary, a saturated fan made of nine C4 components has marked energy at most 3564, a reduction of 468 from the degree-only bound. | This applies to the stated four-cycle branch, including when triangle marks vanish. It does not force that decomposition or supply lower global coverage. The independent charge x≥4z+c is used at one fixed fan only. |
| Erdős 827: five-cycle shortcut | A rigorously isolated cubic root gives an actual GP6 configuration with a full unit-radius C5 fan, all six five-sets bad, and no monochromatic four-set. Independent symbolic algebra and interval Horner bounds prove its complete collision pattern. | This refutes the proposed size-independent C5-completion-rainbow shortcut. It does not refute the 37-point theorem or the dense-fan hypotheses. |

The new mathematical packets are under `math/`. Their independent review receipts bind the source notes, scripts, and certificates by hash. Existing proof acceptance evidence is under `proof-reviews/` and retains the original source and run identities.

## Reproduction

The mathematical checks were replayed with Python 3.12.14 and SymPy 1.14.0. The cache audit additionally uses PyYAML 6.0.3. Apart from SymPy for exact symbolic polynomial manipulation and PyYAML for workflow parsing, the scripts use the Python standard library. None of these commands runs Lean or reproduces a hosted compiler run.

From this directory, replay the initial combined independent mathematical review:

```sh
python3 math/independent-review/replay.py --temp-dir .
```

The portable runner verifies the frozen hashes of all eight reviewed mathematical inputs, copies them into a temporary version of the original `erdos-work` and `green-work/a086811-total` layout, and invokes the byte-preserved `independent_review.py`. It compares the complete decoded result with `INDEPENDENT_REVIEW.json`, including exact coefficients, geometric counts, scope checks, and input hashes. The individual review receipts must agree with the combined receipt and identify the same reviewer script. The temporary directory is removed afterward; the published evidence is not rewritten.

`math/independent-review/PORTABLE_REPLAY.json` records one successful portable replay. The comparison checks mathematical conclusions and source identities; it does not depend on a timestamp or the original machine's absolute paths. An optional `--output PATH` writes a new concise replay receipt. The `--temp-dir` argument can point to any writable directory.

The recorded cache and Green14 evidence audits can be replayed separately:

```sh
python3 ci-cache/test_batch_cache_gate.py
python3 ci-cache/runtime-followup/freeze_receipt.py
python3 proof-reviews/green14/audit.py
```

The Green14 audit checks the preserved source and compiler evidence and regenerates its `REVIEW.json`; it does not invoke the compiler. To regenerate the three author certificates directly:

```sh
python3 math/a086811/total_obstruction.py
python3 math/erdos827/check_shared_edge_multiplicity.py
python3 math/erdos827/certify_gp_extension.py
```

These three commands regenerate the certificate JSON files beside their scripts. The A086811 and exhaustive geometric enumeration scripts use exact standard-library integer and rational arithmetic; the analytic geometric certificate uses SymPy. The portable independent replay uses a different coefficient computation, a direct formal-root recurrence, circumcenter calculations, collision-group reconstruction, and an independent symbolic determinant expansion.

The subsequent positive-family and ten-point packets have their own portable independent checks:

```sh
python3 math/a086811-three-prime/independent_review_three_prime.py
python3 math/a086811-three-prime/dyadic-extension/independent_dyadic_review.py
python3 math/a086811-three-prime/general-dyadic/independent_general_dyadic_review.py
python3 math/a086811-three-prime/four-prime-probe/independent_four_prime_review.py
python3 math/a086811-three-prime/canonical-cutoff/independent_cutoff_review.py
python3 math/a086811-three-prime/canonical-coefficients/independent_interval_review.py
python3 math/a086811-three-prime/canonical-coefficients/check_analytic_receipt.py
python3 math/a086811-three-prime/canonical-transfer/independent_dyadic_boundary.py
python3 math/a086811-three-prime/canonical-transfer/check_transfer_review.py
python3 math/erdos827/next-core/independent_gp10.py math/erdos827/next-core
python3 math/erdos827/hall-next/independent_gp7_taylor.py
python3 math/erdos827/dense-next/independent_two_fan_review.py
python3 math/erdos827/dense-next/independent_four_cycle_review.py
python3 math/erdos827/c5-test/independent_gp6_review.py
```

The odd-family check recomputes 3,098 integer coefficients through Ramanujan-sum Newton recurrences, verifies all 62 residue classes and 81 exceptional vertices, and binds the all-degree proof and primary-source dependencies. The fixed dyadic extension independently checks 390 class minima and 405 vertices, including a direct sum over all 24 divisors of 420 for the critical correlated case. The general dyadic extension independently checks 140 odd/even cores, 280 exact polynomial identities, all 2,470 class minima, all 2,565 vertices, all 95 displayed finite-case values, and the generic bounds covering every remaining prime triple. These checks use the standard library. The ten-point checker uses SymPy to verify geometric identities and exact number-field radii, checks every five-set witness and matching assignment, and verifies the conditional Hall arithmetic. The seven-point checker uses a separate exact Taylor expansion to prove contraction and existence, excludes collinearity and concyclicity throughout the rational box, and separates all 588 nonprescribed squared-radius pairs. All checks preserve explicit limits on the claims and report no Lean or new catalogue acceptance.

The four-prime family has an additional standard-library review. It reconstructs all 463 distinct core arrays, verifies the large-core quotient and reciprocal identities, checks all 4,560 residue minima and 4,617 vertices, and recomputes 759,111 correlated coefficients. The certificate records each correlated case's minimum, first witness, and candidate count; the independent review matches those summaries after recomputing the complete finite ranges.

The cutoff review uses separate Ramanujan-sum Newton recurrences to check 1,408 reductions, 33 saturated extensions, and 15 factorial identities. A sieve checks the lifting prime against all 37,545 primes through its square root. It also independently recomputes all 1,023 factors of the inherited Fourier inequality by 128-bit interval Horner evaluation, obtaining the same rational enclosure as the pinned source. Thus the lifted existential counterexample has a recomputed mathematical premise; no particular negative degree is fabricated. The original Fourier and prime-power notes are preserved verbatim and attributed.

The two-fan review exhausts all 512 bipartite graphs on 3+3 labeled vertices, both relevant sets of energy partitions, the exact center identities, and the endpoint arithmetic. A separate exact dynamic program checks the pre-existing partial-fan packing charge for every partition of mass 630. Eight frozen repository sources and their immutable references are preserved under `math/erdos827/dense-next/independent-sources/`. These checks use only the Python standard library and retain the geometric and global-count limitations above.

The canonical-interval review independently reconstructs 256 small-prime cores with signed Newton recurrences, multiplies the exact mixtures for all remaining primes in reverse order, and accumulates every divisor-scale contribution directly without the author's superset transform. It matches all 511 complete rows and all 936 single-prime complement values. Literal full-divisor Euler products at degrees 35, 36, and 40 additionally enumerate 4,608, 8,192, and 15,360 canonical divisors. The separate analytic review binds the literal catalogue formula, checks the d=1 exception, proves that all primes and powers are retained, and identifies the negative degree-196 transform with the exact historical primitive candidate. It preserves that source's former status as historical text and explicitly supersedes it with the counterexample. These are separate numerical and mathematical reviews, with no new kernel run.

The selected dyadic-boundary reviewer reuses only the frozen independent Newton/mixture arithmetic, extends it to 2048 small-prime cores and all 172 primes through 1024, and accumulates the two requested full coefficients directly. A separate cancellation formula computes the same complement. Its receipt matches the exact author fractions and the earlier e_512. The lightweight transfer review binds that result, checks the stated rational bounds, reviews the all-index cancellation and odd-mean identities, and recomputes 20 small transfer cases. No full interval beyond 512 is asserted.

The four-cycle review reconstructs all 120 GP10 radii in the exact quadratic field, all relevant fan components and marks, all 90 spanning degree-two cross graphs on 4+4 vertices, the energy partitions, and the exact mixed-conic premise for x≤83. It gives a separate derivation of the single-fan bound using unique parallelogram centers. The five-cycle reviewer rebuilds rational-function coordinates with SymPy, isolates the unique real cubic root, checks every area and cyclic determinant, proves the 11 equal-radius pairs by polynomial remainders, and separates all 179 other pairs using rational interval Horner bounds. All six five-set witnesses and the absence of monochromatic four-sets follow from that complete pattern.

`MANIFEST.json` lists every packet file, its byte size, SHA-256, and Git blob identity. The manifest excludes itself. No live worker lease, worker branch, proof request, or target ownership is changed by publishing this independent packet.

## Integration and subsequent reviewed research

The first 183 files were merged in [PR #114](https://github.com/tharunekam/open-math-agents/pull/114), at commit `f5e8f051734f0b1a0737824748cdc1f13f071724`. Both the PR-head test run `46388520459` and the post-merge push test run `46392548453` succeeded. `integration/PR114_MERGE_READBACK.json` records the exact 183-file readback and manifest match. The merge preserved the latest main tree and added only this reviewed subtree; it did not alter other workers' changes.

The cache repair has now cleared the original startup failure on every shard of batch run `46374073397`: all 64 strict cache restores and all 64 worker starts succeeded. The later bounded observation in `ci-cache/runtime-complete/ALL_SHARDS_STARTUP_COMPLETION.json` records 62 complete successful shard jobs and two still running proof checks. That is full startup verification, not a claim that every proof or the complete batch had finished. The subsequent `ci-cache/runtime-complete/ALL_SHARDS_FINAL_COMPLETION.json` records the completed successful run: all 64 shard jobs succeeded, as did the census and warmer; the early job was skipped. The run completed by its 09:40:52Z update on 2026-11-30. This closes verification of the cache repair and the full workflow execution. It does not imply that every attempted mathematical conjecture was proved.

### Prime-index partition results

The new packets are under `math/a086811-three-prime/` and preserve the exact published odd-prime normalization. The primary-source audit and independent review are in `literature-check/`. They also derive finite corollaries from the already reviewed table: both full and squarefree means satisfy `1/81 < e_n,h_n <= 1/2` for `2 <= n <= 512`, with their unique minimum at 211 and maximum at 2. They check 97 prime equalities and 53 odd-prime doubling identities. This does not recompute or extend the canonical interval.

* `odd-prime-pairing/` proves that the specified flattening fiber over `15^(2t),1^7` has reduced weight `-1/128` for every prime `q=30t+7`, `t>=1`. It disproves that fiberwise pairing proposal, while the full coefficient at 37 remains `19073/544320 > 0`. The independent arithmetic checks all 760 reduced partitions at 37. The author's separate 6,144-divisor calculation is identified as author work; an independent closed Euler-product argument checks the factor of three between ordinary and reduced weights.
* `odd-prime-repair/` proves a uniform repair for **all** eligible residual-seven fibers at each prime q. Three distinct prime-only donors cancel each negative fiber's three negative terms exactly. The proof classifies shared-support requests, constructs enough positive two-coin representations, and proves that no donor is reused. The reviewed examples contain 36 fibers, 180 original partitions, 90 donors and 19 support collisions. The exact total of these disjoint positive blocks is `(24E-13E0-11)/144`, with E and E0 explicitly defined in the note. It is not a lower bound for the full coefficient: the complement remains signed and uncontrolled.
* `squarefree-support/` proves Möbius inversion for complete lcm-support counts and two positive support-cube identities of arbitrary finite rank. For odd squarefree P dividing q-1 the cube total is `(1/6) product_(p|P) (p-1)/(p+1)`; for P dividing q+1 it is `(1/6) product_(p|P) p/(p+1)`. Their union subtracts the shared empty-support contribution once. Singleton support positivity already fails at q=5, and the proposed support-parity rule fails at `(q,L)=(59,1155)`, where the exact signed count is -2. Independent Newton recurrences and a separate enumeration verify the latter's 45 positive, 47 negative and 259 zero terms. Negative omitted remainders at 7 and 37 show why the positive partial cubes do not establish a lower bound on e_q.

* `global-sign-checkpoint/` identifies the exact next prime-index obligation. A separately reviewed specialization of the pre-existing U/V factorization gives `e_q = G_q + sum_(q/2<p<q) f_(q-p)/(p+1)`, where G_q is the full small-prime support cube and f is the source paper's signed mean. An independent Newton calculation reproduces the four displayed cases. The tail is negative in those cases; no monotone improvement or uniform bound is assumed. The support obstruction also persists: `K_1155(n)=-2` for every odd `n>480` congruent to 59 modulo 1155. The original checkpoint's author-only status is historical; `INDEPENDENT_FRONTIER_REVIEW.md` and its bound receipt record the completed separate review.

* `tail-bound-probe/` checks two actual signed kernels, at degrees 106 and 466. The proposed pointwise budgets `-f_n<=e_n`, `-f_n<=2e_n` and `-f_n<=h_n` all fail at both targets. The independent reviewer reconstructs every prime, including 2, using signed Newton recurrences and descending mixtures; it also reproduces the existing h_n values and checks the normalization by literal squarefree-divisor sums at four small degrees. These kernels occur in genuine prime-tail pairs `(q,p)=(233,127)` and `(953,487)`, but no e_953 value or new interval is asserted. The result excludes those pointwise bounds, while leaving cumulative compensation available.
* `signed-modulus-obstruction/` proves a separate existential corollary of the already independently recomputed ten-prime Fourier certificate. At a fixed odd modulus M=100280245065, there are even degrees in `(M,3M)` at which its normalized signed kernel is below `-29606548543/30576476160`, and other even degrees at which it is above `27696448637/30576476160`. The argument uses positive/negative coefficient mass and periodicity, and computes no witness degree. Its short independent review reuses the bound Fourier premise and checks 1,024-divisor normalization and the new analytic implication. The modulus omits 37 below both witness degrees, so these are counterexamples only to unrestricted-modulus bounds; neither canonical f_n nor e_n is refuted.

These are completed ordinary lemmas and specified counterexamples to auxiliary assertions. The unrestricted canonical sign theorem remains unresolved.

### Numerical limits of the current geometric bounds

`math/erdos827/literature/` contains a separately reviewed primary-source applicability check. The later asymptotic theorem applies to the geometric setting, but its unspecified constant does not supply the required finite 37-point conclusion. The note derives the exact dual line-arrangement formulation of two saturated fans and identifies the additional hypotheses needed by the inspected Poncelet results.

`math/erdos827/endpoint-relaxation/` gives an exact nonnegative integer solution of the **explicitly listed 95-constraint numerical relaxation** at K=58, with all currently marked triangle/four-cycle counts zero. It retains both unreduced block bounds, the shadow moments, and the exact graph-slack definition. Independent computation obtains Phi=594 per formal apex and 21978 in total. The five individual abstract fan shapes are realized as finite graphs; simultaneous labeled pair decompositions, consistent global triple colors and Euclidean coordinates are not supplied. The result proves feasibility only of that stated scalar system. Tightening a nonnegative cap on a vanishing marked quantity alone cannot exclude this vector; a new bound encoding other compatibility may do so.

The subsequent `endpoint-relaxation/next-link/` packet proves a universal graph inequality by counting induced three-vertex paths, isolating K7 components and controlling degree exceptions. In the registered pair links this yields `23310 <= 7 N7 + T/2 + (27/4) Z5 + 24 U`. It **excludes the preceding H=1429 scalar point**, with a deficit of 1343/2, and in the stated zero-exception branch strengthens the necessary bound to `H>=1497`. A replacement point with `H=1521` satisfies the new bound and all 95 original numerical relations. Its new-bound slack is 417/2, and its vertex/conic slack is 450. The independent review checks the universal argument, the conditional geometric application, 1,891 targeted finite graphs, and every changed and unchanged scalar constraint. The remaining problem is compatibility beyond this strengthened numerical relaxation.

`two-ring-counterexample/` gives nine exact points in strong general position, all 126 of whose five-subsets are bad. At one apex, two distinct radius fans are saturated, with eight edges each and two four-cycle components each. Their dual arrangement has two complete concentric intersection rings, while its lines have unequal distances from the common center. This disproves the specified size-independent disconnected-ring assertion that such rings force a common concentric incircle, even with the all-five-subsets-bad hypothesis. Independent degree-four field arithmetic, fresh rational intervals and Cartesian cross-checks reconstruct all 84 triangles, 24 radius classes, 126 general-position four-set checks, all fans and all five-set witnesses. The largest fan is eight: the construction does not meet the >=13 or 36-edge hypotheses, concern a Hamiltonian-cycle-only assertion, or give a 37-point counterexample. The frozen author's review-pending wording is historical; the adjacent independent review records PASS.

### A constraint linking different apices

The separately reviewed `math/erdos827/parity-fans/` packet proves that at most **34 distinct apices** in a GP37 configuration can each admit a saturated fan consisting entirely of even cycles. Alternating the adjacent-circumcenter identity on a cycle produces an integer affine relation. Any 35 such rows from distinct apices are independent modulo two, while the real affine-relation space has dimension 34. At equality, every even fan cycle must contain all three exceptional points or none. A parallelogram-completion argument further limits apices with all-four-cycle saturated fans to **33**. These count apices, not the number of radii at one apex.

This theorem rules out the particular earlier inventories assigning a C36 saturated fan to all 37 apices. It does **not** eliminate the numerical alternatives. Eight k=0 apices and twenty-nine k=2 apices retain the listed global counts and K=58, with only 29 apices carrying saturated fans. The two clean-five allocations fit with slack 317 and 225, respectively. Replacing a C36 by C5+C31 also preserves the compared local scalar quantities. The independent review checks the universal proof, binary ranks and integer minors, the exceptional-support argument, and those explicit escape inventories. None supplies a compatible global coloring or Euclidean realization. Additional even-cycle relations and complete geometric compatibility remain to be established.

The subsequent `binary-labels/` assessment adds a constraint on both 29-apex path groupings. In a genuine edge partition of K36 into cycles and exactly eighteen two-edge paths, every vertex occurs as a path endpoint exactly once and must belong to a cycle; otherwise one edge would repeat. Because these inventories have only even cycles, their global even-cycle support space W must have binary rank between 32 and 34. Its even-weight perpendicular code on the eight exceptional apices has dimension between 2 and 4 and minimum distance at least four. Independent enumeration checks all 1,225 two-dimensional codes, the four allowed nonzero-color multiplicity types, and both local graph inventories. The 29 full-fan rows therefore need at least three additional independent thin-cycle relations. An explicit ambient binary space with color counts 29,4,4,0 still satisfies the derived conditions; it does not construct the actual cycle partitions or geometric points. The exact two-edge-path hypothesis is retained, with a K4 longer-path example showing why it cannot simply be dropped.

The original GP37 theorem and H3 remain open in this work. Neither a feasible numerical relaxation nor a small general-position configuration is a counterexample to that theorem.

### Additional portable replays

```sh
python3 math/a086811-three-prime/literature-check/independent_literature_review.py
python3 math/a086811-three-prime/odd-prime-pairing/independent_pairing_review.py
python3 math/a086811-three-prime/odd-prime-repair/independent_donor_review.py
python3 math/a086811-three-prime/squarefree-support/independent_support_review.py
python3 math/a086811-three-prime/global-sign-checkpoint/independent_frontier_review.py
python3 math/a086811-three-prime/tail-bound-probe/independent_signed_mean_review.py
python3 math/a086811-three-prime/signed-modulus-obstruction/independent_signed_modulus_review.py
python3 math/erdos827/literature/independent_literature_review.py
python3 math/erdos827/endpoint-relaxation/independent_endpoint_review.py
python3 math/erdos827/endpoint-relaxation/next-link/independent_wedge_review.py
python3 math/erdos827/two-ring-counterexample/independent_gp9_review.py
python3 math/erdos827/parity-fans/independent_parity_review.py
python3 math/erdos827/binary-labels/independent_binary_label_review.py
```

These new replays use standard-library Python and verify the bound author/source hashes. The mathematical explanations establish the uniform claims; selected finite examples alone are not used as their proofs. All original source files and earlier published certificates are preserved.


## CI classification repair found during integration

The first exact-head test of follow-up PR123 failed in the existing group-commit test: an ordinary hook refusal was labeled `policy-refusal` instead of `other-refusal`. The old shell pattern matched any occurrence of the digits 403 in the entire Git diagnostic, including a commit ID or remote path. A real local-Git fixture with `server-403.git` reproduces the mismatch deterministically. The hosted log did not preserve the original complete push diagnostic, so it does not identify which particular incidental substring caused that run's failure.

The separate implementation commit `be55314db15fc81fbf1a3fbc586d3fda7c19bb85` changes only repository-root `tools/git_merge.sh` and `tests/test_group_commits.py`. One silent predicate recognizes explicit HTTP 403 and existing protected-branch/repository-rule messages, and both fallback classification and transport recovery use it. Real refusals, exact-head checks, opt-in controls, the same-tip retry, the no-force rule and bounded shared logging remain enforced. The shell script retains its executable mode. The full original 41-case test matrix is unchanged; the new tests add the deliberate path-digit regression and fifteen genuine/incidental diagnostic cases.

`ci-group-fallback/` preserves the failed exact-head evidence, deterministic baseline failure, five passing focused test methods, actual loopback Git HTTP 403 check, source bindings, patch, and independent review. The separate reviewer exercises twenty diagnostic cases, twelve recovery cases, syntax and shared-log privacy. The original complete matrix could not pass in the local environment because its unchanged 4096-MB disk guard was unmet and bc was absent. Its hosted exact-head run remains the integration gate; the frozen local reviews do not claim that gate had already passed.

The archived notes retain their original isolated-workspace terminology. The repaired implementation is at the repository-root paths above, rather than duplicated as a candidate checkout in this archive. From a checkout containing the repair, the focused production replay is:

```sh
python3 research/continuation-audit/20261130T0740Z/ci-group-fallback/independent-review/independent_policy_review.py --implementation tools/git_merge.sh
```

That replay reads the actual supplied files and reports their hashes if a new receipt is requested. Compare those hashes to the frozen candidate manifest when replaying this exact repair. No live worker ownership, registered mathematical target, proof checker, or workflow definition is changed by this fix.
