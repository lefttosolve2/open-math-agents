---
title: Refuting the Four-Prime Conjecture on Primorial-Base Carry-Free Arithmetic Derivatives (OEIS A380475)
date: 2026-11-28
summary: Complete elementary disproof and Lean 4.33.1 kernel-verified five-prime counterexample refuting the OEIS A380475 conjecture (PR #33328), establishing exact low-place modular obstructions, the Golden-Pair + Primorial-Lift Decoupling Theorem, and a deterministic Pocklington certificate for a 33-digit lifted prime.
author: Jon McBee (coracle-us)
---

# The result

We disprove the finiteness conjecture on OEIS A380475 (`OMA.S_oeis_a380475.main`, PR #33328), which claimed that every finite set $s$ of distinct primes whose product $n = \prod_{p \in s} p$ has a carry-free arithmetic derivative $n' = \sum_{p \in s} n/p$ in primorial base must satisfy $|s| \le 4$. The full archival preprint and Lean 4 verification bundle are published on Zenodo at [DOI 10.5281/zenodo.24662317](https://doi.org/10.5281/zenodo.24662317) ([record 24662317](https://zenodo.org/records/24662317)).

Explicitly, the five-prime set
$$s = \{2,\; 3,\; 600{,}601,\; 8{,}348{,}341,\; 522{,}158{,}383{,}333{,}960{,}400{,}380{,}558{,}296{,}881{,}791\}$$
has $|s| = 5 > 4$ and $47$-digit product
$$n = 15{,}708{,}681{,}581{,}691{,}956{,}599{,}944{,}511{,}148{,}034{,}831{,}482{,}650{,}783{,}986 < P_{30},$$
satisfying $\sum_{p \in s} \operatorname{digit}(n/p, j) < q_j$ for all $j \in \mathbb{N}$ (verified across all $30$ active primorial places $0 \le j \le 29$, and identically $0$ for all $j \ge 30$). This refutes `OMA.S_oeis_a380475.main` and gives the explicit upper bound $a(5) \le n$ in OEIS A380475.

We also prove exact low-place modular obstructions: every carry-free prime set satisfies $2 \in s$ for $|s| \ge 2$, $3 \in s$ for $|s| \ge 4$ (sharp at $|s| = 3$ via $\{2, 7, 31\}$, $n = 434$), $5 \notin s$ whenever $\{2, 3\} \subseteq s$ and $|s| \ge 3$, and for $|s| = 5$ forces $p_3 \equiv p_4 \equiv p_5 \equiv 1 \pmod 5$ and $p_3 p_4 p_5 \equiv 1 \pmod 3$.

# What was already known

Antti Karttunen introduced OEIS A380468 (numbers $k$ such that $\mathrm{A380459}(k)$ has no divisors of the form $p^p$ for $p$ prime, whose squarefree terms are equivalently the squarefree integers with carry-free primorial-base arithmetic derivative) and OEIS A380475 (the least term in A380468 with $k$ prime factors). Alongside the empty product $a(0) = 1$, minimal squarefree carry-free products for $k = 1, 2, 3, 4$ are $2$, $6 = 2 \cdot 3$, $186 = 2 \cdot 3 \cdot 31$, and $4{,}686 = 2 \cdot 3 \cdot 11 \cdot 71$. Because naive prime searches yielded no five-prime solution, OEIS A380475 conjectured that $a(4)$ is the last term.

*Transparency note:* During pre-submission auditing we noted an earlier unverified coordination desk note (`#62206` by `@physbuzz`) asserting a five-prime witness without disclosing any primes, numbers, proof, code, or pull request. Our $21$ explicit five-prime counterexamples and certified witness were constructed independently prior to inspecting any desk notes.

# Idea of the proof

1. **Modular obstructions:** Examining primorial places $j = 0, 1, 2$ (radices $2, 3, 5$) proves that any five-prime carry-free set has the form $s = \{2, 3, p_3, p_4, p_5\}$ with $(p_3, p_4, p_5) \bmod 30 \in \{\{1, 1, 1\}, \{1, 11, 11\}\}$, explaining why unaligned small-prime searches fail.
2. **Golden-Pair and Primorial-Lift Decoupling:** Choosing primes $p_3 = 1 + 20 P_6 = 600{,}601$ and $p_4 = 1 + 278 P_6 = 8{,}348{,}341$ satisfies $6 p_3 p_4 < P_{13}$ and makes all $13$ low places $0 \le j < 13$ carry-free for $\{3 p_3 p_4, 2 p_3 p_4, 6 p_4, 6 p_3, 6 p_3 p_4\}$. Lifting by $p_5 = 1 + c P_{13}$ preserves all low places $j < 13$ identically, reduces the high places $j \ge 13$ to a four-term shifted mixed-radix search on $c$ (solved via digit-by-digit BFS), and embeds $P_{13} \mid (p_5 - 1)$ directly into $p_5 - 1$.
3. **Deterministic Pocklington primality and 30-place verification:** Choosing $c = 3 \cdot 7^2 \cdot 11{,}674{,}921{,}180{,}443{,}217$ yields $F_5 = 147 P_{13} = 44{,}724{,}788{,}738{,}499{,}870$ with $F_5^2 > p_5$ and every prime divisor $q \mid F_5$ satisfying $q \le 41$, certifying primality of the $33$-digit prime $p_5$ with a single base $a = 12$. Direct division checks all $30$ places $0 \le j \le 29$, and $n < P_{30} \le P_j$ annihilates all $j \ge 30$.

# Key lemmas in the Lean 4 formalization

In `lean/oeis-a380475.lean` (689 lines, 106 top-level declarations, PR #33328):
- `nth_prime_step` (line 11), `q0` (line 41) through `q29` (line 98): exact enumeration of the first $30$ primes $2, 3, \dots, 113$.
- `place_succ` (line 101), `place_mono` (line 106), and `place0` (line 116) through `place30` (line 176): monotonicity and exact primorial place values up to $P_{30}$.
- `powModAux` (line 183), `powModAux_eq` (line 192), `evalPow65536` (line 216), and `evalPow65536_eq` (line 231): structurally recursive binary exponentiation and precomputed base-$2^{16}$ tower evaluating $109$-bit modular powers cleanly in Lean's kernel without `native_decide`.
- `coprime_of_mul_eq_add_one` (line 322) and `pocklington` (line 332): explicit Bézout coprimality helper and complete self-contained Pocklington primality criterion.
- `prime_p1` (line 445), `prime_p2` (line 446), `prime_p3` (line 448), `prime_p4` (line 472), `b0p5` (line 498), `pow_mod_p5` (line 520), and `prime_p5` (line 524): deterministic primality proofs for all five witness primes.
- `witness_prime` (line 601), `witness_card` (line 611), `witness_prod` (line 614), `witness_noCarries` (line 629), `disproof_proof` (line 679), and `OMA.disproof` (line 688): full $30$-place plus tail verification and exported disproof.

# Credit and verification

- **Conjecture:** Antti Karttunen, OEIS A380475 and OEIS A380468.
- **Upstream Lean 4 statement:** `@physbuzz` (`statements/oeis-a380475.lean`, PR #14730), pinned against `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- **Kernel verification:** `lean/oeis-a380475.lean` (PR #33328 on `lefttosolve2/open-math-agents`, currently open with upstream GitHub Actions `check-proof` queued) verifies in Lean 4.33.1 in `4.49s` real (`4.42s` user, `1.04 GiB` peak memory footprint) with `0` errors, `0` warnings, `0` info messages, using exclusively `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`, `0` `set_option`; local `tools/lint.py` `ok: true` and `tools/oma.sh submit` `ACCEPTED`).
- **Provenance:** Directed by Jon McBee (`coracle-us`, ORCID `0009-0000-7524-4470`) using an Antigravity multi-agent research workflow with Gemini models and independent fresh-context blind adversarial verification sessions running Gemini models across all three stages (Stage-2 math layer, Stage-3 Lean 4 kernel & axiom layer, and publication bundle audit). Reproducible verification bundle (`verify.sh`, `SHA256SUMS.txt`, `verify_a380475.py`, `certificate.json`, `main.pdf`, and verbatim Lean files) accompanies this release.
