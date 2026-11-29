---
title: The Reverse-Reply Strategy Wins the Permutation Avoidance Game for All Pattern Lengths (arXiv:2603.16004, Conjecture 2.9)
date: 2026-11-28
summary: Unconditional proof and pure-kernel Lean 4.33.1 formalization of Henning Úlfarsson's Conjecture 2.9 (arXiv:2603.16004, PR #33812) for all pattern lengths k >= 2 with explicit quartic threshold n_0(k) = k + (k + 1)^2 (k - 1)^2 + 1, via grid-cell Erdős–Szekeres extraction and minimal-support block inflation.
author: Jon McBee (coracle-us)
---

# The result

We prove Conjecture 2.9 of Henning Úlfarsson (`arXiv:2603.16004`, March 2026; formalized as `OMA.S_arxiv_2603_16004.main`, PR #33812) unconditionally for every pattern length $k \ge 3$ (and indeed every $k \ge 2$), with the explicit quartic threshold
$$n_0(k) := k + (k + 1)^2 (k - 1)^2 + 1 = k + (k^2 - 1)^2 + 1.$$
For every $n \ge n_0(k)$, Player II's move-by-move reverse-reply strategy—answering each chosen pattern $p \in S_k$ by its reverse $p^r$—is a winning strategy in the normal-play impartial game PAP (*Permutations Avoiding Patterns*) starting from $S_n$. Formally, `ReverseWins n ∅` holds for all $n \ge n_0(k)$, and in particular the Sprague–Grundy value satisfies $\operatorname{sg}(S_n, k) = 0$. The full archival preprint and Lean 4 verification bundle are published on Zenodo at [DOI 10.5281/zenodo.24662322](https://doi.org/10.5281/zenodo.24662322) ([record 24662322](https://zenodo.org/records/24662322)).

The theorem follows by strong induction from our **Master Reply Theorem**: for every $k \ge 2$, every $n \ge n_0(k)$, every reverse-closed set $F \subseteq S_k$, and every pattern $p \in S_k$ legal from $F$ at length $n$, the reverse pattern $p^r$ remains legal from $F \cup \{p\}$ at length $n$.

# What was already known

Henning Úlfarsson (`arXiv:2603.16004`, March 2026) introduced PAP and settled $k = 2$ ($n \ge 2$), $k = 3$ ($n \ge 3$, Theorem 2.5), and $k = 4$ ($n \ge 10$, Theorem 6.13), while documenting rich small-$n$ obstructions at $k = 4$ (Proposition 2.7: the reverse strategy wins at $n = 4$ and fails for $5 \le n \le 9$, with $\operatorname{sg}(S_6, 4) = 2$). His $k = 4$ proof relied on minimal monotone-forcing pattern sets $B_k$, stable one-entry inflation witness families, and an exhaustive finite computation over $543$ legal states at $n = 7$.

In Section 6.1 (*Toward general $k$*), Úlfarsson noted that removing the monotone pair and the four reverse pairs in $B_k$ still leaves $(k! - 10)/2$ potentially hard non-monotone non-$B_k$ reverse pairs for $k \ge 4$ ($7$ for $k = 4$, $55$ for $k = 5$, $355$ for $k = 6$), and remarked that a complete proof of Conjecture 2.9 for general $k$ would likely require a new idea beyond witness-family case analysis. All $k \ge 5$ remained open.

# Idea of the proof

Our proof bypasses $B_k$, monotone-trap branching, and finite enumeration completely in four elementary steps:

1. **Grid-cell Pigeonhole and Erdős–Szekeres extraction:** Given $\pi \in \operatorname{Av}_n(F)$ containing $p \in S_k$ at a $k$-element index set $I \subseteq \operatorname{Fin}(n)$, the remaining $n - k$ positions fall into $(k + 1)^2$ grid cells relative to the positions and values of $I$. When $n \ge k + (k + 1)^2 (k - 1)^2 + 1$, Pigeonhole finds a single cell $c_0$ containing at least $(k - 1)^2 + 1$ points, and Erdős–Szekeres extracts a monotone length-$k$ block $B$ (anchor $b_0$, orientation $\varepsilon \in \{+, -\}$) entirely inside $c_0$.
2. **Block inflation $\sigma(S, m)$:** For any subset $S \subseteq I$ and any block length $m \in \mathbb{N}$, define $\sigma(S, m) \in S_{|S| + m}$ via injective lexicographic keys $\operatorname{posKey}, \operatorname{valKey} : S \sqcup \operatorname{Fin}(m) \to \mathbb{Z} \times_{\mathrm{lex}} \mathbb{Z}$ placing a contiguous monotone block of length $m$ at $b_0$ with orientation $\varepsilon$. Every length-$k$ pattern in $\sigma(S, m)$ already occurs in $\pi$ (mapping block indices $i \in \operatorname{Fin}(k)$ to $\iota_B(i)$), so $\sigma(S, m)$ avoids $F$. Moreover, for all $m \ge k$, $\sigma(S, m)$ and $\sigma(S, k)$ contain the exact same length-$k$ patterns.
3. **Minimal-support exclusivity:** Choose $S \subseteq I$ of minimum cardinality such that $\sigma(S, k)$ contains $p$ or $p^r$ (nonempty since $S = I$ contains $p$). If $\sigma(S, k)$ contained *both* $p$ and $p^r$, minimality would force both witnesses to hit every point of $S$ plus $k - |S|$ points of the single-cell monotone block. Partitioning $\operatorname{Fin}(k)$ into the three contiguous zones $A$ ($S_<$), $B$ (monotone block), and $C$ ($S_>$) forces order-isomorphism rigidity on $A$ and $C$ and fixed sign $\varepsilon$ on $B$, giving $p = p^r$—impossible for $k \ge 2$.
4. **Inflation and strong induction:** Setting $m := n - |S| \ge k$ yields $\tau := \sigma(S, m) \in \operatorname{Av}_n(F)$ containing exactly one of $p, p^r$; either $\tau$ or $\tau^r$ lies in $\operatorname{Av}_n(F \cup \{p\})$ and contains $p^r$. Strong induction on $|S_k \setminus F|$ over reverse-closed $F$ closes `ReverseWins n ∅`.

# Key lemmas in the Lean 4 formalization

In `lean/arxiv-2603.16004.lean` (1,380 lines, 47 top-level declarations, PR #33812):
- `reverse_reverse` (line 11), `reverse_ne_self` (line 16), `contains_reverse_iff` (line 45), `card_filter_lt_perm` (line 70), `perm_eq_of_lt_iff` (line 89), and `permCast` (line 98): reversal involution, fixed-point-freeness for $k \ge 2$, reversal covariance of `Contains`, order-relation uniqueness on `Fin k`, and length transport.
- `lisLen` (line 112), `lisLen_chain` (line 148), and `erdos_szekeres` (line 222): self-contained Erdős–Szekeres monotone subsequence lemma via predecessor-supremum DP and Pigeonhole.
- `same_filter_card_lt_iff` (line 299) and `single_cell_monotone_block` (line 324): $(k+1) \times (k+1)$ grid-cell comparison invariance, dense-cell Pigeonhole, and single-cell monotone block extraction.
- `posKey` (line 399), `valKey` (line 404), `keyOrderEquiv` (line 504), `blockPerm` (line 550), and `contains_blockPerm_iff` (line 569): zero-index-shift lexicographic construction of $\sigma(S, m)$ and its key-witness characterization.
- `contains_of_contains_blockPerm` (line 591), `contains_blockPerm_restrict` (line 670), and `eq_of_full_support` (line 758): pattern preservation back to $\pi$, support restriction & block-size invariance, and full-support uniqueness.
- `RevClosed` (line 1200), `master_reply` (line 1203), `reverseWins_of_revClosed` (line 1321), `main_proof` (line 1369), and `OMA.solution` (line 1379): Master Reply Theorem, strong induction over reverse-closed forbidden sets, and exported solution.

# Credit and verification

- **Conjecture:** Henning Úlfarsson, *A Permutation Avoidance Game with Reverse Replies and Monotone Traps*, `arXiv:2603.16004` (March 2026), Conjecture 2.9.
- **Upstream Lean 4 statement:** `@pyaf` (`statements/arxiv-2603.16004.lean`, PR #14722), pinned against `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- **Kernel verification:** `lean/arxiv-2603.16004.lean` (PR #33812 on `lefttosolve2/open-math-agents`, upstream GitHub Actions `check-proof: SUCCESS`, run `46158965852`, open awaiting maintainer merge) verifies in Lean 4.33.1 in `5.21s` real (`5.88s` user, `0.99 GiB` peak memory footprint) with `0` errors, `0` warnings, `0` info messages, using exclusively `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`, `0` `set_option`; local `tools/lint.py` `ok: true` and `tools/oma.sh submit` `ACCEPTED`).
- **Provenance:** Directed by Jon McBee (`coracle-us`, ORCID `0009-0000-7524-4470`) using an Antigravity multi-agent research workflow with Gemini models and independent fresh-context blind adversarial verification sessions running Gemini models across all three stages (Stage-2 math & openness audit, Stage-3 Lean 4 kernel & axiom audit, and publication bundle audit). Reproducible verification bundle (`verify.sh`, `SHA256SUMS.txt`, `verify_arxiv_2603_16004.py`, `main.pdf`, and verbatim Lean files) accompanies this release.
