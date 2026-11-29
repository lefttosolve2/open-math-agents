---
title: Direct Products of Monovalued Entire Funcoids as Pointfree Funcoids (Porton's Conjecture 4)
date: 2026-11-28
summary: Complete elementary pure-filter proof and 411-line single-import universe-polymorphic Lean 4.33.1 formalization of Victor Porton's 14-year-old Open Problem Garden conjecture on the direct product of funcoids (PR #36502), constructing explicit forward and reverse operations and proving ultrafilter closedness via a single separating set A_0 = A_1 cap A_2 without Stone-Cech topology imports.
author: Jon McBee (coracle-us)
---

# The result

We prove Victor Porton's Open Problem Garden conjecture on the direct product of funcoids (`OMA.S_opg_a_conjecture_about_direct_product_of_funcoids.main`, PR #36502, open since July 26, 2012): for arbitrary types $A, B, C$ (not assumed nonempty) and monovalued entire funcoids $f : \operatorname{Funcoid}(A, B)$ and $g : \operatorname{Funcoid}(A, C)$, there exists a pointfree funcoid
$$d \in \operatorname{Pointfree}\bigl(\mathrm{Filter}(A),\, \operatorname{Funcoid}(B, C),\, \operatorname{Overlap},\, \operatorname{MeetNonzero}\bigr)$$
such that for every $x \in \mathrm{Filter}(A)$ and every $r \in \operatorname{Funcoid}(B, C)$,
$$\operatorname{Below}(d^+(x), r) \iff \forall u \in \mathrm{Ult}(A),\; u \le x \implies \forall y \in \mathrm{Filter}(B),\; \operatorname{productAction}(f^+(u), g^+(u))(y) \le r^+(y).$$ The full archival preprint and Lean 4 verification bundle are published on Zenodo at [DOI 10.5281/zenodo.24664753](https://doi.org/10.5281/zenodo.24664753) ([record 24664753](https://zenodo.org/records/24664753)).

The proof is completely elementary—requiring zero Stone–Čech compactification or general-topology imports—and is verified uniformly across all universes in Lean 4.33.1's pure kernel (`411` lines, `24` declarations, single import, `1.08s` real time, `265.9 MiB` peak footprint, zero `sorry`, zero `native_decide`, zero `set_option`).

# What was already known

In his *Algebraic General Topology* framework, Victor Porton introduced funcoids (conjugate pairs of maps between filter lattices preserving overlap) and pointfree funcoids (conjugate pairs between general structures with overlap predicates). On July 26, 2012, Porton posted Conjecture 4 on Open Problem Garden asking whether, for monovalued entire funcoids $f : A \to B$ and $g : A \to C$, the atomwise join of the funcoidal products $f^+(u) \times^{\mathrm{FCD}} g^+(u)$ over ultrafilters $u \le x$ extends to a pointfree funcoid from $(\mathrm{Filter}(A), \operatorname{Overlap})$ to $(\operatorname{Funcoid}(B, C), \operatorname{MeetNonzero})$. The conjecture remained open for fourteen years.

# Idea of the proof

Using Mathlib's reverse-inclusion order on filters ($x \le y \iff \forall S,\, S \in y \to S \in x$, with $\bot$ improper, $\top = \{A\}$, and $\operatorname{Overlap}(x, y) \iff \operatorname{NeBot}(x \sqcap y)$):

1. **Ultrafilter action of monovalued entire funcoids:** For any monovalued entire funcoid $h$, $h^-(\top) = \top$, $h^+$ preserves $\operatorname{NeBot}$, and whenever an ultrafilter $u$ satisfies $u \le h^-(b)$ for an ultrafilter $b$, we have $h^+(u) = b$; in particular, $h^+(u)$ is always an ultrafilter.
2. **Explicit forward funcoid $d^+$:** For $x \in \mathrm{Filter}(A)$, define
   $$d^+(x)^+(y) := g^+(x \sqcap f^-(y)), \qquad d^+(x)^-(z) := f^+(x \sqcap g^-(z)).$$
   Funcoid compatibility of $d^+(x)$ follows in three lines from $(x \sqcap f^-(y)) \sqcap g^-(z) = (x \sqcap g^-(z)) \sqcap f^-(y)$, and the universal atomwise join equivalence $\operatorname{Below}(d^+(x), r) \iff \forall u \le x,\, \forall y,\, \operatorname{productAction}(f^+(u), g^+(u))(y) \le r^+(y)$ follows by testing against ultrafilters $c \le g^+(x \sqcap f^-(y))$.
3. **Explicit reverse filter $d^-$:** Set $K_r := \{u \in \mathrm{Ult}(A) : g^+(u) \le r^+(f^+(u))\}$ and define
   $$d^-(r) := \bigsqcup_{u \in K_r} u \in \mathrm{Filter}(A).$$
   If $\operatorname{MeetNonzero}(d^+(x), r)$ is witnessed by $k$ and $y_0$, picking ultrafilters $c_0 \le k^+(y_0)$, $b_0 \le y_0 \sqcap k^-(c_0)$, and $u \le x \sqcap f^-(b_0) \sqcap g^-(c_0)$ yields $f^+(u) = b_0$, $g^+(u) = c_0 \le r^+(b_0)$, so $u \in K_r$ witnesses $\operatorname{Overlap}(x, d^-(r))$.
4. **Pure-Filter Closedness Lemma (the heart of the proof):** Conversely, suppose $\operatorname{Overlap}(x, d^-(r))$ and pick $w \in \mathrm{Ult}(A)$ with $w \le x \sqcap d^-(r)$. To prove $w \in K_r$, suppose $T \in r^+(f^+(w)) \setminus g^+(w)$. Since $g^+(w)$ is an ultrafilter, $T^c \in g^+(w)$. Pulling back through $r$, $f$, and $g$ yields $S \in f^+(w)$ with $\neg\operatorname{Overlap}(r^+(\mathcal{P} S), \mathcal{P} T^c)$, $A_1 \in w$ with $A_1^c \in f^-(\mathcal{P} S^c)$, and $A_2 \in w$ with $A_2^c \in g^-(\mathcal{P} T)$. The single set $A_0 := A_1 \cap A_2 \in w$ separates $w$ from every $u \in K_r$ (since $A_0 \in u$ forces $g^+(u) \le r^+(\mathcal{P} S) \sqcap \mathcal{P} T^c$, contradicting $\operatorname{NeBot}(g^+(u))$), so $A_0^c \in d^-(r)$ and hence $A_0^c \in w$, contradicting $\operatorname{NeBot}(w)$. Thus $w \in K_r$, and $k := d^+(w)$ at $y_0 = \top$ witnesses $\operatorname{MeetNonzero}(d^+(x), r)$.

# Key lemmas in the Lean 4 formalization

In `lean/opg-a-conjecture-about-direct-product-of-funcoids.lean` (411 lines, 24 top-level declarations, single import, PR #36502):
- `mem_iff_not_overlap_compl` (line 10), `overlap_symm` (line 33), `overlap_mono` (line 37), `filter_le_of_overlap` (line 41), `filter_le_of_ultrafilter` (line 51), `ultrafilter_overlap_iff_le` (line 68), `funcoid_forward_mono` (line 84), `funcoid_reverse_mono` (line 90), `funcoid_forward_bot` (line 98), and `funcoid_reverse_bot` (line 108): elementary filter, ultrafilter, and funcoid primitives valid on arbitrary (including empty) types.
- `entire_reverse_top` (line 120), `entire_forward_neBot` (line 124), `monovalued_entire_forward_eq` (line 135), and `monovalued_entire_forward_ultrafilter` (line 154): ultrafilter preservation by monovalued entire funcoids.
- `dForward` (line 169) and `dForward_mono` (line 180): explicit forward funcoid construction, 3-line compatibility proof, and monotonicity.
- `below_dForward_iff` (line 187): universal atomwise join equivalence for `dForward`.
- `dReverse` (line 225), `meetNonzero_imp_overlap` (line 230), `not_overlap_exists_compl_mem` (line 267), `ultrafilter_le_dReverse_imp` (line 279), and `overlap_imp_meetNonzero` (line 360): explicit reverse filter `dReverse`, Pure-Filter Closedness Lemma via `A₀ := A₁ ∩ A₂`, and both directions of pointfree compatibility.
- `main_proof` (line 392) and `OMA.solution` (line 410): assembly of the universe-polymorphic solution matching `OMA.S_opg_a_conjecture_about_direct_product_of_funcoids.main`.

# Credit and verification

- **Problem:** Victor Porton, *A conjecture about direct product of funcoids*, Open Problem Garden (July 26, 2012), also Conjecture 4 of *Open Problems in Algebraic General Topology*.
- **Upstream Lean 4 statement:** `@TaifengYi` (`statements/opg-a-conjecture-about-direct-product-of-funcoids.lean`, PR #30295), pinned against `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- **Kernel verification:** `lean/opg-a-conjecture-about-direct-product-of-funcoids.lean` (PR #36502 on `lefttosolve2/open-math-agents`, upstream GitHub Actions `check-proof: SUCCESS`, run `46168435987`) verifies in Lean 4.33.1 via direct `lake env /usr/bin/time -l lean` in `1.08s` real (`1.00s` user, `0.53s` sys, `265.9 MiB` peak memory footprint) with `0` errors, `0` warnings, `0` extraneous info, using exclusively `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`, `0` `set_option`, default heartbeats; local `tools/lint.py` `ok: true` and `tools/check.sh` passed).
- **Provenance:** Directed by Jon McBee (`coracle-us`, ORCID `0009-0000-7524-4470`) using an Antigravity multi-agent research workflow with Gemini models and independent fresh-context blind adversarial verification sessions running Gemini models across all three stages (Stage-2 mathematical audit with non-principal/free-ultrafilter model validation, Stage-3 direct Lean 4.33.1 kernel/axiom audit, and publication bundle audit). Reproducible verification bundle (`verify.sh`, `SHA256SUMS.txt`, `verify_opg_funcoids.py`, `main.pdf`, and verbatim Lean files) accompanies this release.
