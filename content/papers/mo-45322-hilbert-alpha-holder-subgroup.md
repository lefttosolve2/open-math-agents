---
title: Closed alpha-Holder Connected Additive Subgroups of Hilbert Space Without Higher Holder Regularity (MathOverflow #45322)
date: 2026-12-01
summary: Affirmative resolution and 4,071-line Lean 4.33.1 proof of Pietro Majer's 16-year-old MathOverflow Question #45322 (merged PR #38277), realizing fractional Sobolev integer subgroups H^{1/2-alpha}([0,1], Z) as closed alpha-Holder connected additive subgroups of l^2(N, R) admitting no beta-Holder paths for any beta > alpha.
author: Jon McBee (coracle-us)
---

# The result

We prove MathOverflow Question #45322 (`OMA.S_mo_45322.main`, merged PR #38277), open since November 8, 2010: for every $\alpha \in (0, 1/2)$, the separable real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ contains a closed additive subgroup $G$ that is $\alpha$-Hölder path-connected yet **not** $\beta$-Hölder path-connected for any $\beta > \alpha$. The full archival preprint and Lean 4 verification bundle are published on Zenodo at [DOI 10.5281/zenodo.24727909](https://doi.org/10.5281/zenodo.24727909) ([record 24727909](https://zenodo.org/records/24727909)).

The entire proof is self-contained—avoiding Hardy inequalities, Fourier analysis, Besov spaces, and classical Sobolev embeddings—and is kernel-verified in `4,071` lines (`174` declarations) of Lean 4.33.1 on exclusively `[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `native_decide`, and zero `set_option`.

# Background

Every closed connected additive subgroup of $\mathbb{R}^n$ is a linear subspace, but in infinite dimensions $L^2([0, 1], \mathbb{Z}) \le L^2([0, 1], \mathbb{R})$ is a closed non-linear subgroup that is $1/2$-Hölder path-connected via reparameterized horizontal sweeps $\phi \mathbf{1}_{[0, t]}$. As Pietro Majer noted in his November 8, 2010 MathOverflow post, the exponent $1/2$ is critical: any closed additive subgroup of a real Hilbert space connected by $\alpha$-Hölder paths with $\alpha > 1/2$ must be a linear subspace. Majer asked whether every subcritical exponent $0 < \alpha < 1/2$ occurs sharply as the supremum Hölder regularity of a closed additive subgroup.

# Idea of the proof

Fix $0 < \alpha < 1/2$ and set $s := \frac{1}{2} - \alpha \in (0, \frac{1}{2})$, so $1 - 2s = 2\alpha \in (0, 1)$.

1. **Graph realization of $H^s([0, 1])$:** Define $H$ as the closed subspace of $L^2([0, 1], \lambda_I) \times_2 L^2([0, 1]^2, \mu_2)$ (where $d\mu_2(x, y) = |x - y|^{-(1+2s)}\,dx\,dy$) cut out by $F(x, y) = f(x) - f(y)$ a.e. Subinterval indicators show $\dim_{\mathbb{R}} H = \infty$, while $\sigma$-finiteness of $\mu_2$ gives separability and completeness, yielding a linear isometric equivalence $e : H \simeq_{\mathrm{li}} \ell^2(\mathbb{N}, \mathbb{R})$. Let $G_H := \{(f, F) \in H : f(x) \in \mathbb{Z}\text{ a.e.}\}$ and $G := e(G_H)$.
2. **No $\beta$-Hölder paths for $\beta > \alpha$:** An elementary 4-line 1D fractional isoperimetric bound shows $\int_{I \setminus A} |x - y|^{-(1+2s)}\,dy \ge 2^{-(1+2s)}\delta^{-2s}$ whenever $0 < \delta = \lambda_I(A) \le 1/4$. For any $g = (f, F) \in G_H$ with $\|g\|_H \le 1/4$, this yields $\|f\|_{L^1(I)} \le 2^{s/\alpha}\|g\|_H^{1/\alpha}$. Subdividing any hypothetical $\beta$-Hölder path from $0$ to $(\mathbf{1}_I, 0)$ into $m$ equal subintervals gives $1 \le 2^{s/\alpha} C^{1/\alpha} m^{1 - \beta/\alpha} \to 0$, contradiction.
3. **Dyadic integer layers and Young telescoping:** Decompose any $g = (f, F) \in G_H$ into $1$-Lipschitz bounded integer layers $h_r = \phi_r \circ f$ supported on $E_r = \{|f| > M_r\}$ ($M_0 = 0$, $M_r = 2^{r-1}$). The layers satisfy $\sum_r [h_r]_{H^s}^2 \le [g]_{H^s}^2$ and the sharp pointwise reverse quadratic bound $\bigl(\sum_{r=a}^b |\phi_r(y_2) - \phi_r(y_1)|\bigr)^2 \le 10 \sum_{r=a}^b |\phi_r(y_2) - \phi_r(y_1)|^2$. Applying the same 4-line isoperimetric bound plus Young's inequality ($p = \frac{1}{2\alpha}$, $q = \frac{1}{2s}$) proves $\sum_{r=0}^\infty 2^{r/\alpha}\lambda_I(E_r) < \infty$.
4. **Monotone rearrangement and concatenated sweeps:** An elementary rearrangement bound $\int_A (x - a)^{-2s}\,dx \le \frac{\lambda_I(A)^{2\alpha}}{2\alpha}$ controls every truncated layer $h_r \cdot \mathbf{1}_{[a, b]}$. Reparameterizing each layer sweep $h_r \cdot \mathbf{1}_{[0, \tau_r(u)]}$ by $F_r(x) = \int_0^x (\rho_r(t) + 2^{r/\alpha}\mathbf{1}_{E_r}(t))\,dt$ yields uniform $\alpha$-Hölder paths of finite total length $L = \sum_r L_r < \infty$, whose concatenation connects $0$ to $g$ inside $G_H$.

# Key declarations in the Lean 4 formalization

In `lean/mo-45322.lean` (`4,071` lines, `174` declarations, merged PR #38277):
- `Iset` (line 11), `Ks` (line 19), `μ₂` (line 22), `μ₂_absolutelyContinuous_μΩ` (line 154), and `μΩ_absolutelyContinuous_μ₂` (line 157): $\sigma$-finiteness and null-set equivalence of $\mu_2$ and $\lambda_\Omega$.
- `Hsub` (line 386), `Hsub_norm_sq_eq` (line 478), and `exists_equiv_hilbert` (line 835): complete separable infinite-dimensional Hilbert space $H^s([0, 1])$ and linear isometric equivalence to `OMA.S_mo_45322.Hilbert`.
- `Gsub` (line 893), `isClosed_Gsub` (line 915), and `transfer_holderConnected` (line 931): closed integer-valued subgroup and isometric transfer.
- `isoperimetric_1d` (line 997), `l1_le_of_small_norm` (line 1066), and `not_holderConnectedH_of_gt` (line 1303): 1D fractional isoperimetric bound and impossibility of $\beta$-Hölder connectedness for $\beta > \alpha$.
- Section 5 (lines 1457–2676): dyadic integer layers, reverse quadratic bound, and Young-telescoped level-set summability.
- `Fcum` (line 3410), `Fcum_tau_eq` (line 3493), `holderConnectedH_Gsub` (line 3991), `main_proof` (line 4045), and `OMA.solution` (line 4071): rearrangement bound, concatenated horizontal sweeps, and final theorem.

# Credit and verification

- **Problem:** Pietro Majer, MathOverflow Question #45322 (*Closed connected additive subgroups of the Hilbert space*, November 8, 2010).
- **Upstream Lean 4 statement:** `statements/mo-45322.lean` (`OMA.S_mo_45322.main`), pinned against `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- **Kernel verification:** Merged as PR #38277 on `lefttosolve2/open-math-agents` (`4,071` lines, `174` declarations, axioms exclusively `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero `set_option`).
- **Provenance:** Directed by Jon McBee (`coracle-us`, ORCID `0009-0000-7524-4470`) using an Antigravity multi-agent research workflow with Gemini models and independent fresh-context blind adversarial verification sessions running Gemini models.
