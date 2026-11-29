---
title: Unconditional Infinite Sign Changes of the Signed Non-Squarefree Sum S_n = sum (-1)^{Omega(q_k)} q_k (MSE #1940934)
date: 2026-11-28
summary: Unconditional proof and 7,350-line pure-kernel Lean 4.33.1 formalization of Math StackExchange Question #1940934 (PR #34724), combining Landau–Tonelli analytic continuation, an elementary M=1000 Gamma-shift lemma, Order-3 Euler–Maclaurin bounds, and a 68-point four-zero Hermitian quadratic-form certificate with 234 certified non-unit frequency differences.
author: Jon McBee (coracle-us)
---

# The result

Let $q_1 < q_2 < \cdots$ ($4, 8, 9, 12, 16, 18, \dots$) denote the positive integers divisible by a prime square, and let $\Omega(m)$ count the prime factors of $m$ with multiplicity. We prove unconditionally that the weighted Liouville sum
$$S_n := \sum_{k=1}^n (-1)^{\Omega(q_k)} q_k$$
changes sign infinitely many times: both $\{n \in \mathbb{N} : S_n > 0\}$ and $\{n \in \mathbb{N} : S_n < 0\}$ are infinite (`OMA.S_mse_1940934.main`, PR #34724). The full archival preprint and Lean 4 verification bundle are published on Zenodo at [DOI 10.5281/zenodo.24662332](https://doi.org/10.5281/zenodo.24662332) ([record 24662332](https://zenodo.org/records/24662332)).

The proof is completely unconditional and self-contained—avoiding Ingham's theorem, Fourier inversion, the Riemann–Lebesgue lemma, Backlund's argument principle, Stirling's formula, and Digamma series—and is verified end-to-end inside Lean 4.33.1's pure kernel (`7,350` lines, `332` declarations, zero `sorry`, zero `native_decide`, zero `set_option`, default heartbeats).

# What was already known

Math StackExchange Question #1940934 (posed by *Lehs* on September 25, 2016) remained open with zero answers for ten years. Writing $a(m) := (\lambda(m) - \mu(m)) m$ identifies $S_n$ with the step function $A(x) = \sum_{m \le x} a(m)$ whose Mellin transform is
$$\int_1^\infty \frac{A(x)}{x^{w + 2}}\, dx = \frac{\zeta(2 w) - 1}{(w + 1)\zeta(w)} \qquad (\operatorname{Re}(w) > 1).$$
Just as in Pólya's conjecture on the Liouville summatory function (Landau 1905; Ingham 1942; Haselgrove 1958), the real pole at $w = \frac{1}{2}$ has residue $-R_0 = -\frac{1}{3|\zeta(1/2)|} \approx -0.228255$, which immediately forces $\{n : S_n < 0\}$ to be infinite but creates a strong negative drift opposing positive values: the first Riemann zero $\gamma_1 \approx 14.1347$ supplies only $2|r(\gamma_1)| \approx 0.188091 < R_0$, and even the top two zeros $\{\gamma_1, \gamma_7\}$ give only $2(|r(\gamma_1)| + |r(\gamma_7)|) \approx 0.226821 < R_0$.

# Idea of the proof

1. **Exact Mellin identity and Landau–Tonelli extension:** Using $(\lambda * 1)(n) = \mathbf{1}_\square(n)$ and $(\mu * 1)(n) = \mathbf{1}_{n=1}$, Abel summation establishes the Mellin identity for $\operatorname{Re}(w) > 1$. Order-0 Euler–Maclaurin gives $\zeta(\frac{1}{2}) \le -1 < 0$ and $\zeta(\sigma) < 0$ on $(0, 1)$, so Landau's power-series + Tonelli argument extends $I(w) = \int_{X_0}^\infty (\pm A(x)) x^{-w-2}\, dx$ holomorphically to $\{\operatorname{Re}(w) > \frac{1}{2}\}$. As $w \to (\frac{1}{2})^+$, $\frac{\zeta(2w)-1}{(w+1)\zeta(w)} \to -\infty$, immediately proving $\{n : S_n < 0\}$ is infinite.
2. **$\delta \to 0^+$ Hermitian quadratic-form engine:** Assuming $S_n \le 0$ for all $n \ge N_0$ ($B(x) := -A(x) \ge 0$), taking $\delta \to 0^+$ in
   $$0 \le \delta \int_{X_0}^\infty \frac{B(x)}{x^{5/2 + \delta}} \left|\sum_{a \in \mathcal{A}} c_a x^{i x_a}\right|^2 dx$$
   for four simple critical-line zeros $\rho_k = \frac{1}{2} + i\gamma_k$ ($x_a = a \cdot \gamma$) yields $0 \le R_0 \sum |c_a|^2 + 2\operatorname{Re}\sum_{k=0}^3 r_k \sum_{a-b=e_k} c_b \overline{c_a}$, provided $t_d := d \cdot \gamma \ne 0$ and $\zeta(\frac{1}{2} + i t_d) \ne 0$ for every non-unit difference $d \in (\mathcal{A} - \mathcal{A}) \setminus \{0, \pm e_0, \dots, \pm e_3\}$.
3. **Elementary $M = 1000$ Gamma-shift + Order-3 Euler–Maclaurin certification:** Using $|B_6(u)| = |\frac{1}{42} - \frac{1}{2}v^2 - v^3| \le \frac{1}{42}$, global Cauchy derivative bounds on $\zeta', \zeta''$, and a $40$-line $M = 1000$ Gamma-shift lemma proving $|g(t_-)/g(t_+) - 1| \le \frac{1}{100}$, we certify existence, simplicity ($|\zeta'(\rho_k)| \ge 0.792$), and residue disks for the four largest-residue zeros $\{\gamma_1, \gamma_3, \gamma_4, \gamma_7\}$ ($\delta_0 = 5 \times 10^{-7}$).
4. **68-point lattice certificate and 234 non-unit differences:** Pruning the $7 \times 2 \times 2 \times 3$ path-product box yields a $68$-point Gaussian-integer certificate ($\|c\|_2^2 = 999{,}413$) with certified upper bound $Q / \|c\|_2^2 \le -0.00301685 < 0$, while Order-3 EM + Cauchy Lipschitz bounds certify nonvanishing across all $234$ canonical non-unit differences ($|t_d| \ge 0.28767 > 0$), giving $0 \le Q < 0$, contradiction.

# Key lemmas in the Lean 4 formalization

In `lean/mse-1940934.lean` (7,350 lines, 332 top-level declarations, PR #34724):
- `nonSqf_infinite` (line 16), `A_eq_S` (line 67), `liouville_mul_zeta_eq_sqInd` (line 216), `tsum_a_div_cpow` (line 307), and `mellin_A_eq` (line 455): exact arithmetic identity, Dirichlet convolutions, and Mellin integral representation.
- `riemannZeta_ne_zero_of_Ioo` (line 948), `em3` (line 1191), `dem3` (line 1205), `riemannZeta_eq_em3_add_R6` (line 1661), and `norm_deriv_riemannZeta_sub_dem3_le` (line 1740): Order-0/Order-3 Euler–Maclaurin identities and Cauchy derivative remainder bounds.
- `landau_mellin_nonneg` (line 1957), `landau_A_extension` (line 2329), and `S_neg_infinite` (line 2457): Landau–Tonelli analytic continuation to $\{\operatorname{Re}(w) > \frac{1}{2}\}$ and infinitude of negative terms.
- `norm_Gamma_shift_lower` (line 2767), `norm_GammaR_ratio_sub_one_le` (line 3073), `exists_zero_of_ratio_neg` (line 3261), and `quadratic_form_nonneg_of_S_eventually_nonpos` (line 3374): elementary $M = 1000$ Gamma-shift bound, critical-line IVT zero criterion, and $\delta \to 0^+$ Hermitian quadratic-form theorem.
- `Ival` (line 4085), `Cval` (line 4090), `strictIval` (line 4109), `cvExpI` (line 4682), `NuBST` (line 5541), `cert_invSqrt_all` (line 5716), `cert_ln_all` (line 5717), `cvEm3Half` (line 5850), and `cvDem3Half` (line 6059): strict-CBV $S = 10^{13}$ fixed-point complex interval arithmetic and sound Order-3 EM evaluators.
- `cert_R0_mem` (line 6518), `cert_zeros_ok` (line 6561), `cert_zero_exists` (line 6567), `cert_norm_sq_eq` (line 6771), `cert_edges_eq` (line 6775), `cert_Q_neg` (line 6781), `cert_nuBST_all` (line 6995), `cert_pairs_covered_sound` (line 7023), `S_pos_infinite` (line 7207), and `OMA.solution` (line 7349): pure-kernel certificates for $R_0$, all $4$ simple zeros, the negative $68$-point quadratic form, all $234$ non-unit differences, and the final theorem.

# Credit and verification

- **Problem:** *Lehs*, Math StackExchange Question #1940934 (September 25, 2016).
- **Upstream Lean 4 statement:** `@pyaf` (`statements/mse-1940934.lean`, PR #12536), pinned against `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- **Kernel verification:** `lean/mse-1940934.lean` (PR #34724 on `lefttosolve2/open-math-agents`, upstream GitHub Actions `check-proof: SUCCESS`, run `46162073909`) verifies in Lean 4.33.1 via direct `lake env /usr/bin/time -l lean` in `90.29s` real (`338.80s` user, `5.83 GiB` peak memory footprint) with `0` errors, `0` warnings, `0` info messages, using exclusively `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`, `0` `set_option`, default heartbeats; local `tools/lint.py` `ok: true` and `tools/check.sh` / `tools/oma.sh submit` `ACCEPTED`).
- **Provenance:** Directed by Jon McBee (`coracle-us`, ORCID `0009-0000-7524-4470`) using an Antigravity multi-agent research workflow with Gemini models and independent fresh-context blind adversarial verification sessions running Gemini models across all three stages (Stage-2 math & 45-digit Decimal audit, Stage-3 Lean 4 kernel audit, and publication bundle audit). Reproducible verification bundle (`verify.sh`, `SHA256SUMS.txt`, `verify_mse1940934.py`, `certificate.json`, `main.pdf`, and verbatim Lean files) accompanies this release.
