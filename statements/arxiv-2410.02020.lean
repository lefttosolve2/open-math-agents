import Mathlib

/-!
# Multisoliton solutions for equivariant wave maps on a $2+1$ dimensional wormhole

Source: https://arxiv.org/abs/2410.02020  (Bizoń, Jendrej, Maliborski)
Credit: @SirMacke

Setting (Sec. 2 of the paper, wormhole `-dt² + dr² + (r²+1) dφ²`, equivariant ansatz `Φ = kφ`,
`x = arsinh r`, a = 1): the wave map equation is
  `cosh² x · u_tt = u_xx - (k²/2) sin(2u)`                                (paper eq. (6)),
with kink `Q(x) = 2 arctan(e^{kx})` (eq. (9)).  As in Sections 3-4 of the paper
("For simplicity ... we set k equal to 2") we take `k = 2`, so `k²/2 = 2` and `Q x = 2 arctan (e^{2x})`.

The N-chains are (eq. (12a), (12b), with `c₀ = 0`):
  `N = 2J`  :  Σ_{j=1}^J (-1)^j [Q(x + c_j) - Q(x - c_j)]
  `N = 2J+1`:  Q(x) + Σ_{j=1}^J (-1)^j [Q(x + c_j) + Q(x - c_j)].
The conjecture: for every `N ≥ 2` there is a (smooth, finite energy) solution `u` which, up to an error
tending to zero (in the energy norm: weighted kinetic part `∫ cosh² x (u_t - ∂_t u_N)²`, gradient part
`∫ (u_x - ∂_x u_N)²`, and `∫ (u - u_N)²`, computed with `lintegral` so that non-integrable means `∞`),
is such a chain with `c_j(t) → ∞`, `c_j(t) - c_{j-1}(t) → ∞`, and with radii `r_j = e^{c_j}` growing in
geometric progression, i.e. (paper (18), (28)) `r_j ~ (A t)^{α_j}` so `c_j(t) / log t → α_j` where
`α_j = j/(J+1)` for `N = 2J+1` and `α_j = (2j-1)/(2J+1)` for `N = 2J`; both are `(2j - [N even])/(N+1)`.
The solution is required for `t ≥ 0` (smooth up to `t = 0`, equation for `t > 0`).
-/

namespace OMA.S_arxiv_2410_02020

/-- The kink `Q(x) = 2 arctan (e^{kx})` for `k = 2`. -/
noncomputable def Q (x : ℝ) : ℝ := 2 * Real.arctan (Real.exp (2 * x))

/-- The `N`-chain of alternating kinks/antikinks with positions `c j t` (`j = 1, …, ⌊N/2⌋`). -/
noncomputable def chain (N : ℕ) (c : ℕ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if N % 2 = 0 then
    ∑ j ∈ Finset.Icc 1 (N / 2), (-1 : ℝ) ^ j * (Q (x + c j t) - Q (x - c j t))
  else
    Q x + ∑ j ∈ Finset.Icc 1 (N / 2), (-1 : ℝ) ^ j * (Q (x + c j t) + Q (x - c j t))

/-- Partial derivative in `t`. -/
noncomputable def pt (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s => f s x) t

/-- Partial derivative in `x`. -/
noncomputable def px (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun y => f t y) x

/-- The conjectured exponent `α_j = (2j - [N even]) / (N+1)`. -/
noncomputable def alpha (N j : ℕ) : ℝ :=
  (2 * (j : ℝ) - (if N % 2 = 0 then 1 else 0)) / ((N : ℝ) + 1)

open Filter Topology in
theorem main : ∀ N : ℕ, 2 ≤ N → ∃ (u : ℝ → ℝ → ℝ) (c : ℕ → ℝ → ℝ),
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ∧
    (∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Real.cosh x ^ 2 * pt (pt u) t x = px (px u) t x - 2 * Real.sin (2 * u t x)) ∧
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (c j)) ∧ (∀ t, c 0 t = 0) ∧
    (∀ j ∈ Finset.Icc 1 (N / 2),
      Tendsto (c j) atTop atTop ∧
      Tendsto (fun t => c j t - c (j - 1) t) atTop atTop ∧
      Tendsto (fun t => c j t / Real.log t) atTop (𝓝 (alpha N j))) ∧
    Tendsto (fun t : ℝ => ∫⁻ x : ℝ, ENNReal.ofReal
      (Real.cosh x ^ 2 * (pt u t x - pt (chain N c) t x) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => ∫⁻ x : ℝ, ENNReal.ofReal
      ((px u t x - px (chain N c) t x) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => ∫⁻ x : ℝ, ENNReal.ofReal
      ((u t x - chain N c t x) ^ 2)) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2410_02020
