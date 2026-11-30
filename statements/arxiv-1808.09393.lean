import Mathlib

/-!
# Explicit time factor for the crystal surface model

Xiangsheng Xu, *Special solutions to a fourth-order nonlinear parabolic equation
in non-divergence form*, the positive solution (2.10) of (2.5).
https://arxiv.org/abs/1808.09393

The separation ansatz leads to an autonomous quintic decay equation.
Its explicit positive time factor attains the given positive initial
amplitude and satisfies the equation for every positive time.
-/

namespace OMA.S_arxiv_1808_09393

noncomputable def timeFactor (a lam t : ℝ) : ℝ :=
  (a⁻¹ ^ (4 : ℕ) + 4 * lam * t) ^ (-(1 / 4) : ℝ)

theorem main :
    ∀ (a lam : ℝ), 0 < a → 0 < lam →
    timeFactor a lam 0 = a ∧
      ∀ t > 0, 0 < timeFactor a lam t ∧
        HasDerivAt (timeFactor a lam) (-lam * (timeFactor a lam t) ^ (5 : ℕ)) t := by
  sorry

end OMA.S_arxiv_1808_09393
