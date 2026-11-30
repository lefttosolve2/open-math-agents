import Mathlib

/-!
# Positive determinant for the regularized cross-diffusion system

Xiangsheng Xu, *Existence theorem for a partially parabolic cross-diffusion system*,
equations (1.27) and (1.40).
https://arxiv.org/abs/2304.04329

The cutoff bounds both off-diagonal factors of the approximate diffusion matrix.
For positive densities and a regularization parameter in (0, 1), the determinant
has the stated cutoff formula and is strictly positive.
-/

namespace OMA.S_arxiv_2304_04329

def cutoff (bound value : ℝ) : ℝ := min bound (max 0 value)

noncomputable def diffusionMatrix (ε ρ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + ε, cutoff (1 / ε) (Real.sqrt ρ) * cutoff 1 (Real.sqrt (ρ * μ)) / Real.sqrt μ;
    cutoff (1 / ε) (Real.sqrt μ) * cutoff 1 (Real.sqrt (ρ * μ)) / Real.sqrt ρ, 1 + ε]

theorem main : ∀ (ε ρ μ : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 → 0 < ρ → 0 < μ →
    (diffusionMatrix ε ρ μ).det =
      (1 + ε)^2 -
        (cutoff (1 / ε) (Real.sqrt ρ) * cutoff (1 / ε) (Real.sqrt μ) /
          (Real.sqrt ρ * Real.sqrt μ)) * (cutoff 1 (Real.sqrt (ρ * μ)))^2 ∧
    0 < (diffusionMatrix ε ρ μ).det := by
  sorry

end OMA.S_arxiv_2304_04329
