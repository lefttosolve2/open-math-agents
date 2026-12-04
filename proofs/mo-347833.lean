import OMAStatements.S_mo_347833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347833.main := by
  intro ε hε0 hε1 φ₁ φ₂ K hsum h1 h2 hlip
  have hneg : -ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpos : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hφ₂ : φ₂ (-ε) = 0 := h2 (-ε) hneg (le_refl _)
  have hφ₁_neg : φ₁ (-ε) = 1 := by linarith [hsum (-ε) hneg, hφ₂]
  have hφ₁_pos : φ₁ ε = 0 := h1 ε hpos (le_refl _)
  have hdist : dist (φ₁ (-ε)) (φ₁ ε) ≤ (K : ℝ) * dist (-ε) ε :=
    hlip.dist_le_mul (-ε) hneg ε hpos
  rw [hφ₁_neg, hφ₁_pos, Real.dist_eq, Real.dist_eq] at hdist
  have hlhs : |(1 : ℝ) - 0| = 1 := by norm_num
  have hrhs : |-ε - ε| = 2 * ε := by
    rw [show (-ε - ε : ℝ) = -(2 * ε) by ring, abs_neg, abs_of_pos (by linarith)]
  rw [hlhs, hrhs] at hdist
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ε)]
  exact hdist
