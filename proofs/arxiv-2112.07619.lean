import OMAStatements.S_arxiv_2112_07619
import Mathlib

open Polynomial OMA.S_arxiv_2112_07619 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_07619.main := by
  have hr0 : (0:ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr2 : 2 < Real.sqrt 5 := by nlinarith
  have hr3 : Real.sqrt 5 < 3 := by nlinarith
  have hphi : φ = (1 + Real.sqrt 5) / 2 := rfl
  have hphi1 : 1 < φ := by rw [hphi]; linarith
  have hphi2 : φ ^ 2 = φ + 1 := by rw [hphi]; nlinarith
  have hs0 : (0:ℝ) ≤ Real.sqrt φ := Real.sqrt_nonneg _
  have hs : Real.sqrt φ ^ 2 = φ := Real.sq_sqrt (by linarith)
  have hlam : lam = φ + Real.sqrt φ := rfl
  have hquad : lam ^ 2 - 2 * φ * lam + 1 = 0 := by rw [hlam]; nlinarith
  have hlam1 : 1 < lam := by rw [hlam]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix, Matrix.charmatrix_apply, A, Fin.succAbove]
    ring
  · have hfac : lam ^ 4 - 2 * lam ^ 3 - 2 * lam ^ 2 - 2 * lam + 1
        = (lam ^ 2 - 2 * φ * lam + 1) * (lam ^ 2 - (2 - 2 * φ) * lam + 1) := by
      linear_combination (4 * lam ^ 2) * hphi2
    rw [hfac, hquad, zero_mul]
  · intro z hz
    have hphiC : ((φ:ℂ)) ^ 2 = (φ:ℂ) + 1 := by exact_mod_cast hphi2
    have hsC : ((Real.sqrt φ : ℂ)) ^ 2 = (φ:ℂ) := by exact_mod_cast hs
    have hfac : z ^ 4 - 2 * z ^ 3 - 2 * z ^ 2 - 2 * z + 1
        = (z ^ 2 - 2 * (φ:ℂ) * z + 1) * (z ^ 2 - ((2 - 2 * φ : ℝ) : ℂ) * z + 1) := by
      push_cast
      linear_combination (4 * z ^ 2) * hphiC
    rw [hfac] at hz
    rcases mul_eq_zero.mp hz with h | h
    · have h2 : (z - ((φ + Real.sqrt φ : ℝ) : ℂ)) * (z - ((φ - Real.sqrt φ : ℝ) : ℂ)) = 0 := by
        push_cast
        linear_combination h + hphiC - hsC
      rcases mul_eq_zero.mp h2 with h3 | h3
      · rw [sub_eq_zero.mp h3, Complex.norm_real, Real.norm_eq_abs, ← hlam]
        exact le_of_eq (abs_of_pos (by linarith))
      · rw [sub_eq_zero.mp h3, Complex.norm_real, Real.norm_eq_abs, hlam]
        rw [abs_le]; constructor <;> nlinarith
    · set b : ℝ := 2 - 2 * φ with hb
      have hb1 : -2 < b := by rw [hb, hphi]; linarith
      have hb2 : b < 0 := by rw [hb]; linarith
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp [pow_two] at hre him
      have hn : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      have hy : z.im * (2 * z.re - b) = 0 := by linarith
      rcases mul_eq_zero.mp hy with hy | hy
      · rw [hy] at hre
        have hq : z.re * z.re - b * z.re + 1 = 0 := by linarith
        exfalso
        nlinarith [sq_nonneg (2 * z.re - b), mul_pos (by linarith : (0:ℝ) < b + 2) (by linarith : (0:ℝ) < -b)]
      · have h1 : ‖z‖ ^ 2 = 1 := by
          rw [hn]; linear_combination (-1) * hre + z.re * hy
        have h2 : ‖z‖ = 1 := by
          have h0 := norm_nonneg z
          nlinarith
        rw [h2]; exact le_of_lt hlam1
