import OMAStatements.S_mo_433840
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, ?_⟩
  intro b hb h
  have h' : (b * star b)⁻¹ = -1 := by rw [mul_inv]; exact h
  have h2 : b * star b = -1 := by
    rw [← inv_inv (b * star b), h']
    norm_num
  have h3 : b * star b = ((Complex.normSq b : ℝ) : ℂ) := Complex.mul_conj b
  rw [h3] at h2
  have h4 : (Complex.normSq b : ℝ) = -1 := by exact_mod_cast h2
  linarith [Complex.normSq_nonneg b]
