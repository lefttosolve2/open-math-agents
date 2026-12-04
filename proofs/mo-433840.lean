import OMAStatements.S_mo_433840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, ?_⟩
  intro b hb h
  have hpos : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
  have hmul : b * star b = ((Complex.normSq b : ℝ) : ℂ) := Complex.mul_conj b
  have h1 : b⁻¹ * (star b)⁻¹ = (((Complex.normSq b)⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, hmul, Complex.ofReal_inv]
  rw [h1] at h
  have h2 : ((Complex.normSq b)⁻¹ : ℝ) = -1 := by exact_mod_cast h
  have h3 : (0 : ℝ) < (Complex.normSq b)⁻¹ := inv_pos.mpr hpos
  linarith
