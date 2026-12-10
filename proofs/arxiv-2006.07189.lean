import OMAStatements.S_arxiv_2006_07189
import Mathlib

lemma OMA.S2006.jordan (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : u ≤ Real.sin (Real.pi / 2 * u) := by
  have hpi := Real.pi_pos
  have := Real.mul_le_sin (x := Real.pi / 2 * u) (by positivity) (by nlinarith)
  have e : 2 / Real.pi * (Real.pi / 2 * u) = u := by field_simp
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_07189.main := by
  intro x₁ x₂ h₁ h₁₂ h₂ D
  have hpi := Real.pi_pos
  have hcos : Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂) =
      2 * Real.sin (Real.pi / 2 * (x₁ + x₂)) * Real.sin (Real.pi / 2 * (x₂ - x₁)) := by
    rw [Real.cos_sub_cos]
    have e1 : (Real.pi * x₁ + Real.pi * x₂) / 2 = Real.pi / 2 * (x₁ + x₂) := by ring
    have e2 : (Real.pi * x₁ - Real.pi * x₂) / 2 = -(Real.pi / 2 * (x₂ - x₁)) := by ring
    rw [e1, e2, Real.sin_neg]; ring
  have hd := OMA.S2006.jordan (x₂ - x₁) (by linarith) (by linarith)
  have hsq : 0 < Real.sqrt 2 := by positivity
  have hD : D = Real.sqrt 2 / Real.pi ^ 2 *
      (2 * Real.sin (Real.pi / 2 * (x₁ + x₂)) * Real.sin (Real.pi / 2 * (x₂ - x₁))) := by
    show Real.sqrt 2 / Real.pi ^ 2 * (Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂)) = _
    rw [hcos]
  have hc : 0 < Real.sqrt 2 / Real.pi ^ 2 := by positivity
  constructor
  · intro hs
    have hs' := OMA.S2006.jordan (x₁ + x₂) (by linarith) hs
    rw [hD]
    have h3 : (x₂ - x₁) * (x₁ + x₂) ≤
        Real.sin (Real.pi / 2 * (x₁ + x₂)) * Real.sin (Real.pi / 2 * (x₂ - x₁)) := by
      have := mul_le_mul hd hs' (by linarith) (by linarith)
      linarith
    have h4 : Real.sqrt 2 / (8 * Real.pi ^ 2) = Real.sqrt 2 / Real.pi ^ 2 / 8 := by
      field_simp
    rw [h4]
    have h5 : 0 ≤ (x₂ - x₁) * (x₁ + x₂) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · intro hs
    have hs' := OMA.S2006.jordan (2 - (x₁ + x₂)) (by linarith) (by linarith)
    have hsin : Real.sin (Real.pi / 2 * (x₁ + x₂)) = Real.sin (Real.pi / 2 * (2 - (x₁ + x₂))) := by
      rw [show Real.pi / 2 * (2 - (x₁ + x₂)) = Real.pi - Real.pi / 2 * (x₁ + x₂) by ring,
        Real.sin_pi_sub]
    rw [hD, hsin]
    have h3 : (x₂ - x₁) * (2 - (x₁ + x₂)) ≤
        Real.sin (Real.pi / 2 * (2 - (x₁ + x₂))) * Real.sin (Real.pi / 2 * (x₂ - x₁)) := by
      have := mul_le_mul hd hs' (by linarith) (by linarith)
      linarith
    have h4 : Real.sqrt 2 / (2 * Real.pi ^ 2) = Real.sqrt 2 / Real.pi ^ 2 / 2 := by
      field_simp
    rw [h4]
    have h5 : 0 ≤ (x₂ - x₁) * (2 - (x₁ + x₂)) := mul_nonneg (by linarith) (by linarith)
    nlinarith
