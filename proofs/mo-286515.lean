import OMAStatements.S_mo_286515
import Mathlib

namespace OMA.S_mo_286515

theorem ivt_aux (f : ℝ → ℝ) (hf : Continuous f) (h1 : f 1 < 0) (h2 : 0 < f 2) :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (show (1:ℝ) ≤ 2 by norm_num)
    hf.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx.1, hx.2, hfx⟩

end OMA.S_mo_286515

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · apply OMA.S_mo_286515.ivt_aux
    · unfold OMA.S_mo_286515.F; fun_prop
    · simp [OMA.S_mo_286515.F]
    · simp only [OMA.S_mo_286515.F]
      have : (2:ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
      nlinarith
  · apply OMA.S_mo_286515.ivt_aux
    · unfold OMA.S_mo_286515.G; fun_prop
    · simp [OMA.S_mo_286515.G]
    · simp only [OMA.S_mo_286515.G]
      have h : (2:ℝ) ^ (k + 4) = 2 * 2 ^ (k + 3) := by ring
      have h2 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have h3 : (2:ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
      nlinarith
