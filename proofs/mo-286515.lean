import OMAStatements.S_mo_286515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · have hc : ContinuousOn (OMA.S_mo_286515.F k) (Set.Icc 1 2) := by
      unfold OMA.S_mo_286515.F
      fun_prop
    have h1 : OMA.S_mo_286515.F k 1 = -1 := by
      norm_num [OMA.S_mo_286515.F]
    have h2 : OMA.S_mo_286515.F k 2 = 1 := by
      simp only [OMA.S_mo_286515.F]
      rw [pow_succ (2 : ℝ) (k + 2)]
      ring
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc
      (show (0 : ℝ) ∈ Set.Ioo (OMA.S_mo_286515.F k 1) (OMA.S_mo_286515.F k 2) by
        rw [h1, h2]; norm_num)
    exact ⟨x, hx.1, hx.2, hx0⟩
  · have hc : ContinuousOn (OMA.S_mo_286515.G k) (Set.Icc 1 2) := by
      unfold OMA.S_mo_286515.G
      fun_prop
    have h1 : OMA.S_mo_286515.G k 1 = -1 := by
      norm_num [OMA.S_mo_286515.G]
    have h2 : 0 < OMA.S_mo_286515.G k 2 := by
      simp only [OMA.S_mo_286515.G]
      have e : (2 : ℝ) ^ (k + 4) - 2 * 2 ^ (k + 3) + 2 ^ (k + 2) - 1 = 2 ^ (k + 2) - 1 := by
        ring
      rw [e]
      have : (4 : ℝ) ≤ 2 ^ (k + 2) := by
        rw [pow_add]
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc
      (show (0 : ℝ) ∈ Set.Ioo (OMA.S_mo_286515.G k 1) (OMA.S_mo_286515.G k 2) by
        rw [h1]; exact ⟨by norm_num, h2⟩)
    exact ⟨x, hx.1, hx.2, hx0⟩
