import OMAStatements.S_mo_286515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · have hcont : Continuous (fun x : ℝ => x ^ (k + 3) - 2 * x ^ (k + 2) + x - 1) := by
      fun_prop
    have h1 : (fun x : ℝ => x ^ (k + 3) - 2 * x ^ (k + 2) + x - 1) 1 < 0 := by
      norm_num
    have h2 : 0 < (fun x : ℝ => x ^ (k + 3) - 2 * x ^ (k + 2) + x - 1) 2 := by
      have h : (2 : ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
      simp only
      linarith
    obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ :=
      intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn ⟨h1, h2⟩
    exact ⟨x, hx1, hx2, hx⟩
  · have hcont : Continuous
        (fun x : ℝ => x ^ (k + 4) - 2 * x ^ (k + 3) + x ^ (k + 2) - 1) := by
      fun_prop
    have h1 : (fun x : ℝ => x ^ (k + 4) - 2 * x ^ (k + 3) + x ^ (k + 2) - 1) 1 < 0 := by
      norm_num
    have h2 : 0 < (fun x : ℝ => x ^ (k + 4) - 2 * x ^ (k + 3) + x ^ (k + 2) - 1) 2 := by
      have h : (2 : ℝ) ^ (k + 4) = 2 * 2 ^ (k + 3) := by ring
      have h' : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
      have hp : (0 : ℝ) < 2 ^ k := by positivity
      have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      simp only
      linarith
    obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ :=
      intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn ⟨h1, h2⟩
    exact ⟨x, hx1, hx2, hx⟩
