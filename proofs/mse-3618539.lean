import OMAStatements.S_mse_3618539
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3618539.main := by
  intro a₁ a₂ a₃ a₄ h4
  let p : ℝ → ℝ := fun x => x ^ 4 + a₁ * x ^ 3 + a₂ * x ^ 2 + a₃ * x + a₄
  have hc : Continuous p := by
    show Continuous (fun x : ℝ => x ^ 4 + a₁ * x ^ 3 + a₂ * x ^ 2 + a₃ * x + a₄)
    fun_prop
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 + |a₁| + |a₂| + |a₃| + |a₄| := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    linarith [abs_nonneg a₁, abs_nonneg a₂, abs_nonneg a₃, abs_nonneg a₄]
  have hR3 : 0 < R ^ 3 := pow_pos (by linarith) 3
  have hRT : R ^ 4 = R ^ 3 + |a₁| * R ^ 3 + |a₂| * R ^ 3 + |a₃| * R ^ 3 + |a₄| * R ^ 3 := by
    rw [hR]
    ring
  have k2 : |a₂| * R ^ 2 ≤ |a₂| * R ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by norm_num)) (abs_nonneg a₂)
  have hR13 : R ≤ R ^ 3 := by simpa using pow_le_pow_right₀ hR1 (show 1 ≤ 3 by norm_num)
  have k3 : |a₃| * R ≤ |a₃| * R ^ 3 := mul_le_mul_of_nonneg_left hR13 (abs_nonneg a₃)
  have k4 : |a₄| ≤ |a₄| * R ^ 3 := le_mul_of_one_le_right (abs_nonneg a₄) (one_le_pow₀ hR1)
  have big : ∀ x : ℝ, |x| = R → 0 < p x := by
    intro x hx
    have e1 : -(|a₁| * R ^ 3) ≤ a₁ * x ^ 3 := by
      have h := neg_abs_le (a₁ * x ^ 3)
      rwa [abs_mul, abs_pow, hx] at h
    have e2 : -(|a₂| * R ^ 2) ≤ a₂ * x ^ 2 := by
      have h := neg_abs_le (a₂ * x ^ 2)
      rwa [abs_mul, abs_pow, hx] at h
    have e3 : -(|a₃| * R) ≤ a₃ * x := by
      have h := neg_abs_le (a₃ * x)
      rwa [abs_mul, hx] at h
    have e4 : -|a₄| ≤ a₄ := neg_abs_le a₄
    have x4 : x ^ 4 = R ^ 4 := by
      rw [← hx]
      exact (Even.pow_abs ⟨2, rfl⟩ x).symm
    show 0 < x ^ 4 + a₁ * x ^ 3 + a₂ * x ^ 2 + a₃ * x + a₄
    linarith
  have hp0 : p 0 = a₄ := by
    show (0 : ℝ) ^ 4 + a₁ * 0 ^ 3 + a₂ * 0 ^ 2 + a₃ * 0 + a₄ = a₄
    ring
  have hpR : 0 < p R := big R (abs_of_pos (by linarith))
  have hpmR : 0 < p (-R) := big (-R) (by rw [abs_neg]; exact abs_of_pos (by linarith))
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ R) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (p 0) (p R) from ⟨by rw [hp0]; exact h4, hpR⟩)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' (by linarith : -R ≤ (0 : ℝ)) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (p 0) (p (-R)) from ⟨by rw [hp0]; exact h4, hpmR⟩)
  exact ⟨x, y, (hx.2.trans hy.1).ne, hx0, hy0⟩
