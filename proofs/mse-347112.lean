import OMAStatements.S_mse_347112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_347112.main := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.pi / 7 := ⟨_, rfl⟩
  rw [show 2 * Real.pi / 7 = 2 * θ by rw [hθ]; ring, show 3 * Real.pi / 7 = 3 * θ by rw [hθ]; ring,
    show Real.pi / 7 = θ from hθ.symm]
  have e1 : 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) := (Real.sin_two_mul θ).symm
  have e2 : 2 * Real.sin θ * Real.cos (2 * θ) = Real.sin (3 * θ) - Real.sin θ := by
    have a1 := Real.sin_add (2 * θ) θ
    have a2 := Real.sin_sub (2 * θ) θ
    rw [show 2 * θ + θ = 3 * θ by ring] at a1
    rw [show 2 * θ - θ = θ by ring] at a2
    linear_combination a2 - a1
  have e3 : 2 * Real.sin θ * Real.cos (3 * θ) = Real.sin (4 * θ) - Real.sin (2 * θ) := by
    have a1 := Real.sin_add (3 * θ) θ
    have a2 := Real.sin_sub (3 * θ) θ
    rw [show 3 * θ + θ = 4 * θ by ring] at a1
    rw [show 3 * θ - θ = 2 * θ by ring] at a2
    linear_combination a2 - a1
  have e4 : Real.sin (4 * θ) = Real.sin (3 * θ) := by
    rw [show 4 * θ = Real.pi - 3 * θ by rw [hθ]; ring, Real.sin_pi_sub]
  have hs : 0 < Real.sin θ := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hθ]; positivity
    · rw [hθ]; linarith [Real.pi_pos]
  have hk : 2 * Real.sin θ * (Real.cos θ - Real.cos (2 * θ) + Real.cos (3 * θ)) = 2 * Real.sin θ * (1 / 2) := by
    linear_combination e1 - e2 + e3 + e4
  exact mul_left_cancel₀ (mul_pos two_pos hs).ne' hk
