import OMAStatements.S_mo_413968
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ
  let ψ : ℂ → ℂ := fun z => (Real.exp (-c / 2) : ℂ) * φ z
  constructor
  · exact (differentiable_const (c := (Real.exp (-c / 2) : ℂ))).mul hφ
  · intro z
    dsimp [ψ]
    rw [norm_mul]
    rw [Complex.norm_real]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp c * (Real.exp (-c / 2)) ^ 2 = 1 := by
      calc
        Real.exp c * (Real.exp (-c / 2)) ^ 2 =
            Real.exp c * (Real.exp (-c / 2) * Real.exp (-c / 2)) := by ring
        _ = Real.exp c * Real.exp ((-c / 2) + (-c / 2)) := by
          rw [Real.exp_add]
        _ = 1 := by
          rw [← Real.exp_add]
          rw [show c + (-c / 2 + -c / 2) = 0 by ring]
          rw [Real.exp_zero]
    calc
      Real.exp c * (Real.exp (-c / 2) * ‖φ z‖) ^ 2 =
          (Real.exp c * (Real.exp (-c / 2)) ^ 2) * ‖φ z‖ ^ 2 := by ring
      _ = ‖φ z‖ ^ 2 := by rw [he, one_mul]
