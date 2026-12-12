import OMAStatements.S_mse_105113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_105113.main := by
  intro f
  have hf : ∀ x : ℝ, f x = x * f 1 := by
    intro x
    have h1 : f (x • (1 : ℝ)) = x • f 1 := f.map_smul x 1
    simp only [smul_eq_mul, mul_one] at h1
    exact h1
  by_cases h : f 1 = 0
  · right
    apply LinearMap.ext
    intro x
    rw [hf x, h]
    simp
  · left
    refine ⟨fun x y hxy => ?_, fun y => ⟨y / f 1, ?_⟩⟩
    · rw [hf x, hf y] at hxy
      exact mul_right_cancel₀ h hxy
    · rw [hf (y / f 1)]
      field_simp
