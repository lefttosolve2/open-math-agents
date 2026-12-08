import OMAStatements.S_mse_99949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_99949.main := by
  refine ⟨fun R _ x y h => ⟨isUnit_of_mul_isUnit_left h, isUnit_of_mul_isUnit_right h⟩, ?_⟩
  refine ⟨Module.End ℤ (ℕ → ℤ), inferInstance, LinearMap.funLeft ℤ ℤ Nat.succ,
    LinearMap.funLeft ℤ ℤ (fun n => n - 1), ?_, ?_⟩
  · have h1 : LinearMap.funLeft ℤ ℤ Nat.succ * LinearMap.funLeft ℤ ℤ (fun n : ℕ => n - 1) = 1 := by
      apply LinearMap.ext
      intro g
      funext n
      simp [LinearMap.funLeft_apply]
    rw [h1]
    exact isUnit_one
  · intro hu
    rw [Module.End.isUnit_iff] at hu
    have h0 := hu.1 (show LinearMap.funLeft ℤ ℤ Nat.succ (fun n : ℕ => if n = 0 then (1 : ℤ) else 0) =
        LinearMap.funLeft ℤ ℤ Nat.succ 0 by
      funext n
      simp [LinearMap.funLeft_apply])
    have h00 := congrFun h0 0
    simp at h00
