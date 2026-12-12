import OMAStatements.S_mse_70777
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_70777.main := by
  let S : Module.End ℚ (ℕ → ℚ) :=
    { toFun := fun f n => if n = 0 then 0 else f (n - 1)
      map_add' := fun f g => funext fun n => by by_cases h : n = 0 <;> simp [h]
      map_smul' := fun c f => funext fun n => by by_cases h : n = 0 <;> simp [h] }
  let L : Module.End ℚ (ℕ → ℚ) := LinearMap.funLeft ℚ ℚ (fun n : ℕ => n + 1)
  refine ⟨Module.End ℚ (ℕ → ℚ), inferInstance, S, L, ?_, ?_⟩
  · refine LinearMap.ext fun f => funext fun n => ?_
    simp [S, L]
  · intro c h
    have h1 := congrFun (LinearMap.congr_fun h (fun _ => (1 : ℚ))) 0
    simp [S] at h1
