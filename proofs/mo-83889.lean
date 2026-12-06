import OMAStatements.S_mo_83889
import Mathlib

/-- At `x = 0`, `z = 0` the series is `L₀(0) = 1`, but the claimed sum is
`(0 - 1)⁻¹ * exp 0 = -1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  have h0 := h 0 0 (by norm_num)
  have h1 : HasSum (fun n => OMA.S_mo_83889.L n 0 * (0 : ℝ) ^ n) 1 := by
    have : (fun n => OMA.S_mo_83889.L n 0 * (0 : ℝ) ^ n) = fun n => if n = 0 then 1 else 0 := by
      funext n
      rcases n with _ | n
      · simp [OMA.S_mo_83889.L]
      · simp
    rw [this]
    exact hasSum_ite_eq 0 1
  have := h0.unique h1
  norm_num at this
