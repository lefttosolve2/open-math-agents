import OMAStatements.S_mse_3017051
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3017051.main := by
  have hmono : StrictMono (fun x : ℝ => x + Real.arctan x) :=
    strictMono_id.add Real.arctan_strictMono
  refine ⟨hmono.injective, fun y => ?_⟩
  have hc : Continuous (fun x : ℝ => x + Real.arctan x) :=
    continuous_id.add Real.continuous_arctan
  have h1 : y - 2 + Real.arctan (y - 2) ≤ y := by
    linarith [Real.arctan_lt_pi_div_two (y - 2), Real.pi_le_four]
  have h2 : y ≤ y + 2 + Real.arctan (y + 2) := by
    linarith [Real.neg_pi_div_two_lt_arctan (y + 2), Real.pi_le_four]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : y - 2 ≤ y + 2) hc.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx⟩
