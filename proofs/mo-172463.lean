import OMAStatements.S_mo_172463
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172463.main := by
  refine ⟨?_, ?_⟩
  · intro a p K i j
    have h00 : K 0 0 = 0 := by simp [K, p]
    have h11 : K 1 1 = 0 := by simp [K, p]
    have h01 : K 0 1 = -(a / (1 + a ^ 2)) := by
      show a * ((0 : ℝ) - 1) / ((0 - 1) ^ 2 + a ^ 2) = -(a / (1 + a ^ 2))
      ring
    have h10 : K 1 0 = a / (1 + a ^ 2) := by
      show a * ((1 : ℝ) - 0) / ((1 - 0) ^ 2 + a ^ 2) = a / (1 + a ^ 2)
      ring
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, h00, h11, h01, h10] <;> ring
  · have hc : Continuous (fun a : ℝ => (a / (1 + a ^ 2)) ^ 2) := by
      have hne : ∀ a : ℝ, 1 + a ^ 2 ≠ 0 := fun a => by positivity
      exact (continuous_id.div (continuous_const.add (continuous_id.pow 2)) hne).pow 2
    have ht := hc.tendsto 0
    simpa using ht
