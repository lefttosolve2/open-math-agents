import OMAStatements.S_mse_3503554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3503554.main := by
  intro n A B hA hB
  have hc : Continuous (fun t : ℝ => (t • A + (1 - t) • B).det) := by
    apply Continuous.matrix_det
    fun_prop
  have h0 : (fun t : ℝ => (t • A + (1 - t) • B).det) 0 = B.det := by simp
  have h1 : (fun t : ℝ => (t • A + (1 - t) • B).det) 1 = A.det := by simp
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun t : ℝ => (t • A + (1 - t) • B).det) 0) ((fun t : ℝ => (t • A + (1 - t) • B).det) 1) := by
    rw [h0, h1]
    exact ⟨hB.le, hA.le⟩
  obtain ⟨c, _, hc0⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hmem
  exact ⟨c, hc0⟩
