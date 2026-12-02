import OMAStatements.S_mse_1410653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1410653.main := by
  intro n hn
  rintro ⟨A, h⟩
  have h0 := congr_fun (congr_fun h ⟨0, hn⟩) ⟨0, hn⟩
  rw [Matrix.mul_apply] at h0
  have hs : 0 ≤ ∑ j, (Matrix.transpose A) ⟨0, hn⟩ j * A j ⟨0, hn⟩ :=
    Finset.sum_nonneg (fun j _ => by rw [Matrix.transpose_apply]; exact mul_self_nonneg _)
  rw [h0] at hs
  simp at hs
  norm_num at hs
