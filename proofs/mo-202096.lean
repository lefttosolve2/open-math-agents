import OMAStatements.S_mo_202096
import Mathlib
open OMA.S_mo_202096
theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  have h : ∀ s : Fin 3 → Bool, (matrix s 0 0 * matrix s 1 1 * matrix s 2 2 - matrix s 0 0 * matrix s 1 2 * matrix s 2 1
      - matrix s 0 1 * matrix s 1 0 * matrix s 2 2 + matrix s 0 1 * matrix s 1 2 * matrix s 2 0
      + matrix s 0 2 * matrix s 1 0 * matrix s 2 1 - matrix s 0 2 * matrix s 1 1 * matrix s 2 0) = 0
      ∧ ∀ i, matrix s i i = 1 := by decide +kernel
  refine ⟨fun s => ?_, fun s i j hij => ?_, by decide +kernel, by decide +kernel⟩
  · rw [Matrix.det_fin_three]; exact h s
  · simp only [matrix, if_neg hij]; split_ifs <;> norm_num
