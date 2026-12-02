import OMAStatements.S_mse_2565773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2565773.main := by
  intro K _ n A hA
  have hf : ∀ v : Fin n → K, Matrix.toLin' A (Matrix.toLin' A v) = Matrix.toLin' A v := by
    intro v
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hA]
  rw [eq_top_iff]
  intro v _
  have h0 : v - Matrix.toLin' A v ∈ Module.End.eigenspace (Matrix.toLin' A) 0 := by
    rw [Module.End.mem_eigenspace_iff, map_sub, hf, sub_self, zero_smul]
  have h1 : Matrix.toLin' A v ∈ Module.End.eigenspace (Matrix.toLin' A) 1 := by
    rw [Module.End.mem_eigenspace_iff, hf, one_smul]
  have : v = (v - Matrix.toLin' A v) + Matrix.toLin' A v := by abel
  rw [this]
  exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 h0) (Submodule.mem_iSup_of_mem 1 h1)
