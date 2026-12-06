import OMAStatements.S_mse_2269553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2269553.main := by
  intro n A hA hev
  have hdet : (A + 1).det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hval : Module.End.HasEigenvalue (Matrix.toLin' A) (-1) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      refine ⟨?_, hv⟩
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, neg_one_smul]
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at hAv
      exact eq_neg_of_add_eq_zero_left hAv
    have h1 := hev _ hval
    norm_num at h1
  have hU : IsUnit (A + 1) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have h0 : (A - 1) * (A + 1) = 0 := by
    rw [sub_mul, mul_add, hA, mul_one, one_mul]
    abel
  exact sub_eq_zero.mp (hU.mul_left_eq_zero.mp h0)
