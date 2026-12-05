import OMAStatements.S_mo_341720

-- Problem: Sufficient conditions for unitarity of a representation of a Lie Superalgebra
-- Upstream: formal-conjectures statements/mo-341720.lean:0 (declaration OMA.S_mo_341720.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_341720
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_341720.main := by
  have hEv : E *ᵥ v = ![1, 0] := by
    ext i
    fin_cases i <;> simp [E, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S_mo_341720.comm, H, E, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S_mo_341720.comm, H, F, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S_mo_341720.comm, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [F, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [H, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun (hEv.symm.trans h) 0
    simp at h0
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, J, F, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, J, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  · intro z hz
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hq : q (z • v) = ‖z‖ ^ 2 := by simp [q, v]
    rw [hq]
    positivity
  · simp [q, v]
  · rw [hEv]; simp [q]
  · simp [J, Matrix.det_fin_two]
