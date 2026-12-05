import OMAStatements.S_mo_341720
import Mathlib

/-!
Every conjunct is a direct computation with explicit 2x2 complex matrices and vectors:
compare entries after `fin_cases`, and compute the norms in `q` directly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_341720.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [OMA.S_mo_341720.comm, OMA.S_mo_341720.H, OMA.S_mo_341720.E]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [OMA.S_mo_341720.comm, OMA.S_mo_341720.H, OMA.S_mo_341720.F]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_341720.comm, OMA.S_mo_341720.H, OMA.S_mo_341720.E, OMA.S_mo_341720.F]
  · ext i
    fin_cases i <;>
      simp [OMA.S_mo_341720.F, OMA.S_mo_341720.v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;>
      simp [OMA.S_mo_341720.H, OMA.S_mo_341720.v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun h 0
    simp [OMA.S_mo_341720.E, OMA.S_mo_341720.v, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h0
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_341720.E, OMA.S_mo_341720.J, OMA.S_mo_341720.F, Matrix.mul_apply,
        Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_341720.H, OMA.S_mo_341720.J, Matrix.mul_apply, Fin.sum_univ_two]
  · intro z hz
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simp [OMA.S_mo_341720.q, OMA.S_mo_341720.v]
    positivity
  · simp [OMA.S_mo_341720.q, OMA.S_mo_341720.v]
  · simp [OMA.S_mo_341720.q, OMA.S_mo_341720.E, OMA.S_mo_341720.v, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · simp [OMA.S_mo_341720.J, Matrix.det_fin_two]
