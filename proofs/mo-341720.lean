import OMAStatements.S_mo_341720
open OMA.S_mo_341720
open Matrix
namespace OMAAux_S_mo_341720
-- qualify: J
-- qualify: comm
open Matrix
theorem main_aux :
    OMA.S_mo_341720.comm H E = 2 • E ∧
    OMA.S_mo_341720.comm H F = -2 • F ∧
    OMA.S_mo_341720.comm E F = H ∧
    F *ᵥ v = 0 ∧
    H *ᵥ v = -v ∧
    (E *ᵥ v) ≠ 0 ∧
    star E * OMA.S_mo_341720.J = -(OMA.S_mo_341720.J * F) ∧
    star H * OMA.S_mo_341720.J = OMA.S_mo_341720.J * H ∧
    (∀ z : ℂ, z ≠ 0 → 0 < q (z • v)) ∧
    q v = 1 ∧
    q (E *ᵥ v) = -1 ∧
    OMA.S_mo_341720.J.det ≠ 0  := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_341720.comm, OMA.S_mo_341720.H, OMA.S_mo_341720.E, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_341720.comm, H, F, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_341720.comm, OMA.S_mo_341720.H, OMA.S_mo_341720.E, F, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [F, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [H, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have := congrFun h 0
    simp [E, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, OMA.S_mo_341720.J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H, OMA.S_mo_341720.J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · intro z hz
    have : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simp [q, v]
    positivity
  · simp [q, v]
  · simp [q, v, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [OMA.S_mo_341720.J, Matrix.det_fin_two]
end OMAAux_S_mo_341720

theorem OMA.solution : type_of% @OMA.S_mo_341720.main := by exact @OMAAux_S_mo_341720.main_aux
