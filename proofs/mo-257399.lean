import OMAStatements.S_mo_257399
import Mathlib
open OMA.S_mo_257399
open Complex
namespace OMAAux_S_mo_257399

theorem main_aux : ¬ (e (exp (Real.pi / 4 * I)) (-I) = 3 * Real.pi / 4) := by
  intro h
  have le : e (Complex.exp (Real.pi / 4 * Complex.I)) (-Complex.I) ≤ 1 / 2 := by
    unfold e
    rw [div_le_iff₀ (by positivity)]
    have := Complex.abs_arg_le_pi (-Complex.I / Complex.exp (Real.pi / 4 * Complex.I))
    linarith
  rw [h] at le
  have := Real.pi_gt_three
  linarith
end OMAAux_S_mo_257399

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by exact @OMAAux_S_mo_257399.main_aux
