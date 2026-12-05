import OMAStatements.S_mo_257399
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.P_mo_257399

open OMA.S_mo_257399
open Complex

theorem disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  have hle : e (exp (Real.pi / 4 * I)) (-I) ≤ 1 / 2 := by
    unfold e
    have hpi : 0 < Real.pi := Real.pi_pos
    have harg : |arg (-I / exp (Real.pi / 4 * I))| ≤ Real.pi := abs_arg_le_pi _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    linarith
  rw [h] at hle
  linarith [Real.pi_gt_three]

end OMA.P_mo_257399

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) :=
  OMA.P_mo_257399.disproof
