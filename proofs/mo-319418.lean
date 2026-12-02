import OMAStatements.S_mo_319418
import Mathlib

/-!
Proof for mo-319418: the 10 points (0,0), (0,1), (1,1), (1,3), (2,0), (3,5), (4,2), (4,3), (5,2),
(5,4) of the 6 × 6 grid (found by a backtracking search) have no three collinear and no four with
vanishing in-circle determinant; all conditions are checked by the kernel.
-/

open OMA.S_mo_319418

theorem OMA.solution : type_of% @OMA.S_mo_319418.main := by
  refine ⟨{(0, 0), (0, 1), (1, 1), (1, 3), (2, 0), (3, 5), (4, 2), (4, 3), (5, 2), (5, 4)},
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
