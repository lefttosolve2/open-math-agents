import OMAStatements.S_mo_150708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  refine ⟨?_, ?_⟩
  · intro z
    have h1 : deriv (fun w : ℂ => w ^ 4) = fun w => 4 * w ^ 3 := by
      funext w
      rw [(hasDerivAt_pow 4 w).deriv]
      norm_num
    rw [h1, ((hasDerivAt_pow 3 z).const_mul (4 : ℂ)).deriv]
    norm_num
    ring
  · intro x
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
    ring
