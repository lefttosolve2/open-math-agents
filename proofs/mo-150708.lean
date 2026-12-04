import OMAStatements.S_mo_150708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  refine ⟨?_, ?_⟩
  · intro z
    have h1 : deriv (fun w : ℂ => w ^ 4) = fun w => 4 * w ^ 3 := by
      funext w
      have h := (hasDerivAt_pow 4 w).deriv
      rw [h]
      norm_num
    rw [h1]
    have h2 := ((hasDerivAt_pow 3 z).const_mul 4).deriv
    rw [h2]
    norm_num
    ring
  · intro x
    rw [Matrix.det_diagonal]
    simp only [Fin.prod_univ_four]
    ring
