import OMAStatements.S_mo_126621
import Mathlib.Tactic

/-- Any selection of rows of the rectangular Vandermonde has distinct nodes. -/
theorem OMA.solution : type_of% @OMA.S_mo_126621.main := by
  intro m n _
  let A : Matrix (Fin n) (Fin m) ℚ := fun i j => (i.val : ℚ) ^ j.val
  refine ⟨A, fun rows => ?_⟩
  change (Matrix.vandermonde (fun i : Fin m => ((rows i).val : ℚ))).det ≠ 0
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  change ((rows i).val : ℚ) = ((rows j).val : ℚ) at h
  apply rows.injective
  apply Fin.ext
  exact_mod_cast h
