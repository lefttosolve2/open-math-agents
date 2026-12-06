import OMAStatements.S_mo_98434

open scoped BigOperators ZMod

theorem OMA.solution : type_of% @OMA.S_mo_98434.main := by
  classical
  intro n _ a d C lambda _ _ z
  have hcoeff (t : ZMod n) :
      (n : ℂ)⁻¹ * (∑ k : ZMod n, ZMod.stdAddChar (k * t) * lambda k) = (a t : ℂ) := by
    simpa only [ZMod.invDFT_apply, smul_eq_mul] using
      congrFun (ZMod.dft.symm_apply_apply (fun j => (a j : ℂ))) t
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply, Matrix.add_apply,
    Complex.ofReal_add, Matrix.of_apply, Matrix.scalar_apply, hcoeff]
  change (if i = j then z else 0) - ((a (j - i) : ℂ) + ↑(if i = j then d i else 0)) =
    (if i = j then z - (d i : ℂ) else 0) - (a (j - i) : ℂ)
  split_ifs <;> push_cast <;> ring
