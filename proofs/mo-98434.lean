import OMAStatements.S_mo_98434

open scoped ZMod

theorem OMA.solution : type_of% @OMA.S_mo_98434.main := by
  classical
  intro n _ a d C lam hC hd z
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  have hi (k : ZMod n) :
      (n : ℂ)⁻¹ * ∑ l : ZMod n, ZMod.stdAddChar (l * k) *
        lam l = (a k : ℂ) := by
    change (n : ℂ)⁻¹ • (∑ l : ZMod n, ZMod.stdAddChar (l * k) •
        (𝓕 (fun t => (a t : ℂ))) l) = (a k : ℂ)
    rw [← ZMod.invDFT_apply, LinearEquiv.symm_apply_apply]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.map_apply, Matrix.scalar_apply, hi]
  have hadd : (C + Matrix.diagonal d) i j = a (j - i) + if i = j then d i else 0 := by
    rw [Matrix.add_apply, Matrix.diagonal_apply]
  change (if i = j then z else 0) - ((C + Matrix.diagonal d) i j : ℂ) =
    (if i = j then z - (d i : ℂ) else 0) - (a (j - i) : ℂ)
  rw [hadd, Complex.ofReal_add]
  split <;> simp_all <;> ring
