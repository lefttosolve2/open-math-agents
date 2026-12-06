import OMAStatements.S_mo_98434
import Mathlib

open scoped BigOperators ZMod

theorem OMA.solution : type_of% @OMA.S_mo_98434.main := by
  intro n _ a d C lambda hC hd z
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  have hinv : (a (j - i) : ℂ) =
      (n : ℂ)⁻¹ * ∑ k : ZMod n, ZMod.stdAddChar (k * (j - i)) * lambda k := by
    have := congrFun (ZMod.dft.left_inv (fun x => (a x : ℂ))) (j - i)
    simpa [lambda, ZMod.invDFT_apply, smul_eq_mul] using this.symm
  have hentry : ((C + Matrix.diagonal d) i j : ℝ) =
      a (j - i) + if i = j then d i else 0 := by
    rfl
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, hentry,
    Complex.ofReal_add, Matrix.of_apply, hinv]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]
