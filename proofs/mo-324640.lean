import OMAStatements.S_mo_324640

open OMA.S_mo_324640 MvPolynomial

namespace OMA
section
variable {K : Type} [Field K]

theorem quartic_skip00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
theorem quartic_skip01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
theorem quartic_skip10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
theorem quartic_skip11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
theorem quartic_skip20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
theorem quartic_skip21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl

theorem quartic_deriv_two (i : Fin 2) : pderiv (R := K) i 2 = 0 :=
  Derivation.map_natCast (pderiv i) 2
theorem quartic_deriv_three (i : Fin 2) : pderiv (R := K) i 3 = 0 :=
  Derivation.map_natCast (pderiv i) 3
theorem quartic_deriv_four (i : Fin 2) : pderiv (R := K) i 4 = 0 :=
  Derivation.map_natCast (pderiv i) 4

variable [CharZero K]

theorem quartic_minors_formula (a b c d e x y : K) :
    explicitH a b c d e x y = 48 * gM (minorMatrix (cat a b c d e)) x y := by
  simp only [explicitH, gM, Fin.sum_univ_three, minorMatrix, Matrix.of_apply,
    Matrix.det_fin_two, Matrix.submatrix_apply, quartic_skip00, quartic_skip01,
    quartic_skip10, quartic_skip11, quartic_skip20, quartic_skip21, cat]
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring1

theorem quartic_hessian_formula (a b c d e x y : K) :
    (1 / 3 : K) * eval ![x, y] (hessDet (quartic a b c d e)) =
      explicitH a b c d e x y := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [hessDet, quartic, h01, h10, explicitH, quartic_deriv_two,
    quartic_deriv_three, quartic_deriv_four]
  ring1

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  have hm := OMA.quartic_minors_formula a b c d e x y
  exact ⟨hm, (OMA.quartic_hessian_formula a b c d e x y).trans hm⟩
