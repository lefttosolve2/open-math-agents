import OMAStatements.S_mo_239017

namespace OMA.P_mo_239017
open OMA.S_mo_239017

theorem solution : ∀ z : ℂ,
    (deriv (fun w : ℂ => w - 2*w^2) z)^2 +
    (deriv (fun w : ℂ => -Complex.I*(w+2*w^2)) z)^2 +
    (deriv (fun w : ℂ => -2*Complex.I*w^3) z)^2 = -16*z-36*z^4 ∧
    (-16*(1 : ℂ)-36*(1 : ℂ)^4) ≠ 0 := by
  intro z
  have h1 : deriv (fun w : ℂ => w - 2 * w ^ 2) z = 1 - 4 * z := by
    have hd : HasDerivAt (fun w : ℂ => w - 2 * w ^ 2) (1 - 2 * ((2 : ℕ) * z ^ (2 - 1))) z :=
      (hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).const_mul 2)
    rw [hd.deriv]; norm_num; ring
  have h2 : deriv (fun w : ℂ => -Complex.I * (w + 2 * w ^ 2)) z = -Complex.I * (1 + 4 * z) := by
    have hd : HasDerivAt (fun w : ℂ => -Complex.I * (w + 2 * w ^ 2))
        (-Complex.I * (1 + 2 * ((2 : ℕ) * z ^ (2 - 1)))) z :=
      ((hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul 2)).const_mul (-Complex.I)
    rw [hd.deriv]; norm_num; ring
  have h3 : deriv (fun w : ℂ => -2 * Complex.I * w ^ 3) z = -6 * Complex.I * z ^ 2 := by
    have hd : HasDerivAt (fun w : ℂ => -2 * Complex.I * w ^ 3)
        ((-2 * Complex.I) * ((3 : ℕ) * z ^ (3 - 1))) z :=
      (hasDerivAt_pow 3 z).const_mul (-2 * Complex.I)
    rw [hd.deriv]; norm_num; ring
  constructor
  · rw [h1, h2, h3]
    linear_combination ((1 + 4 * z) ^ 2 + 36 * z ^ 4) * Complex.I_sq
  · norm_num

end OMA.P_mo_239017

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := OMA.P_mo_239017.solution
