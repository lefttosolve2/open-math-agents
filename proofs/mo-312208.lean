import OMAStatements.S_mo_312208
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_312208.main := by
  intro a r₁ r₂ r₃ r₄
  generalize hb : -a * (r₁ + r₂ + r₃ + r₄) = b
  generalize hc : a * (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) = c
  generalize hd : -a * (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄) = d
  generalize he : a * (r₁ * r₂ * r₃ * r₄) = e
  have hdeg : (OMA.S_mo_312208.res a b c d e).degree = 3 := by
    unfold OMA.S_mo_312208.res
    compute_degree!
  rw [discr_of_degree_eq_three hdeg]
  simp only [OMA.S_mo_312208.res, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X,
    coeff_C]
  norm_num
  subst hb hc hd he
  ring
