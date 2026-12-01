import OMAStatements.S_mo_390251
import Mathlib

namespace Mo390251

open Polynomial OMA.S_mo_390251

noncomputable section

theorem f_reducible :
    ReduciblePoly ((X : ℚ[X]) ^ 2 - 1) := by
  refine ⟨X - 1, X + 1, ?_, ?_, ?_⟩
  · simpa only [← Polynomial.C_1] using Polynomial.not_isUnit_X_sub_C (1 : ℚ)
  · exact Polynomial.not_isUnit_X_add_C (1 : ℚ)
  · ring

theorem fplus_not_irred :
    ¬ Irreducible (((X : ℚ[X]) ^ 2 - 1) + 1) := by
  intro h
  have hsq : Irreducible ((X : ℚ[X]) * X) := by
    convert h using 1 <;> ring
  have hu : IsUnit (X : ℚ[X]) ∨ IsUnit (X : ℚ[X]) :=
    hsq.isUnit_or_isUnit rfl
  exact hu.elim Polynomial.not_isUnit_X Polynomial.not_isUnit_X

end

end Mo390251

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  exact Mo390251.fplus_not_irred
    (h ((Polynomial.X : Polynomial ℚ) ^ 2 - 1) Mo390251.f_reducible)
