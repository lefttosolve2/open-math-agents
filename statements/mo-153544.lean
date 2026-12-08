import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Bounded Hilbert-function samples do not determine the Hilbert polynomial

Source: https://mathoverflow.net/questions/153544
Credit: @thatoneguy006

For each d at least two, consider the one-dimensional complete local
hypersurface Q[[x,y]]/(y^d). Its maximal-ideal associated graded ring
is Q[x,y]/(y^d), since the relation is homogeneous. The power-series
coefficient filtration identifies the degree-n piece with the space
of degree-n homogeneous polynomials modulo those divisible by y^d.

We calculate the dimension using the actual degree-n image in the
polynomial quotient. The resulting functions can agree on every
index through an arbitrary prescribed bound and still have different
constant Hilbert polynomials.
-/

open MvPolynomial

namespace OMA.S_mo_153544

noncomputable def exponent (n : ℕ) (j : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (n - j.val) + Finsupp.single 1 j.val

noncomputable def homogeneousForm (n : ℕ) : (Fin (n + 1) → ℚ) →ₗ[ℚ] MvPolynomial (Fin 2) ℚ where
  toFun v := ∑ j, monomial (exponent n j) (v j)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_monomial, smul_eq_mul]

noncomputable def relation (d : ℕ) : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X (1 : Fin 2) ^ d}

noncomputable def quotientForm (d n : ℕ) :
    (Fin (n + 1) → ℚ) →ₗ[ℚ] (MvPolynomial (Fin 2) ℚ ⧸ relation d) :=
  (Ideal.Quotient.mkₐ ℚ (relation d)).toLinearMap.comp (homogeneousForm n)

noncomputable def hilbert (d n : ℕ) : ℕ :=
  Module.finrank ℚ (LinearMap.range (quotientForm d n))

theorem main :
    (∀ d n, hilbert d n = min d (n + 1)) ∧
    (∀ B : ℕ, ∃ d e : ℕ, 2 ≤ d ∧ 2 ≤ e ∧ d ≠ e ∧
      (∀ n ≤ B, hilbert d n = hilbert e n) ∧
      (∀ n ≥ max d e, hilbert d n = d ∧ hilbert e n = e)) := by
  sorry

end OMA.S_mo_153544

