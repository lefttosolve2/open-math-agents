import Mathlib

/-!
# Geometric interpretation of homological quantities in Artinian local Gorenstein algebras

Source: https://mathoverflow.net/questions/295443
Credit: @SirMacke

The precise question in the source (second bullet): for the `n`-variable analogue of the algebra of
the elliptic Fermat curve,
  `A = K[x_1, …, x_n] / (x_i x_j (i ≠ j), x_i^3 - x_j^3)`
(for `n = 3`: `K[x,y,z]/(yz,xz,xy,y^3-z^3,x^3-z^3)`; for `n = 4` the source lists exactly the
relations `x_i x_j` (i ≠ j) and the differences of the cubes), with `S` the unique simple module
(the residue field `A / 𝔪`, `𝔪 = (x_1, …, x_n)`), the guess is that `a_l = dim_K Ext^l_A(S, S)`
satisfies the recurrence `a_l = n a_{l-1} - a_{l-2}` ("Is this true?").

Conventions chosen here:
* `K` is an arbitrary field, as in the source ("over a field K").
* `n ≥ 3`: the source speaks of the elliptic Fermat curve (`n = 3`) and its higher analogues.
* `Ext` is Mathlib's `CategoryTheory.Abelian.Ext` in `ModuleCat A`; it is a `K`-vector space
  through the `K`-linear structure of `ModuleCat A` (`ModuleCat.Algebra.instLinear`).
* We also assert that each `Ext^l_A(S,S)` is finite-dimensional, which the source takes for
  granted when it speaks of the numbers `dim Ext^l_A(S,S)`.
* The recurrence is stated in `ℤ` for `l ≥ 2`.
-/

open CategoryTheory ModuleCat.Algebra

namespace OMA.S_mo_295443

universe u

/-- The defining ideal: all products `x_i x_j` with `i ≠ j`, and all differences `x_i^3 - x_j^3`. -/
noncomputable def fermatIdeal (K : Type u) [Field K] (n : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span ({p | ∃ i j : Fin n, i ≠ j ∧ p = MvPolynomial.X i * MvPolynomial.X j} ∪
    {p | ∃ i j : Fin n, p = MvPolynomial.X i ^ 3 - MvPolynomial.X j ^ 3})

/-- The algebra `A = K[x_1, …, x_n] / (x_i x_j (i ≠ j), x_i^3 - x_j^3)`. -/
abbrev FermatAlg (K : Type u) [Field K] (n : ℕ) : Type u :=
  MvPolynomial (Fin n) K ⧸ fermatIdeal K n

/-- The maximal ideal `𝔪 = (x_1, …, x_n)` of `A`. -/
noncomputable def maxIdeal (K : Type u) [Field K] (n : ℕ) : Ideal (FermatAlg K n) :=
  Ideal.span (Set.range fun i : Fin n => Ideal.Quotient.mk (fermatIdeal K n) (MvPolynomial.X i))

/-- The unique simple module `S = A / 𝔪` (the residue field), as an object of `ModuleCat A`. -/
noncomputable abbrev simpleMod (K : Type u) [Field K] (n : ℕ) : ModuleCat.{u} (FermatAlg K n) :=
  ModuleCat.of (FermatAlg K n) (FermatAlg K n ⧸ maxIdeal K n)

theorem main : ∀ (K : Type u) [Field K] (n : ℕ), 3 ≤ n →
    (∀ l : ℕ, FiniteDimensional K (Abelian.Ext (simpleMod K n) (simpleMod K n) l)) ∧
    ∀ l : ℕ, 2 ≤ l →
      (Module.finrank K (Abelian.Ext (simpleMod K n) (simpleMod K n) l) : ℤ) =
        n * Module.finrank K (Abelian.Ext (simpleMod K n) (simpleMod K n) (l - 1)) -
          Module.finrank K (Abelian.Ext (simpleMod K n) (simpleMod K n) (l - 2)) := by
  sorry

end OMA.S_mo_295443
