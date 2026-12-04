import Mathlib

/-!
# Comparing the i-th minima of a lattice and discrete subgroup

Source: https://mathoverflow.net/questions/499105
Credit: @bufoproover

Let F be a finite field of prime-power cardinality q. Adjoin S = T^(1/2) to
F((T⁻¹)) and write the resulting field as K = F((S⁻¹)), with T = S².
For the lattice setup, use the Laurent-series absolute value normalized by
|S| = √q: zero has absolute value zero, and a nonzero series whose least
exponent in S⁻¹ is n has absolute value (√q)^(-n). For nonzero polynomials
f and g in T⁻¹, this gives |f/g| = q^(deg g - deg f), reversing the sign
in the displayed degree formula of the source.

For the fixed diagonal matrix g_t = diag(S, S, T⁻¹), compare the lattice
g_t F[S]³ and the discrete subgroup g_t F[T]³ inside K³. These polynomial
rings are embedded by evaluating the polynomial variable at S and T,
respectively. For i = 1, 2, 3, the i-th successive minimum is the infimum
of the nonnegative radii for which the subgroup vectors in the closed
sup-norm ball about zero span a K-subspace of dimension at least i.

The source notes equality for i = 1 and the inequality from inclusion for
all i, and asks for an explicit comparison constant. The sharp comparison
for the displayed matrix is equality for every i, with multiplicative
constant 1.
-/

namespace OMA.S_mo_499105

noncomputable def rootT (F : Type*) [Field F] : LaurentSeries F :=
  HahnSeries.single (-1 : ℤ) (1 : F)

noncomputable def scaledPolynomials {F : Type*} [Field F]
    (a : LaurentSeries F) : Set (Fin 3 → LaurentSeries F) :=
  Set.range fun p : Fin 3 → Polynomial F =>
    Matrix.mulVec (Matrix.diagonal ![rootT F, rootT F, (rootT F ^ (2 : ℕ))⁻¹])
      (fun j => Polynomial.eval₂ (HahnSeries.C : F →+* LaurentSeries F) a (p j))

noncomputable def seriesAbs {F : Type*} [Field F] [Fintype F]
    (x : LaurentSeries F) : ℝ := by
  classical
  exact if x = 0 then 0 else (Real.sqrt (Fintype.card F : ℝ)) ^ (-HahnSeries.order x)

noncomputable def successiveMinimum {F : Type*} [Field F] [Fintype F]
    (A : Set (Fin 3 → LaurentSeries F)) (i : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧
    i ≤ Module.finrank (LaurentSeries F)
      (Submodule.span (LaurentSeries F) {v ∈ A | ∀ j, seriesAbs (v j) ≤ r})}

theorem main : ∀ (F : Type*) [Field F] [Fintype F] (i : ℕ), 1 ≤ i → i ≤ 3 →
    successiveMinimum (scaledPolynomials (rootT F)) i =
      successiveMinimum (scaledPolynomials (rootT F ^ (2 : ℕ))) i := by
  sorry

end OMA.S_mo_499105
