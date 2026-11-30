import Mathlib

/-!
# Reflection generation for integral orthogonal groups at the dyadic prime

https://mathoverflow.net/questions/316555

The question asks whether the bound of 2n − 1 lattice symmetries extends
to dyadic fields. Here K is a non-archimedean local field of characteristic
zero with residue characteristic two, and R is its valuation ring.
In lattice coordinates one can scale the quadratic form to be integral
without changing its isometries or reflections. Clearing the reflection
denominator gives the identity below, with polar form equal to twice the
associated symmetric bilinear form.
-/

namespace OMA.S_mo_316555

def IsLatticeReflection {R : Type*} [CommRing R] {n : ℕ}
    (q : QuadraticForm R (Fin n → R)) (r : (Fin n → R) ≃ₗ[R] (Fin n → R)) : Prop :=
  ∃ u : Fin n → R, (∃ i, IsUnit (u i)) ∧ q u ≠ 0 ∧
    ∀ x, q u • (x - r x) = QuadraticMap.polar q u x • u

theorem main :
    ∀ (K : Type) [NontriviallyNormedField K] [ProperSpace K] [IsUltrametricDist K] [CharZero K]
      (R : Type) [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K],
      ‖(2 : K)‖ < 1 →
      (∀ x : K, ‖x‖ ≤ 1 ↔ ∃ y : R, algebraMap R K y = x) →
      ∀ (n : ℕ) (q : QuadraticForm R (Fin n → R)),
      (∀ u, (∀ x, QuadraticMap.polar q u x = 0) → u = 0) →
      ∀ σ : (Fin n → R) ≃ₗ[R] (Fin n → R),
        (∀ x, q (σ x) = q x) →
        ∃ rs : List ((Fin n → R) ≃ₗ[R] (Fin n → R)),
          rs.length ≤ 2 * n - 1 ∧
          (∀ r ∈ rs, IsLatticeReflection q r) ∧
          ∀ x, rs.foldr (fun r y ↦ r y) x = σ x := by
  sorry

end OMA.S_mo_316555
