import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Lagrange resolvents with half the roots zero

Source: https://mathoverflow.net/questions/151985
Question by Tito Piezas III. Formalization by @deepqntm.

The roots of the irreducible rational polynomial are indexed in the order of a
Galois automorphism of order `p`. The resolvent polynomial uses the nonzero
frequencies of this ordering and a primitive `p`-th root of unity.
-/

namespace OMA.S_mo_151985

open Polynomial
open scoped BigOperators Polynomial

/-- The product over the `p - 1` Lagrange resolvents, including multiplicities. -/
noncomputable def resolventPolynomial {p : ℕ} (roots : Fin p → ℂ) (ζ : ℂ) : ℂ[X] :=
  ∏ frequency : Fin (p - 1),
    (X - C ((∑ i : Fin p, roots i * ζ ^ ((frequency.val + 1) * i.val)) ^ p))

theorem main :
    ∀ p : ℕ, Nat.Prime p → 2 < p →
      ∃ (f : ℚ[X]) (σ : f.Gal) (x : f.SplittingField)
        (e : f.SplittingField →ₐ[ℚ] ℂ) (ζ : ℂ) (q : ℚ[X]),
        f.Monic ∧ Irreducible f ∧ f.natDegree = p ∧ Group.IsSolvable f.Gal ∧
        orderOf σ = p ∧ f.eval₂ (algebraMap ℚ f.SplittingField) x = 0 ∧
        IsPrimitiveRoot ζ p ∧ q.Monic ∧ Irreducible q ∧
        q.natDegree = (p - 1) / 2 ∧ q.coeff 0 ≠ 0 ∧
        let roots : Fin p → f.SplittingField := fun i => (σ ^ i.val) x
        Function.Injective roots ∧
          resolventPolynomial (e ∘ roots) ζ =
            X ^ ((p - 1) / 2) * q.map (algebraMap ℚ ℂ) := by
  sorry

end OMA.S_mo_151985
