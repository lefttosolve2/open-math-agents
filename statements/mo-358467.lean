import Mathlib

/-!
# A maximal rank CR subalgebra in the compact case

The question asks for an n-dimensional complex Lie subalgebra of H which
meets its conjugate only at zero, under the stated dimension and sum
conditions on H. This formalizes the case offered in the post where the real
Lie algebra is the Lie algebra of a compact Lie group. In finite dimension
this is expressed by a positive definite symmetric ad-invariant real
bilinear form.

The complexification is scalar extension from ℝ to ℂ. Conjugation applies
complex conjugation to the scalar factor of the tensor product. The sum
condition is a sum of vector spaces, expressed by writing each vector as a
sum of a vector from H and a conjugate of a vector from H. The zero
intersection condition uses the same conjugation.

Source [MathOverflow 358467](https://mathoverflow.net/questions/358467).
-/

namespace OMA.S_mo_358467

open scoped TensorProduct

noncomputable section

universe u

abbrev Complexification (g : Type u) [AddCommGroup g] [Module ℝ g] := ℂ ⊗[ℝ] g

def conjugate {g : Type u} [AddCommGroup g] [Module ℝ g] :
    Complexification g →ₗ[ℝ] Complexification g :=
  TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id

theorem main :
    ∀ (n : ℕ) (g : Type u) [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g],
      Module.finrank ℝ g = 2 * n + 1 →
      ∀ b : LinearMap.BilinForm ℝ g,
        (∀ x y, b x y = b y x) →
        (∀ x ≠ 0, 0 < b x x) →
        (∀ x y z : g, b ⁅x, y⁆ z + b y ⁅x, z⁆ = 0) →
        ∀ H : LieSubalgebra ℂ (Complexification g),
          Module.finrank ℂ H = n + 1 →
          (∀ z : Complexification g, ∃ x ∈ H, ∃ y ∈ H, z = x + conjugate y) →
          ∃ H' : LieSubalgebra ℂ (Complexification g), H' ≤ H ∧ Module.finrank ℂ H' = n ∧
            ∀ x ∈ H', ∀ y ∈ H', x = conjugate y → x = 0 := by
  sorry

end

end OMA.S_mo_358467
