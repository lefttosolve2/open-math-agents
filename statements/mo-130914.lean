import Mathlib
/-! # A polynomial oscillator analogue for the general linear Lie algebra
Source: https://mathoverflow.net/questions/130914
In every positive finite dimension over the complex numbers, Eᵢⱼ ↦ xᵢ ∂ⱼ gives a faithful Lie algebra action on the symmetric algebra, realized as multivariate polynomials. Derivations are in particular linear operators.
-/
namespace OMA.S_mo_130914
theorem main : ∀ n : ℕ, 0 < n →
    ∃ ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ),
      Function.Injective ρ ∧
      (∀ A B, ρ (A * B - B * A) = ⁅ρ A, ρ B⁆) ∧
      (∀ A p, ρ A p = ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.C (A i j) * MvPolynomial.X i * MvPolynomial.pderiv j p) := by sorry
end OMA.S_mo_130914
