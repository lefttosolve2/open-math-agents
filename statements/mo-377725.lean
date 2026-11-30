import Mathlib

/-! Source: https://mathoverflow.net/questions/377725 -/

open scoped InnerProductSpace

namespace OMA.S_mo_377725

noncomputable def coordinates {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]
    (b : Module.Basis (Fin n) ℂ A) : A ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  b.equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm

/-- Over ℂ the fusion basis is orthonormal. Frobenius reciprocity says
that left multiplication by a basis element has adjoint given by the dual
basis element. The matrix blocks exhibit the irreducibles and multiplicities:
in a d-by-d block, left multiplication acts on each of the d columns. -/
theorem main : ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ)
    (b : Module.Basis (Fin n) ℂ A) (dual : Fin n → Fin n),
    (∀ i (x y : A),
      ⟪coordinates b x, coordinates b (b i * y)⟫_ℂ =
        ⟪coordinates b (b (dual i) * x), coordinates b y⟫_ℂ) →
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[ℂ] ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by sorry

end OMA.S_mo_377725
