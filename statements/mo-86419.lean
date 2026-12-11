import Mathlib

/-!
# Equivariant differential forms
Source: https://mathoverflow.net/questions/86419

A symmetric-algebra coefficient of a differential form is evaluated at a Lie
algebra element by evaluating each linear functional there and multiplying the
resulting scalar into the form.  The theorem states this construction in the
form needed for equivariant differential forms, with arbitrary real vector
spaces standing for the Lie algebra and the space of forms.
-/

open scoped TensorProduct

namespace OMA.S_mo_86419

theorem main :
    ∀ (V W : Type*) [AddCommGroup V] [Module ℝ V]
      [AddCommGroup W] [Module ℝ W],
      ∃ E : (SymmetricAlgebra ℝ (V →ₗ[ℝ] ℝ) ⊗[ℝ] W) →ₗ[ℝ] (V → W),
        ∀ (i : ℕ) (x : Fin i → V →ₗ[ℝ] ℝ) (ω : W) (a : V),
          E ((∏ k, SymmetricAlgebra.ι ℝ _ (x k)) ⊗ₜ[ℝ] ω) a =
            (∏ k, x k a) • ω := by
  sorry

end OMA.S_mo_86419
