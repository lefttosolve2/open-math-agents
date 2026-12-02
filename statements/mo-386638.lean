import Mathlib
/-! # G-equivariant differential forms
https://mathoverflow.net/questions/386638

Use coordinates on the Lie algebra and any real representation W (in particular differential forms).
-/
namespace OMA.S_mo_386638
open scoped TensorProduct
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev V (n : ℕ) := Fin n → ℝ
noncomputable def change {n : ℕ} (a : V n ≃ₗ[ℝ] V n) : P n →ₐ[ℝ] P n :=
  MvPolynomial.aeval (fun i => ∑ j : Fin n, MvPolynomial.C (a.symm (Pi.single j 1) i) * MvPolynomial.X j)
theorem main : ∀ (n : ℕ) (G W : Type*) [Group G] [AddCommGroup W] [Module ℝ W]
    (A : G →* (V n ≃ₗ[ℝ] V n)) (B : G →* (W ≃ₗ[ℝ] W)),
    ∃ E : (P n ⊗[ℝ] W) →ₗ[ℝ] (V n → W), Function.Injective E ∧
      (∀ p w x, E (p ⊗ₜ[ℝ] w) x = MvPolynomial.eval x p • w) ∧
      LinearMap.range E = Submodule.span ℝ {f | ∃ (p : P n) (w : W), f = fun x => MvPolynomial.eval x p • w} ∧
      ∀ t, (∀ g, TensorProduct.map (change (A g)).toLinearMap (B g).toLinearMap t = t) ↔
        ∀ g x, E t (A g x) = B g (E t x) := by sorry
end OMA.S_mo_386638
