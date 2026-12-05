import Mathlib

/-! # Polarizations of Hodge structures
https://mathoverflow.net/questions/134362

We use the Hodge-Riemann theorem (with Lefschetz signs on the primitive summands) through its output: the ambient rational cohomology is polarizable. We prove the restriction assertion for arbitrary such ambient Hodge structures. -/
namespace OMA.S_mo_134362

open scoped TensorProduct
abbrev Cx (V : Type*) [AddCommGroup V] [Module ℚ V] := TensorProduct ℚ ℂ V

noncomputable def bar {V : Type*} [AddCommGroup V] [Module ℚ V] : Cx V →ₗ[ℚ] Cx V :=
  TensorProduct.map (Complex.conjAe.toLinearEquiv.toLinearMap.restrictScalars ℚ) LinearMap.id

structure Hodge (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℚ V] where
  piece : ℤ → Submodule ℂ (Cx V)
  decomp : DirectSum.IsInternal piece
  conjugate : ∀ p z, z ∈ piece p → bar z ∈ piece ((n : ℤ) - p)

def Polarizes {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V] (h : Hodge n V)
    (Q : LinearMap.BilinForm ℚ V) : Prop :=
  (∀ x y, Q y x = (-1 : ℚ)^n * Q x y) ∧
  (∀ p r, p + r ≠ (n : ℤ) → ∀ z ∈ h.piece p, ∀ w ∈ h.piece r, Q.baseChange ℂ z w = 0) ∧
  (∀ p z, z ∈ h.piece p → z ≠ 0 → 0 < (Complex.I ^ (2*p - (n : ℤ)) * Q.baseChange ℂ z (bar z)).re)

/-- Every rational Hodge substructure of a polarizable ambient pure Hodge structure is polarizable. -/
theorem main : ∀ (n : ℕ) (H V : Type*) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (h : Hodge n H) (v : Hodge n V)
    (i : V →ₗ[ℚ] H), Function.Injective i → Function.Injective (i.baseChange ℂ) →
    (∀ p z, z ∈ v.piece p → i.baseChange ℂ z ∈ h.piece p) →
    (∃ Q, Polarizes h Q) → ∃ q, Polarizes v q := by sorry

end OMA.S_mo_134362
