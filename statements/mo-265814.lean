import Mathlib

/-!
# MathOverflow 265814: Finite-dimensional representations of C*-algebra tensor products

Source: https://mathoverflow.net/questions/265814

Let `A` and `B` be unital complex C*-algebras, `H` a finite-dimensional complex Hilbert space,
and `π : A ⊗_ℂ B → B(H)` a unital *-representation of the algebraic tensor product `A ⊗_ℂ B`.
Then for every element `x ∈ A ⊗_ℂ B` and every `ε > 0`, there exist complex Hilbert spaces `H₁`
and `H₂` and unital *-representations `α : A → B(H₁)` and `β : B → B(H₂)` such that
`‖π x‖ - ε ≤ ‖(α ⊗ β) x‖` (in fact, one can construct explicit finite-dimensional Hilbert
subspaces `H₁, H₂ ⊆ H` with `‖π x‖ ≤ ‖(α ⊗ β) x‖`).
-/

namespace OMA.S_mo_265814

open scoped TensorProduct

/-- The tensor product linear representation `(α ⊗ β) : A ⊗_ℂ B → B(H₁ ⊗_ℂ H₂)` associated to
unital *-representations `α : A → B(H₁)` and `β : B → B(H₂)`, acting on elementary tensors by
`a ⊗ₜ b ↦ TensorProduct.mapL (α a) (β b)`. -/
noncomputable def tensorRep {A B H₁ H₂ : Type}
    [CStarAlgebra A] [CStarAlgebra B]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (α : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (β : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    (A ⊗[ℂ] B) →ₗ[ℂ] ((H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => TensorProduct.mapL (α a) (β b)
          map_add' := fun b₁ b₂ => by
            rw [map_add]
            ext v
            simp [TensorProduct.mapL_apply, TensorProduct.map_add_right]
          map_smul' := fun c b => by
            rw [map_smul]
            ext v
            induction v using TensorProduct.induction_on with
            | zero => simp
            | tmul x y => simp [TensorProduct.mapL_apply, TensorProduct.map_tmul, TensorProduct.tmul_smul, RingHom.id_apply]
            | add x y hx hy => simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ContinuousLinearMap.smul_apply, RingHom.id_apply, map_add] at hx hy ⊢; rw [hx, hy] }
      map_add' := fun a₁ a₂ => by
        ext b v
        rw [map_add]
        simp [TensorProduct.mapL_apply, TensorProduct.map_add_left]
      map_smul' := fun c a => by
        ext b v
        rw [map_smul]
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [TensorProduct.mapL_apply, TensorProduct.map_tmul, TensorProduct.smul_tmul', RingHom.id_apply]
        | add x y hx hy => simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ContinuousLinearMap.smul_apply, RingHom.id_apply, map_add] at hx hy ⊢; rw [hx, hy] }

theorem main :
    ∀ (A B H : Type)
      [CStarAlgebra A] [CStarAlgebra B]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (π : (A ⊗[ℂ] B) →⋆ₐ[ℂ] (H →L[ℂ] H))
      (x : A ⊗[ℂ] B) (ε : ℝ),
      0 < ε →
      ∃ (H₁ H₂ : Type)
        (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁) (_ : CompleteSpace H₁)
        (_ : NormedAddCommGroup H₂) (_ : InnerProductSpace ℂ H₂) (_ : CompleteSpace H₂)
        (α : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (β : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)),
        ‖π x‖ - ε ≤ ‖tensorRep α β x‖ := by
  sorry

end OMA.S_mo_265814
