import OMAStatements.S_mo_312486

open scoped TensorProduct

namespace ZetaAux

variable (k A : Type*) [Field k] [Ring A] [Algebra k A]

noncomputable def G : A →ₗ[k] A →ₗ[k] (A ⊗[k] A) :=
  TensorProduct.mk k A A - (LinearMap.mul k A).compr₂ ((TensorProduct.mk k A A).flip 1)

lemma G_apply (a b : A) : G k A a b = a ⊗ₜ b - (a * b) ⊗ₜ (1 : A) := by
  simp [G]

noncomputable def H : (A ⧸ (k ∙ (1 : A))) →ₗ[k] (A →ₗ[k] A ⊗[k] A) :=
  (k ∙ (1 : A)).liftQ (G k A).flip (by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext a
    simp [G])

noncomputable def ψ : A ⊗[k] (A ⧸ (k ∙ (1 : A))) →ₗ[k] A ⊗[k] A :=
  TensorProduct.lift (H k A).flip

lemma ψ_tmul (a b : A) :
    ψ k A (a ⊗ₜ[k] (Submodule.Quotient.mk b : A ⧸ (k ∙ (1 : A)))) =
      a ⊗ₜ b - (a * b) ⊗ₜ (1 : A) := by
  simp [ψ, H, G_apply]

lemma mk_one : (Submodule.Quotient.mk (1 : A) : A ⧸ (k ∙ (1 : A))) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self 1)

lemma ψ_lTensor (x : A ⊗[k] A) :
    ψ k A (((k ∙ (1 : A)).mkQ).lTensor A x) = x - (LinearMap.mul' k A x) ⊗ₜ[k] (1 : A) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [ψ_tmul, LinearMap.mul'_apply]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, TensorProduct.add_tmul]
    abel

lemma mul_ψ (y : A ⊗[k] (A ⧸ (k ∙ (1 : A)))) : LinearMap.mul' k A (ψ k A y) = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a q =>
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp [ψ_tmul, LinearMap.mul'_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_312486.main := by
  intro k A _ _ _
  let g : A ⊗[k] (A ⧸ (k ∙ (1 : A))) →ₗ[k] LinearMap.ker (LinearMap.mul' k A) :=
    LinearMap.codRestrict _ (ZetaAux.ψ k A) (fun y => LinearMap.mem_ker.mpr (ZetaAux.mul_ψ k A y))
  have h1 : (((k ∙ (1 : A)).mkQ.lTensor A) ∘ₗ (LinearMap.ker (LinearMap.mul' k A)).subtype) ∘ₗ g
      = LinearMap.id := by
    apply TensorProduct.ext'
    intro a q
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp [g, ZetaAux.ψ_tmul, ZetaAux.mk_one]
  have h2 : g ∘ₗ (((k ∙ (1 : A)).mkQ.lTensor A) ∘ₗ (LinearMap.ker (LinearMap.mul' k A)).subtype)
      = LinearMap.id := by
    ext x
    have hx := LinearMap.mem_ker.mp x.2
    simp [g, ZetaAux.ψ_lTensor, hx]
  exact ⟨LinearEquiv.ofLinearMap _ g h1 h2, fun x => rfl⟩
