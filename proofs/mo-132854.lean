import OMAStatements.S_mo_132854

namespace OMA.P_mo_132854

open OMA.S_mo_132854

theorem solution : ∀ (E F : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (J : E →ₗ[ℝ] E) (K : F →ₗ[ℝ] F)
    (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (η : F →ₗ[ℝ] F →ₗ[ℝ] ℝ),
    (∀ e, e ≠ 0 → 0 < ω e (J e)) →
    (∀ f, f ≠ 0 → 0 < η f (K f)) →
    (∀ x y, ω (J x) (J y) = ω x y) →
    (∀ x y, η (K x) (K y) = η x y) →
    (∀ e f, e ≠ 0 ∨ f ≠ 0 → 0 < ω e (J e) + η f (K f)) ∧
    (∀ e₁ e₂ f₁ f₂, ω (J e₁) (J e₂) + η (K f₁) (K f₂) = ω e₁ e₂ + η f₁ f₂) := by
  intro E F _ _ _ _ J K ω η hω_pos hη_pos hω_inv hη_inv
  have hω_nn : ∀ e, 0 ≤ ω e (J e) := fun e => by
    by_cases h : e = 0
    · subst h; simp
    · exact le_of_lt (hω_pos e h)
  have hη_nn : ∀ f, 0 ≤ η f (K f) := fun f => by
    by_cases h : f = 0
    · subst h; simp
    · exact le_of_lt (hη_pos f h)
  refine ⟨fun e f hef => ?_, fun e₁ e₂ f₁ f₂ => by rw [hω_inv, hη_inv]⟩
  rcases hef with he | hf
  · linarith [hω_pos e he, hη_nn f]
  · linarith [hω_nn e, hη_pos f hf]

end OMA.P_mo_132854

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := OMA.P_mo_132854.solution
