import OMAStatements.S_mo_198269
import Mathlib

namespace OMA.P198269

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The projection `x ↦ x - (χ x / χ w) • w` onto `ker χ` along `w`. -/
noncomputable def proj (χ : X →L[𝕜] 𝕜) (w : X) : X →L[𝕜] X :=
  ContinuousLinearMap.id 𝕜 X - (χ w)⁻¹ • χ.smulRight w

lemma proj_apply (χ : X →L[𝕜] 𝕜) (w x : X) : proj χ w x = x - ((χ w)⁻¹ * χ x) • w := by
  simp [proj, ContinuousLinearMap.smulRight_apply, smul_smul]

lemma proj_mem (χ : X →L[𝕜] 𝕜) (w : X) (hw : χ w ≠ 0) (x : X) :
    proj χ w x ∈ LinearMap.ker (χ : X →ₗ[𝕜] 𝕜) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, proj_apply, map_sub, map_smul, smul_eq_mul]
  field_simp
  ring

lemma proj_proj (χ η : X →L[𝕜] 𝕜) (w : X) (hχ : χ w ≠ 0) (hη : η w ≠ 0) (h : X) (h0 : χ h = 0) :
    proj χ w (proj η w h) = h := by
  rw [proj_apply, proj_apply, map_sub, map_smul, h0, smul_eq_mul]
  rw [sub_sub, sub_eq_self, ← add_smul]
  have : (η w)⁻¹ * η h + (χ w)⁻¹ * (0 - (η w)⁻¹ * η h * χ w) = 0 := by
    field_simp
    ring
  rw [this, zero_smul]

end OMA.P198269

open OMA.P198269 in
theorem OMA.solution : type_of% @OMA.S_mo_198269.main := by
  intro 𝕜 _ X _ _ _ φ ψ hφ _ hψ _
  obtain ⟨w, hφw, hψw⟩ : ∃ w : X, φ w ≠ 0 ∧ ψ w ≠ 0 := by
    obtain ⟨a, ha⟩ : ∃ a, φ a ≠ 0 := by
      by_contra h
      push_neg at h
      exact hφ (ContinuousLinearMap.ext h)
    obtain ⟨b, hb⟩ : ∃ b, ψ b ≠ 0 := by
      by_contra h
      push_neg at h
      exact hψ (ContinuousLinearMap.ext h)
    by_cases h1 : ψ a ≠ 0
    · exact ⟨a, ha, h1⟩
    by_cases h2 : φ b ≠ 0
    · exact ⟨b, h2, hb⟩
    push_neg at h1 h2
    exact ⟨a + b, by simp [h2, ha], by simp [h1, hb]⟩
  let T : LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) →L[𝕜] LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜) :=
    ((proj ψ w).comp (LinearMap.ker (φ : X →ₗ[𝕜] 𝕜)).subtypeL).codRestrict _
      (fun h => proj_mem ψ w hψw h)
  let S : LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜) →L[𝕜] LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) :=
    ((proj φ w).comp (LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜)).subtypeL).codRestrict _
      (fun h => proj_mem φ w hφw h)
  refine ⟨ContinuousLinearEquiv.equivOfInverse T S ?_ ?_⟩
  · intro h
    apply Subtype.ext
    have h0 : φ (h : X) = 0 := h.2
    exact proj_proj φ ψ w hφw hψw h h0
  · intro k
    apply Subtype.ext
    have h0 : ψ (k : X) = 0 := k.2
    exact proj_proj ψ φ w hψw hφw k h0
