import OMAStatements.S_mo_407804
import Mathlib

/-!
# Bochner-induced integral of a tempered-distribution-valued map (MathOverflow 407804)

Given a continuously embedded Hilbert space `j : H →L[ℂ] 𝓢'(E, ℂ)` and an a.e. representative
`f : Ω → H` of `Φ` with `Integrable f μ`, the element `T := j (∫ ω, f ω ∂μ)` satisfies
`T φ = ∫ ω, Φ ω φ ∂μ` for every Schwartz function `φ` by commuting the continuous linear
functional `h ↦ (j h) φ` with the Bochner integral, and is unique by extensionality on `𝓢(E, ℂ)`.
-/

open MeasureTheory SchwartzMap

theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hae
  have heval : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (j (∫ ω, f ω ∂μ)) φ = ∫ ω, Φ ω φ ∂μ := by
    intro φ
    let L : H →L[ℂ] ℂ :=
      { toLinearMap :=
          { toFun := fun h => (j h) φ
            map_add' := fun h₁ h₂ => by simp
            map_smul' := fun c h => by simp }
        cont := (by continuity : Continuous (fun T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) => T φ)).comp
          j.continuous }
    have hL : L (∫ ω, f ω ∂μ) = ∫ ω, L (f ω) ∂μ := (L.integral_comp_comm hf).symm
    have hcongr : ∫ ω, L (f ω) ∂μ = ∫ ω, Φ ω φ ∂μ :=
      integral_congr_ae (hae.mono fun ω hω => by simp [L, hω])
    simpa [L] using hL.trans hcongr
  refine ⟨j (∫ ω, f ω ∂μ), heval, fun T hT => ?_⟩
  ext φ
  exact (hT φ).trans (heval φ).symm
