import OMAStatements.S_mo_188358
import Mathlib

-- Problem: mo-188358
-- Upstream: https://mathoverflow.net/questions/188358
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux188358

open MeasureTheory

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Reflection in the `x`-axis. -/
noncomputable def R : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 2 => if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

lemma R_apply (p : E) (i : Fin 2) : R p i = if i = 1 then -(p i) else p i := by
  unfold R
  simp only [LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> simp

lemma R_R (p : E) : R (R p) = p := by
  ext i
  simp only [R_apply]
  split_ifs <;> simp

lemma R_axis (t : ℝ) : R (t • EuclideanSpace.single 0 (1 : ℝ)) = t • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  simp only [R_apply]
  fin_cases i <;> simp

lemma R_preimage (t z : ℝ) :
    R ⁻¹' ((fun p : E => ‖p - t • EuclideanSpace.single 0 (1 : ℝ)‖) ⁻¹' {z}) =
      (fun p : E => ‖p - t • EuclideanSpace.single 0 (1 : ℝ)‖) ⁻¹' {z} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  have : ‖R p - t • EuclideanSpace.single 0 (1 : ℝ)‖ = ‖p - t • EuclideanSpace.single 0 (1 : ℝ)‖ := by
    conv_lhs => rw [← R_axis t, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [this]

lemma integral_zero (g : E → ℝ) (hg : ∀ p, g (R p) = -g p) (t z : ℝ) :
    ∫ p in (fun p : E => ‖p - t • EuclideanSpace.single 0 (1 : ℝ)‖) ⁻¹' {z}, g p ∂μH[1] = 0 := by
  have h1 : MeasurePreserving (R : E → E) μH[1] μH[1] :=
    R.toIsometryEquiv.measurePreserving_hausdorffMeasure 1
  have h2 : MeasurableEmbedding (R : E → E) := R.toHomeomorph.measurableEmbedding
  have h3 := h1.setIntegral_preimage_emb h2 g
    ((fun p : E => ‖p - t • EuclideanSpace.single 0 (1 : ℝ)‖) ⁻¹' {z})
  rw [R_preimage] at h3
  simp only [hg, integral_neg] at h3
  linarith

end OMA.Aux188358

open OMA.Aux188358 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_188358.main := by
  let e1 : E := EuclideanSpace.single 1 (1 : ℝ)
  let φ : ContDiffBump e1 := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun p => φ p - φ (R p), ?_, ?_, ⟨e1, ?_⟩, ?_⟩
  · exact φ.contDiff.sub (φ.contDiff.comp R.contDiff)
  · have hc : HasCompactSupport (fun p : E => φ (R p)) :=
      φ.hasCompactSupport.comp_homeomorph R.toHomeomorph
    exact φ.hasCompactSupport.sub hc
  · have h1 : φ e1 = 1 := φ.one_of_mem_closedBall (by simp [φ])
    have h2 : φ (R e1) = 0 := by
      apply φ.zero_of_le_dist
      have : R e1 = -e1 := by
        ext i
        simp only [R_apply, e1]
        fin_cases i <;> simp
      rw [this, dist_eq_norm]
      have : -e1 - e1 = (-2 : ℝ) • e1 := by module
      rw [this, norm_smul]
      simp [e1, φ]
      norm_num
    simp [h1, h2]
  · intro t _ z
    exact integral_zero _ (fun p => by simp [R_R]) t z
