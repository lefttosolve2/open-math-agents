import OMAStatements.S_arxiv_2206_01726
import Mathlib

open scoped RealInnerProductSpace

namespace OMAAux220601726

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distance to a subspace is attained at a point with the orthogonality property. -/
lemma infDist_eq_of_orth (K : Submodule ℝ E) {u v : E} (hv : v ∈ K)
    (h : ∀ w ∈ K, ⟪u - v, w⟫ = 0) : Metric.infDist u (K : Set E) = ‖u - v‖ := by
  rw [Metric.infDist_eq_iInf, (K.norm_eq_iInf_iff_inner_eq_zero hv).2 h]
  simp only [dist_eq_norm]
  rfl

/-- Gram determinant formula for the distance to `F ⊔ ℝ ∙ a`. -/
lemma key (F : Submodule ℝ E) (a b p q : E) (hp : p ∈ F) (hq : q ∈ F) (ua ub : E)
    (hua : a = p + ua) (hub : b = q + ub)
    (ha : ∀ g ∈ F, ⟪ua, g⟫ = 0) (hb : ∀ g ∈ F, ⟪ub, g⟫ = 0) :
    (Metric.infDist b ((F ⊔ ℝ ∙ a : Submodule ℝ E) : Set E)) ^ 2 * ‖ua‖ ^ 2 =
      ‖ua‖ ^ 2 * ‖ub‖ ^ 2 - ⟪ua, ub⟫ ^ 2 := by
  subst hua hub
  by_cases h0 : ua = 0
  · simp [h0]
  have hn : ‖ua‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * ‖ua‖ ^ 2 = ⟪ua, ub⟫ :=
    ⟨⟪ua, ub⟫ / ‖ua‖ ^ 2, div_mul_cancel₀ _ hn⟩
  have hw : (q - c • p) + c • (p + ua) ∈ F ⊔ ℝ ∙ (p + ua) :=
    Submodule.add_mem_sup (F.sub_mem hq (F.smul_mem _ hp))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have e : (q + ub) - ((q - c • p) + c • (p + ua)) = ub - c • ua := by
    rw [smul_add]; abel
  have horth : ∀ x ∈ F ⊔ ℝ ∙ (p + ua),
      ⟪(q + ub) - ((q - c • p) + c • (p + ua)), x⟫ = 0 := by
    intro x hx
    obtain ⟨f, hf, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [e]
    simp only [inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      ha f hf, hb f hf, ha p hp, hb p hp, real_inner_self_eq_norm_sq, real_inner_comm ua ub]
    linear_combination (-t) * hc
  rw [infDist_eq_of_orth _ hw horth, e, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm ua ub]
  linear_combination (c * ‖ua‖ ^ 2 - ⟪ua, ub⟫) * hc

end OMAAux220601726

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01726.main := by
  intro k F v₁ v₂ hfin
  have hpos : 0 < Metric.infDist v₂
      ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := by
    rw [← IsClosed.notMem_iff_infDist_pos (Submodule.closed_of_finiteDimensional _)
      ⟨0, Submodule.zero_mem _⟩]
    intro hmem
    have hle : F ⊔ Submodule.span ℝ {v₁, v₂} ≤ F ⊔ ℝ ∙ v₁ := by
      refine sup_le le_sup_left (Submodule.span_le.2 ?_)
      rintro x (rfl | rfl)
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact hmem
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank F (ℝ ∙ v₁)
    have h3 : Module.finrank ℝ (ℝ ∙ v₁) ≤ 1 :=
      (finrank_span_le_card ({v₁} : Set (EuclideanSpace ℝ (Fin k)))).trans (by simp)
    omega
  rw [le_div_iff₀ hpos]
  have hP1 : F.starProjection v₁ ∈ F := F.starProjection_apply_mem v₁
  have hP2 : F.starProjection v₂ ∈ F := F.starProjection_apply_mem v₂
  have o1 : ∀ g ∈ F, ⟪v₁ - F.starProjection v₁, g⟫ = 0 :=
    fun g hg => F.starProjection_inner_eq_zero v₁ g hg
  have o2 : ∀ g ∈ F, ⟪v₂ - F.starProjection v₂, g⟫ = 0 :=
    fun g hg => F.starProjection_inner_eq_zero v₂ g hg
  have d1 := OMAAux220601726.infDist_eq_of_orth F hP1 o1
  have d2 := OMAAux220601726.infDist_eq_of_orth F hP2 o2
  have k1 := OMAAux220601726.key F v₁ v₂ _ _ hP1 hP2 _ _ (by abel) (by abel) o1 o2
  have k2 := OMAAux220601726.key F v₂ v₁ _ _ hP2 hP1 _ _ (by abel) (by abel) o2 o1
  rw [real_inner_comm] at k2
  have hle : ‖v₂ - F.starProjection v₂‖ ≤ ‖v₂‖ := by
    rw [← d2]
    simpa using Metric.infDist_le_dist_of_mem (x := v₂) F.zero_mem
  have heq : ‖v₁ - F.starProjection v₁‖ * Metric.infDist v₂
      ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) =
      Metric.infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) * ‖v₂ - F.starProjection v₂‖ := by
    refine (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) Metric.infDist_nonneg)
      (mul_nonneg Metric.infDist_nonneg (norm_nonneg _))).1 ?_
    linear_combination k1 - k2
  rw [d1, heq]
  exact mul_le_mul_of_nonneg_left hle Metric.infDist_nonneg
