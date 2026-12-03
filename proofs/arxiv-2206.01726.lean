import OMAStatements.S_arxiv_2206_01726
import Mathlib

namespace Ax220601726

open scoped InnerProductSpace

theorem main' (k : ℕ) (F : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin k))
    (hrank : Module.finrank ℝ ↥(F ⊔ Submodule.span ℝ {v₁, v₂}) = Module.finrank ℝ F + 2) :
    Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) ≤
      Metric.infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) * ‖v₂‖ /
      Metric.infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := by
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = F.starProjection v₁ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = F.starProjection v₂ := ⟨_, rfl⟩
  have ha₁F : a₁ ∈ F := by
    rw [ha₁]
    exact F.starProjection_apply_mem v₁
  have ha₂F : a₂ ∈ F := by
    rw [ha₂]
    exact F.starProjection_apply_mem v₂
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = v₁ - a₁ := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = v₂ - a₂ := ⟨_, rfl⟩
  have orth₁ : ∀ f ∈ F, ⟪w₁, f⟫_ℝ = 0 := by
    intro f hf
    rw [hw₁, ha₁]
    exact Submodule.starProjection_inner_eq_zero v₁ f hf
  have orth₂ : ∀ f ∈ F, ⟪w₂, f⟫_ℝ = 0 := by
    intro f hf
    rw [hw₂, ha₂]
    exact Submodule.starProjection_inner_eq_zero v₂ f hf
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪w₁, w₂⟫_ℝ := ⟨_, rfl⟩
  have I1 : ∀ y ∈ (F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))),
      ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - c ^ 2 ≤ dist v₁ y ^ 2 * ‖w₂‖ ^ 2 := by
    intro y hy
    obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hg
    obtain ⟨z, hz⟩ : ∃ z, z = a₁ - f - s • a₂ := ⟨_, rfl⟩
    have hzF : z ∈ F := by
      rw [hz]
      exact F.sub_mem (F.sub_mem ha₁F hf) (F.smul_mem s ha₂F)
    have e : v₁ - (f + s • v₂) = (w₁ - s • w₂) + z := by
      rw [hw₁, hw₂, hz]
      module
    have hin : ⟪w₁ - s • w₂, z⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, orth₁ z hzF, orth₂ z hzF]
      ring
    have h1 : dist v₁ (f + s • v₂) ^ 2 = ‖w₁ - s • w₂‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [dist_eq_norm, e, norm_add_sq_real, hin]
      ring
    have h2 : ‖w₁ - s • w₂‖ ^ 2 = ‖w₁‖ ^ 2 - 2 * s * c + s ^ 2 * ‖w₂‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, ← hc, mul_pow, Real.norm_eq_abs,
        sq_abs]
      ring
    rw [h1, h2]
    nlinarith [sq_nonneg (c - s * ‖w₂‖ ^ 2), mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖w₂‖)]
  have hcl₁ : IsClosed ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
      Set (EuclideanSpace ℝ (Fin k))) := Submodule.closed_of_finiteDimensional _
  have hcl₂ : IsClosed ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
      Set (EuclideanSpace ℝ (Fin k))) := Submodule.closed_of_finiteDimensional _
  obtain ⟨y₁, hy₁, hd₁⟩ := hcl₁.exists_infDist_eq_dist ⟨0, Submodule.zero_mem _⟩ v₁
  obtain ⟨d₁, hd₁def⟩ : ∃ d₁, d₁ = Metric.infDist v₁
      ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂def⟩ : ∃ d₂, d₂ = Metric.infDist v₂
      ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := ⟨_, rfl⟩
  rw [← hd₁def, ← hd₂def]
  have hG1 : ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - c ^ 2 ≤ d₁ ^ 2 * ‖w₂‖ ^ 2 := by
    rw [hd₁def, hd₁]
    exact I1 y₁ hy₁
  have hnot : v₂ ∉ (F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := by
    intro hmem
    have hle : F ⊔ Submodule.span ℝ {v₁, v₂} ≤ F ⊔ ℝ ∙ v₁ := by
      apply sup_le le_sup_left
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact hmem
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank F (ℝ ∙ v₁)
    have h3 : Module.finrank ℝ (ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) ≤ 1 := by
      have h4 := finrank_span_le_card ({v₁} : Set (EuclideanSpace ℝ (Fin k))) (R := ℝ)
      simpa using h4
    omega
  have hd₂pos : 0 < d₂ := by
    rw [hd₂def]
    exact (hcl₂.notMem_iff_infDist_pos ⟨0, Submodule.zero_mem _⟩).mp hnot
  have hd₁nn : 0 ≤ d₁ := by
    rw [hd₁def]
    exact Metric.infDist_nonneg
  have hw₂le : ‖w₂‖ ^ 2 ≤ ‖v₂‖ ^ 2 := by
    have e : v₂ = w₂ + a₂ := by
      rw [hw₂]
      abel
    have h := norm_add_sq_real w₂ a₂
    rw [← e, orth₂ a₂ ha₂F] at h
    nlinarith [sq_nonneg ‖a₂‖]
  have hmain : ‖w₁‖ * d₂ ≤ d₁ * ‖v₂‖ := by
    by_cases hA : ‖w₁‖ = 0
    · rw [hA, zero_mul]
      exact mul_nonneg hd₁nn (norm_nonneg _)
    · have hApos : 0 < ‖w₁‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA)) 2
      obtain ⟨t, ht⟩ : ∃ t, t = c / ‖w₁‖ ^ 2 := ⟨_, rfl⟩
      have hmemy : a₂ - t • a₁ + t • v₁
          ∈ (F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :=
        Submodule.add_mem _ (Submodule.mem_sup_left (F.sub_mem ha₂F (F.smul_mem t ha₁F)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)))
      have hle := Metric.infDist_le_dist_of_mem (x := v₂) hmemy
      rw [← hd₂def] at hle
      have e : v₂ - (a₂ - t • a₁ + t • v₁) = w₂ - t • w₁ := by
        rw [hw₁, hw₂]
        module
      rw [dist_eq_norm, e] at hle
      have h2 : ‖w₂ - t • w₁‖ ^ 2 = ‖w₂‖ ^ 2 - 2 * t * c + t ^ 2 * ‖w₁‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, real_inner_comm, ← hc, mul_pow,
          Real.norm_eq_abs, sq_abs]
        ring
      have h3 : d₂ ^ 2 ≤ ‖w₂ - t • w₁‖ ^ 2 := pow_le_pow_left₀ hd₂pos.le hle 2
      have h4 : ‖w₂ - t • w₁‖ ^ 2 * ‖w₁‖ ^ 2 = ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - c ^ 2 := by
        rw [h2, ht]
        field_simp
        ring
      have h5 : (‖w₁‖ * d₂) ^ 2 ≤ (d₁ * ‖v₂‖) ^ 2 := by
        have h6 : (‖w₁‖ * d₂) ^ 2 ≤ ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - c ^ 2 := by
          rw [← h4, mul_pow]
          nlinarith [mul_le_mul_of_nonneg_right h3 hApos.le]
        have h7 : ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - c ^ 2 ≤ (d₁ * ‖v₂‖) ^ 2 := by
          rw [mul_pow]
          nlinarith [mul_le_mul_of_nonneg_left hw₂le (sq_nonneg d₁), hG1]
        linarith
      exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hd₂pos.le)
        (mul_nonneg hd₁nn (norm_nonneg _))).mp h5
  have h0 : Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) ≤ ‖w₁‖ := by
    have h := Metric.infDist_le_dist_of_mem (x := v₁)
      (s := (F : Set (EuclideanSpace ℝ (Fin k)))) ha₁F
    rw [dist_eq_norm, ← hw₁] at h
    exact h
  refine h0.trans ?_
  rw [le_div_iff₀ hd₂pos]
  exact hmain

end Ax220601726

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01726.main := fun k F v₁ v₂ hrank => Ax220601726.main' k F v₁ v₂ hrank
