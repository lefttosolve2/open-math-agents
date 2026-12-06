import OMAStatements.S_arxiv_1901_04855
import Mathlib

namespace OMA.P_arxiv_1901_04855

lemma smoothTransition_nonneg (x : ℝ) : 0 ≤ Real.smoothTransition x :=
  Real.smoothTransition.nonneg x

lemma smoothTransition_le_one (x : ℝ) : Real.smoothTransition x ≤ 1 :=
  Real.smoothTransition.le_one x

lemma smoothTransition_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.smoothTransition x = 0 :=
  Real.smoothTransition.zero_of_nonpos hx

lemma smoothTransition_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.smoothTransition x = 1 :=
  Real.smoothTransition.one_of_one_le hx

lemma smoothTransition_contDiff (n : ℕ) : ContDiff ℝ n Real.smoothTransition :=
  Real.smoothTransition.contDiff

lemma bounded_iteratedDeriv_of_support_subset_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hsupp : ∀ x, x ∉ Set.Icc a b → f x = 0) (j : ℕ) :
    ∃ B : ℝ, ∀ x : ℝ, |iteratedDeriv j f x| ≤ B := by
  have hcont : Continuous (fun x => |iteratedDeriv j f x|) :=
    Continuous.abs ((hf j).continuous_iteratedDeriv j le_rfl)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
  refine ⟨max M 0, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc a b
  · exact le_trans (hM ⟨x, hx, rfl⟩) (le_max_left _ _)
  · have hnhds : f =ᶠ[nhds x] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      exact hsupp y hy
    have hderiv0 : iteratedDeriv j f x = 0 := by
      rw [hnhds.iteratedDeriv_eq]
      simp
    rw [hderiv0, abs_zero]
    exact le_max_right _ _

end OMA.P_arxiv_1901_04855

open OMA.P_arxiv_1901_04855 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := by
  intro δ hδ0 hδ1
  let fp : ℝ → ℝ := fun x =>
    Real.smoothTransition ((x + δ) / δ) * Real.smoothTransition ((1 + δ - x) / δ)
  let fm : ℝ → ℝ := fun x =>
    Real.smoothTransition (x / δ) * Real.smoothTransition ((1 - x) / δ)
  have hfp_smooth : ∀ n : ℕ, ContDiff ℝ n fp := fun n => by
    have h1 : ContDiff ℝ n (fun x : ℝ => (x + δ) / δ) :=
      ((contDiff_id.add contDiff_const).div_const δ)
    have h2 : ContDiff ℝ n (fun x : ℝ => (1 + δ - x) / δ) :=
      ((contDiff_const.sub contDiff_id).div_const δ)
    exact ((smoothTransition_contDiff n).comp h1).mul ((smoothTransition_contDiff n).comp h2)
  have hfm_smooth : ∀ n : ℕ, ContDiff ℝ n fm := fun n => by
    have h1 : ContDiff ℝ n (fun x : ℝ => x / δ) := contDiff_id.div_const δ
    have h2 : ContDiff ℝ n (fun x : ℝ => (1 - x) / δ) :=
      ((contDiff_const.sub contDiff_id).div_const δ)
    exact ((smoothTransition_contDiff n).comp h1).mul ((smoothTransition_contDiff n).comp h2)
  have hfp_supp : ∀ x, x ∉ Set.Icc (-δ) (1 + δ) → fp x = 0 := by
    intro x hx
    simp only [Set.mem_Icc, not_and, not_le] at hx
    by_cases hx1 : -δ ≤ x
    · have hx2 : 1 + δ < x := hx hx1
      have harg : (1 + δ - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      simp [fp, smoothTransition_zero_of_nonpos harg]
    · push_neg at hx1
      have harg : (x + δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      simp [fp, smoothTransition_zero_of_nonpos harg]
  have hfm_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → fm x = 0 := by
    intro x hx
    simp only [Set.mem_Icc, not_and, not_le] at hx
    by_cases hx1 : 0 ≤ x
    · have hx2 : 1 < x := hx hx1
      have harg : (1 - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      simp [fm, smoothTransition_zero_of_nonpos harg]
    · push_neg at hx1
      have harg : x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      simp [fm, smoothTransition_zero_of_nonpos harg]
  have hfp_cs : HasCompactSupport fp :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => by
      by_contra hnot
      exact hx (hfp_supp x hnot)
  have hfm_cs : HasCompactSupport fm :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => by
      by_contra hnot
      exact hx (hfm_supp x hnot)
  refine ⟨fp, fm, hfp_smooth, hfm_smooth, hfp_cs, hfm_cs,
    bounded_iteratedDeriv_of_support_subset_Icc hfp_smooth hfp_supp,
    bounded_iteratedDeriv_of_support_subset_Icc hfm_smooth hfm_supp, fun x => ?_⟩
  have hfp_nonneg : 0 ≤ fp x :=
    mul_nonneg (smoothTransition_nonneg _) (smoothTransition_nonneg _)
  have hfp_le_one : fp x ≤ 1 :=
    mul_le_one₀ (smoothTransition_le_one _) (smoothTransition_nonneg _) (smoothTransition_le_one _)
  have hfm_nonneg : 0 ≤ fm x :=
    mul_nonneg (smoothTransition_nonneg _) (smoothTransition_nonneg _)
  have hfm_le_one : fm x ≤ 1 :=
    mul_le_one₀ (smoothTransition_le_one _) (smoothTransition_nonneg _) (smoothTransition_le_one _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hx : x ∈ Set.Icc δ (1 - δ)
    · rw [Set.indicator_of_mem hx]
      rcases hx with ⟨hx1, hx2⟩
      have h1 : 1 ≤ x / δ := (one_le_div hδ0).mpr hx1
      have h2 : 1 ≤ (1 - x) / δ := (one_le_div hδ0).mpr (by linarith)
      simp [fm, smoothTransition_one_of_one_le h1, smoothTransition_one_of_one_le h2]
    · rw [Set.indicator_of_notMem hx]
      exact hfm_nonneg
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      exact hfm_le_one
    · rw [Set.indicator_of_notMem hx, hfm_supp x hx]
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      rcases hx with ⟨hx1, hx2⟩
      have h1 : 1 ≤ (x + δ) / δ := (one_le_div hδ0).mpr (by linarith)
      have h2 : 1 ≤ (1 + δ - x) / δ := (one_le_div hδ0).mpr (by linarith)
      simp [fp, smoothTransition_one_of_one_le h1, smoothTransition_one_of_one_le h2]
    · rw [Set.indicator_of_notMem hx]
      exact hfp_nonneg
  · by_cases hx : x ∈ Set.Icc (-δ) (1 + δ)
    · rw [Set.indicator_of_mem hx]
      exact hfp_le_one
    · rw [Set.indicator_of_notMem hx, hfp_supp x hx]
