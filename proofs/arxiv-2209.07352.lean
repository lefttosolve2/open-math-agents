import OMAStatements.S_arxiv_2209_07352
import Mathlib

open scoped ContDiff
open Set Filter Topology

namespace OMA.S_arxiv_2209_07352

lemma local_icc (I : Set ℝ) (hI : I.OrdConnected) (z : ℝ) (hz : z ∈ I) :
    ∃ a b : ℝ, a ∈ I ∧ b ∈ I ∧ a ≤ z ∧ z ≤ b ∧ Icc a b ⊆ I ∧ Icc a b ∈ 𝓝[I] z := by
  by_cases hl : ∃ y ∈ I, y < z <;> by_cases hr : ∃ y ∈ I, z < y
  · obtain ⟨a, ha, haz⟩ := hl
    obtain ⟨b, hb, hzb⟩ := hr
    exact ⟨a, b, ha, hb, haz.le, hzb.le, hI.out ha hb,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds haz hzb)⟩
  · obtain ⟨a, ha, haz⟩ := hl
    push_neg at hr
    refine ⟨a, z, ha, hz, haz.le, le_rfl, hI.out ha hz, ?_⟩
    rw [mem_nhdsWithin]
    exact ⟨Ioi a, isOpen_Ioi, haz, fun y ⟨hy1, hy2⟩ => ⟨le_of_lt hy1, hr y hy2⟩⟩
  · push_neg at hl
    obtain ⟨b, hb, hzb⟩ := hr
    refine ⟨z, b, hz, hb, le_rfl, hzb.le, hI.out hz hb, ?_⟩
    rw [mem_nhdsWithin]
    exact ⟨Iio b, isOpen_Iio, hzb, fun y ⟨hy1, hy2⟩ => ⟨hl y hy2, le_of_lt hy1⟩⟩
  · push_neg at hl hr
    refine ⟨z, z, hz, hz, le_rfl, le_rfl, hI.out hz hz, ?_⟩
    rw [mem_nhdsWithin]
    exact ⟨univ, isOpen_univ, trivial, fun y ⟨_, hy2⟩ => ⟨hl y hy2, hr y hy2⟩⟩

end OMA.S_arxiv_2209_07352

open OMA.S_arxiv_2209_07352 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07352.main := by
  intro B I hI h0 V hV
  by_cases hsub : I.Subsingleton
  · refine ⟨0, contDiffOn_const, fun z hz => ?_⟩
    exact HasFDerivWithinAt.of_subsingleton hsub
  · obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Set.not_subsingleton_iff.mp hsub
    set W : ℝ → ℝ := fun t => V t * t ^ B with hW
    have hWs : ContDiffOn ℝ ∞ W I := hV.mul (contDiffOn_id.pow B)
    have hWc : ContinuousOn W I := hWs.continuousOn
    set c := x₁
    set G : ℝ → ℝ := fun x => ∫ t in c..x, W t with hG
    have hGd : ∀ z ∈ I, HasDerivWithinAt G (W z) I z := by
      intro z hz
      obtain ⟨a, b, ha, hb, haz, hzb, hab, hmem⟩ := local_icc I hI z hz
      have : Fact (z ∈ Icc a b) := ⟨⟨haz, hzb⟩⟩
      have hint : IntervalIntegrable W MeasureTheory.volume c z :=
        (hWc.mono (hI.uIcc_subset hx₁ hz)).intervalIntegrable
      have h1 : HasDerivWithinAt G (W z) (Icc a b) z :=
        intervalIntegral.integral_hasDerivWithinAt_right hint
          ((hWc.mono hab).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z)
          ((hWc.mono hab) z ⟨haz, hzb⟩)
      exact h1.mono_of_mem_nhdsWithin hmem
    have huniq : UniqueDiffOn ℝ I := by
      apply uniqueDiffOn_convex hI.convex
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(x₁ + x₂) / 2, by
          rw [mem_interior_iff_mem_nhds]
          exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) (hI.out hx₁ hx₂)⟩
      · exact ⟨(x₁ + x₂) / 2, by
          rw [mem_interior_iff_mem_nhds]
          exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) (hI.out hx₂ hx₁)⟩
    have hGs : ContDiffOn ℝ ∞ G I := by
      rw [contDiffOn_infty_iff_derivWithin huniq]
      refine ⟨fun z hz => (hGd z hz).differentiableWithinAt, ?_⟩
      exact hWs.congr fun z hz => (hGd z hz).derivWithin (huniq z hz)
    have hpow : ∀ x ∈ I, x ^ (B + 1) ≠ 0 := fun x hx =>
      pow_ne_zero _ (fun h => h0 (h ▸ hx))
    refine ⟨fun x => G x / x ^ (B + 1), hGs.div (contDiffOn_id.pow _) hpow, fun z hz => ?_⟩
    refine (hGd z hz).congr (fun x hx => ?_) ?_
    · simp only; rw [div_mul_cancel₀ _ (hpow x hx)]
    · simp only; rw [div_mul_cancel₀ _ (hpow z hz)]
