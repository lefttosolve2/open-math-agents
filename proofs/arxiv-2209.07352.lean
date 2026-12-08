import OMAStatements.S_arxiv_2209_07352
import Mathlib

open scoped ContDiff
open Set Filter Topology intervalIntegral

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07352.main := by
  intro B I hI h0 V hV
  rcases I.subsingleton_or_nontrivial with hs | hnt
  · exact ⟨fun _ => 0, contDiffOn_const, fun z _ =>
      hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_subsingleton hs)⟩
  obtain ⟨a, ha⟩ := hnt.nonempty
  have hU : UniqueDiffOn ℝ I :=
    uniqueDiffOn_convex hI.convex (hI.convex.nontrivial_iff_nonempty_interior.1 hnt)
  have hg : ContDiffOn ℝ ∞ (fun t => V t * t ^ B) I := hV.mul (contDiffOn_id.pow B)
  have hW : ∀ z ∈ I, HasDerivWithinAt (fun u => ∫ t in a..u, V t * t ^ B) (V z * z ^ B) I z := by
    intro z hz
    have := hI
    have := hI.measurableSet.nhdsWithin_isMeasurablyGenerated z
    have : TendstoIxxClass Ioc (𝓟 I) (𝓟 I) :=
      tendstoIxxClass_of_subset fun _ _ => Ioc_subset_Icc_self
    have : FTCFilter z (𝓝[I] z) (𝓝[I] z) := { pure_le := pure_le_nhdsWithin hz, le_nhds := inf_le_left }
    exact integral_hasDerivWithinAt_right (hg.continuousOn.mono (hI.uIcc_subset ha hz)).intervalIntegrable
      (hg.continuousOn.stronglyMeasurableAtFilter_nhdsWithin hI.measurableSet z) (hg.continuousOn z hz)
  have hne : ∀ x ∈ I, x ^ (B + 1) ≠ 0 := fun x hx => pow_ne_zero _ fun h => h0 (h ▸ hx)
  exact ⟨fun x => (∫ t in a..x, V t * t ^ B) / x ^ (B + 1),
    ((contDiffOn_infty_iff_derivWithin hU).2 ⟨fun z hz => (hW z hz).differentiableWithinAt,
      hg.congr fun z hz => (hW z hz).derivWithin (hU z hz)⟩).div (contDiffOn_id.pow (B + 1)) hne,
    fun z hz => (hW z hz).congr_of_mem (fun x hx => div_mul_cancel₀ _ (hne x hx)) hz⟩
