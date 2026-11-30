import OMAStatements.S_mo_351565
import Mathlib

/-! Disproof. Take `T = 1`. The irrational points of `(0, 1)` have measure `1`, so by inner
regularity they contain a compact set `K` of positive measure. Let `f` be the indicator function of
`K`, which is measurable. If `A` is a null subset of `[0, 1]`, some `t ∈ K` lies outside `A`. Fix
`δ > 0`. There is a rational `q` with `max (t - δ) 0 < q < t`; it is not in the closed set `K`, so an
open interval `I` around `q`, shrunk to lie in `(max (t - δ) 0, t)`, misses `K`. `I` has positive
measure, so it is not contained in the null set `N`, and any `s ∈ I \ N` gives
`|f t - f s| = |1 - 0| = 1`, contradicting `ε = 1`. -/

namespace OMA.P_mo_351565
open OMA.S_mo_351565 MeasureTheory Set

theorem result : ¬ (type_of% @OMA.S_mo_351565.main) := by
  intro h
  -- the irrational points of `(0, 1)`
  set S : Set ℝ := Ioo 0 1 \ range ((↑) : ℚ → ℝ) with hS
  have hSm : MeasurableSet S :=
    measurableSet_Ioo.diff (Set.countable_range _).measurableSet
  have hSvol : volume S = 1 := by
    rw [hS, measure_sdiff_null ((Set.countable_range _).measure_zero _), Real.volume_Ioo]
    simp
  obtain ⟨K, hKS, hKc, hKpos⟩ := hSm.exists_lt_isCompact_of_ne_top (by rw [hSvol]; simp)
    (show (0 : ENNReal) < volume S by rw [hSvol]; exact one_pos)
  have hKcl : IsClosed K := hKc.isClosed
  set f : ℝ → ℝ := K.indicator (fun _ => (1 : ℝ)) with hf
  have hfm : Measurable f := measurable_const.indicator hKcl.measurableSet
  obtain ⟨A, hA0, hA⟩ := h 1 one_pos f hfm
  -- a point of `K` outside `A`
  obtain ⟨t, htK, htA⟩ : ∃ t ∈ K, t ∉ A := by
    by_contra hcon
    push Not at hcon
    have hsub : K ⊆ A ∩ Icc 0 1 := fun x hx =>
      ⟨hcon x hx, Ioo_subset_Icc_self (hKS hx).1⟩
    have := measure_mono (μ := volume) hsub
    rw [hA0] at this
    exact absurd (le_antisymm this (zero_le)) hKpos.ne'
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := (hKS htK).1
  obtain ⟨δ, hδ, N, hN0, hN⟩ := hA t (Ioo_subset_Icc_self ht01) htA 1 one_pos
  set lo : ℝ := max (t - δ) 0 with hlo
  have hlot : lo < t := max_lt (by linarith) ht01.1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlot
  have hqK : (q : ℝ) ∉ K := fun hq => (hKS hq).2 ⟨q, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hKcl.isOpen_compl (q : ℝ) hqK
  set a : ℝ := max lo (q - r) with ha
  set b : ℝ := min t (q + r) with hb
  have hab : a < b := by
    rw [ha, hb]
    refine max_lt (lt_min hlot (by linarith)) (lt_min (by linarith) (by linarith))
  have hIK : ∀ s ∈ Ioo a b, s ∉ K := by
    intro s hs
    have h1 : q - r < s := lt_of_le_of_lt (le_max_right _ _) hs.1
    have h2 : s < q + r := lt_of_lt_of_le hs.2 (min_le_right _ _)
    have : s ∈ Metric.ball (q : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    exact hball this
  have hI01 : Ioo a b ⊆ Icc 0 1 := by
    intro s hs
    have h0 : 0 ≤ lo := le_max_right _ _
    have h1 : lo ≤ a := le_max_left _ _
    have h2 : b ≤ t := min_le_left _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2, ht01.2]⟩
  -- a point of the interval outside `N`
  obtain ⟨s, hsI, hsN⟩ : ∃ s ∈ Ioo a b, s ∉ N := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioo a b ⊆ N ∩ Icc 0 1 := fun x hx => ⟨hcon x hx, hI01 hx⟩
    have := measure_mono (μ := volume) hsub
    rw [hN0, Real.volume_Ioo] at this
    have : ENNReal.ofReal (b - a) = 0 := le_antisymm this (zero_le)
    rw [ENNReal.ofReal_eq_zero] at this
    linarith
  have hts : t - δ < s := by
    have h1 : t - δ ≤ lo := le_max_left _ _
    have h2 : lo ≤ a := le_max_left _ _
    linarith [hsI.1]
  have hst : s ≤ t := le_trans hsI.2.le (min_le_left _ _)
  have key := hN s (hI01 hsI) hts hst hsN
  rw [hf, Set.indicator_of_mem htK, Set.indicator_of_notMem (hIK s hsI)] at key
  norm_num at key

end OMA.P_mo_351565

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351565.main) := OMA.P_mo_351565.result
