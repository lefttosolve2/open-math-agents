import OMAStatements.S_arxiv_2407_04837
import Mathlib

open OMA.S_arxiv_2407_04837 Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04837.main := by
  intro n r p C hr hCc hCne hC
  have hfd : ∀ i (x y : Plane), dist (homothety (r i) (p i) x) (homothety (r i) (p i) y) =
      (r i : ℝ) * dist x y := by
    intro i x y
    have : homothety (r i) (p i) x - homothety (r i) (p i) y = (r i : ℝ) • (x - y) := by
      unfold homothety; module
    rw [dist_eq_norm, dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (r i).coe_nonneg]
  have hfix : ∀ i, homothety (r i) (p i) (p i) = p i := by
    intro i; unfold homothety; module
  have hfp : ∀ i (x : Plane), dist (homothety (r i) (p i) x) (p i) = (r i : ℝ) * dist x (p i) := by
    intro i x
    have := hfd i x (p i)
    rwa [hfix] at this
  have hsub : ∀ i x, x ∈ C → homothety (r i) (p i) x ∈ C := by
    intro i x hx
    rw [hC]
    exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  have hcov : ∀ x ∈ C, ∃ i, ∃ y ∈ C, homothety (r i) (p i) y = x := by
    intro x hx
    rw [hC] at hx
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, y, hy, rfl⟩
  have hclosed : IsClosed C := hCc.isClosed
  have hpC : ∀ i, p i ∈ C := by
    intro i
    obtain ⟨x0, hx0⟩ := hCne
    have hiter : ∀ k : ℕ, (homothety (r i) (p i))^[k] x0 ∈ C ∧
        dist ((homothety (r i) (p i))^[k] x0) (p i) = (r i : ℝ) ^ k * dist x0 (p i) := by
      intro k
      induction k with
      | zero => simp [hx0]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hsub i _ ih.1, ?_⟩
        rw [hfp, ih.2, pow_succ]; ring
    have hlim : Tendsto (fun k : ℕ => (homothety (r i) (p i))^[k] x0) atTop (𝓝 (p i)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h0 : Tendsto (fun k : ℕ => (r i : ℝ) ^ k * dist x0 (p i)) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r i).coe_nonneg
          (by exact_mod_cast (hr i).2)).mul_const (dist x0 (p i))
        simpa using this
      exact h0.congr (fun k => ((hiter k).2).symm)
    exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall (fun k => (hiter k).1))
  have hKcomp : IsCompact (convexHull ℝ (Set.range p)) :=
    (Set.finite_range p).isCompact_convexHull ℝ
  have hKne : (convexHull ℝ (Set.range p)).Nonempty := by
    obtain ⟨x0, hx0⟩ := hCne
    obtain ⟨i, -, -, -⟩ := hcov x0 hx0
    exact ⟨p i, subset_convexHull ℝ _ (Set.mem_range_self i)⟩
  have hKmap : ∀ i q, q ∈ convexHull ℝ (Set.range p) →
      homothety (r i) (p i) q ∈ convexHull ℝ (Set.range p) := by
    intro i q hq
    have hpi : p i ∈ convexHull ℝ (Set.range p) := subset_convexHull ℝ _ (Set.mem_range_self i)
    have hr1 : (r i : ℝ) < 1 := by exact_mod_cast (hr i).2
    exact (convex_convexHull ℝ _) hq hpi (r i).coe_nonneg (by linarith) (by ring)
  have hCK : C ⊆ convexHull ℝ (Set.range p) := by
    obtain ⟨xs, hxs, hmax⟩ := hCc.exists_isMaxOn hCne
      (Metric.continuous_infDist_pt (convexHull ℝ (Set.range p))).continuousOn
    rw [isMaxOn_iff] at hmax
    obtain ⟨i, y, hy, hyx⟩ := hcov xs hxs
    obtain ⟨q, hq, hqd⟩ := hKcomp.exists_infDist_eq_dist hKne y
    have h1 : Metric.infDist xs (convexHull ℝ (Set.range p)) ≤
        (r i : ℝ) * Metric.infDist y (convexHull ℝ (Set.range p)) := by
      rw [hqd, ← hfd, hyx]
      exact Metric.infDist_le_dist_of_mem (hKmap i q hq)
    have h2 := hmax y hy
    have h3 : (0 : ℝ) ≤ Metric.infDist xs (convexHull ℝ (Set.range p)) := Metric.infDist_nonneg
    have hr1 : (r i : ℝ) < 1 := by exact_mod_cast (hr i).2
    have hr0 : (0 : ℝ) ≤ r i := (r i).coe_nonneg
    have h4 : Metric.infDist xs (convexHull ℝ (Set.range p)) = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne h3 (Ne.symm hne)
      nlinarith [mul_le_mul_of_nonneg_left h2 hr0, mul_pos (sub_pos.mpr hr1) hpos]
    intro z hz
    rw [hKcomp.isClosed.mem_iff_infDist_zero hKne]
    have h5 := hmax z hz
    rw [h4] at h5
    exact le_antisymm h5 Metric.infDist_nonneg
  apply Set.Subset.antisymm
  · exact convexHull_min hCK (convex_convexHull ℝ _)
  · exact convexHull_mono (Set.range_subset_iff.mpr hpC)
