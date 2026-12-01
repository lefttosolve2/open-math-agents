import OMAStatements.S_arxiv_2402_15311
import Mathlib

/-! Comparison by a first-crossing time. Put `w = u - v`; the hypothesis says
`w_i' > ∑_{j ∈ N i} a_ij (w_j - w_i)`. If some `w_i` becomes negative, let `t*` be the infimum of
the times `t ≥ 0` at which some coordinate is negative. By continuity and `w(0) ≥ 0`, all
coordinates are `≥ 0` at `t*`. A coordinate that is positive at `t*` stays positive just after
`t*`; a coordinate that vanishes at `t*` has derivative `> ∑ a_ij w_j(t*) ≥ 0` there, so it is
positive just after `t*` as well. Hence `w ≥ 0` on a right neighbourhood of `t*`, contradicting
the choice of `t*` as an infimum. -/

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0
  by_contra hcon
  push Not at hcon
  obtain ⟨t0, ht0, i0, hi0⟩ := hcon
  set w : ℝ → V → ℝ := fun t i => u t i - v t i with hw
  have hwd : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun s => w s i) (du t i - dv t i) (Set.Ici 0) t :=
    fun t ht i => (hu t ht i).sub (hv t ht i)
  have hcont : ∀ t, 0 ≤ t → ∀ i, ContinuousWithinAt (fun s => w s i) (Set.Ici 0) t :=
    fun t ht i => (hwd t ht i).continuousWithinAt
  have hineq' : ∀ t, 0 ≤ t → ∀ i,
      ∑ j ∈ N i, a t i j * (w t j - w t i) < du t i - dv t i := by
    intro t ht i
    have h := hineq t ht i
    have e : ∑ j ∈ N i, a t i j * (w t j - w t i) =
        ∑ j ∈ N i, a t i j * (u t j - u t i) - ∑ j ∈ N i, a t i j * (v t j - v t i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by simp only [w]; ring)
    linarith
  set S : Set ℝ := {t | 0 ≤ t ∧ ∃ i, w t i < 0} with hS
  have hSne : S.Nonempty := ⟨t0, ht0, i0, by simp only [w]; linarith⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  set ts := sInf S with hts
  have hts0 : 0 ≤ ts := le_csInf hSne (fun t ht => ht.1)
  have hA : ∀ i, 0 ≤ w ts i := by
    intro i
    by_contra hneg
    push Not at hneg
    rcases eq_or_lt_of_le hts0 with h | h
    · rw [← h] at hneg
      have := h0 i
      simp only [w] at hneg
      linarith
    · have hev : ∀ᶠ s in 𝓝[Set.Ici 0] ts, w s i < 0 := (hcont ts hts0 i) (Iio_mem_nhds hneg)
      rw [nhdsWithin_eq_nhds.2 (Ici_mem_nhds h)] at hev
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hs1 : max 0 (ts - ε / 2) < ts := max_lt h (by linarith)
      have hs3 : ts - ε / 2 ≤ max 0 (ts - ε / 2) := le_max_right _ _
      have hs2 : w (max 0 (ts - ε / 2)) i < 0 := by
        apply hball
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have := csInf_le hSbdd ⟨le_max_left 0 (ts - ε / 2), i, hs2⟩
      linarith
  have hC : ∀ i, ∀ᶠ s in 𝓝[>] ts, 0 ≤ w s i := by
    intro i
    have hsub : 𝓝[>] ts ≤ 𝓝[Set.Ici 0] ts :=
      nhdsWithin_mono _ (fun s hs => le_trans hts0 (le_of_lt hs))
    rcases (hA i).lt_or_eq with hpos | hzero
    · have hev : ∀ᶠ s in 𝓝[Set.Ici 0] ts, 0 < w s i := (hcont ts hts0 i) (Ioi_mem_nhds hpos)
      exact (Filter.Eventually.filter_mono hsub hev).mono fun s hs => hs.le
    · have hsum : 0 ≤ ∑ j ∈ N i, a ts i j * (w ts j - w ts i) := by
        refine Finset.sum_nonneg fun j hj => mul_nonneg (ha ts hts0 i j hj) ?_
        rw [← hzero]
        simpa using hA j
      have hdpos : 0 < du ts i - dv ts i := lt_of_le_of_lt hsum (hineq' ts hts0 i)
      have hd : HasDerivWithinAt (fun s => w s i) (du ts i - dv ts i) (Set.Ici ts) ts :=
        (hwd ts hts0 i).mono (Set.Ici_subset_Ici.2 hts0)
      have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl ts)).1 hd.Ioi_of_Ici
      filter_upwards [ht (Ioi_mem_nhds hdpos), self_mem_nhdsWithin] with s hs hs'
      have hs2 : 0 < slope (fun s => w s i) ts s := hs
      have hs3 : ts < s := hs'
      rw [slope_def_field] at hs2
      have hsub' : 0 < s - ts := sub_pos.2 hs3
      have : 0 < w s i - w ts i := (div_pos_iff_of_pos_right hsub').1 hs2
      linarith
  have hall : ∀ᶠ s in 𝓝[>] ts, ∀ i, 0 ≤ w s i := Filter.eventually_all.2 hC
  obtain ⟨u', hu', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  obtain ⟨s, hsS, hsu⟩ := exists_lt_of_csInf_lt hSne (show sInf S < u' from hu')
  have hts_s : ts ≤ s := csInf_le hSbdd hsS
  obtain ⟨_, j, hj⟩ := hsS
  rcases eq_or_lt_of_le hts_s with heq | hlt
  · rw [← heq] at hj
    linarith [hA j]
  · have := hsub ⟨hlt, hsu⟩ j
    linarith
