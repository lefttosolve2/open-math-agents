import OMAStatements.S_arxiv_2205_00730

namespace OMA.P_arxiv_2205_00730

open OMA.S_arxiv_2205_00730
open Filter Topology

theorem solution : ∀ (P : Type) [Nonempty P] (F : P → ℝ → ℝ),
    (∀ p, ContinuousOn (F p) (Set.Icc 0 1)) → (∀ p, ConvexOn ℝ (Set.Icc 0 1) (F p)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, BddAbove (Set.range fun p => F p t)) →
    ContinuousOn (fun t => ⨆ p, F p t) (Set.Icc 0 1) := by
  intro P _ F hcont hconv hbdd
  let f : ℝ → ℝ := fun t => ⨆ p, F p t
  have hf_conv : ConvexOn ℝ (Set.Icc 0 1) f := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    dsimp only [f]
    refine ciSup_le fun p => ?_
    have hp := (hconv p).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hp ⊢
    have hpx : F p x ≤ ⨆ q, F q x := le_ciSup (hbdd x hx) p
    have hpy : F p y ≤ ⨆ q, F q y := le_ciSup (hbdd y hy) p
    nlinarith
  have hf_lsc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0,
      ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] t, f t - ε < f s := by
    intro t ht ε hε
    obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup (show f t - ε / 2 < ⨆ q, F q t by linarith)
    have hFp_ev : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] t, F p t - ε / 2 < F p s := by
      have hopen : Set.Ioi (F p t - ε / 2) ∈ 𝓝 (F p t) :=
        Ioi_mem_nhds (by linarith)
      exact hcont p t ht hopen
    filter_upwards [hFp_ev, self_mem_nhdsWithin] with s hs_lt hs_mem
    have hle : F p s ≤ f s := le_ciSup (hbdd s hs_mem) p
    linarith
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hlsc := hf_lsc 0 ht ε hε
    have hlin : Tendsto (fun s : ℝ => f 0 + s * (f 1 - f 0)) (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 (f 0)) := by
      have hc : Continuous (fun s : ℝ => f 0 + s * (f 1 - f 0)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Icc (0 : ℝ) 1))
    have husc : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] 0, f 0 + s * (f 1 - f 0) < f 0 + ε :=
      hlin (Iio_mem_nhds (by linarith))
    filter_upwards [hlsc, husc, self_mem_nhdsWithin] with s hs_lo hs_hi hs_mem
    have hs_le : f s ≤ f 0 + s * (f 1 - f 0) := by
      have h := hf_conv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        (show 0 ≤ 1 - s by linarith [hs_mem.2]) hs_mem.1 (by ring)
      simp only [smul_eq_mul] at h
      have hs_eq : (1 - s) * 0 + s * 1 = s := by ring
      rw [hs_eq] at h
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · by_cases ht1 : t = 1
    · subst ht1
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have hlsc := hf_lsc 1 ht ε hε
      have hlin : Tendsto (fun s : ℝ => f 1 + (1 - s) * (f 0 - f 1)) (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (f 1)) := by
        have hc : Continuous (fun s : ℝ => f 1 + (1 - s) * (f 0 - f 1)) := by fun_prop
        simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Icc (0 : ℝ) 1))
      have husc : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] 1, f 1 + (1 - s) * (f 0 - f 1) < f 1 + ε :=
        hlin (Iio_mem_nhds (by linarith))
      filter_upwards [hlsc, husc, self_mem_nhdsWithin] with s hs_lo hs_hi hs_mem
      have hs_le : f s ≤ f 1 + (1 - s) * (f 0 - f 1) := by
        have h := hf_conv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
          (show 0 ≤ 1 - s by linarith [hs_mem.2]) hs_mem.1 (by ring)
        simp only [smul_eq_mul] at h
        have hs_eq : (1 - s) * 0 + s * 1 = s := by ring
        rw [hs_eq] at h
        linarith
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      have hcont_ioo : ContinuousOn f (Set.Ioo 0 1) :=
        (hf_conv.subset Set.Ioo_subset_Icc_self (convex_Ioo 0 1)).continuousOn isOpen_Ioo
      exact (hcont_ioo.continuousAt (isOpen_Ioo.mem_nhds ht_ioo)).continuousWithinAt

end OMA.P_arxiv_2205_00730

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730.main := OMA.P_arxiv_2205_00730.solution
