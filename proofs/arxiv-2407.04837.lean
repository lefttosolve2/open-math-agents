import OMAStatements.S_arxiv_2407_04837

open OMA.S_arxiv_2407_04837 Metric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04837.main := by
  intro n r p C hr hC hne hfix
  set K := convexHull ℝ (Set.range p) with hK
  have hhom : ∀ i x, homothety (r i) (p i) x = p i + (r i : ℝ) • (x - p i) := by
    intro i x; simp only [homothety, smul_sub, sub_smul, one_smul]; abel
  have hmaps : ∀ i, ∀ x ∈ C, homothety (r i) (p i) x ∈ C := by
    intro i x hx
    rw [hfix]
    exact Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩
  -- each p i lies in C
  have hpC : ∀ i, p i ∈ C := by
    intro i
    obtain ⟨x0, hx0⟩ := hne
    have hiter : ∀ k : ℕ, (homothety (r i) (p i))^[k] x0 = p i + ((r i : ℝ) ^ k) • (x0 - p i) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hhom]
        simp only [add_sub_cancel_left, smul_smul, pow_succ]
        ring_nf
    have hmem : ∀ k : ℕ, (homothety (r i) (p i))^[k] x0 ∈ C := by
      intro k
      induction k with
      | zero => exact hx0
      | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps i _ ih
    have htend : Filter.Tendsto (fun k : ℕ => (homothety (r i) (p i))^[k] x0) Filter.atTop
        (nhds (p i)) := by
      simp only [hiter]
      have h0 : Filter.Tendsto (fun k : ℕ => ((r i : ℝ) ^ k)) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by exact_mod_cast (hr i).2)
      have := (h0.smul_const (x0 - p i)).const_add (p i)
      simpa using this
    exact hC.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
  apply Set.Subset.antisymm
  · -- C ⊆ K
    have hKc : IsCompact K := by rw [hK]; exact (Set.finite_range p).isCompact_convexHull ℝ
    have hKconv : Convex ℝ K := convex_convexHull ℝ _
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨i0, _⟩ : ∃ i, p i = p i := by
      by_contra h
      push Not at h
      have : x0 ∈ ⋃ i, homothety (r i) (p i) '' C := hfix ▸ hx0
      obtain ⟨i, _⟩ := Set.mem_iUnion.1 this
      exact h i rfl
    have hKne : K.Nonempty := ⟨p i0, subset_convexHull ℝ _ ⟨i0, rfl⟩⟩
    have hpK : ∀ i, p i ∈ K := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
    have hcontr : ∀ i y, infDist (homothety (r i) (p i) y) K ≤ (r i : ℝ) * infDist y K := by
      intro i y
      have hri : (0 : ℝ) < r i := by exact_mod_cast (hr i).1
      have : infDist (homothety (r i) (p i) y) K / (r i : ℝ) ≤ infDist y K := by
        rw [le_infDist hKne]
        intro k hk
        rw [div_le_iff₀ hri]
        have hfk : homothety (r i) (p i) k ∈ K := by
          rw [homothety]
          exact hKconv hk (hpK i) (by positivity)
            (by have := (hr i).2; rw [sub_nonneg]; exact_mod_cast this.le) (by ring)
        calc infDist (homothety (r i) (p i) y) K
            ≤ dist (homothety (r i) (p i) y) (homothety (r i) (p i) k) := infDist_le_dist_of_mem hfk
          _ = dist y k * (r i : ℝ) := by
            rw [hhom, hhom, dist_eq_norm, dist_eq_norm]
            rw [show p i + (r i : ℝ) • (y - p i) - (p i + (r i : ℝ) • (k - p i)) =
              (r i : ℝ) • (y - k) by rw [smul_sub, smul_sub, smul_sub]; abel]
            rw [norm_smul, Real.norm_of_nonneg hri.le, mul_comm]
      rwa [div_le_iff₀ hri, mul_comm] at this
    obtain ⟨xm, hxmC, hxmax⟩ := hC.exists_isMaxOn ⟨x0, hx0⟩
      (continuous_infDist_pt K).continuousOn
    have hM0 : infDist xm K = 0 := by
      have : xm ∈ ⋃ i, homothety (r i) (p i) '' C := hfix ▸ hxmC
      obtain ⟨i, y, hy, hyx⟩ := Set.mem_iUnion.1 this
      have h1 := hcontr i y
      rw [hyx] at h1
      have h2 : infDist y K ≤ infDist xm K := hxmax hy
      have hri1 : (r i : ℝ) < 1 := by exact_mod_cast (hr i).2
      have h0 := infDist_nonneg (x := xm) (s := K)
      have h0' := infDist_nonneg (x := y) (s := K)
      have hri0 : (0 : ℝ) ≤ r i := (r i).2
      nlinarith
    have hCK : C ⊆ K := by
      intro x hx
      have hx0 : infDist x K = 0 := le_antisymm (hM0 ▸ hxmax hx) infDist_nonneg
      exact (hKc.isClosed.mem_iff_infDist_zero hKne).2 hx0
    exact convexHull_min hCK (convex_convexHull ℝ _)
  · exact convexHull_mono (by rintro _ ⟨i, rfl⟩; exact hpC i)
