import OMAStatements.S_arxiv_2402_15311

-- Problem: Scaling Limit of the Kuramoto Model on Random Geometric Graphs
-- Upstream: formal-conjectures statements/arxiv-2402.15311.lean:0 (declaration OMA.S_arxiv_2402_15311.main)
-- Credit: @pich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- The helper proves the comparison by a first-crossing-time argument.

theorem kuramoto_aux_nonneg {V : Type*} [Finite V] (N : V → Finset V) (a : ℝ → V → V → ℝ)
    (w D : ℝ → V → ℝ)
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ i : V, ∀ j ∈ N i, 0 ≤ a t i j)
    (hw : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => w s i) (D t i) (Set.Ici 0) t)
    (hD : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      ∑ j ∈ N i, a t i j * (w t j - w t i) < D t i)
    (h0 : ∀ i : V, 0 ≤ w 0 i) :
    ∀ t : ℝ, 0 ≤ t → ∀ i : V, 0 ≤ w t i := by
  intro t1 ht1 i1
  by_contra hneg
  have hneg' : w t1 i1 < 0 := not_le.mp hneg
  obtain ⟨B, hB⟩ : ∃ B : Set ℝ, B = {t : ℝ | 0 ≤ t ∧ ∃ i : V, w t i < 0} := ⟨_, rfl⟩
  have hmemB : ∀ t : ℝ, t ∈ B ↔ (0 ≤ t ∧ ∃ i : V, w t i < 0) := by
    intro t
    rw [hB]
    exact Iff.rfl
  have hne : B.Nonempty := ⟨t1, (hmemB t1).2 ⟨ht1, i1, hneg'⟩⟩
  have hbdd : BddBelow B := by
    refine ⟨0, fun b hb => ?_⟩
    exact ((hmemB b).1 hb).1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, sInf B = T := ⟨_, rfl⟩
  have hTB : ∀ b ∈ B, T ≤ b := by
    intro b hb
    have h := csInf_le hbdd hb
    rw [hT] at h
    exact h
  have hT0 : 0 ≤ T := by
    rw [← hT]
    exact le_csInf hne (fun b hb => ((hmemB b).1 hb).1)
  have hA : ∀ s : ℝ, 0 ≤ s → s < T → ∀ i : V, 0 ≤ w s i := by
    intro s hs0 hsT i
    by_contra h
    have h' : w s i < 0 := not_le.mp h
    have hmem : s ∈ B := (hmemB s).2 ⟨hs0, i, h'⟩
    have h2 := hTB s hmem
    linarith
  have hcont : ∀ i : V, ContinuousOn (fun s : ℝ => w s i) (Set.Ici 0) := by
    intro i t ht
    have ht' : (0:ℝ) ≤ t := ht
    exact (hw t ht' i).continuousWithinAt
  have hGi : ∀ i : V,
      IsClosed (Set.Ici (0:ℝ) ∩ (fun s : ℝ => w s i) ⁻¹' Set.Ici (0:ℝ)) :=
    fun i => (hcont i).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hX : ∀ i : V, 0 ≤ w T i := by
    intro i
    rcases eq_or_lt_of_le hT0 with h | h
    · rw [← h]
      exact h0 i
    · have hsub : Set.Ico (0:ℝ) T ⊆
          Set.Ici (0:ℝ) ∩ (fun s : ℝ => w s i) ⁻¹' Set.Ici (0:ℝ) := by
        intro s hs
        exact ⟨hs.1, hA s hs.1 hs.2 i⟩
      have hcl := closure_minimal hsub (hGi i)
      have hTmem : T ∈ closure (Set.Ico (0:ℝ) T) := by
        rw [closure_Ico h.ne]
        exact ⟨hT0, le_refl T⟩
      exact (hcl hTmem).2
  have hpos : ∀ i : V, ∀ᶠ s in nhdsWithin T (Set.Ioi T), 0 < w s i := by
    intro i
    have hsub1 : Set.Ioi T ⊆ Set.Ici (0:ℝ) := by
      intro s hs
      have hs' : T < s := hs
      exact le_of_lt (lt_of_le_of_lt hT0 hs')
    have hsub2 : Set.Ioi T ⊆ Set.Ici (0:ℝ) \ {T} := by
      intro s hs
      have hs' : T < s := hs
      exact ⟨le_of_lt (lt_of_le_of_lt hT0 hs'), hs'.ne'⟩
    rcases (hX i).lt_or_eq with hp | hz
    · have ht : Filter.Tendsto (fun s : ℝ => w s i) (nhdsWithin T (Set.Ici (0:ℝ)))
          (nhds (w T i)) :=
        (hw T hT0 i).continuousWithinAt
      have hev : ∀ᶠ s in nhdsWithin T (Set.Ici (0:ℝ)), 0 < w s i :=
        ht.eventually (lt_mem_nhds hp)
      exact Filter.Eventually.filter_mono (nhdsWithin_mono T hsub1) hev
    · have hDpos : 0 < D T i := by
        have hsum : 0 ≤ ∑ j ∈ N i, a T i j * (w T j - w T i) := by
          apply Finset.sum_nonneg
          intro j hj
          apply mul_nonneg (ha T hT0 i j hj)
          have := hX j
          linarith
        exact lt_of_le_of_lt hsum (hD T hT0 i)
      have hev2 : ∀ᶠ s in nhdsWithin T (Set.Ici (0:ℝ) \ {T}),
          0 < slope (fun x : ℝ => w x i) T s :=
        (hasDerivWithinAt_iff_tendsto_slope.1 (hw T hT0 i)).eventually (lt_mem_nhds hDpos)
      have hev4 : ∀ᶠ s in nhdsWithin T (Set.Ioi T), 0 < slope (fun x : ℝ => w x i) T s :=
        Filter.Eventually.filter_mono (nhdsWithin_mono T hsub2) hev2
      have hev5 : ∀ᶠ s in nhdsWithin T (Set.Ioi T), s ∈ Set.Ioi T :=
        eventually_mem_nhdsWithin
      filter_upwards [hev4, hev5] with s h4 h5
      have hs' : T < s := h5
      have hsT : 0 < s - T := sub_pos.mpr hs'
      have hinv : 0 < (s - T)⁻¹ := inv_pos.mpr hsT
      have hslope : slope (fun x : ℝ => w x i) T s = (s - T)⁻¹ * w s i := by
        simp [slope, vsub_eq_sub, ← hz]
      rw [hslope] at h4
      nlinarith [hinv, h4]
  have hall : ∀ᶠ s in nhdsWithin T (Set.Ioi T), ∀ i : V, 0 < w s i :=
    Filter.eventually_all.2 hpos
  obtain ⟨c, hcT, hcgood⟩ : ∃ c : ℝ, T < c ∧ ∀ s : ℝ, T < s → s < c → ∀ j : V, 0 < w s j := by
    have h1 : ∀ᶠ s in nhds T, s ∈ Set.Ioi T → ∀ j : V, 0 < w s j :=
      eventually_nhdsWithin_iff.1 hall
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨T + ε, by linarith, fun s hs1 hs2 j => ?_⟩
    have hd : dist s T < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact hball hd (show s ∈ Set.Ioi T from hs1) j
  have hlt : sInf B < c := by
    rw [hT]
    exact hcT
  obtain ⟨b, hbB, hbc⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨_hb0, i, hi⟩ := (hmemB b).1 hbB
  have hTb : T ≤ b := hTB b hbB
  rcases eq_or_lt_of_le hTb with heq | hlt2
  · rw [← heq] at hi
    linarith [hX i]
  · linarith [hcgood b hlt2 hbc i]

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0
  have hD : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      ∑ j ∈ N i, a t i j * ((u t j - v t j) - (u t i - v t i)) < du t i - dv t i := by
    intro t ht i
    have hsum : ∑ j ∈ N i, a t i j * ((u t j - v t j) - (u t i - v t i))
        = (∑ j ∈ N i, a t i j * (u t j - u t i)) - ∑ j ∈ N i, a t i j * (v t j - v t i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h1 := hineq t ht i
    rw [hsum]
    linarith
  have hw : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => u s i - v s i) (du t i - dv t i) (Set.Ici 0) t :=
    fun t ht i => (hu t ht i).sub (hv t ht i)
  have h0' : ∀ i : V, 0 ≤ u 0 i - v 0 i := fun i => sub_nonneg.mpr (h0 i)
  have hcore := kuramoto_aux_nonneg N a (fun t i => u t i - v t i)
    (fun t i => du t i - dv t i) ha hw hD h0'
  intro t ht i
  have h : 0 ≤ u t i - v t i := hcore t ht i
  linarith
