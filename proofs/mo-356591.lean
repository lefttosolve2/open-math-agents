import OMAStatements.S_mo_356591

open MeasureTheory Metric Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_356591.main := by
  intro M _ _ _ _ _ μ _ C hC
  let t : Set (M × ℝ) := {p | 0 < p.2 ∧ IsCompact (closedBall p.1 p.2) ∧
    μ (closedBall p.1 (3 * p.2)) ≤ (C : ENNReal) * μ (closedBall p.1 p.2)}
  obtain ⟨u, hut, huc, hud, hu⟩ := Vitali.exists_disjoint_covering_ae μ univ t C
    (fun p => p.2) (fun p => p.1) (fun p => closedBall p.1 p.2)
    (fun a _ => subset_rfl) (fun a ha => ha.2.2)
    (fun a ha => ⟨a.1, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ ha.1)⟩)
    (fun a _ => isClosed_closedBall)
    (by
      intro x _ ε hε
      obtain ⟨δ, hδ, hδc⟩ := exists_isCompact_closedBall x
      have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r ∧ r < min ε δ := by
        have h1 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
        have h2 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < min ε δ :=
          nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hε hδ))
        exact h1.and h2
      obtain ⟨r, hr, ⟨hr0, hrm⟩⟩ := ((hC x).and_eventually hev).exists
      refine ⟨(x, r), ⟨hr0, ?_, hr⟩, ?_, rfl⟩
      · exact hδc.of_isClosed_subset isClosed_closedBall
          (closedBall_subset_closedBall (le_of_lt (lt_of_lt_of_le hrm (min_le_right _ _))))
      · exact le_of_lt (lt_of_lt_of_le hrm (min_le_left _ _)))
  exact ⟨u, huc, fun p hp => ⟨(hut hp).1, (hut hp).2.1⟩, hud, hu⟩
