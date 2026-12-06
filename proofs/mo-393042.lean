import OMAStatements.S_mo_393042

open MeasureTheory Set Filter TopologicalSpace Metric
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_393042.main := by
  intro X _ _ _ x₀ μ _ hm
  constructor
  · intro h
    let ε (n : ℕ) := ENNReal.ofReal (1 / (n + 1 : ℝ))
    have hε (n : ℕ) : 0 < ε n := ENNReal.ofReal_pos.2 (by positivity)
    choose F π hfst hF hcost using fun n => h (ε n) (hε n)
    let A : Set X := ⋃ n, (F n : Set X)
    let S := closure A
    have hs : IsClosed S := isClosed_closure
    refine ⟨S, hs, (countable_iUnion (fun n => (F n).finite_toSet.countable)).isSeparable.closure, ?_⟩
    let cost := ∫⁻ x, infEDist x S ∂μ
    have hle (n : ℕ) : cost ≤ ∫⁻ p, edist p.1 p.2 ∂π n := by
      dsimp [cost]
      rw [← hfst n, lintegral_map measurable_infEDist measurable_fst]
      apply lintegral_mono_ae
      filter_upwards [hF n] with p hp
      exact infEDist_le_edist_of_mem (subset_closure (mem_iUnion.2 ⟨n, hp⟩))
    have hzero : cost = 0 := by
      by_contra hz
      have hfin : cost ≠ ∞ := ((hle 0).trans_lt (hcost 0)).ne_top
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hz hfin)
      have hlt : ε n < cost := by
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin).2 hn
      exact (not_lt_of_ge (hle n)) ((hcost n).trans hlt)
    filter_upwards [(lintegral_eq_zero_iff measurable_infEDist).mp hzero] with x hx
    exact (mem_iff_infEDist_zero_of_closed hs).mpr hx
  · rintro ⟨S, _, hSep, hS⟩ ε hε
    let T := insert x₀ S
    have hT : IsSeparable T := (Set.countable_singleton x₀).isSeparable.union hSep
    let _ : SeparableSpace T := hT.separableSpace
    have hx₀ : x₀ ∈ T := mem_insert _ _
    let s := SimpleFunc.approxOn id measurable_id T x₀ hx₀
    have hMeas (n : ℕ) : Measurable (fun x => edist x (s n x)) := by
      exact (s n).measurable_bind (fun y x => edist x y) (fun _ => measurable_edist_left)
    have hlim : Tendsto (fun n => ∫⁻ x, edist x (s n x) ∂μ) atTop (𝓝 0) := by
      have ht : Tendsto (fun n => ∫⁻ x, edist x (s n x) ∂μ) atTop
          (𝓝 (∫⁻ _ : X, (0 : ℝ≥0∞) ∂μ)) := by
        refine tendsto_lintegral_of_dominated_convergence (fun x => edist x x₀)
          hMeas ?_ hm.ne ?_
        · intro n
          exact Eventually.of_forall fun x => by
            change edist x (s n x) ≤ edist x x₀
            rw [edist_comm x (s n x), edist_comm x x₀]
            exact SimpleFunc.edist_approxOn_le measurable_id hx₀ x n
        · filter_upwards [hS] with x hx
          have hs : Tendsto (fun n => s n x) atTop (𝓝 x) :=
            SimpleFunc.tendsto_approxOn measurable_id hx₀ (subset_closure (mem_insert_of_mem _ hx))
          have hc : Continuous (edist x) := continuous_const.edist continuous_id
          simpa [Function.comp_def] using (hc.tendsto x).comp hs
      simpa using ht
    have hev := hlim.eventually (gt_mem_nhds hε)
    obtain ⟨n, hn⟩ := hev.exists
    let g : X → X × X := fun x => (x, s n x)
    have hg : Measurable g := measurable_id.prodMk (s n).measurable
    refine ⟨(s n).range, μ.map g, ?_, ?_, (lintegral_map_le _ g).trans_lt hn⟩
    · rw [Measure.map_map measurable_fst hg]
      exact Measure.map_id
    · apply (ae_map_iff hg.aemeasurable (measurable_snd ((s n).range.finite_toSet.measurableSet))).2
      exact Eventually.of_forall (s n).mem_range_self
