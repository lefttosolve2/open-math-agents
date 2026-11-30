import OMAStatements.S_arxiv_2103_00102

open Filter OMA.S_arxiv_2103_00102
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α _ hV _ hCover hpos hOne hlim hCont
  have hBound (n : ℕ) (y : X) (hy : y ∈ V n) : |Real.log (α y)| ≤ logBound α (V n) := by
    have hlog : ContinuousOn (fun x => |Real.log (α x)|) (V n) :=
      ((hCont n).log fun z _ => (hpos z).ne').abs
    have hc := ((hV n).1.1.isCompact.image_of_continuousOn hlog).insert 0
    exact le_csSup hc.bddAbove (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)
  have hVcompl (n : ℕ) : V n ⊆ Fᶜ := hCover ▸ Set.subset_iUnion V n
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ F
  · have hAvoid (N : ℕ) : ∀ᶠ y in 𝓝 x, ∀ i < N, y ∉ V i := by
      induction N with
      | zero => exact Filter.Eventually.of_forall fun _ i hi => (Nat.not_lt_zero i hi).elim
      | succ N ih =>
        have hopen : (V N)ᶜ ∈ 𝓝 x :=
          (hV N).1.1.isOpen_compl.mem_nhds fun h => hVcompl N h hx
        filter_upwards [ih, hopen] with y hy hyN i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hy i hi
        · exact hyN
    have hlog : Tendsto (fun y => Real.log (α y)) (𝓝 x) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hlim.eventually (Iio_mem_nhds hε))
      filter_upwards [hAvoid N] with y hy
      by_cases hyF : y ∈ F
      · simpa [hOne y hyF] using hε
      · obtain ⟨n, hn⟩ : ∃ n, y ∈ V n :=
          Set.mem_iUnion.mp (hCover.symm ▸ (show y ∈ Fᶜ from hyF))
        have hNn : N ≤ n := le_of_not_gt fun h => hy n h hn
        have hlt : |Real.log (α y)| < ε := (hBound n y hn).trans_lt (hN n hNn)
        simpa only [Real.dist_eq, sub_zero] using hlt
    simpa only [ContinuousAt, Function.comp_def, Real.exp_log (hpos _), Real.exp_zero,
      hOne x hx] using Real.continuous_exp.continuousAt.tendsto.comp hlog
  · obtain ⟨n, hn⟩ : ∃ n, x ∈ V n :=
      Set.mem_iUnion.mp (hCover.symm ▸ (show x ∈ Fᶜ from hx))
    exact ((hCont n) x hn).continuousAt ((hV n).1.2.mem_nhds hn)
