import OMAStatements.S_mo_216313

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_216313.main := by
  intro Ω E _ μ _ _ _ _ _ u Sol hu hcpt hlim huniq
  -- almost surely the whole sequence converges
  have hconv : ∀ᵐ w ∂μ, ∃ l : E, Tendsto (fun n => u n w) atTop (𝓝 l) := by
    filter_upwards [hcpt, hlim, huniq] with w h1 h2 h3
    obtain ⟨r0, hr0, x, hx⟩ := h1 id strictMono_id
    have hSx : Sol w x := h2 r0 x hr0 hx
    refine ⟨x, tendsto_of_subseq_tendsto ?_⟩
    intro ns hns
    obtain ⟨φ, hφ, hφ2⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨r, hr, y, hy⟩ := h1 (ns ∘ φ) hφ2
    have hSy : Sol w y := h2 ((ns ∘ φ) ∘ r) y (hφ2.comp hr) hy
    have hxy : y = x := h3 y x hSy hSx
    refine ⟨φ ∘ r, ?_⟩
    rw [← hxy]
    exact hy
  obtain ⟨U, hU, hUlim⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (hu n).aemeasurable) hconv
  refine ⟨U, hU.aemeasurable, ?_⟩
  filter_upwards [hUlim, hlim] with w hw h2
  exact ⟨h2 id (U w) strictMono_id hw, hw⟩
