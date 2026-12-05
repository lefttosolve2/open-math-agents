import OMAStatements.S_mo_76171

open MeasureTheory Set OMA.S_mo_76171

theorem OMA.solution : type_of% @OMA.S_mo_76171.main := by
  intro Ω _ μ _ n a b F _ _ _ hbox
  have hflux : ∀ᵐ ω ∂μ, flux (a ω) (b ω) (F ω) = divVolume (a ω) (b ω) (F ω) := by
    filter_upwards [hbox] with ω hω
    obtain ⟨hab, hd, hi⟩ := hω
    exact (integral_divergence_of_hasFDerivAt_off_countable
      (a ω) (b ω) hab (F ω) (fderiv ℝ (F ω)) ∅ countable_empty
      hd.continuous.continuousOn (fun x _ => (hd x).hasFDerivAt) hi).symm
  refine ⟨hflux, fun p _ => integral_congr_ae ?_⟩
  filter_upwards [hflux] with ω hω
  exact congrArg (fun z : ℝ => z ^ p) hω
