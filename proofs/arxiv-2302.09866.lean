import OMAStatements.S_arxiv_2302_09866

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09866.main := by
  intro Ω _ μ _ X hX a b hmem
  set m : ℝ := ∫ x, X x ∂μ
  have hint : Integrable X μ := by
    refine Integrable.of_bound hX.aestronglyMeasurable (max |a| |b|) ?_
    filter_upwards [hmem] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    have ha : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ max |a| |b| := by linarith [le_abs_self b, le_max_right |a| |b|]
    exact ⟨ha.trans hω.1, hω.2.trans hb⟩
  have hY_meas : AEMeasurable (fun ω => X ω - m) μ := hX.sub_const m
  have hY_mem : ∀ᵐ ω ∂μ, X ω - m ∈ Set.Icc (a - m) (b - m) := by
    filter_upwards [hmem] with ω hω
    exact ⟨sub_le_sub_right hω.1 m, sub_le_sub_right hω.2 m⟩
  have hY_int : ∫ ω, (X ω - m) ∂μ = 0 := by
    rw [integral_sub hint (integrable_const m), integral_const]
    simp [m]
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hY_meas hY_mem hY_int
  refine (congrArg (fun c : NNReal => HasSubgaussianMGF (fun ω => X ω - m) c μ) ?_).mp hsub
  refine Subtype.ext ?_
  have hdiff : (b - m) - (a - m) = b - a := by ring
  calc (((‖(b - m) - (a - m)‖₊ / 2 : NNReal) ^ 2 : NNReal) : ℝ)
      = (‖(b - m) - (a - m)‖ / 2) ^ 2 := by
          rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm]
    _ = (b - a) ^ 2 / 4 := by rw [hdiff, Real.norm_eq_abs, div_pow, sq_abs]; ring
