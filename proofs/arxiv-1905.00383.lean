import OMAStatements.S_arxiv_1905_00383

open MeasureTheory Set
open scoped MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00383.main := by
  intro Ω m₀ μ _ F G E A H hF hG hE hH _ _ htrace
  let K := G ⊔ MeasurableSpace.generateFrom {E}
  let f := (H ∩ E).indicator (fun _ : Ω => (1 : ℝ))
  change A.indicator (μ[μ[f | K] | F]) =ᵐ[μ] A.indicator (μ[f | F])
  have hK : K ≤ m₀ := sup_le hG (MeasurableSpace.generateFrom_le (by simpa using hE))
  have hEK : MeasurableSet[K] E :=
    (show MeasurableSpace.generateFrom {E} ≤ K from le_sup_right) E
      (MeasurableSpace.measurableSet_generateFrom (mem_singleton E))
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator (hH.inter hE)
  have hfE : E.indicator f = f := by
    dsimp only [f]
    rw [Set.indicator_indicator, ← Set.inter_assoc, Set.inter_comm E H,
      Set.inter_assoc, Set.inter_self]
  have hsupport : μ[f | K] =ᵐ[μ] E.indicator (μ[f | K]) := by
    simpa only [hfE] using condExp_indicator hf hEK
  have heq : μ[μ[f | K] | F] =ᵐ[μ] μ[f | F] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hF hf
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro S hS _
    calc
      ∫ x in S, (μ[μ[f | K] | F]) x ∂μ = ∫ x in S, (μ[f | K]) x ∂μ :=
        setIntegral_condExp hF integrable_condExp hS
      _ = ∫ x in S, E.indicator (μ[f | K]) x ∂μ :=
        integral_congr_ae (ae_restrict_of_ae hsupport)
      _ = ∫ x in S ∩ E, (μ[f | K]) x ∂μ := setIntegral_indicator hE
      _ = ∫ x in S ∩ E, f x ∂μ := setIntegral_condExp hK hf (htrace S hS)
      _ = ∫ x in S, f x ∂μ := by rw [← setIntegral_indicator hE, hfE]
  filter_upwards [heq] with x hx
  by_cases hxA : x ∈ A <;> simp [hxA, hx]
