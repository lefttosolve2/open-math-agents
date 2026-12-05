import OMAStatements.S_arxiv_1905_00383

namespace OMA.P_arxiv_1905_00383

open OMA.S_arxiv_1905_00383 MeasureTheory Set

theorem solution : type_of% @OMA.S_arxiv_1905_00383.main := by
  intro Ω m₀ μ _ F G E A H hF hG hE hH hAF hAG htrace
  let G' : MeasurableSpace Ω := G ⊔ MeasurableSpace.generateFrom {E}
  have hG'_le : G' ≤ m₀ := sup_le hG (MeasurableSpace.generateFrom_le fun s hs => by
    rcases Set.mem_singleton_iff.mp hs with rfl; exact hE)
  have hE_G' : MeasurableSet[G'] E :=
    (le_sup_right : MeasurableSpace.generateFrom {E} ≤ G') _
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E))
  let f : Ω → ℝ := (H ∩ E).indicator (fun _ => (1 : ℝ))
  have hf_int : Integrable f μ :=
    (integrable_const (1 : ℝ)).indicator (hH.inter hE)
  have hceG'_int : Integrable (μ[f | G']) μ := integrable_condExp
  have hceG'_zero_off_E : E.indicator (μ[f | G']) =ᵐ[μ] μ[f | G'] := by
    have h1 := condExp_indicator (μ := μ) (m := G') hf_int hE_G'
    have hfE : E.indicator f = f := by
      ext x
      dsimp only [f]
      by_cases hx : x ∈ E
      · simp [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx h.2)]
    rw [hfE] at h1
    exact h1.symm
  -- Show μ[μ[f | G'] | F] =ᵐ[μ] μ[f | F] on A, i.e. A.indicator ... =ᵐ[μ] A.indicator ...
  -- Use condExp_indicator for A ∈ F!
  have hL : A.indicator (μ[μ[f | G'] | F]) =ᵐ[μ] μ[A.indicator (μ[f | G']) | F] :=
    (condExp_indicator hceG'_int hAF).symm
  have hR : A.indicator (μ[f | F]) =ᵐ[μ] μ[A.indicator f | F] :=
    (condExp_indicator hf_int hAF).symm
  refine hL.trans (Filter.EventuallyEq.trans ?_ hR.symm)
  -- Show μ[A.indicator (μ[f | G']) | F] =ᵐ[μ] μ[A.indicator f | F] via ae_eq_condExp_of_forall_setIntegral_eq
  refine ae_eq_condExp_of_forall_setIntegral_eq hF (hf_int.indicator (hF A hAF))
    (fun s _ _ => (integrable_condExp.integrableOn)) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hsF _
  rw [setIntegral_condExp hF (hceG'_int.indicator (hF A hAF)) hsF]
  rw [setIntegral_indicator (hF A hAF), setIntegral_indicator (hF A hAF)]
  -- Need ∫ x in s ∩ A, μ[f | G'] x ∂μ = ∫ x in s ∩ A, f x ∂μ
  have hsA_F : MeasurableSet[F] (s ∩ A) := hsF.inter hAF
  have hsAE_G' : MeasurableSet[G'] ((s ∩ A) ∩ E) := htrace (s ∩ A) hsA_F
  have hLHS : ∫ x in s ∩ A, μ[f | G'] x ∂μ = ∫ x in (s ∩ A) ∩ E, μ[f | G'] x ∂μ := by
    rw [← setIntegral_indicator hE]
    refine setIntegral_congr_ae (hF _ hsA_F) ?_
    filter_upwards [hceG'_zero_off_E] with x hx _
    exact hx.symm
  have hRHS : ∫ x in s ∩ A, f x ∂μ = ∫ x in (s ∩ A) ∩ E, f x ∂μ := by
    rw [← setIntegral_indicator hE]
    refine setIntegral_congr_fun (hF _ hsA_F) fun x _ => ?_
    dsimp only [f]
    by_cases hx : x ∈ E
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx h.2)]
  rw [hLHS, hRHS, setIntegral_condExp hG'_le hf_int hsAE_G']

end OMA.P_arxiv_1905_00383

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00383.main :=
  OMA.P_arxiv_1905_00383.solution
