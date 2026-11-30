import OMAStatements.S_mo_492461

open Set MeasureTheory Filter
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_492461.main := by
  intro n _ U _ hUb _ hfin f F c ε _ _ _ hTrace _
  have : IsFiniteMeasure (OMA.S_mo_492461.surface U) := hfin
  have hF_lp : MemLp F 2 (OMA.S_mo_492461.surface U) := hTrace.1
  have hc_lp : MemLp (fun _ : OMA.S_mo_492461.E n => c + ε) 2 (OMA.S_mo_492461.surface U) :=
    memLp_const (c + ε)
  have hG_lp : MemLp (fun x => max (F x) (c + ε)) 2 (OMA.S_mo_492461.surface U) := by
    have hmeas : AEStronglyMeasurable (fun x => max (F x) (c + ε)) (OMA.S_mo_492461.surface U) :=
      hF_lp.aestronglyMeasurable.sup hc_lp.aestronglyMeasurable
    have hsum : MemLp (fun x => ‖F x‖ + ‖c + ε‖) 2 (OMA.S_mo_492461.surface U) :=
      hF_lp.norm.add (memLp_const ‖c + ε‖)
    refine hsum.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    rcases le_total (F x) (c + ε) with hle | hle
    · rw [max_eq_right hle]
      exact le_add_of_nonneg_left (norm_nonneg (F x))
    · rw [max_eq_left hle]
      exact le_add_of_nonneg_right (norm_nonneg (c + ε))
  constructor
  · refine ⟨hG_lp, ?_⟩
    filter_upwards [hTrace.2] with x hx δ hδ
    have hsub : ∀ r : ℝ,
        volume ((U ∩ Metric.ball x r) ∩ {y | δ < |max (f y) (c + ε) - max (F x) (c + ε)|}) /
          volume (U ∩ Metric.ball x r) ≤
        volume ((U ∩ Metric.ball x r) ∩ {y | δ < |f y - F x|}) /
          volume (U ∩ Metric.ball x r) := by
      intro r
      apply ENNReal.div_le_div_right
      apply measure_mono
      intro y hy
      refine ⟨hy.1, ?_⟩
      exact lt_of_lt_of_le hy.2 (abs_max_sub_max_le_abs (f y) (F x) (c + ε))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hx δ hδ)
      (fun _ => zero_le') hsub
  · constructor
    · intro hall
      have h1_H1 : OMA.S_mo_492461.H1 U (fun _ => (1 : ℝ)) := by
        refine ⟨fun _ => (1 : ℝ), Filter.EventuallyEq.rfl, ?_, ?_⟩
        · have : IsFiniteMeasure (volume.restrict U) :=
            ⟨by simp [hUb.measure_lt_top]⟩
          exact memLp_const (1 : ℝ)
        · intro i
          refine ⟨?_, ?_⟩
          · have h0 : (fun x : OMA.S_mo_492461.E n =>
                deriv (fun t : ℝ => (1 : ℝ)) 0) = fun _ => (0 : ℝ) := by
              ext x
              exact deriv_const 0 (1 : ℝ)
            rw [h0]
            exact MemLp.zero
          · exact Filter.Eventually.of_forall fun _ a b _ =>
              ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
      have h1_Trace : OMA.S_mo_492461.Trace U (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
        refine ⟨memLp_const (1 : ℝ), Filter.Eventually.of_forall fun x δ hδ => ?_⟩
        have hempty : {y : OMA.S_mo_492461.E n | δ < |(1 : ℝ) - 1|} = ∅ := by
          ext y
          simp [not_lt_of_ge (le_of_lt hδ)]
        have hzero : (fun r : ℝ =>
            volume ((U ∩ Metric.ball x r) ∩ {y : OMA.S_mo_492461.E n | δ < |(1 : ℝ) - 1|}) /
              volume (U ∩ Metric.ball x r)) = fun _ => (0 : ℝ≥0∞) := by
          ext r
          rw [hempty, inter_empty, measure_empty, ENNReal.zero_div]
        rw [hzero]
        exact tendsto_const_nhds
      have hle := hall (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) h1_H1 h1_Trace
      simp only [mul_one] at hle
      have hF_int : Integrable F (OMA.S_mo_492461.surface U) := hF_lp.integrable one_le_two
      have hG_int : Integrable (fun x => max (F x) (c + ε)) (OMA.S_mo_492461.surface U) :=
        hG_lp.integrable one_le_two
      have hsub_int : Integrable (fun x => max (F x) (c + ε) - F x) (OMA.S_mo_492461.surface U) :=
        hG_int.sub hF_int
      have hsub_nn : (0 : OMA.S_mo_492461.E n → ℝ) ≤ᵐ[OMA.S_mo_492461.surface U]
          (fun x => max (F x) (c + ε) - F x) :=
        Filter.Eventually.of_forall fun x => sub_nonneg.mpr (le_max_left (F x) (c + ε))
      have hint_le : ∫ x, (max (F x) (c + ε) - F x) ∂OMA.S_mo_492461.surface U ≤ 0 := by
        rw [integral_sub hG_int hF_int]
        exact sub_nonpos.mpr hle
      have hint_ge : 0 ≤ ∫ x, (max (F x) (c + ε) - F x) ∂OMA.S_mo_492461.surface U :=
        integral_nonneg_of_ae hsub_nn
      have hint_eq : ∫ x, (max (F x) (c + ε) - F x) ∂OMA.S_mo_492461.surface U = 0 :=
        le_antisymm hint_le hint_ge
      have hae_zero : (fun x => max (F x) (c + ε) - F x) =ᵐ[OMA.S_mo_492461.surface U] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int).mp hint_eq
      filter_upwards [hae_zero] with x hx
      have hmax : max (F x) (c + ε) = F x := sub_eq_zero.mp hx
      calc c + ε ≤ max (F x) (c + ε) := le_max_right (F x) (c + ε)
        _ = F x := hmax
    · intro hae h H _ _
      have heq : (fun x => max (F x) (c + ε) * H x) =ᵐ[OMA.S_mo_492461.surface U]
          (fun x => F x * H x) := by
        filter_upwards [hae] with x hx
        rw [max_eq_left hx]
      rw [integral_congr_ae heq]
