import OMAStatements.S_mo_332926
open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology
open OMA.S_mo_332926
namespace OMAAux_S_mo_332926

theorem main_aux :
    ∀ {K : Type} [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [CompactSpace K]
      [MeasurableSpace K] [BorelSpace K] (μ ν : ProbabilityMeasure K)
      (S : Finset K) (_ : (μ : Measure K) (↑S : Set K)ᶜ = 0)
      (_ : ∀ x ∈ S, IsOpen ({x} : Set K) ∧ 0 < ν {x})
      (νs : ℕ → ProbabilityMeasure K) (_ : Tendsto νs atTop (𝓝 ν)),
        Tendsto (fun n => klDiv (μ : Measure K) (νs n : Measure K))
          atTop (𝓝 (klDiv (μ : Measure K) (ν : Measure K)))  := by
  classical
  intro K _ _ _ _ _ μ ν S hS hpos νs hν
  have clopen : ∀ x ∈ S, IsClopen ({x} : Set K) := fun x hx => by
    letI := TopologicalSpace.metrizableSpaceMetric K
    exact ⟨isClosed_singleton, (hpos x hx).1⟩
  have mass : ∀ x ∈ S, Filter.Tendsto (fun n => (νs n : MeasureTheory.Measure K).real {x}) Filter.atTop
      (nhds ((ν : MeasureTheory.Measure K).real {x})) := by
    intro x hx
    letI := TopologicalSpace.metrizableSpaceMetric K
    have h := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν
      (E := {x}) (by rw [(clopen x hx).frontier_eq]; simp)
    exact (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp h
  have νpos : ∀ x ∈ S, 0 < (ν : MeasureTheory.Measure K).real {x} := by
    intro x hx
    have h := (hpos x hx).2
    have h' : (ν : MeasureTheory.Measure K) {x} ≠ 0 := by
      rw [← MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact_mod_cast h.ne'
    exact ENNReal.toReal_pos h' (MeasureTheory.measure_ne_top _ _)
  have formula : ∀ ρ : MeasureTheory.ProbabilityMeasure K,
      (∀ x ∈ S, 0 < (ρ : MeasureTheory.Measure K).real {x}) →
      InformationTheory.klDiv (μ : MeasureTheory.Measure K) (ρ : MeasureTheory.Measure K) =
        ENNReal.ofReal (∑ x ∈ S, (μ : MeasureTheory.Measure K).real {x} *
          Real.log ((μ : MeasureTheory.Measure K).real {x} / (ρ : MeasureTheory.Measure K).real {x})) := by
    intro ρ hρ
    set m := (μ : MeasureTheory.Measure K) with hm
    set r := (ρ : MeasureTheory.Measure K) with hr
    have rne : ∀ x ∈ S, r {x} ≠ 0 := by
      intro x hx h
      have := hρ x hx
      rw [MeasureTheory.measureReal_def, h] at this
      simp at this
    have ac : m.AbsolutelyContinuous r := by
      refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
      have e : A ∩ (↑S : Set K) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨xA, xS⟩
        exact rne x xS (MeasureTheory.measure_mono_null (Set.singleton_subset_iff.mpr xA) hA)
      refine MeasureTheory.measure_mono_null (fun x hx => ?_) hS
      intro xS
      have : x ∈ A ∩ (↑S : Set K) := ⟨hx, xS⟩
      rw [e] at this
      exact this
    have restr : m.restrict (↑S : Set K) = m :=
      MeasureTheory.Measure.restrict_eq_self_of_ae_mem (MeasureTheory.ae_iff.mpr hS)
    have int : MeasureTheory.Integrable (MeasureTheory.llr m r) m := by
      have : MeasureTheory.IntegrableOn (MeasureTheory.llr m r) (↑S : Set K) m :=
        MeasureTheory.IntegrableOn.finset
      rwa [MeasureTheory.IntegrableOn, restr] at this
    have rn : ∀ x ∈ S, MeasureTheory.llr m r x = Real.log (m.real {x} / r.real {x}) := by
      intro x hx
      have h := MeasureTheory.Measure.setLIntegral_rnDeriv ac ({x} : Set K)
      rw [MeasureTheory.lintegral_singleton] at h
      have h' := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_mul] at h'
      have ne : r.real {x} ≠ 0 := (hρ x hx).ne'
      unfold MeasureTheory.llr
      rw [MeasureTheory.measureReal_def m, ← h', ← MeasureTheory.measureReal_def r, mul_div_cancel_right₀ _ ne]
    have val : ∫ x, MeasureTheory.llr m r x ∂m = ∑ x ∈ S, m.real {x} * Real.log (m.real {x} / r.real {x}) := by
      conv_lhs => rw [← restr]
      rw [MeasureTheory.setIntegral_finset]
      · rw [restr]
        exact Finset.sum_congr rfl fun x hx => by rw [rn x hx, smul_eq_mul]
      · exact MeasureTheory.IntegrableOn.finset
    rw [InformationTheory.klDiv_of_ac_of_integrable ac int, val]
    congr 1
    have a : r.real Set.univ = 1 := by rw [MeasureTheory.measureReal_def, MeasureTheory.measure_univ]; rfl
    have b : m.real Set.univ = 1 := by rw [MeasureTheory.measureReal_def, MeasureTheory.measure_univ]; rfl
    rw [a, b, add_sub_cancel_right]
  have ev : ∀ᶠ n in Filter.atTop, ∀ x ∈ S, 0 < (νs n : MeasureTheory.Measure K).real {x} := by
    rw [Filter.eventually_all_finset]
    intro x hx
    exact (mass x hx).eventually (eventually_gt_nhds (νpos x hx))
  rw [formula ν νpos]
  refine Filter.Tendsto.congr' (ev.mono fun n hn => (formula (νs n) hn).symm) ?_
  refine ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun x hx => ?_)
  rcases eq_or_ne ((μ : MeasureTheory.Measure K).real {x}) 0 with h0 | h0
  · simp only [h0, zero_mul]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.mul ?_
    exact (tendsto_const_nhds.div (mass x hx) (νpos x hx).ne').log (div_ne_zero h0 (νpos x hx).ne')
end OMAAux_S_mo_332926

theorem OMA.solution : type_of% @OMA.S_mo_332926.main := by exact @OMAAux_S_mo_332926.main_aux
