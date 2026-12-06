import OMAStatements.S_mo_332926
import Mathlib

namespace OMA.X332926
open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

theorem klFormula {K : Type} [MeasurableSpace K] [MeasurableSingletonClass K] (μ ρ : Measure K)
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (S : Finset K) (hμS : μ (↑S)ᶜ = 0)
    (hρ : ∀ x ∈ S, ρ {x} ≠ 0) :
    klDiv μ ρ = ENNReal.ofReal (∑ x ∈ S, ρ.real {x} * klFun (μ.real {x} / ρ.real {x}) +
      ρ.real (↑S)ᶜ) := by
  have hac : μ ≪ ρ := by
    intro A hA
    have hsub : A ⊆ (↑S)ᶜ := by
      intro x hxA hxS
      exact hρ x hxS (measure_mono_null (Set.singleton_subset_iff.2 hxA) hA)
    exact measure_mono_null hsub hμS
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  rw [← lintegral_add_compl _ S.measurableSet, lintegral_finset]
  have hval : ∀ x ∈ S, μ.rnDeriv ρ x = μ {x} / ρ {x} := by
    intro x hx
    have h := Measure.setLIntegral_rnDeriv hac {x}
    rw [lintegral_singleton] at h
    rw [ENNReal.eq_div_iff (hρ x hx) (measure_ne_top _ _), mul_comm]
    exact h
  have hcomp : ∫⁻ x in (↑S)ᶜ, ENNReal.ofReal (klFun (μ.rnDeriv ρ x).toReal) ∂ρ = ρ (↑S)ᶜ := by
    have h0 := Measure.setLIntegral_rnDeriv hac (↑S)ᶜ
    rw [hμS] at h0
    have hae : ∀ᵐ x ∂(ρ.restrict (↑S)ᶜ), μ.rnDeriv ρ x = 0 :=
      (lintegral_eq_zero_iff (Measure.measurable_rnDeriv μ ρ)).1 h0
    have hae2 : (fun x => ENNReal.ofReal (klFun (μ.rnDeriv ρ x).toReal)) =ᵐ[ρ.restrict (↑S)ᶜ]
        fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [hae] with x hx
      simp [hx, klFun_zero]
    rw [lintegral_congr_ae hae2]
    simp
  rw [hcomp]
  have hnn : ∀ x ∈ S, 0 ≤ ρ.real {x} * klFun (μ.real {x} / ρ.real {x}) := fun x _ =>
    mul_nonneg measureReal_nonneg (klFun_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg))
  rw [ENNReal.ofReal_add (Finset.sum_nonneg hnn) measureReal_nonneg,
    ENNReal.ofReal_sum_of_nonneg hnn, ofReal_measureReal (measure_ne_top _ _)]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [hval x hx, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _),
    mul_comm, ENNReal.toReal_div]
  rfl

end OMA.X332926

open Filter MeasureTheory InformationTheory OMA.X332926 in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_332926.main := by
  intro K _ _ _ _ _ μ ν S hμS hS νs hlim
  have hclo : ∀ E : Set K, IsClopen E →
      Tendsto (fun n => (νs n : Measure K).real E) atTop (𝓝 ((ν : Measure K).real E)) := by
    intro E hE
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
      (BoundedContinuousFunction.mkOfCompact
        ⟨E.indicator (fun _ => (1 : ℝ)), hE.continuous_indicator continuous_const⟩)
    simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at h
    have e : ∀ ρ : Measure K, ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂ρ = ρ.real E := by
      intro ρ
      rw [integral_indicator hE.isClosed.measurableSet]
      simp
    simpa only [e] using h
  have hsing : ∀ x ∈ S, IsClopen ({x} : Set K) := fun x hx => ⟨isClosed_singleton, (hS x hx).1⟩
  have hSc : IsClopen ((↑S : Set K)ᶜ) := by
    refine IsClopen.compl ⟨S.finite_toSet.isClosed, ?_⟩
    rw [← Set.biUnion_of_singleton (↑S : Set K)]
    exact isOpen_biUnion fun x hx => (hS x hx).1
  have hpos : ∀ x ∈ S, 0 < (ν : Measure K).real {x} := by
    intro x hx
    have := (hS x hx).2
    rw [Measure.real, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
    exact_mod_cast this
  have hev : ∀ᶠ n in atTop, ∀ x ∈ S, (νs n : Measure K) {x} ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro x hx
    filter_upwards [(hclo {x} (hsing x hx)).eventually (lt_mem_nhds (hpos x hx))] with n hn
    intro h0
    rw [Measure.real, h0] at hn
    simp at hn
  have hlimν : klDiv (μ : Measure K) (ν : Measure K) = ENNReal.ofReal
      (∑ x ∈ S, (ν : Measure K).real {x} * klFun ((μ : Measure K).real {x} / (ν : Measure K).real {x}) +
        (ν : Measure K).real (↑S)ᶜ) := by
    apply klFormula _ _ S hμS
    intro x hx h0
    have := hpos x hx
    rw [Measure.real, h0] at this
    simp at this
  rw [hlimν]
  have hcongr : (fun n => ENNReal.ofReal
      (∑ x ∈ S, (νs n : Measure K).real {x} *
          klFun ((μ : Measure K).real {x} / (νs n : Measure K).real {x}) +
        (νs n : Measure K).real (↑S)ᶜ)) =ᶠ[atTop]
      fun n => klDiv (μ : Measure K) (νs n : Measure K) := by
    filter_upwards [hev] with n hn
    exact (klFormula _ _ S hμS hn).symm
  refine Tendsto.congr' hcongr (ENNReal.tendsto_ofReal ?_)
  refine Tendsto.add (tendsto_finsetSum _ fun x hx => ?_) (hclo _ hSc)
  exact (hclo {x} (hsing x hx)).mul ((continuous_klFun.tendsto _).comp
    (tendsto_const_nhds.div (hclo {x} (hsing x hx)) (ne_of_gt (hpos x hx))))
