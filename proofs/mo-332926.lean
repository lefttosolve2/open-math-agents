import OMAStatements.S_mo_332926

open Filter MeasureTheory InformationTheory Set
open scoped ENNReal Topology

private theorem klDiv_finset {K : Type} [MeasurableSpace K] [MeasurableSingletonClass K]
    (μ ν : ProbabilityMeasure K) (S : Finset K)
    (hS : (μ : Measure K) (↑S : Set K)ᶜ = 0) (hν : ∀ x ∈ S, 0 < ν {x}) :
    klDiv (μ : Measure K) (ν : Measure K) =
      ENNReal.ofReal (∑ x ∈ S, (μ : Measure K).real {x} *
        Real.log ((μ : Measure K).real {x} / (ν : Measure K).real {x})) := by
  let P : Measure K := μ
  let Q : Measure K := ν
  have hRestr : P.restrict (↑S : Set K) = P :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hS)
  have hAtom (x : K) (hx : x ∈ S) : Q {x} ≠ 0 := by
    have h := (hν x hx).ne'
    intro hz
    apply h
    change ((Q {x}).toNNReal) = 0
    rw [hz]
    rfl
  have hAC : P ≪ Q := by
    intro U hU
    have h : U ∩ (↑S : Set K) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hxU, hxS⟩
      exact hAtom x hxS (measure_mono_null (singleton_subset_iff.mpr hxU) hU)
    rw [← hRestr, Measure.restrict_apply' S.measurableSet, h, measure_empty]
  have hIntegrable : Integrable (llr P Q) P := by
    suffices Integrable (llr P Q) (P.restrict (↑S : Set K)) by rwa [hRestr] at this
    change IntegrableOn (llr P Q) (↑S : Set K) P
    rw [show (↑S : Set K) = ⋃ x ∈ S, ({x} : Set K) by ext; simp]
    exact integrableOn_finset_iUnion.mpr fun x _ => integrableOn_singleton
  have hRN (x : K) (hx : x ∈ S) :
      (P.rnDeriv Q x).toReal = P.real {x} / Q.real {x} := by
    have he := P.setLIntegral_rnDeriv hAC ({x} : Set K)
    rw [lintegral_singleton] at he
    have hre := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_mul] at hre
    change (P.rnDeriv Q x).toReal = (P {x}).toReal / (Q {x}).toReal
    apply (eq_div_iff (ENNReal.toReal_pos (hAtom x hx) (measure_ne_top _ _)).ne').2
    exact hre
  change klDiv P Q = _
  rw [klDiv_of_ac_of_integrable hAC hIntegrable]
  simp only [probReal_univ, add_sub_cancel_right]
  congr 1
  calc
    (∫ x, llr P Q x ∂P) = ∫ x in (↑S : Set K), llr P Q x ∂P := by rw [hRestr]
    _ = _ := by
      rw [setIntegral_finset S (hRestr.symm ▸ hIntegrable : Integrable (llr P Q) (P.restrict ↑S))]
      apply Finset.sum_congr rfl
      intro x hx
      simp [llr, hRN x hx, smul_eq_mul, P, Q]

theorem OMA.solution : type_of% @OMA.S_mo_332926.main := by
  intro K _ _ _ _ _ μ ν S hS hν νs hWeak
  have hPoint (x : K) (hx : x ∈ S) :
      Tendsto (fun n => (νs n : Measure K).real {x}) atTop
        (𝓝 ((ν : Measure K).real {x})) := by
    have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hWeak
      (E := {x}) ⟨isClosed_singleton, (hν x hx).1⟩
    exact NNReal.continuous_coe.continuousAt.tendsto.comp ht
  have hPos (x : K) (hx : x ∈ S) : 0 < (ν : Measure K).real {x} :=
    NNReal.coe_pos.mpr (hν x hx).2
  have hEv : ∀ᶠ n in atTop, ∀ x ∈ S, 0 < νs n {x} := by
    rw [Filter.eventually_all_finset]
    intro x hx
    have he := (hPoint x hx).eventually (lt_mem_nhds (hPos x hx))
    exact he.mono fun _ h => NNReal.coe_pos.mp h
  rw [klDiv_finset μ ν S hS (fun x hx => (hν x hx).2)]
  let term (ρ : ProbabilityMeasure K) (x : K) :=
    (μ : Measure K).real {x} * Real.log ((μ : Measure K).real {x} / (ρ : Measure K).real {x})
  have hs : Tendsto (fun n => ∑ x ∈ S, term (νs n) x) atTop (𝓝 (∑ x ∈ S, term ν x)) := by
    apply tendsto_finsetSum
    intro x hx
    by_cases hZero : (μ : Measure K).real {x} = 0
    · simp only [term, hZero, zero_mul, tendsto_const_nhds]
    · exact tendsto_const_nhds.mul ((Real.continuousAt_log
        (div_ne_zero hZero (hPos x hx).ne')).tendsto.comp
        (tendsto_const_nhds.div (hPoint x hx) (hPos x hx).ne'))
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs).congr' ?_
  filter_upwards [hEv] with n hn
  exact (klDiv_finset μ (νs n) S hS hn).symm
