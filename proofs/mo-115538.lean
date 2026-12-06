import OMAStatements.S_mo_115538
import Mathlib

namespace OMA.X_mo_115538

open MeasureTheory ProbabilityTheory Set Filter

/-- A function measurable for the conditioning sigma-algebra is almost surely constant
under the regular conditional law. -/
theorem conc {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (u : Ω → ℝ) (hu : Measurable[m] u) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂(condExpKernel (mΩ := mΩ) P m ω), u y = u ω := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P, (condExpKernel (mΩ := mΩ) P m ω).real (u ⁻¹' Iic (q : ℝ))
      = (u ⁻¹' Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) ω := by
    intro q
    have hs : MeasurableSet[m] (u ⁻¹' Iic (q : ℝ)) := hu measurableSet_Iic
    have h1 := condExpKernel_ae_eq_condExp (μ := P) hm (hm _ hs)
    have h2 : P[(u ⁻¹' Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) | m]
        = (u ⁻¹' Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) :=
      condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator hs)
        ((integrable_const (1 : ℝ)).indicator (hm _ hs))
    rw [h2] at h1
    exact h1
  rw [← ae_all_iff] at hq
  filter_upwards [hq] with ω hω
  rw [ae_iff]
  have hsub : {y | ¬ u y = u ω} ⊆ ⋃ q : ℚ,
      (if u ω ≤ (q : ℝ) then (u ⁻¹' Iic (q : ℝ))ᶜ else u ⁻¹' Iic (q : ℝ)) := by
    intro y hy
    rw [mem_iUnion]
    rcases lt_or_gt_of_ne hy with h | h
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      refine ⟨q, ?_⟩
      rw [if_neg (not_le.2 hq2)]
      exact hq1.le
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      refine ⟨q, ?_⟩
      rw [if_pos hq1.le]
      exact not_le.2 hq2
  refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
  have hsΩ : MeasurableSet (u ⁻¹' Iic (q : ℝ)) := hm _ (hu measurableSet_Iic)
  have hωq := hω q
  by_cases hle : u ω ≤ (q : ℝ)
  · rw [if_pos hle]
    rw [indicator_of_mem (show ω ∈ u ⁻¹' Iic (q : ℝ) from hle)] at hωq
    rw [prob_compl_eq_zero_iff hsΩ]
    rw [measureReal_def] at hωq
    exact (ENNReal.toReal_eq_one_iff _).1 hωq
  · rw [if_neg hle]
    rw [indicator_of_notMem (show ω ∉ u ⁻¹' Iic (q : ℝ) from hle)] at hωq
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hωq

theorem core {Ω E : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (H D : ℝ × Ω → E) (M : Ω → ℝ) (hH : Measurable H) (hD : Measurable D) (hM : Integrable M P)
    (hderiv : ∀ t ω, HasDerivAt (fun s => H (s, ω)) (D (t, ω)) t)
    (hbound : ∀ t ω, ‖H (t, ω)‖ ≤ M ω ∧ ‖D (t, ω)‖ ≤ M ω) :
    let F := fun ω t => ∫ y, H (t, y) ∂condExpKernel (mΩ := mΩ) P m ω;
    let G := fun ω t => ∫ y, D (t, y) ∂condExpKernel (mΩ := mΩ) P m ω;
    (∀ t, (fun ω => F ω t) =ᵐ[P] P[fun ω => H (t, ω) | m]) ∧
    (∀ t, (fun ω => G ω t) =ᵐ[P] P[fun ω => D (t, ω) | m]) ∧
    (∀ᵐ ω ∂P, ∀ t, HasDerivAt (F ω) (G ω t) t) ∧
    ∀ u : Ω → ℝ, Measurable[m, borel ℝ] u →
      (fun ω => G ω (u ω)) =ᵐ[P] P[fun ω => D (u ω, ω) | m] := by
  intro F G
  have hHm : ∀ t, Measurable (fun ω => H (t, ω)) := fun t =>
    hH.comp (measurable_const.prodMk measurable_id)
  have hDm : ∀ t, Measurable (fun ω => D (t, ω)) := fun t =>
    hD.comp (measurable_const.prodMk measurable_id)
  have hHt : ∀ t, Integrable (fun ω => H (t, ω)) P := fun t =>
    hM.mono' (hHm t).aestronglyMeasurable (ae_of_all _ fun ω => (hbound t ω).1)
  have hDt : ∀ t, Integrable (fun ω => D (t, ω)) P := fun t =>
    hM.mono' (hDm t).aestronglyMeasurable (ae_of_all _ fun ω => (hbound t ω).2)
  refine ⟨fun t => (condExp_ae_eq_integral_condExpKernel hm (hHt t)).symm,
    fun t => (condExp_ae_eq_integral_condExpKernel hm (hDt t)).symm, ?_, ?_⟩
  · filter_upwards [hM.condExpKernel_ae (m := m)] with ω hω
    intro t
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := condExpKernel (mΩ := mΩ) P m ω) (F := fun s y => H (s, y))
      (F' := fun s y => D (s, y)) (x₀ := t) (s := Set.univ) (bound := M) Filter.univ_mem
      (Eventually.of_forall fun s => (hHm s).aestronglyMeasurable)
      (hω.mono' (hHm t).aestronglyMeasurable (ae_of_all _ fun y => (hbound t y).1))
      (hDm t).aestronglyMeasurable
      (ae_of_all _ fun y s _ => (hbound s y).2) hω
      (ae_of_all _ fun y s _ => hderiv s y)
    exact h.2
  · intro u hu
    have hu' : Measurable[m] u := by
      rw [← (BorelSpace.measurable_eq (α := ℝ))] at hu
      exact hu
    have huΩ : Measurable u := hu'.mono hm le_rfl
    have hDu : Integrable (fun ω => D (u ω, ω)) P :=
      hM.mono' (hD.comp (huΩ.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun ω => (hbound (u ω) ω).2)
    have h1 := condExp_ae_eq_integral_condExpKernel hm hDu
    filter_upwards [h1, conc P hm u hu'] with ω h1ω hω
    rw [h1ω]
    show ∫ y, D (u ω, y) ∂condExpKernel (mΩ := mΩ) P m ω
      = ∫ y, D (u y, y) ∂condExpKernel (mΩ := mΩ) P m ω
    apply integral_congr_ae
    filter_upwards [hω] with y hy
    rw [hy]

end OMA.X_mo_115538

open MeasureTheory ProbabilityTheory OMA.X_mo_115538 in
theorem OMA.solution : type_of% @OMA.S_mo_115538.main := by
  intro Ω E mΩ i1 i2 i3 i4 i5 i6 i7 i8 P i9 m hm H D M hH hD hM hderiv hbound
  exact @core Ω E m mΩ i1 i2 i3 i4 i5 i6 i7 i8 P i9 hm H D M hH hD hM hderiv hbound
