import OMAStatements.S_mo_320580

open OMA.S_mo_320580

namespace OMA.P_mo_320580

open MeasureTheory Filter
open scoped NNReal Topology ProbabilityTheory

noncomputable def mu : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

lemma mu_prob : IsProbabilityMeasure mu := by
  constructor
  simp only [mu, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul]
  rw [← two_mul, mul_one, ENNReal.inv_mul_cancel] <;> norm_num

noncomputable def FF : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq := fun t => if t < 1 then ⊥ else ⊤
  mono' := by
    intro a b hab
    by_cases hb : b < 1
    · simp [hb, lt_of_le_of_lt hab hb]
    · simp only [hb, if_false]
      split_ifs <;> exact le_top
  le' := fun _ => le_top

lemma FF_apply (t : ℝ≥0) : FF t = if t < 1 then ⊥ else ⊤ := rfl

noncomputable def g (ω : Bool) : ℝ := if ω then 3 else -3

noncomputable def MM (t : ℝ≥0) (ω : Bool) : ℝ := if 1 ≤ t then g ω else 0

noncomputable def LL (t : ℝ≥0) (ω : Bool) : ℝ := if 1 < t then g ω else 0

noncomputable def AA (t : ℝ≥0) (_ : Bool) : ℝ := if 1 ≤ t then 3 else 0

lemma abs_g (ω : Bool) : |g ω| = 3 := by cases ω <;> simp [g]

lemma lv_eq (t : ℝ≥0) (ω : Bool) : largeVariation MM LL 1 t ω = AA t ω := by
  unfold largeVariation
  have h : (fun s : ℝ≥0 => if s ≤ t ∧ 1 < |MM s ω - LL s ω| then |MM s ω - LL s ω| else 0)
      = fun s => if s = 1 then AA t ω else 0 := by
    funext s
    rcases lt_trichotomy s 1 with hs | hs | hs
    · have h1 : ¬ (1 : ℝ≥0) ≤ s := not_le.mpr hs
      have h2 : ¬ (1 : ℝ≥0) < s := fun h => lt_asymm h hs
      simp [MM, LL, h1, h2, hs.ne]
    · subst hs
      simp only [MM, LL, le_refl, if_true, lt_irrefl, if_false, sub_zero, abs_g, AA]
      by_cases ht : (1 : ℝ≥0) ≤ t
      · simp [ht]
      · simp [ht]
    · have h1 : (1 : ℝ≥0) ≤ s := hs.le
      simp [MM, LL, h1, hs, hs.ne']
  rw [h, tsum_ite_eq]

lemma integral_g : ∫ ω, g ω ∂mu = 0 := by
  unfold mu
  rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp [g]

lemma sm_top (f : Bool → ℝ) : StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f :=
  (measurable_from_top (f := f)).stronglyMeasurable

lemma mart : Martingale MM FF mu := by
  have := mu_prob
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [FF_apply]
    by_cases hi : i < 1
    · have : MM i = fun _ => 0 := by funext ω; simp [MM, not_le.mpr hi]
      rw [if_pos hi, this]
      exact stronglyMeasurable_const
    · rw [if_neg hi]; exact sm_top _
  · by_cases hi : i < 1
    · have hF : FF i = ⊥ := by rw [FF_apply, if_pos hi]
      rw [hF, condExp_bot]
      have hMi : MM i = fun _ => 0 := by funext ω; simp [MM, not_le.mpr hi]
      rw [hMi]
      refine Eventually.of_forall (fun ω => ?_)
      by_cases hj : 1 ≤ j
      · simp only [MM, hj, if_true]; exact integral_g
      · simp [MM, hj]
    · have hj : 1 ≤ j := le_trans (not_lt.mp hi) hij
      have hi' : 1 ≤ i := not_lt.mp hi
      have heq : MM j = MM i := by funext ω; simp [MM, hj, hi']
      rw [heq]
      refine Eventually.of_forall (fun ω => ?_)
      rw [condExp_of_stronglyMeasurable (FF.le i)]
      · rw [FF_apply, if_neg hi]; exact sm_top _
      · exact Integrable.of_finite

lemma pred : IsStronglyPredictable FF AA := by
  have hfst : Measurable[FF.predictable] (Prod.fst : ℝ≥0 × Bool → ℝ≥0) := by
    apply measurable_of_Ioi
    intro x
    have : (Prod.fst : ℝ≥0 × Bool → ℝ≥0) ⁻¹' Set.Ioi x = Set.Ioi x ×ˢ Set.univ := by
      ext p; simp
    rw [this]
    exact measurableSet_predictable_Ioi_prod MeasurableSet.univ
  have hg : Measurable (fun t : ℝ≥0 => if 1 ≤ t then (3 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have : Function.uncurry AA = (fun t : ℝ≥0 => if 1 ≤ t then (3 : ℝ) else 0) ∘ Prod.fst := by
    funext p; rfl
  unfold IsStronglyPredictable
  rw [this]
  exact (hg.comp hfst).stronglyMeasurable

end OMA.P_mo_320580

open OMA.P_mo_320580 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_320580.main := by
  refine ⟨mu, mu_prob, FF, MM, LL, AA, mart, ?_, ?_, pred, ?_, ?_, ?_⟩
  · intro t ω
    by_cases ht : 1 ≤ t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have : 1 ≤ s := le_trans ht hs
      simp [MM, ht, this]
    · have ht' : t < 1 := not_le.mp ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht')] with s hs
      have : ¬ 1 ≤ s := not_le.mpr hs
      simp [MM, ht, this]
  · intro t ω
    by_cases ht : 1 < t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hs
      have : 1 ≤ s := le_of_lt hs
      simp [MM, LL, ht, this]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have : ¬ 1 ≤ s := not_le.mpr (lt_of_lt_of_le hs (not_lt.mp ht))
      simp [MM, LL, ht, this]
  · intro ω
    refine ⟨by simp [AA], fun a b hab => ?_⟩
    simp only [AA]
    by_cases ha : 1 ≤ a
    · simp [ha, le_trans ha hab]
    · simp only [ha, if_false]; split_ifs <;> norm_num
  · have : largeVariation MM LL 1 - AA = 0 := by
      funext t ω; simp [lv_eq]
    rw [this]; exact martingale_zero (E := ℝ) _ _
  · refine Eventually.of_forall (fun ω => ?_)
    simp only [lv_eq, AA, MM, LL, le_refl, if_true, lt_irrefl, if_false, sub_self, sub_zero,
      abs_g]
    all_goals norm_num
