import OMAStatements.S_mo_266221
import Mathlib

namespace OMA.W259

open MeasureTheory ProbabilityTheory

noncomputable def hh : C(ℝ, ℝ) := ⟨fun x => max 0 (min 1 (x - 1)), by fun_prop⟩

lemma hh_nonneg (x : ℝ) : 0 ≤ hh x := le_max_left _ _

lemma hh_eq_zero (x : ℝ) : hh x = 0 ↔ x ≤ 1 := by
  simp only [hh, ContinuousMap.coe_mk]
  constructor
  · intro h
    by_contra hx
    replace hx := not_le.mp hx
    have : 0 < min 1 (x - 1) := lt_min one_pos (by linarith)
    have := le_max_right 0 (min 1 (x - 1))
    linarith
  · intro hx
    apply le_antisymm
    · apply max_le le_rfl
      exact (min_le_right _ _).trans (by linarith)
    · exact le_max_left _ _

lemma sum_zero (x y : ℝ) : hh x + hh y = 0 ↔ x ≤ 1 ∧ y ≤ 1 := by
  rw [← hh_eq_zero, ← hh_eq_zero]
  have := hh_nonneg x
  have := hh_nonneg y
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp

instance sampleProb : IsProbabilityMeasure OMA.S_mo_266221.sample := by
  unfold OMA.S_mo_266221.sample; infer_instance

lemma fst_map : OMA.S_mo_266221.sample.map Prod.fst = gaussianReal 0 1 := by
  unfold OMA.S_mo_266221.sample
  simp

lemma sum_map : OMA.S_mo_266221.sample.map (fun z => z.1 + z.2) = gaussianReal 0 4 := by
  have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := 3)
  unfold Measure.conv at this
  unfold OMA.S_mo_266221.sample
  rw [this]
  congr 1
  · simp
  · ext; simp; norm_num

lemma two_map : OMA.S_mo_266221.sample.map (fun z => 2 * z.1) = gaussianReal 0 4 := by
  have : (fun z : ℝ × ℝ => 2 * z.1) = (fun x => 2 * x) ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map (by fun_prop) measurable_fst, fst_map, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp; norm_num

end OMA.W259

open MeasureTheory ProbabilityTheory OMA.W259 in
theorem OMA.solution : type_of% @OMA.S_mo_266221.main := by
  refine ⟨?_, hh, fun x => ⟨hh_nonneg x, ?_⟩, ?_⟩
  · intro i
    cases i
    · rfl
    · have e1 : OMA.S_mo_266221.coupled true = Real.exp ∘ (fun z => 2 * z.1) := by
        funext z; simp [OMA.S_mo_266221.coupled]
      have e2 : OMA.S_mo_266221.monitored true = Real.exp ∘ (fun z => z.1 + z.2) := by
        funext z; simp [OMA.S_mo_266221.monitored]
      rw [e1, e2, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) (by fun_prop), two_map, sum_map]
  · simp only [hh, ContinuousMap.coe_mk]
    exact max_le zero_le_one (min_le_left _ _)
  · intro heq
    have hm1 : Measurable (fun z : ℝ × ℝ => hh (OMA.S_mo_266221.coupled false z) +
        hh (OMA.S_mo_266221.coupled true z)) := by
      apply Continuous.measurable
      unfold OMA.S_mo_266221.coupled
      simp only [Bool.false_eq_true, if_false, if_true]
      fun_prop
    have hm2 : Measurable (fun z : ℝ × ℝ => hh (OMA.S_mo_266221.monitored false z) +
        hh (OMA.S_mo_266221.monitored true z)) := by
      apply Continuous.measurable
      unfold OMA.S_mo_266221.monitored
      simp only [Bool.false_eq_true, if_false, if_true]
      fun_prop
    have h0 := congrArg (fun μ : Measure ℝ => μ {0}) heq
    rw [Measure.map_apply hm1 (measurableSet_singleton 0),
      Measure.map_apply hm2 (measurableSet_singleton 0)] at h0
    have eA : (fun z : ℝ × ℝ => hh (OMA.S_mo_266221.coupled false z) +
        hh (OMA.S_mo_266221.coupled true z)) ⁻¹' {0} = {z | z.1 ≤ 0} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, sum_zero,
        OMA.S_mo_266221.coupled, Bool.false_eq_true, if_false, if_true]
      rw [Real.exp_le_one_iff, Real.exp_le_one_iff]
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, by linarith⟩
    have eB : (fun z : ℝ × ℝ => hh (OMA.S_mo_266221.monitored false z) +
        hh (OMA.S_mo_266221.monitored true z)) ⁻¹' {0} = {z | z.1 ≤ 0} ∩ {z | z.1 + z.2 ≤ 0} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, sum_zero,
        OMA.S_mo_266221.monitored, Bool.false_eq_true, if_false, if_true, Set.mem_inter_iff]
      rw [Real.exp_le_one_iff, Real.exp_le_one_iff]
    rw [eA, eB] at h0
    have hBm : MeasurableSet ({z : ℝ × ℝ | z.1 ≤ 0} ∩ {z | z.1 + z.2 ≤ 0}) :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const)
    have hdiff := measure_sdiff (μ := OMA.S_mo_266221.sample) (s₁ := {z : ℝ × ℝ | z.1 ≤ 0})
      Set.inter_subset_left hBm.nullMeasurableSet (measure_ne_top _ _)
    rw [h0, tsub_self] at hdiff
    have hsub : Set.Ioo (-1 : ℝ) 0 ×ˢ Set.Ioi (1 : ℝ) ⊆
        {z : ℝ × ℝ | z.1 ≤ 0} \ ({z | z.1 ≤ 0} ∩ {z | z.1 + z.2 ≤ 0}) := by
      rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy⟩
      simp only [Set.mem_Ioi] at hy
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_inter_iff, not_and, not_le]
      exact ⟨hx2.le, fun _ => by linarith⟩
    have hpos : OMA.S_mo_266221.sample (Set.Ioo (-1 : ℝ) 0 ×ˢ Set.Ioi (1 : ℝ)) ≠ 0 := by
      unfold OMA.S_mo_266221.sample
      rw [Measure.prod_prod]
      apply mul_ne_zero
      · intro h
        have := gaussianReal_absolutelyContinuous' (0:ℝ) (v := 1) one_ne_zero h
        simp at this
      · intro h
        have := gaussianReal_absolutelyContinuous' (0:ℝ) (v := 3) (by norm_num) h
        simp at this
    exact hpos (measure_mono_null hsub hdiff)
