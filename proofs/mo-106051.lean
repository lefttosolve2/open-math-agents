import OMAStatements.S_mo_106051

open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem afflaw (m c : ℝ) :
    HasLaw (fun z => m + c * z) (gaussianReal m (.mk (c ^ 2) (sq_nonneg _)))
      (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun z : ℝ => m + c * z) = (m + ·) ∘ (c * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_106051.main := by
  intro μ s t hs ht _
  have hs' : 0 < (s : ℝ) := hs
  have ht' : 0 < (t : ℝ) := ht
  refine ⟨fun z => μ + s * z, fun z => μ + t * z, fun z => μ + - (t : ℝ) * z, ?_, ?_, ?_, ?_⟩
  · convert afflaw μ (s : ℝ) using 2
    exact Subtype.ext rfl
  · convert afflaw μ (t : ℝ) using 2
    exact Subtype.ext rfl
  · convert afflaw μ (- (t : ℝ)) using 2
    exact Subtype.ext (by simp)
  have h1 : {z : ℝ | μ < max (μ + (s : ℝ) * z) (μ + (t : ℝ) * z)} = Set.Ioi 0 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_max_iff, lt_add_iff_pos_right]
    rw [mul_pos_iff_of_pos_left hs', mul_pos_iff_of_pos_left ht', or_self]
  have h2 : {z : ℝ | μ < max (μ + (s : ℝ) * z) (μ + -(t : ℝ) * z)} = {0}ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, lt_max_iff,
      lt_add_iff_pos_right]
    rw [mul_pos_iff_of_pos_left hs', neg_mul, neg_pos]
    have hn : (t : ℝ) * z < 0 ↔ z < 0 := by
      rw [mul_neg_iff]
      simp [ht', not_lt_of_ge ht'.le]
    rw [hn]
    exact ⟨fun h hz => by subst z; rcases h with h | h <;> exact (lt_irrefl _ h),
      fun h => (lt_or_gt_of_ne h).symm⟩
  rw [h1, h2]
  have hfull : gaussianReal 0 1 ({0}ᶜ : Set ℝ) = 1 := by
    have hnull : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
      (gaussianReal_absolutelyContinuous 0 (show (1 : ℝ≥0) ≠ 0 by norm_num)) (measure_singleton _)
    rw [measure_compl (measurableSet_singleton 0) (by simp), hnull, measure_univ, tsub_zero]
  rw [hfull]
  have hpos : gaussianReal 0 1 (Set.Ioc (-1 : ℝ) 0) ≠ 0 := by
    intro hn
    have := (gaussianReal_absolutelyContinuous' 0 (show (1 : ℝ≥0) ≠ 0 by norm_num)) hn
    norm_num [Real.volume_Ioc] at this
  have hh : gaussianReal 0 1 (Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioi 0) ≤ 1 := prob_le_one
  rw [measure_union (by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy) measurableSet_Ioi] at hh
  have hfin : gaussianReal 0 1 (Set.Ioi (0 : ℝ)) ≠ ⊤ := measure_ne_top _ _
  calc
    _ < gaussianReal 0 1 (Set.Ioc (-1 : ℝ) 0) + gaussianReal 0 1 (Set.Ioi 0) := by
      simpa using (ENNReal.add_lt_add_right hfin (pos_iff_ne_zero.mpr hpos))
    _ ≤ _ := hh
