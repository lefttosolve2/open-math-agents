import OMAStatements.S_mo_283791
import Mathlib

open MeasureTheory Set OMA.S_mo_283791
open scoped ENNReal

private def orderedCuts : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 (1 / 2) ∧ p.2 ∈ Ioo (1 / 2) (p.1 + 1 / 2)}

private theorem measurable_orderedCuts : MeasurableSet orderedCuts := by
  unfold orderedCuts
  apply MeasurableSet.inter (measurableSet_Ioo.preimage measurable_fst)
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_fst.add_const _))

private theorem ordered_volume :
    ((volume : Measure ℝ).prod volume) orderedCuts = 1 / 8 := by
  rw [Measure.prod_apply measurable_orderedCuts]
  have hs (x : ℝ) : (Prod.mk x ⁻¹' orderedCuts) =
      if x ∈ Ioo (0 : ℝ) (1 / 2) then Ioo (1 / 2) (x + 1 / 2) else ∅ := by
    ext y
    by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 2) <;> simp [orderedCuts, hx]
  simp_rw [hs]
  have hv (x : ℝ) : (volume : Measure ℝ)
      (if x ∈ Ioo (0 : ℝ) (1 / 2) then Ioo (1 / 2) (x + 1 / 2) else ∅) =
      (Ioo (0 : ℝ) (1 / 2)).indicator (fun x => ENNReal.ofReal x) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [if_pos hx, indicator_of_mem hx, Real.volume_Ioo]
      congr 1
      ring
    · rw [if_neg hx, indicator_of_notMem hx, measure_empty]
  simp_rw [hv]
  rw [lintegral_indicator measurableSet_Ioo]
  have hi : IntegrableOn (fun x : ℝ => x) (Ioo 0 (1 / 2)) :=
    (continuous_id.intervalIntegrable 0 (1 / 2)).1.mono_set Ioo_subset_Ioc_self
  have hpos : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] (fun x : ℝ => x) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun _ hx => hx.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_id]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  have hsplit : triangleCuts = orderedCuts ∪ Prod.swap ⁻¹' orderedCuts := by
    ext p
    rcases p with ⟨x, y⟩
    simp only [triangleCuts, orderedCuts, Set.mem_ofPred_eq, mem_union, mem_preimage,
      Prod.swap, mem_Icc, mem_Ioo]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor
      · intro ⟨hx, hy, h₁, h₂, h₃⟩
        exact Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro (⟨hx, hy, hz⟩ | ⟨hy, hx, _⟩)
        · exact ⟨⟨hx.1.le, by linarith [hx.2]⟩, ⟨by linarith, by linarith [hx.2]⟩,
            by linarith [hx.2], by linarith, by linarith⟩
        · linarith [hy.2]
    · rw [min_eq_right h, max_eq_left h]
      constructor
      · intro ⟨hx, hy, h₁, h₂, h₃⟩
        exact Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro (⟨hx, hy, _⟩ | ⟨hy, hx, hz⟩)
        · linarith [hx.2]
        · exact ⟨⟨by linarith, by linarith [hy.2]⟩, ⟨hy.1.le, by linarith [hy.2]⟩,
            by linarith [hy.2], by linarith, by linarith⟩
  have hd : Disjoint orderedCuts (Prod.swap ⁻¹' orderedCuts) := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge (show (1 / 2 : ℝ) ≤ p.1 from hq.2.1.le)) hp.1.2
  have hm : MeasurableSet (Prod.swap ⁻¹' orderedCuts) :=
    measurable_orderedCuts.preimage measurable_swap
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hswap : μ (Prod.swap ⁻¹' orderedCuts) = μ orderedCuts := by
    rw [← Measure.map_apply measurable_swap measurable_orderedCuts]
    exact congrArg (fun m : Measure (ℝ × ℝ) => m orderedCuts)
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).map_eq
  change μ triangleCuts = _
  rw [hsplit, measure_union hd hm, hswap, ordered_volume]
  have h₈ : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) / 8) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have h₄ : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) / 4) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [h₈, h₄, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num
