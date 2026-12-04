import OMAStatements.S_mo_140594

namespace OMA.X_mo_140594
open MeasureTheory Set Metric Bornology OMA.S_mo_140594
open scoped ENNReal

noncomputable def addD {n : ℕ} (μ ν : RadonDifference n) : RadonDifference n where
  pos := μ.pos + ν.pos
  neg := μ.neg + ν.neg
  pos_finite := ⟨fun K hK => by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨(μ.pos_finite).lt_top_of_isCompact hK, (ν.pos_finite).lt_top_of_isCompact hK⟩⟩
  neg_finite := ⟨fun K hK => by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨(μ.neg_finite).lt_top_of_isCompact hK, (ν.neg_finite).lt_top_of_isCompact hK⟩⟩

theorem localize_apply {n : ℕ} (d : RadonDifference n) {A : Set (Space n)} (hA : IsBounded A)
    {i : Set (Space n)} (hi : MeasurableSet i) :
    d.localize hA i = (d.pos (i ∩ A)).toReal - (d.neg (i ∩ A)).toReal := by
  have := d.pos_finite; have := d.neg_finite
  have := finiteRestriction d.pos hA; have := finiteRestriction d.neg hA
  rw [RadonDifference.localize, VectorMeasure.sub_apply,
    Measure.toSignedMeasure_apply_measurable hi, Measure.toSignedMeasure_apply_measurable hi,
    measureReal_restrict_apply hi, measureReal_restrict_apply hi]
  rfl

theorem localize_add {n : ℕ} (μ ν : RadonDifference n) {B : Set (Space n)} (hB : IsBounded B) :
    (addD μ ν).localize hB = μ.localize hB + ν.localize hB := by
  ext i hi
  rw [VectorMeasure.add_apply, localize_apply _ hB hi, localize_apply _ hB hi,
    localize_apply _ hB hi]
  have := μ.pos_finite; have := ν.pos_finite; have := μ.neg_finite; have := ν.neg_finite
  have h1 : μ.pos (i ∩ B) ≠ ∞ := (measure_mono inter_subset_right).trans_lt hB.measure_lt_top |>.ne
  have h2 : ν.pos (i ∩ B) ≠ ∞ := (measure_mono inter_subset_right).trans_lt hB.measure_lt_top |>.ne
  have h3 : μ.neg (i ∩ B) ≠ ∞ := (measure_mono inter_subset_right).trans_lt hB.measure_lt_top |>.ne
  have h4 : ν.neg (i ∩ B) ≠ ∞ := (measure_mono inter_subset_right).trans_lt hB.measure_lt_top |>.ne
  simp only [addD, Measure.add_apply]
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_add h3 h4]
  ring

theorem localize_restrict {n : ℕ} (d : RadonDifference n) (A B : Set (Space n))
    (hA : IsBounded A) (hB : IsBounded B) (hAm : MeasurableSet A) (hAB : A ⊆ B) :
    (d.localize hB).restrict A = d.localize hA := by
  ext i hi
  rw [VectorMeasure.restrict_apply _ hAm hi, localize_apply _ hB (hi.inter hAm),
    localize_apply _ hA hi, inter_assoc, inter_eq_left.mpr hAB]

end OMA.X_mo_140594

open MeasureTheory Set Metric Bornology OMA.S_mo_140594 OMA.X_mo_140594 in
theorem OMA.solution : type_of% @OMA.S_mo_140594.main := by
  intro n p _ μ ν hμ hν
  have hle : morreyNorm p (addD μ ν) ≤ morreyNorm p μ + morreyNorm p ν := by
    unfold morreyNorm
    refine iSup₂_le fun x r => ?_
    rw [localize_add]
    calc morreyWeight n p r * (μ.localize (isBounded_ball (x := x) (r := r)) +
          ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)
        ≤ morreyWeight n p r * ((μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)
          + (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) := by
          gcongr
          exact VectorMeasure.variation_add_le (ball x r)
      _ = morreyWeight n p r * (μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)
          + morreyWeight n p r * (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) :=
          mul_add _ _ _
      _ ≤ _ := add_le_add
          (le_iSup₂ (f := fun (x : Space n) (r : {r : ℝ // 0 < r}) => morreyWeight n p r *
            (μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) x r)
          (le_iSup₂ (f := fun (x : Space n) (r : {r : ℝ // 0 < r}) => morreyWeight n p r *
            (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) x r)
  exact ⟨addD μ ν, fun B hB => localize_add μ ν hB,
    fun A B hA hB hAm hAB => localize_restrict _ A B hA hB hAm hAB, hle,
    hle.trans_lt (ENNReal.add_lt_top.2 ⟨hμ, hν⟩)⟩
