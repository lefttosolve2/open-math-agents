import OMAStatements.S_mo_203075

open Set MeasureTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_203075.main := by
  intro d V hV
  have hspan : affineSpan ℝ V = ⊤ := by
    by_contra hproper
    have hnull := Measure.addHaar_affineSubspace volume (affineSpan ℝ V) hproper
    have hle := measure_mono (μ := volume) (convexHull_subset_affineSpan (𝕜 := ℝ) V)
    exact (not_le_of_gt hV) (hnull ▸ hle)
  refine ⟨AffineBasis.exists_affine_subbasis hspan, ?_⟩
  intro ι _ b hb
  have : Nonempty ι := b.nonempty
  let linearCoord (i : ι) := LinearMap.toContinuousLinearMap (b.coord i).linear
  let normSum : ℝ := ∑ i, ‖linearCoord i‖
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdenom : 0 < (Fintype.card ι : ℝ) * (1 + normSum) :=
    mul_pos hcard (add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ => norm_nonneg (linearCoord i)))
  refine ⟨inv_pos.mpr hdenom, ?_⟩
  intro x hx
  apply convexHull_mono hb
  rw [b.convexHull_eq_nonneg_coord]
  intro i
  let c := Finset.univ.centroid ℝ b
  have hdist : ‖c - x‖ ≤ OMA.S_mo_203075.simplexRadius b := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_closedBall.mp hx
  have hcoord : b.coord i c = (Fintype.card ι : ℝ)⁻¹ := by
    simpa only [c, Finset.card_univ] using b.coord_apply_centroid (Finset.mem_univ i)
  have hnorm : ‖linearCoord i‖ ≤ normSum :=
    Finset.single_le_sum (fun j _ => norm_nonneg (linearCoord j)) (Finset.mem_univ i)
  have hbound : ‖linearCoord i‖ * OMA.S_mo_203075.simplexRadius b ≤ b.coord i c := by
    rw [hcoord]
    apply (mul_inv_le_iff₀ hdenom).mpr
    rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
    exact hnorm.trans (le_add_of_nonneg_left zero_le_one)
  have hvariation : ‖b.coord i c - b.coord i x‖ ≤
      ‖linearCoord i‖ * OMA.S_mo_203075.simplexRadius b := by
    have h := (linearCoord i).le_opNorm_of_le hdist
    change ‖(b.coord i).linear (c -ᵥ x)‖ ≤ _ at h
    rw [AffineMap.linearMap_vsub, vsub_eq_sub] at h
    exact h
  have hsub : b.coord i c - b.coord i x ≤ b.coord i c :=
    (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hvariation.trans hbound)
  simpa only [sub_sub_cancel] using sub_nonneg.mpr hsub
