import OMAStatements.S_mo_203075

namespace OMA.P_mo_203075

open OMA.S_mo_203075 Set MeasureTheory
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_203075.main := by
  classical
  intro d V hvol
  have hspan_top : affineSpan ℝ V = ⊤ := by
    by_contra hne
    have hsub : convexHull ℝ V ⊆ (affineSpan ℝ V : Set (EuclideanSpace ℝ (Fin d))) :=
      convexHull_min (subset_affineSpan ℝ V) (affineSpan ℝ V).convex
    have hzero : volume (affineSpan ℝ V : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
      Measure.addHaar_affineSubspace volume (affineSpan ℝ V) hne
    have hle : volume (convexHull ℝ V) ≤ 0 := (measure_mono hsub).trans hzero.le
    exact not_lt_of_ge hle hvol
  constructor
  · obtain ⟨s, hsV, hs_span, haff⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) V
    rw [hspan_top] at hs_span
    refine ⟨s, hsV, ⟨⟨Subtype.val, haff, ?_⟩, rfl⟩⟩
    rwa [Subtype.range_coe_subtype]
  · intro ι _ b hbV
    have hne : Nonempty ι := b.nonempty
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsum_nn : 0 ≤ ∑ i : ι, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hrad_pos : 0 < simplexRadius b := by
      dsimp only [simplexRadius]
      positivity
    refine ⟨hrad_pos, fun y hy => ?_⟩
    let c : EuclideanSpace ℝ (Fin d) := Finset.univ.centroid ℝ b
    have hdist : ‖y - c‖ ≤ simplexRadius b := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact hy
    have hcoord_c : ∀ i : ι, b.coord i c = (Fintype.card ι : ℝ)⁻¹ := fun i => by
      dsimp only [c]
      rw [Finset.centroid_def, Finset.map_affineCombination _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ Finset.univ_nonempty),
        Finset.affineCombination_eq_linear_combination _ _ _
          (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ Finset.univ_nonempty),
        Finset.centroidWeights_eq_const]
      simp only [smul_eq_mul]
      have hcoord_b : ∀ j : ι, b.coord i (b j) = if j = i then 1 else 0 := fun j => by
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl]; exact b.coord_apply_eq j
        · rw [if_neg hji]; exact b.coord_apply_ne (Ne.symm hji)
      simp only [Function.const_apply, Function.comp_apply, hcoord_b, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, Finset.card_univ]
    have hcoord_nn : ∀ i : ι, 0 ≤ b.coord i y := fun i => by
      have hdiff : b.coord i y - b.coord i c = (b.coord i).linear (y - c) := by
        simpa [vsub_eq_sub] using (AffineMap.linearMap_vsub (b.coord i) y c).symm
      have hle : |b.coord i y - b.coord i c| ≤
          ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ * ‖y - c‖ := by
        rw [hdiff]
        exact (LinearMap.toContinuousLinearMap (b.coord i).linear).le_opNorm (y - c)
      have hnorm_le : ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ ≤
          1 + ∑ j : ι, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖ := by
        have h1 := Finset.single_le_sum
          (f := fun j : ι => ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
        linarith
      have hprod_le : ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ * ‖y - c‖ ≤
          (Fintype.card ι : ℝ)⁻¹ := by
        have h1 : ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ * ‖y - c‖ ≤
            (1 + ∑ j : ι, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖) * simplexRadius b :=
          mul_le_mul hnorm_le hdist (norm_nonneg _) (by linarith)
        have h2 : (1 + ∑ j : ι, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖) *
            simplexRadius b = (Fintype.card ι : ℝ)⁻¹ := by
          dsimp only [simplexRadius]
          have hden : 1 + ∑ j : ι, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖ ≠ 0 := by
            linarith
          field_simp [hcard_pos.ne', hden]
        linarith
      have habs : |b.coord i y - (Fintype.card ι : ℝ)⁻¹| ≤ (Fintype.card ι : ℝ)⁻¹ := by
        rw [hcoord_c i] at hle; exact hle.trans hprod_le
      linarith [(abs_le.mp habs).1]
    have hsum1 : ∑ i : ι, b.coord i y = 1 := b.sum_coord_apply_eq_one y
    have hy_eq : ∑ i : ι, b.coord i y • b i = y := by
      have h := b.affineCombination_coord_eq_self y
      rwa [Finset.affineCombination_eq_linear_combination _ _ _ hsum1] at h
    have hy_hull : y ∈ convexHull ℝ (range b) := by
      have hm := Finset.centerMass_mem_convexHull (t := Finset.univ)
        (w := fun i : ι => b.coord i y) (z := fun i : ι => b i)
        (fun i _ => hcoord_nn i) (by rw [hsum1]; exact zero_lt_one) (fun i _ => Set.mem_range_self i)
      rw [Finset.centerMass, hsum1, inv_one, one_smul, hy_eq] at hm
      exact hm
    exact convexHull_mono hbV hy_hull

end OMA.P_mo_203075

theorem OMA.solution : type_of% @OMA.S_mo_203075.main :=
  OMA.P_mo_203075.solution
