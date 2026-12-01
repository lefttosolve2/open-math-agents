import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R1

/-! Zero-padding Euclidean points preserves unit distances. -/

open scoped BigOperators ENNReal
open SimpleGraph

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1.H1 := by
  intro a b hab
  classical
  let embedding : Fin a ↪ Fin b := Fin.castLEEmb hab
  let pad (x : EuclideanSpace ℝ (Fin a)) : EuclideanSpace ℝ (Fin b) :=
    WithLp.toLp 2 (fun i => if hi : i.val < a then x ⟨i.val, hi⟩ else 0)
  have pad_apply (x : EuclideanSpace ℝ (Fin a)) (i : Fin b) :
      pad x i = if hi : i.val < a then x ⟨i.val, hi⟩ else 0 := rfl
  have preservesDistance (x y : EuclideanSpace ℝ (Fin a)) :
      dist (pad x) (pad y) = dist x y := by
    have exponentPositive : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simp only [PiLp.dist_eq_sum exponentPositive]
    apply congrArg (fun r : ℝ => r ^ (1 / (2 : ℝ≥0∞).toReal))
    let summand (i : Fin b) := dist (pad x i) (pad y i) ^ (2 : ℝ≥0∞).toReal
    change (∑ i, summand i) = ∑ i, dist (x i) (y i) ^ (2 : ℝ≥0∞).toReal
    calc
      (∑ i, summand i) = ∑ i ∈ Finset.univ.map embedding, summand i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hout : ¬ i.val < a := by
          intro ha
          exact hi (Finset.mem_map.mpr ⟨⟨i.val, ha⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [summand, pad_apply, dif_neg hout]
        change dist (0 : ℝ) 0 ^ (2 : ℝ≥0∞).toReal = 0
        rw [_root_.dist_self, Real.zero_rpow (ne_of_gt exponentPositive)]
      _ = ∑ i, dist (x i) (y i) ^ (2 : ℝ≥0∞).toReal := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i _
        have hval : (embedding i).val = i.val := rfl
        simp only [summand, pad_apply, hval, dif_pos i.isLt, Fin.eta]
  let graphMap : Erdos704.unitDistanceGraph a →g Erdos704.unitDistanceGraph b :=
    ⟨pad, fun {x y} h => by
      change dist (pad x) (pad y) = 1
      rw [preservesDistance x y]
      exact h⟩
  exact chromaticNumber_mono_of_hom graphMap
