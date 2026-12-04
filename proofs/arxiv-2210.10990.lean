import OMAStatements.S_arxiv_2210_10990

open Set Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius NNReal

namespace OMA.X_arxiv_2210_10990

open OMA.S_arxiv_2210_10990

theorem norm_matrix_apply_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := Matrix.frobenius_norm_mul M (Matrix.replicateCol Unit (WithLp.ofLp v))
  have hcol : M * Matrix.replicateCol Unit (WithLp.ofLp v) =
      Matrix.replicateCol Unit (M *ᵥ WithLp.ofLp v) := by
    ext i j
    rfl
  rw [hcol, Matrix.frobenius_norm_replicateCol, Matrix.frobenius_norm_replicateCol] at h
  exact h

theorem norm_deriv_sub_le {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ ‖jacobian f u - jacobian f v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  have hmap : Matrix.toEuclideanLin (jacobian f u - jacobian f v) =
      (fderiv ℝ f u - fderiv ℝ f v).toLinearMap := by
    rw [map_sub]
    simp [jacobian]
  simpa only [hmap, ContinuousLinearMap.coe_coe] using
    norm_matrix_apply_le (jacobian f u - jacobian f v) z

theorem remainder_bound {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : Convex ℝ s) (hb : Bornology.IsBounded s)
    (C : ℝ≥0) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hL : LipschitzOnWith C (jacobian f) s)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (C : ℝ) * Metric.diam s ^ 2 := by
  let A := fderiv ℝ f x
  let g := fun z => f z - A z
  have hg z (hz : z ∈ s) : HasFDerivWithinAt g (fderiv ℝ f z - A) s z :=
    ((hd z hz).hasFDerivAt.sub A.hasFDerivAt).hasFDerivWithinAt
  have hbound z (hz : z ∈ s) : ‖fderiv ℝ f z - A‖ ≤ (C : ℝ) * Metric.diam s :=
    calc
      ‖fderiv ℝ f z - A‖ ≤ ‖jacobian f z - jacobian f x‖ := norm_deriv_sub_le f z x
      _ = dist (jacobian f z) (jacobian f x) := (dist_eq_norm _ _).symm
      _ ≤ (C : ℝ) * dist z x := hL.dist_le_mul z hz x hx
      _ ≤ (C : ℝ) * Metric.diam s :=
        mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hb hz hx) C.coe_nonneg
  have hmean := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hg hbound hx hy
  have heq : g y - g x = f y - f x - A (y - x) := by
    dsimp only [g]
    rw [map_sub]
    abel
  rw [heq] at hmean
  refine hmean.trans ?_
  rw [pow_two, ← mul_assoc]
  gcongr
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hb hy hx

end OMA.X_arxiv_2210_10990

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main := by
  classical
  intro m f v C _ _ hd hL x hx
  let s := convexHull ℝ (Set.range v)
  let A := fderiv ℝ f x
  have hs : Convex ℝ s := convex_convexHull ℝ _
  have hb : Bornology.IsBounded s := isBounded_convexHull.mpr (Set.finite_range v).isBounded
  have hv (i : Fin 3) : v i ∈ s := subset_convexHull ℝ _ (mem_range_self i)
  obtain ⟨u, w, hwpos, hw, hcomb⟩ :=
    (convexHull_range_eq_exists_affineCombination (R := ℝ) v).subset hx
  rw [u.affineCombination_eq_linear_combination v w hw] at hcomb
  change (∑ i ∈ u, w i • v i) = x at hcomb
  let p := ∑ i ∈ u, w i • f (v i)
  have hp : p ∈ affineSpan ℝ (Set.range (f ∘ v)) :=
    convexHull_subset_affineSpan _ <|
      (convex_convexHull ℝ _).sum_mem hwpos hw
        (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  have hcancel : (∑ i ∈ u, w i • (v i - x)) = 0 := by
    simp_rw [smul_sub]
    rw [sum_sub_distrib, ← sum_smul, hw, one_smul, hcomb, sub_self]
  have herr : (∑ i ∈ u, w i • (f (v i) - f x - A (v i - x))) = p - f x := by
    simp_rw [smul_sub, ← map_smul A]
    rw [sum_sub_distrib, sum_sub_distrib, ← map_sum, hcancel, map_zero, sub_zero,
      ← sum_smul, hw, one_smul]
  refine (Metric.infDist_le_dist_of_mem hp).trans ?_
  rw [dist_comm, dist_eq_norm, ← herr]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ i ∈ u, ‖w i • (f (v i) - f x - A (v i - x))‖) ≤
        ∑ i ∈ u, w i * ((C : ℝ) * Metric.diam s ^ 2) := by
      apply sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_of_nonneg (hwpos i hi)]
      exact mul_le_mul_of_nonneg_left
        (OMA.X_arxiv_2210_10990.remainder_bound f hs hb C hd hL hx (hv i)) (hwpos i hi)
    _ = (C : ℝ) * Metric.diam s ^ 2 := by
      rw [← sum_mul, hw, one_mul]
