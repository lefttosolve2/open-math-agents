import OMAStatements.S_arxiv_2210_10990

open scoped BigOperators Matrix.Norms.Frobenius NNReal

namespace OMA.S_arxiv_2210_10990

private lemma opNorm_le_frobenius {m : ℕ}
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖A‖ ≤ ‖Matrix.toEuclideanLin.symm A.toLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _)
  intro u
  let M : Matrix (Fin m) (Fin 2) ℝ := Matrix.toEuclideanLin.symm A.toLinearMap
  -- Use the singleton Fintype from the Frobenius column norm lemma.
  let : Fintype (Fin 1) := Unique.fintype
  have h := Matrix.frobenius_norm_mul M (Matrix.replicateCol (Fin 1) (WithLp.ofLp u))
  rw [← Matrix.replicateCol_mulVec, Matrix.frobenius_norm_replicateCol,
    Matrix.frobenius_norm_replicateCol] at h
  rw [← Matrix.toLpLin_apply 2 2 M u] at h
  simpa only [WithLp.toLp_ofLp, M, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe]
    using h

private lemma fderiv_sub_le {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    {C : ℝ≥0} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (h : LipschitzOnWith C (jacobian f) s) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ (C : ℝ) * dist x y := by
  refine (opNorm_le_frobenius (fderiv ℝ f x - fderiv ℝ f y)).trans ?_
  simpa only [jacobian, ContinuousLinearMap.toLinearMap_sub, map_sub, dist_eq_norm]
    using h.dist_le_mul x hx y hy

end OMA.S_arxiv_2210_10990

open OMA.S_arxiv_2210_10990

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main := by
  classical
  intro m f v C _ _ hf hJ x hx
  let s := convexHull ℝ (Set.range v)
  let D := Metric.diam s
  let L := fderiv ℝ f x
  -- Remove the linear part at x before applying the mean value bound.
  let g := fun y => f y - L y
  have hs : Convex ℝ s := convex_convexHull ℝ _
  have hb : Bornology.IsBounded s := ((Set.finite_range v).isCompact_convexHull ℝ).isBounded
  have hv (i : Fin 3) : v i ∈ s := subset_convexHull ℝ _ (Set.mem_range_self i)
  have hdist {y} (hy : y ∈ s) : dist y x ≤ D := Metric.dist_le_diam_of_mem hb hy hx
  have hderiv (y) (hy : y ∈ s) : HasFDerivWithinAt g (fderiv ℝ f y - L) s y :=
    ((hf y hy).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
  have hbound (y) (hy : y ∈ s) : ‖fderiv ℝ f y - L‖ ≤ (C : ℝ) * D :=
    (fderiv_sub_le f hJ hy hx).trans (mul_le_mul_of_nonneg_left (hdist hy) C.2)
  have hg (i : Fin 3) : ‖g (v i) - g x‖ ≤ (C : ℝ) * D ^ 2 := by
    calc
      ‖g (v i) - g x‖ ≤ ((C : ℝ) * D) * ‖v i - x‖ :=
        hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound hx (hv i)
      _ ≤ ((C : ℝ) * D) * D := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hdist (hv i)) (mul_nonneg C.2 Metric.diam_nonneg)
      _ = (C : ℝ) * D ^ 2 := by ring
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨t, w, hw, hw1, hcomb⟩ := hx
  have hvsum : (∑ i ∈ t, w i • v i) = x := by
    simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hw1] using hcomb
  let z := ∑ i ∈ t, w i • f (v i)
  have hz : z ∈ affineSpan ℝ (Set.range (f ∘ v)) := by
    have h := affineCombination_mem_affineSpan (k := ℝ) hw1 (f ∘ v)
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at h
  have hLsum : (∑ i ∈ t, w i • L (v i)) = L x := by
    simpa only [map_sum, map_smul] using congrArg (fun y => L y) hvsum
  have hgsum : (∑ i ∈ t, w i • (g (v i) - g x)) = z - f x := by
    calc
      (∑ i ∈ t, w i • (g (v i) - g x)) = (z - L x) - g x := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
        simp only [g, smul_sub, Finset.sum_sub_distrib, hLsum, z]
      _ = z - f x := by dsimp only [g]; abel
  calc
    Metric.infDist (f x) (affineSpan ℝ (Set.range (f ∘ v))) ≤ dist (f x) z :=
      Metric.infDist_le_dist_of_mem hz
    _ = ‖∑ i ∈ t, w i • (g (v i) - g x)‖ := by
      rw [dist_comm, dist_eq_norm, hgsum]
    _ ≤ ∑ i ∈ t, ‖w i • (g (v i) - g x)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ t, w i * ((C : ℝ) * D ^ 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_smul, Real.norm_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (hg i) (hw i hi)
    _ = (C : ℝ) * D ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]
