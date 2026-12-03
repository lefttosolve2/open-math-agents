import OMAStatements.S_arxiv_2210_10990
import Mathlib

open scoped Matrix.Norms.Frobenius NNReal

theorem OMA.a2210_opF {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin A h‖ ≤ ‖A‖ * ‖h‖ := by
  have h1 := Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit (WithLp.ofLp h))
  rw [← Matrix.replicateCol_mulVec, Matrix.frobenius_norm_replicateCol,
    Matrix.frobenius_norm_replicateCol] at h1
  rw [Matrix.toEuclideanLin_apply]
  simpa using h1

open OMA.S_arxiv_2210_10990 in
theorem OMA.a2210_rem {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K) (C : ℝ≥0)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ f x) (hL : LipschitzOnWith C (jacobian f) K)
    (x w : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ K) (hw : w ∈ K) :
    ‖f w - f x - fderiv ℝ f x (w - x)‖ ≤ C * ‖w - x‖ ^ 2 := by
  set h := w - x with hh
  let ψ : ℝ → EuclideanSpace ℝ (Fin m) := fun t => f (x + t • h) - t • fderiv ℝ f x h
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ K := by
    intro t ht
    have := hK.add_smul_sub_mem hx hw ht
    simpa [hh] using this
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ
      (fderiv ℝ f (x + t • h) h - fderiv ℝ f x h) (Set.Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 := ((hd _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t h1)
    have h3 : HasDerivAt (fun s : ℝ => s • fderiv ℝ f x h) (fderiv ℝ f x h) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f x h)
    exact (h2.sub h3).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖fderiv ℝ f (x + t • h) h - fderiv ℝ f x h‖ ≤ C * ‖h‖ ^ 2 := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have e : fderiv ℝ f (x + t • h) h - fderiv ℝ f x h =
        Matrix.toEuclideanLin (jacobian f (x + t • h) - jacobian f x) h := by
      simp only [jacobian, map_sub, LinearEquiv.apply_symm_apply, LinearMap.sub_apply,
        ContinuousLinearMap.coe_coe]
    rw [e]
    refine (OMA.a2210_opF _ h).trans ?_
    have hl : dist (jacobian f (x + t • h)) (jacobian f x) ≤ C * dist (x + t • h) x :=
      LipschitzOnWith.dist_le_mul hL _ (hmem t htI) _ hx
    rw [dist_eq_norm, dist_eq_norm] at hl
    have hxt : ‖x + t • h - x‖ ≤ ‖h‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [norm_nonneg h, ht.2.le]
    have hC : (0 : ℝ) ≤ C := C.2
    calc ‖jacobian f (x + t • h) - jacobian f x‖ * ‖h‖ ≤ (C * ‖x + t • h - x‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hl (norm_nonneg _)
      _ ≤ (C * ‖h‖) * ‖h‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hxt hC
      _ = C * ‖h‖ ^ 2 := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1
    ⟨zero_le_one, le_rfl⟩
  simp only [ψ, one_smul, zero_smul, add_zero, sub_zero] at key
  have hxw : x + h = w := by rw [hh]; abel
  rw [hxw] at key
  have hre : f w - f x - fderiv ℝ f x h = f w - fderiv ℝ f x h - f x := by abel
  rw [hre]
  simpa using key

open OMA.S_arxiv_2210_10990 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main := by
  intro m f v C _ _ hd hL x hx
  set K := convexHull ℝ (Set.range v) with hKdef
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hbdd : Bornology.IsBounded K := ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hx' := hx
  rw [hKdef, convexHull_range_eq_exists_affineCombination] at hx'
  obtain ⟨s, w, hw0, hw1, hxe⟩ := hx'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hxe
  have hP : s.affineCombination ℝ (f ∘ v) w ∈ affineSpan ℝ (Set.range (f ∘ v)) :=
    affineCombination_mem_affineSpan hw1 _
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hP
  refine (Metric.infDist_le_dist_of_mem hP).trans ?_
  have hvK : ∀ i, v i ∈ K := fun i => subset_convexHull ℝ _ (Set.mem_range_self i)
  have hrem : ∀ i, ‖f (v i) - f x - fderiv ℝ f x (v i - x)‖ ≤
      C * Metric.diam K ^ 2 := by
    intro i
    refine (OMA.a2210_rem f K hK C hd hL x (v i) hx (hvK i)).trans ?_
    have hdist : ‖v i - x‖ ≤ Metric.diam K := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hbdd (hvK i) hx
    have hC : (0 : ℝ) ≤ C := C.2
    have := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    exact mul_le_mul_of_nonneg_left this hC
  have hlin : ∑ i ∈ s, w i • fderiv ℝ f x (v i - x) = 0 := by
    simp_rw [← map_smul, ← map_sum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1,
      one_smul, hxe, sub_self, map_zero]
  have hdiff : f x - ∑ i ∈ s, w i • (f ∘ v) i =
      -∑ i ∈ s, w i • (f (v i) - f x - fderiv ℝ f x (v i - x)) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, hlin, ← Finset.sum_smul, hw1, one_smul,
      Function.comp_apply]
    abel
  rw [dist_eq_norm, hdiff, norm_neg]
  calc ‖∑ i ∈ s, w i • (f (v i) - f x - fderiv ℝ f x (v i - x))‖
      ≤ ∑ i ∈ s, ‖w i • (f (v i) - f x - fderiv ℝ f x (v i - x))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, w i * (C * Metric.diam K ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i hi)]
        exact mul_le_mul_of_nonneg_left (hrem i) (hw0 i hi)
    _ = C * Metric.diam K ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]
