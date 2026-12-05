import OMAStatements.S_arxiv_2210_10990
import Mathlib

open scoped Matrix.Norms.Frobenius

namespace OMAaux

lemma mulVec_norm_le {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin A u‖ ≤ ‖A‖ * ‖u‖ := by
  have h := Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit u.ofLp)
  rw [← Matrix.replicateCol_mulVec, Matrix.frobenius_norm_replicateCol,
    Matrix.frobenius_norm_replicateCol] at h
  exact h

lemma opNorm_le_frob {m : ℕ} (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖L‖ ≤ ‖Matrix.toEuclideanLin.symm L.toLinearMap‖ := by
  refine L.opNorm_le_bound (norm_nonneg _) fun u => ?_
  have h := mulVec_norm_le (Matrix.toEuclideanLin.symm L.toLinearMap) u
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

lemma jac_bound {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤
      dist (OMA.S_arxiv_2210_10990.jacobian f y) (OMA.S_arxiv_2210_10990.jacobian f x) := by
  have h := opNorm_le_frob (fderiv ℝ f y - fderiv ℝ f x)
  rw [dist_eq_norm]
  unfold OMA.S_arxiv_2210_10990.jacobian
  rw [← map_sub]
  exact h

end OMAaux

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main := by
  intro m f v C _ _ hdiff hlip x hx
  have hTb : Bornology.IsBounded (convexHull ℝ (Set.range v)) :=
    isBounded_convexHull.2 (Set.finite_range v).isBounded
  have hTc : Convex ℝ (convexHull ℝ (Set.range v)) := convex_convexHull ℝ _
  have hD0 : 0 ≤ Metric.diam (convexHull ℝ (Set.range v)) := Metric.diam_nonneg
  have hx' := hx
  rw [convexHull_range_eq_exists_affineCombination] at hx'
  obtain ⟨s, w, hw0, hw1, hxw⟩ := hx'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hxw
  have hbound : ∀ y ∈ convexHull ℝ (Set.range v),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C * Metric.diam (convexHull ℝ (Set.range v)) := by
    intro y hy
    refine (OMAaux.jac_bound f x y).trans ?_
    refine (hlip.dist_le_mul y hy x hx).trans ?_
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hTb hy hx) C.coe_nonneg
  have hmv : ∀ i, ‖f (v i) - f x - fderiv ℝ f x (v i - x)‖ ≤
      C * Metric.diam (convexHull ℝ (Set.range v)) ^ 2 := by
    intro i
    have hvi : v i ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ (Set.mem_range_self i)
    have h1 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := f)
      (f' := fderiv ℝ f) (φ := fderiv ℝ f x)
      (fun y hy => (hdiff y hy).hasFDerivAt.hasFDerivWithinAt) hbound hTc hx hvi
    have h2 : ‖v i - x‖ ≤ Metric.diam (convexHull ℝ (Set.range v)) := by
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hTb hvi hx
    calc ‖f (v i) - f x - fderiv ℝ f x (v i - x)‖
        ≤ C * Metric.diam (convexHull ℝ (Set.range v)) * ‖v i - x‖ := h1
      _ ≤ C * Metric.diam (convexHull ℝ (Set.range v)) *
            Metric.diam (convexHull ℝ (Set.range v)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg C.coe_nonneg hD0)
      _ = C * Metric.diam (convexHull ℝ (Set.range v)) ^ 2 := by ring
  have hP : s.affineCombination ℝ (f ∘ v) w ∈ affineSpan ℝ (Set.range (f ∘ v)) :=
    affineCombination_mem_affineSpan hw1 _
  refine (Metric.infDist_le_dist_of_mem hP).trans ?_
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, dist_comm, dist_eq_norm]
  have hlin : ∑ i ∈ s, w i • (fderiv ℝ f x) (v i - x) = 0 := by
    have : ∑ i ∈ s, w i • (v i - x) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hxw, sub_self]
    calc ∑ i ∈ s, w i • (fderiv ℝ f x) (v i - x)
        = fderiv ℝ f x (∑ i ∈ s, w i • (v i - x)) := by
          rw [map_sum]; simp only [map_smul]
      _ = 0 := by rw [this, map_zero]
  have hkey : ∑ i ∈ s, w i • (f ∘ v) i - f x =
      ∑ i ∈ s, w i • (f (v i) - f x - fderiv ℝ f x (v i - x)) := by
    have e : ∀ i, w i • (f (v i) - f x - fderiv ℝ f x (v i - x)) =
        w i • f (v i) - w i • f x - w i • fderiv ℝ f x (v i - x) := by
      intro i; simp only [smul_sub]
    simp only [e, Finset.sum_sub_distrib, hlin, sub_zero, ← Finset.sum_smul, hw1, one_smul,
      Function.comp_apply]
  rw [hkey]
  calc ‖∑ i ∈ s, w i • (f (v i) - f x - fderiv ℝ f x (v i - x))‖
      ≤ ∑ i ∈ s, ‖w i • (f (v i) - f x - fderiv ℝ f x (v i - x))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, w i * (C * Metric.diam (convexHull ℝ (Set.range v)) ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw0 i hi)]
        exact mul_le_mul_of_nonneg_left (hmv i) (hw0 i hi)
    _ = C * Metric.diam (convexHull ℝ (Set.range v)) ^ 2 := by
        rw [← Finset.sum_mul, hw1, one_mul]
