import OMAStatements.S_arxiv_2210_10990
import Mathlib
open scoped Matrix.Norms.Frobenius NNReal
open OMA.S_arxiv_2210_10990 Set

private lemma opbd {m : ℕ} (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ‖A‖ ≤ ‖Matrix.toEuclideanLin.symm A.toLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let M := Matrix.toEuclideanLin.symm A.toLinearMap
  have h := Matrix.frobenius_norm_mul M (Matrix.replicateCol Unit x.ofLp)
  change ‖Matrix.replicateCol Unit (M.mulVec x.ofLp)‖ ≤ _ at h
  rw [Matrix.frobenius_norm_replicateCol, Matrix.frobenius_norm_replicateCol, ← Matrix.toEuclideanLin_apply] at h
  simpa [M] using h

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main := by
  intro m f v C _ _ hd hL x hx
  let S := convexHull ℝ (range v)
  let D := Metric.diam S
  let A := fderiv ℝ f x
  let g := fun y => f y - A y
  have hb : Bornology.IsBounded S := ((finite_range v).isCompact_convexHull ℝ).isBounded
  have deriv (y) (hy : y ∈ S) : HasFDerivAt g (fderiv ℝ f y - A) y := (hd y hy).hasFDerivAt.sub A.hasFDerivAt
  have bound (y) (hy : y ∈ S) : ‖fderiv ℝ f y - A‖ ≤ C * D := by
    refine (opbd _).trans ?_
    have h := hL.dist_le_mul y hy x hx
    rw [dist_eq_norm] at h
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hb hy hx) C.coe_nonneg))
    simp [jacobian, A, map_sub]
  have lip := (convex_convexHull ℝ (range v)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (fun y hy => (deriv y hy).hasFDerivWithinAt) (C := C * D.toNNReal) (by intro y hy; exact_mod_cast (by simpa [D, Real.coe_toNNReal, Metric.diam_nonneg] using bound y hy : ‖fderiv ℝ f y - A‖ ≤ (C * D.toNNReal : ℝ≥0)))
  let P := affineSpan ℝ (range (f ∘ v))
  let T := {y | ∃ p ∈ P, ‖f x + A (y-x) - p‖ ≤ C * D^2}
  have ct : Convex ℝ T := by
    intro y hy z hz a b ha hb' hab
    obtain ⟨p,hp,hyp⟩ := hy
    obtain ⟨q,hq,hzq⟩ := hz
    refine ⟨a • p + b • q, P.convex hp hq ha hb' hab, ?_⟩
    have e : f x + A (a • y + b • z - x) - (a • p + b • q) = a • (f x + A (y-x)-p) + b • (f x + A (z-x)-q) := by
      have he : b = 1 - a := by linarith
      rw [he]; simp only [map_sub,map_add,map_smul]; module
    rw [e]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb']; calc
      _ ≤ a * (C * D^2) + b * (C * D^2) := add_le_add (mul_le_mul_of_nonneg_left hyp ha) (mul_le_mul_of_nonneg_left hzq hb')
      _ = _ := by rw [← add_mul, hab, one_mul]
  have ht : S ⊆ T := convexHull_min (by
    rintro _ ⟨i,rfl⟩
    have hi := subset_convexHull ℝ (range v) (mem_range_self i)
    refine ⟨f (v i), subset_affineSpan ℝ _ (mem_range_self (f := f ∘ v) i), ?_⟩
    have h := lip.dist_le_mul x hx (v i) hi
    rw [dist_eq_norm] at h
    have e : f x + A (v i - x) - f (v i) = g x - g (v i) := by simp [g]; abel
    rw [e]; refine h.trans ?_
    have d0 : 0 ≤ D := Metric.diam_nonneg
    rw [NNReal.coe_mul, Real.coe_toNNReal D d0, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hb hx hi) (mul_nonneg C.coe_nonneg d0) ) ct
  obtain ⟨p,hp,h⟩ := ht hx
  exact (Metric.infDist_le_dist_of_mem hp).trans (by simpa only [dist_eq_norm, sub_self, map_zero, add_zero] using h)
