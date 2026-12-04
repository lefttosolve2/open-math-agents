import OMAStatements.S_arxiv_2210_10990
import Mathlib

-- Proof of pending statement arxiv-2210.10990 (pull request 143836), verified faithful against
-- Zhenyue Zhang and Zhong-Heng Tan, Convergence Analysis of Discrete Conformal Transformation,
-- Lemma 2.1 (Lemma 3 in v2), equation (2.8) / (13).

open OMA.S_arxiv_2210_10990
open scoped Matrix.Norms.Frobenius NNReal BigOperators

namespace Arxiv221010990Proof

lemma opNorm_le_frobenius {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u => ?_
  have hsq : ‖(Matrix.toEuclideanLin A) u‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin 2, ‖A i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA_sq : ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin 2, ‖A i j‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp only [Real.rpow_two]
      exact Real.sq_sqrt hnn
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hA_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have happly : ((Matrix.toEuclideanLin A) u) i = ∑ j : Fin 2, A i j * u j := by
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
    rw [happly, Real.norm_eq_abs, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2)) (fun j => A i j) (fun j => u j)
    refine hcs.trans ?_
    apply le_of_eq
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs]
  change ‖(Matrix.toEuclideanLin A) u‖ ≤ ‖A‖ * ‖u‖
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin A) u), mul_nonneg (norm_nonneg A) (norm_nonneg u)]

end Arxiv221010990Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main := by
  intro m f v C _ _ hdiff hlip x hx
  let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range v)
  have hT_conv : Convex ℝ T := convex_convexHull ℝ (Set.range v)
  have hT_bdd : Bornology.IsBounded T :=
    (Set.Finite.isCompact_convexHull ℝ (Set.finite_range v)).isBounded
  -- Express x as a convex combination ∑ i, w i • v i.
  have hx_comb : ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = x := by
    have hx' := hx
    rw [convexHull_range_eq_exists_affineCombination] at hx'
    obtain ⟨s, w', hw'_nn, hw'_sum, hw'_eq⟩ := hx'
    refine ⟨fun i => if i ∈ s then w' i else 0,
      fun i => by dsimp only; split_ifs with hi; exact hw'_nn i hi; exact le_rfl,
      by dsimp only; rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hw'_sum, ?_⟩
    rw [← hw'_eq, Finset.affineCombination_eq_linear_combination s v w' hw'_sum]
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hx_comb
  let p : EuclideanSpace ℝ (Fin m) := ∑ i : Fin 3, w i • f (v i)
  have hp_mem : p ∈ affineSpan ℝ (Set.range (f ∘ v)) := by
    have hcomb : Finset.univ.affineCombination ℝ (f ∘ v) w = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      rfl
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hw_sum (f ∘ v)
  have hinf_le : Metric.infDist (f x) (affineSpan ℝ (Set.range (f ∘ v))) ≤ ‖p - f x‖ := by
    calc Metric.infDist (f x) (affineSpan ℝ (Set.range (f ∘ v)))
        ≤ dist (f x) p := Metric.infDist_le_dist_of_mem hp_mem
      _ = ‖p - f x‖ := by rw [dist_comm, dist_eq_norm]
  -- Write p - f x = ∑ i, w i • (f (v i) - f x - fderiv ℝ f x (v i - x)).
  have hsum_zero : ∑ i : Fin 3, w i • (v i - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hw_eq, ← Finset.sum_smul, hw_sum, one_smul, sub_self]
  have hdiff_eq : p - f x = ∑ i : Fin 3, w i • (f (v i) - f x - fderiv ℝ f x (v i - x)) := by
    have h1 : ∑ i : Fin 3, w i • (fderiv ℝ f x (v i - x)) = 0 := by
      simp_rw [← map_smul]
      rw [← map_sum (fderiv ℝ f x), hsum_zero, map_zero]
    simp only [smul_sub, Finset.sum_sub_distrib, h1, sub_zero, ← Finset.sum_smul, hw_sum, one_smul]
    rfl
  -- Bound each remainder term ||f(v i) - f x - Df(x)(v i - x)|| <= C * (diam T)^2 by MVT!
  have hrem_le : ∀ i : Fin 3, ‖f (v i) - f x - fderiv ℝ f x (v i - x)‖ ≤ (C : ℝ) * Metric.diam T ^ 2 := by
    intro i
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) := fun y => f y - fderiv ℝ f x y
    have hv_mem : v i ∈ T := subset_convexHull ℝ (Set.range v) (Set.mem_range_self i)
    have hseg_sub : segment ℝ x (v i) ⊆ T := hT_conv.segment_subset hx hv_mem
    have hseg_conv : Convex ℝ (segment ℝ x (v i)) := convex_segment x (v i)
    have hg_diff : ∀ y ∈ segment ℝ x (v i),
        HasFDerivAt g (fderiv ℝ f y - fderiv ℝ f x) y := by
      intro y hy
      exact (hdiff y (hseg_sub hy)).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
    have hbound : ∀ y ∈ segment ℝ x (v i), ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ (C : ℝ) * Metric.diam T := by
      intro y hy
      have hyT : y ∈ T := hseg_sub hy
      have hlin_eq : fderiv ℝ f y - fderiv ℝ f x =
          (Matrix.toEuclideanLin (jacobian f y - jacobian f x)).toContinuousLinearMap := by
        apply ContinuousLinearMap.ext
        intro u
        change (fderiv ℝ f y - fderiv ℝ f x) u =
          Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm (fderiv ℝ f y).toLinearMap -
            Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap) u
        rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        rfl
      rw [hlin_eq]
      calc ‖(Matrix.toEuclideanLin (jacobian f y - jacobian f x)).toContinuousLinearMap‖
          ≤ ‖jacobian f y - jacobian f x‖ := Arxiv221010990Proof.opNorm_le_frobenius _
        _ = dist (jacobian f y) (jacobian f x) := (dist_eq_norm _ _).symm
        _ ≤ (C : ℝ) * dist y x := by
            have := hlip.dist_le_mul y hyT x hx
            simpa using this
        _ ≤ (C : ℝ) * Metric.diam T :=
            mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hT_bdd hyT hx) C.coe_nonneg
    have hmvt : ‖g (v i) - g x‖ ≤ (C : ℝ) * Metric.diam T * ‖v i - x‖ := by
      have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := g) (f' := fun y => fderiv ℝ f y - fderiv ℝ f x)
        (s := segment ℝ x (v i)) (C := (C : ℝ) * Metric.diam T)
        (fun y hy => (hg_diff y hy).hasFDerivWithinAt)
        hbound hseg_conv (left_mem_segment ℝ x (v i)) (right_mem_segment ℝ x (v i))
      exact hm
    have hgeq : g (v i) - g x = f (v i) - f x - fderiv ℝ f x (v i - x) := by
      dsimp only [g]; rw [map_sub]; abel
    rw [← hgeq]
    calc ‖g (v i) - g x‖ ≤ (C : ℝ) * Metric.diam T * ‖v i - x‖ := hmvt
      _ = (C : ℝ) * Metric.diam T * dist (v i) x := by rw [dist_eq_norm]
      _ ≤ (C : ℝ) * Metric.diam T * Metric.diam T :=
          mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hT_bdd hv_mem hx)
            (mul_nonneg C.coe_nonneg Metric.diam_nonneg)
      _ = (C : ℝ) * Metric.diam T ^ 2 := by ring
  refine hinf_le.trans ?_
  rw [hdiff_eq]
  calc ‖∑ i : Fin 3, w i • (f (v i) - f x - fderiv ℝ f x (v i - x))‖
      ≤ ∑ i : Fin 3, ‖w i • (f (v i) - f x - fderiv ℝ f x (v i - x))‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, w i * ‖f (v i) - f x - fderiv ℝ f x (v i - x)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn i)]
    _ ≤ ∑ i : Fin 3, w i * ((C : ℝ) * Metric.diam T ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrem_le i) (hw_nn i)
    _ = (C : ℝ) * Metric.diam T ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
