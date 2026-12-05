import OMAStatements.S_arxiv_2210_10990

namespace OMA.P_arxiv_2210_10990

open OMA.S_arxiv_2210_10990
open scoped Matrix.Norms.Frobenius NNReal BigOperators

private lemma opNorm_le_frobenius {m : ℕ} (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖L‖ ≤ ‖Matrix.toEuclideanLin.symm L.toLinearMap‖ := by
  let M : Matrix (Fin m) (Fin 2) ℝ := Matrix.toEuclideanLin.symm L.toLinearMap
  have hM : ∀ u : EuclideanSpace ℝ (Fin 2), L u = M.toEuclideanLin u := by
    intro u
    have h := LinearEquiv.apply_symm_apply Matrix.toEuclideanLin L.toLinearMap
    exact (LinearMap.congr_fun h u).symm
  refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg M) fun u => ?_
  rw [hM u]
  have hsq : ‖M.toEuclideanLin u‖ ^ 2 ≤ (‖M‖ * ‖u‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin 2, ‖M i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrpow : ((∑ i : Fin m, ∑ j : Fin 2, ‖M i j‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin 2, (M i j) ^ 2 := by
      have hrew : (∑ i : Fin m, ∑ j : Fin 2, ‖M i j‖ ^ (2 : ℝ)) =
          ∑ i : Fin m, ∑ j : Fin 2, (M i j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [hrew]
      have hnn' : 0 ≤ ∑ i : Fin m, ∑ j : Fin 2, (M i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn']
      norm_num
    rw [hrpow, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
      (fun j => M i j) (fun j => u j)
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  have h1 : 0 ≤ ‖M.toEuclideanLin u‖ := norm_nonneg _
  have h2 : 0 ≤ ‖M‖ * ‖u‖ := mul_nonneg (norm_nonneg M) (norm_nonneg u)
  nlinarith

private lemma rem_bound {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K)
    (C : ℝ≥0)
    (hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z)
    (hlip : LipschitzOnWith C (jacobian f) K)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ K) (hy : y ∈ K) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (C : ℝ) * ‖y - x‖ ^ 2 := by
  let g : ℝ → EuclideanSpace ℝ (Fin m) := fun t =>
    f (x + t • (y - x)) - t • fderiv ℝ f x (y - x)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ K := by
    intro t ht
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [heq]
    exact hK hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ f (x + t • (y - x)) - fderiv ℝ f x) (y - x)) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
      have h1 := ((hasDerivAt_id t).smul_const (y - x)).const_add x
      simpa using h1
    have h1 := (hdiff _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ f x (y - x)) (fderiv ℝ f x (y - x)) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f x (y - x))
    exact (h1.sub h2).congr_deriv (by simp)
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(fderiv ℝ f (x + t • (y - x)) - fderiv ℝ f x) (y - x)‖ ≤ (C : ℝ) * ‖y - x‖ ^ 2 := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    let L := fderiv ℝ f (x + t • (y - x)) - fderiv ℝ f x
    have h1 : ‖L (y - x)‖ ≤ ‖L‖ * ‖y - x‖ := L.le_opNorm (y - x)
    have h2 : ‖L‖ ≤ ‖jacobian f (x + t • (y - x)) - jacobian f x‖ := by
      have hlin : Matrix.toEuclideanLin.symm L.toLinearMap =
          jacobian f (x + t • (y - x)) - jacobian f x := by
        simp only [L, jacobian, ContinuousLinearMap.toLinearMap_sub, map_sub]
      rw [← hlin]
      exact opNorm_le_frobenius L
    have h3 : ‖jacobian f (x + t • (y - x)) - jacobian f x‖ ≤
        (C : ℝ) * ‖(x + t • (y - x)) - x‖ := by
      have hdist := hlip.dist_le_mul (x + t • (y - x)) (hseg t ht_icc) x hx
      simpa [dist_eq_norm] using hdist
    have h4 : ‖(x + t • (y - x)) - x‖ ≤ ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    calc
      ‖L (y - x)‖ ≤ ‖L‖ * ‖y - x‖ := h1
      _ ≤ ‖jacobian f (x + t • (y - x)) - jacobian f x‖ * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ ((C : ℝ) * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ ≤ ((C : ℝ) * ‖y - x‖) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 C.coe_nonneg) (norm_nonneg _)
      _ = (C : ℝ) * ‖y - x‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.Icc (0 : ℝ) 1) (f := g) (C := (C : ℝ) * ‖y - x‖ ^ 2)
    (fun t ht => (hderiv t ht).differentiableAt)
    (fun t ht => by
      rw [(hderiv t ht).deriv]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · let L := fderiv ℝ f (x + (1 : ℝ) • (y - x)) - fderiv ℝ f x
        have h1 : ‖L (y - x)‖ ≤ ‖L‖ * ‖y - x‖ := L.le_opNorm (y - x)
        have h2 : ‖L‖ ≤ ‖jacobian f (x + (1 : ℝ) • (y - x)) - jacobian f x‖ := by
          have hlin : Matrix.toEuclideanLin.symm L.toLinearMap =
              jacobian f (x + (1 : ℝ) • (y - x)) - jacobian f x := by
            simp only [L, jacobian, ContinuousLinearMap.toLinearMap_sub, map_sub]
          rw [← hlin]
          exact opNorm_le_frobenius L
        have h3 : ‖jacobian f (x + (1 : ℝ) • (y - x)) - jacobian f x‖ ≤
            (C : ℝ) * ‖(x + (1 : ℝ) • (y - x)) - x‖ := by
          have hdist := hlip.dist_le_mul (x + (1 : ℝ) • (y - x)) (hseg 1 ht) x hx
          simpa [dist_eq_norm] using hdist
        have h4 : ‖(x + (1 : ℝ) • (y - x)) - x‖ = ‖y - x‖ := by simp
        rw [h4] at h3
        calc
          ‖L (y - x)‖ ≤ ‖L‖ * ‖y - x‖ := h1
          _ ≤ ‖jacobian f (x + (1 : ℝ) • (y - x)) - jacobian f x‖ * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ ≤ ((C : ℝ) * ‖y - x‖) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _ = (C : ℝ) * ‖y - x‖ ^ 2 := by ring
      · exact hbound t ⟨ht.1, hlt⟩)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have heq : f y - f x - fderiv ℝ f x (y - x) = g 1 - g 0 := by
    simp only [g, one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel]
    abel
  rw [heq]
  simpa using hmvt

theorem solution : type_of% @OMA.S_arxiv_2210_10990.main := by
  intro m f v C _ _ hdiff hlip x hx
  let K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range v)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range v)
  have hK_bdd : Bornology.IsBounded K :=
    ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hx_mem := hx
  rw [convexHull_range_eq_exists_affineCombination] at hx_mem
  obtain ⟨s, w, hw_nonneg, hw_sum, hw_eq⟩ := hx_mem
  let y : EuclideanSpace ℝ (Fin m) := s.affineCombination ℝ (f ∘ v) w
  have hy_mem : y ∈ affineSpan ℝ (Set.range (f ∘ v)) :=
    affineCombination_mem_affineSpan hw_sum (f ∘ v)
  have hinf : Metric.infDist (f x) (affineSpan ℝ (Set.range (f ∘ v))) ≤ dist (f x) y :=
    Metric.infDist_le_dist_of_mem hy_mem
  refine le_trans hinf ?_
  rw [dist_comm, dist_eq_norm]
  have hcomb_y : y - f x = ∑ i ∈ s, w i • (f (v i) - f x) := by
    simp only [y, Finset.affineCombination_eq_linear_combination s (f ∘ v) w hw_sum,
      Function.comp_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  have hcomb_x : ∑ i ∈ s, w i • (v i - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
    have hxeq : ∑ i ∈ s, w i • v i = x := by
      simpa [Finset.affineCombination_eq_linear_combination s v w hw_sum] using hw_eq
    rw [hxeq, sub_self]
  have hlin0 : ∑ i ∈ s, w i • fderiv ℝ f x (v i - x) = 0 := by
    have : ∑ i ∈ s, w i • fderiv ℝ f x (v i - x) = fderiv ℝ f x (∑ i ∈ s, w i • (v i - x)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
    rw [this, hcomb_x, map_zero]
  have hdiff_eq : y - f x = ∑ i ∈ s, w i • (f (v i) - f x - fderiv ℝ f x (v i - x)) := by
    rw [hcomb_y, ← sub_zero (∑ i ∈ s, w i • (f (v i) - f x)), ← hlin0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
  rw [hdiff_eq]
  calc
    ‖∑ i ∈ s, w i • (f (v i) - f x - fderiv ℝ f x (v i - x))‖
        ≤ ∑ i ∈ s, ‖w i • (f (v i) - f x - fderiv ℝ f x (v i - x))‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, w i * ‖f (v i) - f x - fderiv ℝ f x (v i - x)‖ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [norm_smul, Real.norm_of_nonneg (hw_nonneg i hi)]
    _ ≤ ∑ i ∈ s, w i * ((C : ℝ) * Metric.diam K ^ 2) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw_nonneg i hi)
      have hvi : v i ∈ K := subset_convexHull ℝ (Set.range v) (Set.mem_range_self i)
      have hrem := rem_bound f K hK_conv C hdiff hlip hx hvi
      have hdist_le : ‖v i - x‖ ≤ Metric.diam K := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hK_bdd hvi hx
      have hsq : ‖v i - x‖ ^ 2 ≤ Metric.diam K ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
      exact le_trans hrem (mul_le_mul_of_nonneg_left hsq C.coe_nonneg)
    _ = (∑ i ∈ s, w i) * ((C : ℝ) * Metric.diam K ^ 2) := (Finset.sum_mul _ _ _).symm
    _ = (C : ℝ) * Metric.diam K ^ 2 := by rw [hw_sum, one_mul]

end OMA.P_arxiv_2210_10990

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main :=
  OMA.P_arxiv_2210_10990.solution
