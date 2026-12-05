import OMAStatements.S_arxiv_2312_06023

namespace OMA_arxiv_2312_06023

open MeasureTheory Complex

lemma fourierCoeff_neg_star (f : OMA.S_arxiv_2312_06023.Fiber → ℂ) (k : ℤ) :
    fourierCoeff (fun θ => -star (f θ)) k = -star (fourierCoeff f (-k)) := by
  have h1 : fourierCoeff (fun θ => -star (f θ)) k = -fourierCoeff (fun θ => star (f θ)) k := by
    simp only [fourierCoeff_eq_intervalIntegral _ k 0, intervalIntegral.integral_neg,
      smul_neg]
  rw [h1]
  congr 1
  simp only [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, neg_neg, star_smul, star_trivial]
  congr 1
  have hconj : star (∫ x in (0 : ℝ)..(2 * Real.pi),
      fourier k (x : OMA.S_arxiv_2312_06023.Fiber) • f x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        star (fourier k (x : OMA.S_arxiv_2312_06023.Fiber) • f x) := by
    simpa [RCLike.star_def] using
      (intervalIntegral.intervalIntegral_conj
        (f := fun x : ℝ => fourier k (x : OMA.S_arxiv_2312_06023.Fiber) • f x)
        (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)).symm
  rw [hconj]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [smul_eq_mul, star_mul', RCLike.star_def, mul_comm, fourier_neg, Circle.coe_inv_eq_conj]

end OMA_arxiv_2312_06023

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06023.main := by
  intro X n m B _ hskew hvan x k i j hk
  rcases hk with hklt | hkgt
  · exact hvan x k i j hklt
  · have hfn : (fun θ => B x θ i j) = fun θ => -star (B x θ j i) := by
      ext θ
      have h := congrFun (congrFun (hskew x θ) j) i
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
      have h' := congrArg star h
      simpa [star_neg, star_star] using h'
    have hcoeff : OMA.S_arxiv_2312_06023.coefficient B x k i j =
        -star (OMA.S_arxiv_2312_06023.coefficient B x (-k) j i) := by
      unfold OMA.S_arxiv_2312_06023.coefficient
      rw [hfn]
      exact OMA_arxiv_2312_06023.fourierCoeff_neg_star (fun θ => B x θ j i) k
    rw [hcoeff, hvan x (-k) j i (by omega), star_zero, neg_zero]
