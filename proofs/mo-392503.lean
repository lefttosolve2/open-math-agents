import OMAStatements.S_mo_392503

open Set

theorem OMA.solution : type_of% @OMA.S_mo_392503.main := by
  intro E F _ _ _ _ _ f x y M hM hf hH
  let p : ℝ → E := fun t => x + t • y
  let q : ℝ → E →L[ℝ] F := fun t => fderiv ℝ f (p t)
  have hp (t : ℝ) : HasDerivAt p y t := by
    simpa [p] using ((hasDerivAt_id t).smul_const y).const_add x
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt q (fderiv ℝ (fderiv ℝ f) (p t) y) t := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ f) (p t) :=
      (hf t ht).fderiv_right (by norm_num)
    exact (h.differentiableAt_one.hasFDerivAt).comp_hasDerivAt t (hp t)
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ (fderiv ℝ f) (p t)‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]
    exact hH t ht
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖q t - q 0‖ ≤ M * ‖y‖ * t := by
    simpa only [sub_zero] using
      (norm_image_sub_le_of_norm_deriv_le_segment'
        (fun u hu => (hq u hu).hasDerivWithinAt)
        (fun u hu => (ContinuousLinearMap.le_opNorm _ y).trans
          (mul_le_mul_of_nonneg_right (hnorm u (Ico_subset_Icc_self hu)) (norm_nonneg y)))
        t ht)
  let g : ℝ → F := fun t => f (p t) - f x - t • fderiv ℝ f x y
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g ((q t - q 0) y) t := by
    have h : HasDerivAt (fun u => f (p u)) (q t y) t :=
      ((hf t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hp t)
    convert (h.sub_const (f x)).sub ((hasDerivAt_id t).smul_const (fderiv ℝ f x y)) using 1
    · ext u
      simp [g, Pi.sub_apply]
    · simp [q, p]
  let B : ℝ → ℝ := fun t => (M / 2 * ‖y‖ ^ 2) * t ^ 2
  have hB (t : ℝ) : HasDerivAt B (M * ‖y‖ ^ 2 * t) t := by
    have h := (hasDerivAt_pow 2 t).const_mul (M / 2 * ‖y‖ ^ 2)
    change HasDerivAt B _ t at h
    convert h using 1
    norm_num
    ring
  have hzero : ‖g 0‖ ≤ B 0 := by simp [g, p, B]
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(q t - q 0) y‖ ≤ M * ‖y‖ ^ 2 * t := by
    calc
      _ ≤ ‖q t - q 0‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖y‖ * t * ‖y‖ := mul_le_mul_of_nonneg_right (hd t (Ico_subset_Icc_self ht)) (norm_nonneg y)
      _ = _ := by ring
  have hh := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    hzero hB hbound (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  simpa [g, p, B] using hh
