import OMAStatements.S_mo_136511

open OMA.S_mo_136511
open Complex

theorem OMA.solution : type_of% @OMA.S_mo_136511.main := by
  have hc : ContDiff ℝ ⊤ (fun z : ℂ => ((Real.cos (2 * Real.pi * z.im) / 8 : ℝ) : ℂ)) := by
    have him : ContDiff ℝ ⊤ Complex.im := Complex.imCLM.contDiff
    have hm : ContDiff ℝ ⊤ (fun z : ℂ => 2 * Real.pi * z.im) :=
      contDiff_const.mul him
    have hc0 : ContDiff ℝ ⊤ (fun z : ℂ => Real.cos (2 * Real.pi * z.im)) :=
      Real.contDiff_cos.comp hm
    exact Complex.ofRealCLM.contDiff.comp (hc0.div_const 8)
  have hs : ContDiff ℝ ⊤ shear := by
    exact contDiff_id.add hc
  have ht : ContDiff ℝ ⊤ unshear := by
    exact contDiff_id.sub hc
  have hl : Function.LeftInverse unshear shear := by
    intro z
    simp only [unshear, shear, Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, sub_zero, add_sub_cancel_right, sub_add_cancel]
  have hr : Function.RightInverse unshear shear := by
    intro z
    simp only [unshear, shear, Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, sub_zero, add_sub_cancel_right, sub_add_cancel]
  have he (z : ℂ) (m n : ℤ) : shear (z + latticePoint m n) = shear z + latticePoint m n := by
    have h : (z + latticePoint m n).im = z.im + n := by
      simp [latticePoint, Complex.mul_im]
    have hc : Real.cos (2 * Real.pi * (z + latticePoint m n).im) =
        Real.cos (2 * Real.pi * z.im) := by
      rw [h, show 2 * Real.pi * (z.im + n) = 2 * Real.pi * z.im + n * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]
    unfold shear
    rw [hc]
    ring
  refine ⟨hs, ht, hl, hr, he, ?_, ?_, ?_⟩
  · intro z w
    unfold liftedDist
    calc
      |‖shear z - shear w‖ - ‖z - w‖| ≤
          ‖(shear z - shear w) - (z - w)‖ := abs_norm_sub_norm_le _ _
      _ = ‖((Real.cos (2 * Real.pi * z.im) / 8 -
          Real.cos (2 * Real.pi * w.im) / 8 : ℝ) : ℂ)‖ := by
        congr 1
        unfold shear
        rw [Complex.ofReal_sub]
        ring
      _ ≤ 1 / 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.neg_one_le_cos (2 * Real.pi * z.im),
          Real.cos_le_one (2 * Real.pi * z.im), Real.neg_one_le_cos (2 * Real.pi * w.im),
          Real.cos_le_one (2 * Real.pi * w.im)]
  · unfold haarAverage
    have h (u v : ℝ) : liftedDist (0 + (u : ℂ) + (v : ℂ) * I)
        (I + (u : ℂ) + (v : ℂ) * I) = 1 := by
      have hp : latticePoint 0 1 = I := by simp [latticePoint]
      have hh := he ((u : ℂ) + (v : ℂ) * I) 0 1
      rw [hp] at hh
      simp only [zero_add]
      rw [show I + (u : ℂ) + (v : ℂ) * I = ((u : ℂ) + (v : ℂ) * I) + I by ring]
      unfold liftedDist
      rw [hh, show ∀ a : ℂ, a - (a + I) = -I by intro a; ring]
      simp
    simp only [h, intervalIntegral.integral_const, sub_zero, one_smul]
  · have hshift (z : ℂ) (u : ℝ) : shear (z + u) = shear z + u := by
      simp only [shear, Complex.add_im, Complex.ofReal_im, add_zero]
      ring
    let f : ℝ → ℝ := fun v => liftedDist ((v : ℂ) * I) (I / 2 + (v : ℂ) * I)
    have hav : haarAverage 0 (I / 2) = ∫ v : ℝ in (0 : ℝ)..1, f v := by
      unfold haarAverage
      have h (u v : ℝ) : liftedDist (0 + (u : ℂ) + (v : ℂ) * I)
          (I / 2 + (u : ℂ) + (v : ℂ) * I) = f v := by
        dsimp [f, liftedDist]
        rw [show 0 + (u : ℂ) + (v : ℂ) * I = (v : ℂ) * I + u by ring,
          show I / 2 + (u : ℂ) + (v : ℂ) * I = I / 2 + (v : ℂ) * I + u by ring,
          hshift, hshift]
        congr 1
        ring
      simp only [h, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hav]
    have hf : Continuous f := by
      dsimp [f, liftedDist]
      fun_prop
    have hi (v : ℝ) : (shear ((v : ℂ) * I) - shear (I / 2 + (v : ℂ) * I)).im = -(1 / 2 : ℝ) := by
      simp only [shear, Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero]
      norm_num [Complex.mul_im, Complex.div_im, Complex.normSq_apply]
    have hb (v : ℝ) : (1 / 2 : ℝ) ≤ f v := by
      have h := Complex.abs_im_le_norm (shear ((v : ℂ) * I) - shear (I / 2 + (v : ℂ) * I))
      rw [hi] at h
      simpa [f, liftedDist] using h
    have hstrict : (1 / 2 : ℝ) < f 0 := by
      have h := (Complex.abs_im_lt_norm (z := shear ((0 : ℂ) * I) - shear (I / 2 + (0 : ℂ) * I))).2
      have hn : (shear ((0 : ℂ) * I) - shear (I / 2 + (0 : ℂ) * I)).re ≠ 0 := by
        norm_num [shear, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_im,
          show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]
      have hh := h hn
      have hh0 := hi 0
      push_cast at hh0
      rw [hh0] at hh
      simpa [f, liftedDist] using hh
    have H := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (1 / 2 : ℝ)) (g := f) (a := 0) (b := 1)
      (by norm_num) continuousOn_const hf.continuousOn (fun x _ => hb x)
      ⟨0, by simp, hstrict⟩
    simpa [intervalIntegral.integral_const] using H
