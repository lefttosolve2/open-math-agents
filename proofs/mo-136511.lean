import OMAStatements.S_mo_136511

open OMA.S_mo_136511 Complex

private noncomputable def offset (y : ℝ) : ℝ := Real.cos (2 * Real.pi * y) / 8

private theorem smooth_offset : ContDiff ℝ ⊤ offset := by
  unfold offset
  fun_prop

private theorem smooth_shear : ContDiff ℝ ⊤ shear := by
  change ContDiff ℝ ⊤ (fun z => z + ofRealCLM (offset (imCLM z)))
  exact contDiff_id.add (ofRealCLM.contDiff.comp (smooth_offset.comp imCLM.contDiff))

private theorem smooth_unshear : ContDiff ℝ ⊤ unshear := by
  change ContDiff ℝ ⊤ (fun z => z - ofRealCLM (offset (imCLM z)))
  exact contDiff_id.sub (ofRealCLM.contDiff.comp (smooth_offset.comp imCLM.contDiff))

private theorem offset_period (y : ℝ) (n : ℤ) : offset (y + n) = offset y := by
  unfold offset
  rw [show 2 * Real.pi * (y + n) = 2 * Real.pi * y + n * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

private theorem shear_lattice (z : ℂ) (m n : ℤ) :
    shear (z + latticePoint m n) = shear z + latticePoint m n := by
  have him : (z + latticePoint m n).im = z.im + n := by
    simp [latticePoint, Complex.mul_im]
  change z + latticePoint m n + (offset (z + latticePoint m n).im : ℂ) =
    z + (offset z.im : ℂ) + latticePoint m n
  rw [him, offset_period]
  abel

private theorem offset_bound (y : ℝ) : |offset y| ≤ 1 / 8 := by
  unfold offset
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by norm_num)

private theorem distance_bound (z w : ℂ) : |liftedDist z w - ‖z - w‖| ≤ 1 / 4 := by
  unfold liftedDist
  refine (abs_norm_sub_norm_le (shear z - shear w) (z - w)).trans ?_
  have h : shear z - shear w - (z - w) = (offset z.im : ℂ) - (offset w.im : ℂ) := by
    change z + (offset z.im : ℂ) - (w + (offset w.im : ℂ)) - (z - w) = _
    abel
  rw [h]
  calc
    _ ≤ ‖(offset z.im : ℂ)‖ + ‖(offset w.im : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 / 8 + 1 / 8 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        add_le_add (offset_bound z.im) (offset_bound w.im)
    _ = 1 / 4 := by norm_num

private theorem translated_vertical_distance (u v t : ℝ) :
    liftedDist (0 + (u : ℂ) + (v : ℂ) * I)
      ((t : ℂ) * I + (u : ℂ) + (v : ℂ) * I) =
      ‖((offset v - offset (t + v) : ℝ) : ℂ) - (t : ℂ) * I‖ := by
  let z : ℂ := 0 + (u : ℂ) + (v : ℂ) * I
  let w : ℂ := (t : ℂ) * I + (u : ℂ) + (v : ℂ) * I
  have hz : z.im = v := by simp [z, Complex.mul_im]
  have hw : w.im = t + v := by simp [w, Complex.mul_im]
  change ‖z + (offset z.im : ℂ) - (w + (offset w.im : ℂ))‖ = _
  rw [hz, hw, Complex.ofReal_sub]
  congr 1
  dsimp [z, w]
  abel

private theorem averaged_vertical (t : ℝ) :
    haarAverage 0 ((t : ℂ) * I) =
      ∫ v : ℝ in (0 : ℝ)..1, ‖((offset v - offset (t + v) : ℝ) : ℂ) - (t : ℂ) * I‖ := by
  unfold haarAverage
  apply intervalIntegral.integral_congr
  intro v _
  calc
    _ = ∫ _ : ℝ in (0 : ℝ)..1, ‖((offset v - offset (t + v) : ℝ) : ℂ) - (t : ℂ) * I‖ := by
      apply intervalIntegral.integral_congr
      intro u _
      exact translated_vertical_distance u v t
    _ = _ := by simp

private theorem average_unit : haarAverage 0 I = 1 := by
  rw [show I = ((1 : ℝ) : ℂ) * I by simp, averaged_vertical]
  have h (v : ℝ) : offset (1 + v) = offset v := by
    simpa [add_comm] using offset_period v 1
  simp [h]

private theorem average_half : 1 / 2 < haarAverage 0 (I / 2) := by
  rw [show I / 2 = ((1 / 2 : ℝ) : ℂ) * I by push_cast; ring, averaged_vertical]
  let q (v : ℝ) : ℂ := ((offset v - offset (1 / 2 + v) : ℝ) : ℂ) - (↑(1 / 2 : ℝ) : ℂ) * I
  have hq : Continuous q := by
    have h₁ := smooth_offset.continuous
    unfold q
    fun_prop
  have him (v : ℝ) : (q v).im = -(1 / 2) := by simp [q, Complex.mul_im]
  have hRe : (q (1 / 2)).re ≠ 0 := by
    simp only [q, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, zero_mul, sub_zero]
    unfold offset
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring,
      show 2 * Real.pi * (1 / 2 + 1 / 2) = 2 * Real.pi by ring,
      Real.cos_pi, Real.cos_two_pi]
    norm_num
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (1 / 2 : ℝ)) (g := fun v => ‖q v‖)
    (a := 0) (b := 1) zero_lt_one continuousOn_const hq.norm.continuousOn
    (fun v _ => by simpa [him] using abs_im_le_norm (q v))
    ⟨1 / 2, by norm_num, by simpa [him] using abs_im_lt_norm.mpr hRe⟩
  simpa [q] using hlt

theorem OMA.solution : type_of% @OMA.S_mo_136511.main := by
  refine ⟨smooth_shear, smooth_unshear, ?_, ?_, shear_lattice, distance_bound,
    average_unit, average_half⟩
  · intro z
    change z + (offset z.im : ℂ) - (offset (z + (offset z.im : ℂ)).im : ℂ) = z
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, add_sub_cancel_right]
  · intro z
    change z - (offset z.im : ℂ) + (offset (z - (offset z.im : ℂ)).im : ℂ) = z
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, sub_add_cancel]
