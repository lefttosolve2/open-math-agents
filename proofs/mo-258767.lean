import OMAStatements.S_mo_258767

open scoped unitInterval
open Topology Filter

namespace OMA.S_mo_258767

private abbrev Plane := ℂ × ℂ

private theorem norm_le_planeNorm (z : Plane) : ‖z‖ ≤ planeNorm z := by
  change max ‖z.1‖ ‖z.2‖ ≤ Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  exact max_le
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

private theorem planeNorm_zero : planeNorm 0 = 0 := by simp [planeNorm]

private theorem planeNorm_pos {z : Plane} (hz : z ≠ 0) : 0 < planeNorm z :=
  (norm_pos_iff.mpr hz).trans_le (norm_le_planeNorm z)

private theorem continuous_planeNorm : Continuous planeNorm := by
  unfold planeNorm
  fun_prop

private theorem planeNorm_smul (r : ℝ) (z : Plane) : planeNorm (r • z) = |r| * planeNorm z := by
  simp only [planeNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, ← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_norm, Real.norm_eq_abs]

private noncomputable def radial (T : Plane ≃ₜ Plane) (z : Plane) : Plane :=
  (planeNorm z / planeNorm (T z)) • T z

private theorem radial_zero (T : Plane ≃ₜ Plane) : radial T 0 = 0 := by
  simp [radial, planeNorm_zero]

private theorem preserves_norm (T : Plane ≃ₜ Plane) (h0 : T 0 = 0) (z : Plane) :
    planeNorm (radial T z) = planeNorm z := by
  by_cases hz : z = 0
  · simp [hz, radial_zero]
  have hTz : T z ≠ 0 := fun he => hz (T.injective (he.trans h0.symm))
  have hpos := planeNorm_pos hTz
  rw [radial, planeNorm_smul, abs_of_nonneg (div_nonneg (planeNorm_pos hz).le hpos.le),
    div_mul_cancel₀ _ hpos.ne']

private theorem continuous_radial (T : Plane ≃ₜ Plane) (h0 : T 0 = 0) :
    Continuous (radial T) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt, radial_zero, tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto planeNorm (𝓝 (0 : Plane)) (𝓝 (0 : ℝ)) := by
      have h := continuous_planeNorm.continuousAt (x := (0 : Plane))
      rwa [ContinuousAt, planeNorm_zero] at h
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun x => (norm_le_planeNorm _).trans_eq (preserves_norm T h0 x)) ht
  · have hTz : T z ≠ 0 := fun he => hz (T.injective (he.trans h0.symm))
    exact (continuous_planeNorm.continuousAt.div
      (continuous_planeNorm.continuousAt.comp T.continuous.continuousAt)
      (planeNorm_pos hTz).ne').smul T.continuous.continuousAt

private theorem radial_inverse (T : Plane ≃ₜ Plane) (h0 : T 0 = 0)
    (hInv : ∀ (r : ℝ) (z : Plane), 0 ≤ r → T.symm (r • z) = r • T.symm z)
    (z : Plane) : radial T.symm (radial T z) = z := by
  by_cases hz : z = 0
  · simp [hz, radial_zero]
  have hTz : T z ≠ 0 := fun he => hz (T.injective (he.trans h0.symm))
  let r : ℝ := planeNorm z / planeNorm (T z)
  have hr : 0 < r := div_pos (planeNorm_pos hz) (planeNorm_pos hTz)
  have hinv : T.symm (radial T z) = r • z := by
    change T.symm (r • T z) = r • z
    rw [hInv r _ hr.le, T.symm_apply_apply]
  rw [radial, preserves_norm T h0, hinv, planeNorm_smul, abs_of_pos hr, smul_smul]
  have hcoef : planeNorm z / (r * planeNorm z) * r = 1 := by
    field_simp [hr.ne', (planeNorm_pos hz).ne']
  rw [hcoef, one_smul]

private noncomputable def shearSwap : Plane ≃ₜ Plane where
  toFun z := (z.2, z.1 + (‖z.2‖ : ℂ))
  invFun z := (z.2 - (‖z.1‖ : ℂ), z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem shearSwap_zero : shearSwap 0 = 0 := by
  change ((0 : ℂ), 0 + (‖(0 : ℂ)‖ : ℂ)) = 0
  simp

private theorem shearSwap_smul (r : ℝ) (z : Plane) (hr : 0 ≤ r) :
    shearSwap (r • z) = r • shearSwap z := by
  change (r • z.2, r • z.1 + (‖r • z.2‖ : ℂ)) =
    (r • z.2, r • (z.1 + (‖z.2‖ : ℂ)))
  simp [smul_add, Real.norm_of_nonneg hr, Complex.real_smul]

private theorem shearSwap_inv_smul (r : ℝ) (z : Plane) (hr : 0 ≤ r) :
    shearSwap.symm (r • z) = r • shearSwap.symm z := by
  change (r • z.2 - (‖r • z.1‖ : ℂ), r • z.1) =
    (r • (z.2 - (‖z.1‖ : ℂ)), r • z.1)
  simp [smul_sub, Real.norm_of_nonneg hr, Complex.real_smul]

private theorem shearSwap_inv_zero : shearSwap.symm 0 = 0 := by
  calc
    shearSwap.symm 0 = shearSwap.symm (shearSwap 0) :=
      congrArg shearSwap.symm shearSwap_zero.symm
    _ = 0 := shearSwap.symm_apply_apply 0

private noncomputable def F : Plane ≃ₜ Plane where
  toFun := radial shearSwap
  invFun := radial shearSwap.symm
  left_inv := radial_inverse shearSwap shearSwap_zero shearSwap_inv_smul
  right_inv := radial_inverse shearSwap.symm shearSwap_inv_zero
    shearSwap_smul
  continuous_toFun := continuous_radial shearSwap shearSwap_zero
  continuous_invFun := continuous_radial shearSwap.symm
    shearSwap_inv_zero

private noncomputable def g : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1

private theorem value_g (z : Plane) : value g z = z.2 := by
  simp [value, g]

private theorem order_g : orderAtOrigin g 1 := by
  unfold orderAtOrigin g
  rw [MvPolynomial.support_X]
  simp [Finsupp.sum_single_index]

private noncomputable def scale (z : ℂ) : ℝ :=
  planeNorm (0, z) / planeNorm (shearSwap (0, z))

private theorem F_on_line (z : ℂ) :
    F (0, z) = (scale z • z, scale z • (‖z‖ : ℂ)) := by
  change (scale z • z, scale z • (0 + (‖z‖ : ℂ))) = _
  rw [zero_add]

private theorem scale_pos {z : ℂ} (hz : z ≠ 0) : 0 < scale z := by
  have hz' : ((0 : ℂ), z) ≠ 0 := fun h => hz (congrArg Prod.snd h)
  exact div_pos (planeNorm_pos hz')
    (planeNorm_pos (fun h => hz' (shearSwap.injective (h.trans shearSwap_zero.symm))))

private theorem bound_on_axes (z : Plane) (hz : z ∈ F '' line ∪ line) :
    1 / 2 * planeNorm z ≤ ‖value g z‖ := by
  rw [value_g]
  have hcoord : ‖z.1‖ ≤ ‖z.2‖ := by
    rcases hz with ⟨⟨x, y⟩, hx, rfl⟩ | hl
    · change x = 0 at hx
      subst x
      rw [F_on_line]
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y), le_rfl]
    · change z.1 = 0 at hl
      rw [hl, norm_zero]
      exact norm_nonneg _
  suffices h : planeNorm z ≤ 2 * ‖z.2‖ by linarith
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hs : ‖z.1‖ ^ 2 ≤ ‖z.2‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z.1) hcoord 2
  nlinarith [sq_nonneg ‖z.2‖]

end OMA.S_mo_258767

open OMA.S_mo_258767

theorem OMA.solution : type_of% @OMA.S_mo_258767.main := by
  refine ⟨g, F, 1, 0, ContinuousMap.const Circle 1, radial_zero shearSwap,
    preserves_norm shearSwap shearSwap_zero, ?_, ?_, ?_, order_g, ?_, by decide⟩
  · intro z hz _
    refine ⟨fun hg => ?_, fun h => by simp [h, value_g]⟩
    by_contra h0
    have hb := bound_on_axes z hz
    rw [hg, norm_zero] at hb
    linarith [planeNorm_pos h0]
  · exact ⟨1 / 2, by norm_num, fun z hz => by simpa only [pow_one] using bound_on_axes z hz⟩
  · intro z
    have hs : 0 < scale (z : ℂ) := scale_pos z.coe_ne_zero
    have hpos : 0 < scale (z : ℂ) * ‖(z : ℂ)‖ :=
      mul_pos hs (norm_pos_iff.mpr z.coe_ne_zero)
    rw [value_g, F_on_line]
    change (1 : ℂ) = (scale (z : ℂ) • (‖(z : ℂ)‖ : ℂ)) /
      (‖scale (z : ℂ) • (‖(z : ℂ)‖ : ℂ)‖ : ℂ)
    rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact (div_self (Complex.ofReal_ne_zero.mpr hpos.ne')).symm
  · refine ⟨ContinuousMap.const I 0, ?_, ?_⟩
    · intro t
      exact Circle.exp_zero
    · simp
