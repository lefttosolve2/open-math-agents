import OMAStatements.S_mo_465870

namespace OMA.Mo465870Disproof

open scoped Matrix.Norms.Elementwise
open OMA.S_mo_465870

private def N : ℝ := 80

private noncomputable def θ (t : ℝ) : ℝ := 2 * Real.pi * N * t
private noncomputable def cx (t : ℝ) : ℝ := Real.sin (θ t)
private noncomputable def cy (t : ℝ) : ℝ := 1 - Real.cos (θ t)
private noncomputable def cz (t : ℝ) : ℝ := Real.sqrt (3 - 2 * Real.cos (θ t))
private noncomputable def cw (t : ℝ) : ℝ := Real.sqrt (2 * (cz t + 1))

private noncomputable def ca (t : ℝ) : ℝ := Real.pi * N * Real.cos (θ t) / cz t
private noncomputable def cb (t : ℝ) : ℝ := Real.pi * N * Real.sin (θ t) / cz t
private noncomputable def cω (t : ℝ) : ℝ := Real.pi * N * (cz t - 1) / (2 * cz t)
private noncomputable def cφ (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, cω u

private noncomputable def s11 (t : ℝ) : ℝ := (cz t + 1 + cx t) / cw t
private noncomputable def s12 (t : ℝ) : ℝ := cy t / cw t
private noncomputable def s22 (t : ℝ) : ℝ := (cz t + 1 - cx t) / cw t

private noncomputable def cX (t : ℝ) : Mat :=
  !![s11 t * Real.cos (cφ t) + s12 t * Real.sin (cφ t),
     -s11 t * Real.sin (cφ t) + s12 t * Real.cos (cφ t);
     s12 t * Real.cos (cφ t) + s22 t * Real.sin (cφ t),
     -s12 t * Real.sin (cφ t) + s22 t * Real.cos (cφ t)]

private noncomputable def cM (t : ℝ) : Mat :=
  !![cz t + cx t, cy t; cy t, cz t - cx t]

private lemma rad_ge_one (u : ℝ) : 1 ≤ 3 - 2 * Real.cos u := by
  have := Real.cos_le_one u
  linarith

private lemma rad_le_five (u : ℝ) : 3 - 2 * Real.cos u ≤ 5 := by
  have := Real.neg_one_le_cos u
  linarith

private lemma cz_ge_one (t : ℝ) : 1 ≤ cz t := by
  unfold cz
  calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ ≤ Real.sqrt (3 - 2 * Real.cos (θ t)) := Real.sqrt_le_sqrt (rad_ge_one _)

private lemma cz_pos (t : ℝ) : 0 < cz t := lt_of_lt_of_le zero_lt_one (cz_ge_one t)
private lemma cz_ne_zero (t : ℝ) : cz t ≠ 0 := ne_of_gt (cz_pos t)
private lemma cz_le_sqrt_five (t : ℝ) : cz t ≤ Real.sqrt 5 :=
  Real.sqrt_le_sqrt (rad_le_five _)

private lemma cz_sq (t : ℝ) : cz t ^ 2 = 3 - 2 * Real.cos (θ t) :=
  Real.sq_sqrt (by linarith [rad_ge_one (θ t)])

private lemma cw_ge_two (t : ℝ) : 2 ≤ cw t := by
  unfold cw
  have h1 : (4 : ℝ) ≤ 2 * (cz t + 1) := by linarith [cz_ge_one t]
  calc (2 : ℝ) = Real.sqrt 4 := by norm_num
    _ ≤ Real.sqrt (2 * (cz t + 1)) := Real.sqrt_le_sqrt h1

private lemma cw_pos (t : ℝ) : 0 < cw t := lt_of_lt_of_le (by norm_num) (cw_ge_two t)
private lemma cw_ne_zero (t : ℝ) : cw t ≠ 0 := ne_of_gt (cw_pos t)

private lemma cw_sq (t : ℝ) : cw t ^ 2 = 2 * (cz t + 1) :=
  Real.sq_sqrt (by linarith [cz_ge_one t])

private lemma cx_sq_add_cy_sq (t : ℝ) : cx t ^ 2 + cy t ^ 2 = cz t ^ 2 - 1 := by
  unfold cx cy
  have hsc := Real.sin_sq_add_cos_sq (θ t)
  have hcz := cz_sq t
  linarith [show (1 - Real.cos (θ t)) ^ 2 = 1 - 2 * Real.cos (θ t) + Real.cos (θ t) ^ 2 by ring]

private lemma cont_θ : Continuous θ := by unfold θ; fun_prop
private lemma cont_cx : Continuous cx := by unfold cx; exact Real.continuous_sin.comp cont_θ
private lemma cont_cy : Continuous cy := by unfold cy; exact continuous_const.sub (Real.continuous_cos.comp cont_θ)
private lemma cont_cz : Continuous cz := by
  unfold cz
  exact Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp cont_θ)))
private lemma cont_cw : Continuous cw := by
  unfold cw
  exact Real.continuous_sqrt.comp (continuous_const.mul (cont_cz.add continuous_const))

private lemma cont_ca : Continuous ca := by
  unfold ca
  exact (continuous_const.mul (Real.continuous_cos.comp cont_θ)).div cont_cz cz_ne_zero

private lemma cont_cb : Continuous cb := by
  unfold cb
  exact (continuous_const.mul (Real.continuous_sin.comp cont_θ)).div cont_cz cz_ne_zero

private lemma cont_cω : Continuous cω := by
  unfold cω
  exact (continuous_const.mul (cont_cz.sub continuous_const)).div
    (continuous_const.mul cont_cz) (fun t => mul_ne_zero two_ne_zero (cz_ne_zero t))

private lemma hasDerivAt_cφ (t : ℝ) : HasDerivAt cφ (cω t) t := by
  unfold cφ
  exact intervalIntegral.integral_hasDerivAt_right
    (cont_cω.intervalIntegrable 0 t)
    (cont_cω.stronglyMeasurableAtFilter _ _)
    cont_cω.continuousAt

private lemma cont_cφ : Continuous cφ :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_cφ t).continuousAt

private lemma cont_s11 : Continuous s11 := by
  unfold s11
  exact ((cont_cz.add continuous_const).add cont_cx).div cont_cw cw_ne_zero

private lemma cont_s12 : Continuous s12 := by
  unfold s12
  exact cont_cy.div cont_cw cw_ne_zero

private lemma cont_s22 : Continuous s22 := by
  unfold s22
  exact ((cont_cz.add continuous_const).sub cont_cx).div cont_cw cw_ne_zero

private lemma cont_cX : Continuous cX := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [cX, Matrix.of_apply]
  · exact (cont_s11.mul (Real.continuous_cos.comp cont_cφ)).add
      (cont_s12.mul (Real.continuous_sin.comp cont_cφ))
  · exact ((cont_s11.neg).mul (Real.continuous_sin.comp cont_cφ)).add
      (cont_s12.mul (Real.continuous_cos.comp cont_cφ))
  · exact (cont_s12.mul (Real.continuous_cos.comp cont_cφ)).add
      (cont_s22.mul (Real.continuous_sin.comp cont_cφ))
  · exact ((cont_s12.neg).mul (Real.continuous_sin.comp cont_cφ)).add
      (cont_s22.mul (Real.continuous_cos.comp cont_cφ))

private lemma cont_cM : Continuous cM := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [cM, Matrix.of_apply]
  · exact cont_cz.add cont_cx
  · exact cont_cy
  · exact cont_cy
  · exact cont_cz.sub cont_cx

private lemma cX_zero : cX 0 = 1 := by
  have hθ : θ 0 = 0 := by unfold θ; ring
  have hcx : cx 0 = 0 := by unfold cx; rw [hθ, Real.sin_zero]
  have hcy : cy 0 = 0 := by unfold cy; rw [hθ, Real.cos_zero]; ring
  have hcz : cz 0 = 1 := by unfold cz; rw [hθ, Real.cos_zero]; norm_num
  have hcw : cw 0 = 2 := by unfold cw; rw [hcz]; norm_num
  have hs11 : s11 0 = 1 := by unfold s11; rw [hcz, hcx, hcw]; norm_num
  have hs12 : s12 0 = 0 := by unfold s12; rw [hcy, hcw]; norm_num
  have hs22 : s22 0 = 1 := by unfold s22; rw [hcz, hcx, hcw]; norm_num
  have hφ : cφ 0 = 0 := by unfold cφ; exact intervalIntegral.integral_same
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cX, hs11, hs12, hs22, hφ]

private lemma hasDerivAt_θ (t : ℝ) : HasDerivAt θ (2 * Real.pi * N) t := by
  unfold θ
  simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * N)

private lemma hasDerivAt_cx (t : ℝ) : HasDerivAt cx (2 * Real.pi * N * Real.cos (θ t)) t := by
  unfold cx
  exact ((Real.hasDerivAt_sin (θ t)).comp t (hasDerivAt_θ t)).congr_deriv (by ring)

private lemma hasDerivAt_cy (t : ℝ) : HasDerivAt cy (2 * Real.pi * N * Real.sin (θ t)) t := by
  unfold cy
  exact ((hasDerivAt_const t (1 : ℝ)).sub
    ((Real.hasDerivAt_cos (θ t)).comp t (hasDerivAt_θ t))).congr_deriv (by ring)

private lemma hasDerivAt_cz (t : ℝ) :
    HasDerivAt cz (2 * Real.pi * N * Real.sin (θ t) / cz t) t := by
  unfold cz
  have hrad : HasDerivAt (fun u => 3 - 2 * Real.cos (θ u)) (4 * Real.pi * N * Real.sin (θ t)) t :=
    ((hasDerivAt_const t (3 : ℝ)).sub
      (((Real.hasDerivAt_cos (θ t)).comp t (hasDerivAt_θ t)).const_mul 2)).congr_deriv (by ring)
  have hne : 3 - 2 * Real.cos (θ t) ≠ 0 := by linarith [rad_ge_one (θ t)]
  refine ((Real.hasDerivAt_sqrt hne).comp t hrad).congr_deriv ?_
  have hcz : Real.sqrt (3 - 2 * Real.cos (θ t)) ≠ 0 := cz_ne_zero t
  field_simp
  ring

private lemma hasDerivAt_cw (t : ℝ) :
    HasDerivAt cw (2 * Real.pi * N * Real.sin (θ t) / (cz t * cw t)) t := by
  unfold cw
  have hrad : HasDerivAt (fun u => 2 * (cz u + 1))
      (4 * Real.pi * N * Real.sin (θ t) / cz t) t :=
    (((hasDerivAt_cz t).add (hasDerivAt_const t (1 : ℝ))).const_mul 2).congr_deriv (by ring)
  have hne : 2 * (cz t + 1) ≠ 0 := by linarith [cz_ge_one t]
  refine ((Real.hasDerivAt_sqrt hne).comp t hrad).congr_deriv ?_
  have hcz : cz t ≠ 0 := cz_ne_zero t
  have hcw : Real.sqrt (2 * (cz t + 1)) ≠ 0 := cw_ne_zero t
  field_simp
  ring

private lemma alg_eq1 (κ s c z w : ℝ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hsc : s ^ 2 + c ^ 2 = 1) (hz2 : z ^ 2 = 3 - 2 * c) (hw2 : w ^ 2 = 2 * (z + 1)) :
    ((2 * κ * s / z + 2 * κ * c) * w - (z + 1 + s) * (2 * κ * s / (z * w))) / w ^ 2 =
      (κ * c / z) * ((z + 1 + s) / w) + (κ * s / z) * ((1 - c) / w) -
        (κ * (z - 1) / (2 * z)) * ((1 - c) / w) := by
  have hc : c = (3 - z ^ 2) / 2 := by linarith
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  field_simp
  have hw3 : w ^ 3 = w ^ 2 * w := by ring
  ring_nf
  simp only [hw2, hs2, hc]
  ring

private lemma alg_eq2 (κ s c z w : ℝ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hsc : s ^ 2 + c ^ 2 = 1) (hz2 : z ^ 2 = 3 - 2 * c) (hw2 : w ^ 2 = 2 * (z + 1)) :
    ((2 * κ * s) * w - (1 - c) * (2 * κ * s / (z * w))) / w ^ 2 =
      (κ * c / z) * ((1 - c) / w) + (κ * s / z) * ((z + 1 - s) / w) +
        (κ * (z - 1) / (2 * z)) * ((z + 1 + s) / w) := by
  have hc : c = (3 - z ^ 2) / 2 := by linarith
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  field_simp
  ring_nf
  simp only [hw2, hs2, hc]
  ring

private lemma alg_eq3 (κ s c z w : ℝ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hsc : s ^ 2 + c ^ 2 = 1) (hz2 : z ^ 2 = 3 - 2 * c) (hw2 : w ^ 2 = 2 * (z + 1)) :
    ((2 * κ * s) * w - (1 - c) * (2 * κ * s / (z * w))) / w ^ 2 =
      (κ * s / z) * ((z + 1 + s) / w) - (κ * c / z) * ((1 - c) / w) -
        (κ * (z - 1) / (2 * z)) * ((z + 1 - s) / w) := by
  have hc : c = (3 - z ^ 2) / 2 := by linarith
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  field_simp
  ring_nf
  simp only [hw2, hs2, hc]
  ring

private lemma alg_eq4 (κ s c z w : ℝ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hsc : s ^ 2 + c ^ 2 = 1) (hz2 : z ^ 2 = 3 - 2 * c) (hw2 : w ^ 2 = 2 * (z + 1)) :
    ((2 * κ * s / z - 2 * κ * c) * w - (z + 1 - s) * (2 * κ * s / (z * w))) / w ^ 2 =
      (κ * s / z) * ((1 - c) / w) - (κ * c / z) * ((z + 1 - s) / w) +
        (κ * (z - 1) / (2 * z)) * ((1 - c) / w) := by
  have hc : c = (3 - z ^ 2) / 2 := by linarith
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  field_simp
  ring_nf
  simp only [hw2, hs2, hc]
  ring

private lemma hasDerivAt_s11 (t : ℝ) :
    HasDerivAt s11 (ca t * s11 t + cb t * s12 t - cω t * s12 t) t := by
  have hnum : HasDerivAt (fun u => cz u + 1 + cx u)
      (2 * Real.pi * N * Real.sin (θ t) / cz t + 2 * Real.pi * N * Real.cos (θ t)) t :=
    (((hasDerivAt_cz t).add (hasDerivAt_const t (1 : ℝ))).add (hasDerivAt_cx t)).congr_deriv
      (by ring)
  refine (hnum.div (hasDerivAt_cw t) (cw_ne_zero t)).congr_deriv ?_
  unfold ca cb cω s11 s12 cx cy
  simpa [mul_assoc] using alg_eq1 (Real.pi * N) (Real.sin (θ t)) (Real.cos (θ t)) (cz t) (cw t)
    (cz_ne_zero t) (cw_ne_zero t) (Real.sin_sq_add_cos_sq (θ t)) (cz_sq t) (cw_sq t)

private lemma hasDerivAt_s12_a (t : ℝ) :
    HasDerivAt s12 (ca t * s12 t + cb t * s22 t + cω t * s11 t) t := by
  refine ((hasDerivAt_cy t).div (hasDerivAt_cw t) (cw_ne_zero t)).congr_deriv ?_
  unfold ca cb cω s11 s12 s22 cx cy
  simpa [mul_assoc] using alg_eq2 (Real.pi * N) (Real.sin (θ t)) (Real.cos (θ t)) (cz t) (cw t)
    (cz_ne_zero t) (cw_ne_zero t) (Real.sin_sq_add_cos_sq (θ t)) (cz_sq t) (cw_sq t)

private lemma hasDerivAt_s12_b (t : ℝ) :
    HasDerivAt s12 (cb t * s11 t - ca t * s12 t - cω t * s22 t) t := by
  refine ((hasDerivAt_cy t).div (hasDerivAt_cw t) (cw_ne_zero t)).congr_deriv ?_
  unfold ca cb cω s11 s12 s22 cx cy
  simpa [mul_assoc] using alg_eq3 (Real.pi * N) (Real.sin (θ t)) (Real.cos (θ t)) (cz t) (cw t)
    (cz_ne_zero t) (cw_ne_zero t) (Real.sin_sq_add_cos_sq (θ t)) (cz_sq t) (cw_sq t)

private lemma hasDerivAt_s22 (t : ℝ) :
    HasDerivAt s22 (cb t * s12 t - ca t * s22 t + cω t * s12 t) t := by
  have hnum : HasDerivAt (fun u => cz u + 1 - cx u)
      (2 * Real.pi * N * Real.sin (θ t) / cz t - 2 * Real.pi * N * Real.cos (θ t)) t :=
    (((hasDerivAt_cz t).add (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_cx t)).congr_deriv
      (by ring)
  refine (hnum.div (hasDerivAt_cw t) (cw_ne_zero t)).congr_deriv ?_
  unfold ca cb cω s12 s22 cx cy
  simpa [mul_assoc] using alg_eq4 (Real.pi * N) (Real.sin (θ t)) (Real.cos (θ t)) (cz t) (cw t)
    (cz_ne_zero t) (cw_ne_zero t) (Real.sin_sq_add_cos_sq (θ t)) (cz_sq t) (cw_sq t)

private lemma isOrderedExp_cX : IsOrderedExponential ca cb cX := by
  refine ⟨cont_cX.continuousOn, cX_zero, ?_⟩
  intro t _ i j
  have hcos : HasDerivAt (fun u => Real.cos (cφ u)) (-Real.sin (cφ t) * cω t) t :=
    (Real.hasDerivAt_cos (cφ t)).comp t (hasDerivAt_cφ t)
  have hsin : HasDerivAt (fun u => Real.sin (cφ u)) (Real.cos (cφ t) * cω t) t :=
    (Real.hasDerivAt_sin (cφ t)).comp t (hasDerivAt_cφ t)
  fin_cases i <;> fin_cases j
  · have h := ((hasDerivAt_s11 t).mul hcos).add ((hasDerivAt_s12_a t).mul hsin)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp [coefficient, cX, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · have h := (((hasDerivAt_s11 t).neg).mul hsin).add ((hasDerivAt_s12_a t).mul hcos)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp [coefficient, cX, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · have h := ((hasDerivAt_s12_b t).mul hcos).add ((hasDerivAt_s22 t).mul hsin)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp [coefficient, cX, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · have h := (((hasDerivAt_s12_b t).neg).mul hsin).add ((hasDerivAt_s22 t).mul hcos)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp [coefficient, cX, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma cX_mul_transpose (t : ℝ) : cX t * (cX t).transpose = cM t := by
  have hcw : cw t ≠ 0 := cw_ne_zero t
  have hw2 : cw t ^ 2 = 2 * (cz t + 1) := cw_sq t
  have hxy : cx t ^ 2 + cy t ^ 2 = cz t ^ 2 - 1 := cx_sq_add_cy_sq t
  have hφ : Real.cos (cφ t) ^ 2 + Real.sin (cφ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (cφ t)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cX, cM, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, s11, s12, s22]
  · field_simp
    have h1 : (cz t + 1 + cx t) ^ 2 + cy t ^ 2 = 2 * (cz t + 1) * (cz t + cx t) := by
      linarith [show (cz t + 1 + cx t) ^ 2 + cy t ^ 2 - (cx t ^ 2 + cy t ^ 2) =
        cz t ^ 2 + 2 * cz t + 1 + 2 * cz t * cx t + 2 * cx t by ring]
    linear_combination ((cz t + 1 + cx t) ^ 2 + cy t ^ 2) * hφ + h1 - (cz t + cx t) * hw2
  · field_simp
    linear_combination (2 * (cz t + 1) * cy t) * hφ - cy t * hw2
  · field_simp
    linear_combination (2 * (cz t + 1) * cy t) * hφ - cy t * hw2
  · field_simp
    have h1 : cy t ^ 2 + (cz t + 1 - cx t) ^ 2 = 2 * (cz t + 1) * (cz t - cx t) := by
      linarith [show cy t ^ 2 + (cz t + 1 - cx t) ^ 2 - (cx t ^ 2 + cy t ^ 2) =
        cz t ^ 2 + 2 * cz t + 1 - 2 * cz t * cx t - 2 * cx t by ring]
    linear_combination (cy t ^ 2 + (cz t + 1 - cx t) ^ 2) * hφ + h1 - (cz t - cx t) * hw2

private noncomputable def entryCLM (i j : Fin 2) : Mat →L[ℝ] ℝ :=
  ({ toFun := fun A => A i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Mat →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma integral_cM_entry (i j : Fin 2) :
    (∫ t in (0 : ℝ)..1, cM t) i j = ∫ t in (0 : ℝ)..1, cM t i j := by
  have h := (entryCLM i j).intervalIntegral_comp_comm
    (cont_cM.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  exact h.symm

private lemma determinantIntegral_cX_le_five : determinantIntegral cX ≤ 5 := by
  unfold determinantIntegral
  have heq : (fun t => cX t * (cX t).transpose) = cM := funext cX_mul_transpose
  rw [heq, Matrix.det_fin_two, integral_cM_entry 0 0, integral_cM_entry 1 1,
    integral_cM_entry 0 1, integral_cM_entry 1 0]
  have h00 : (fun t => cM t 0 0) = fun t => cz t + cx t := rfl
  have h11 : (fun t => cM t 1 1) = fun t => cz t - cx t := rfl
  have h01 : (fun t => cM t 0 1) = cy := rfl
  have h10 : (fun t => cM t 1 0) = cy := rfl
  rw [h00, h11, h01, h10]
  rw [intervalIntegral.integral_add (cont_cz.intervalIntegrable 0 1) (cont_cx.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (cont_cz.intervalIntegrable 0 1) (cont_cx.intervalIntegrable 0 1)]
  have hle_sq :
      ((∫ t in (0 : ℝ)..1, cz t) + ∫ t in (0 : ℝ)..1, cx t) *
        ((∫ t in (0 : ℝ)..1, cz t) - ∫ t in (0 : ℝ)..1, cx t) -
        (∫ t in (0 : ℝ)..1, cy t) * (∫ t in (0 : ℝ)..1, cy t) ≤
      (∫ t in (0 : ℝ)..1, cz t) ^ 2 := by
    nlinarith [sq_nonneg (∫ t in (0 : ℝ)..1, cx t), sq_nonneg (∫ t in (0 : ℝ)..1, cy t)]
  have hz_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, cz t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => le_of_lt (cz_pos t))
  have hz_le : ∫ t in (0 : ℝ)..1, cz t ≤ Real.sqrt 5 := by
    calc ∫ t in (0 : ℝ)..1, cz t
        ≤ ∫ _ in (0 : ℝ)..1, Real.sqrt 5 :=
          intervalIntegral.integral_mono_on (by norm_num)
            (cont_cz.intervalIntegrable 0 1) intervalIntegrable_const
            (fun t _ => cz_le_sqrt_five t)
      _ = Real.sqrt 5 := by simp
  have hsq5 : (∫ t in (0 : ℝ)..1, cz t) ^ 2 ≤ 5 := by
    have h1 : (∫ t in (0 : ℝ)..1, cz t) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by norm_num)] at h1
  linarith

private lemma unitVariance_eq (g : ℝ → ℝ) (hg : Continuous g) :
    unitVariance g = ∫ t in (0 : ℝ)..1, (g t - ∫ u in (0 : ℝ)..1, g u) ^ 2 := by
  unfold unitVariance
  set μ : ℝ := ∫ u in (0 : ℝ)..1, g u
  have h1 : (fun t => (g t - μ) ^ 2) = fun t => g t ^ 2 - 2 * μ * g t + μ ^ 2 := by
    ext t; ring
  rw [h1]
  have ig1 : IntervalIntegrable g MeasureTheory.volume 0 1 := hg.intervalIntegrable 0 1
  have ig2 : IntervalIntegrable (fun t => g t ^ 2) MeasureTheory.volume 0 1 :=
    (hg.pow 2).intervalIntegrable 0 1
  have ig3 : IntervalIntegrable (fun t => 2 * μ * g t) MeasureTheory.volume 0 1 :=
    ig1.const_mul (2 * μ)
  rw [intervalIntegral.integral_add (ig2.sub ig3) intervalIntegrable_const,
      intervalIntegral.integral_sub ig2 ig3,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  ring

private lemma unitVariance_nonneg (g : ℝ → ℝ) (hg : Continuous g) : 0 ≤ unitVariance g := by
  rw [unitVariance_eq g hg]
  exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)

private lemma unitVariance_ge_shift (g : ℝ → ℝ) (hg : Continuous g) (Δ : ℝ)
    (hΔ : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), g (t + 3 / 4) - g t = Δ) :
    Δ ^ 2 / 8 ≤ unitVariance g := by
  rw [unitVariance_eq g hg]
  set μ : ℝ := ∫ u in (0 : ℝ)..1, g u
  set h : ℝ → ℝ := fun t => (g t - μ) ^ 2
  have hh : Continuous h := (hg.sub continuous_const).pow 2
  have hsplit1 : (∫ t in (0 : ℝ)..1, h t) =
      (∫ t in (0 : ℝ)..(1 / 4), h t) + (∫ t in (1 / 4 : ℝ)..1, h t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable 0 (1 / 4)) (hh.intervalIntegrable (1 / 4) 1)).symm
  have hsplit2 : (∫ t in (1 / 4 : ℝ)..1, h t) =
      (∫ t in (1 / 4 : ℝ)..(3 / 4), h t) + (∫ t in (3 / 4 : ℝ)..1, h t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable (1 / 4) (3 / 4)) (hh.intervalIntegrable (3 / 4) 1)).symm
  have hmid : 0 ≤ ∫ t in (1 / 4 : ℝ)..(3 / 4), h t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)
  have hshift : (∫ t in (3 / 4 : ℝ)..1, h t) = ∫ t in (0 : ℝ)..(1 / 4), h (t + 3 / 4) := by
    have hs := intervalIntegral.integral_comp_add_right h (3 / 4 : ℝ) (a := 0) (b := 1 / 4)
    rw [show (0 : ℝ) + 3 / 4 = 3 / 4 by norm_num,
        show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num] at hs
    exact hs.symm
  have hsum : (∫ t in (0 : ℝ)..(1 / 4), h t) + (∫ t in (0 : ℝ)..(1 / 4), h (t + 3 / 4)) =
      ∫ t in (0 : ℝ)..(1 / 4), (h t + h (t + 3 / 4)) :=
    (intervalIntegral.integral_add (hh.intervalIntegrable 0 (1 / 4))
      ((hh.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (1 / 4))).symm
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), Δ ^ 2 / 2 ≤ h t + h (t + 3 / 4) := by
    intro t ht
    have hd := hΔ t ht
    simp only [h]
    rw [← hd]
    nlinarith [sq_nonneg ((g t - μ) + (g (t + 3 / 4) - μ))]
  have hlb : Δ ^ 2 / 8 ≤ ∫ t in (0 : ℝ)..(1 / 4), (h t + h (t + 3 / 4)) := by
    calc Δ ^ 2 / 8 = ∫ _ in (0 : ℝ)..(1 / 4), (Δ ^ 2 / 2) := by
          rw [intervalIntegral.integral_const]; norm_num; ring
      _ ≤ ∫ t in (0 : ℝ)..(1 / 4), (h t + h (t + 3 / 4)) :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            ((hh.intervalIntegrable 0 (1 / 4)).add
              ((hh.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (1 / 4)))
            hpt
  linarith

private noncomputable def cf (u : ℝ) : ℝ :=
  Real.cos u / Real.sqrt (3 - 2 * Real.cos u)

private lemma cont_cf : Continuous cf := by
  unfold cf
  refine Real.continuous_cos.div
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul Real.continuous_cos))) ?_
  intro u
  exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [rad_ge_one u]))

private lemma periodic_cf : Function.Periodic cf (2 * Real.pi) := by
  intro u
  unfold cf
  rw [Real.cos_add_two_pi]

private noncomputable def c_val : ℝ := ∫ u in (0 : ℝ)..(2 * Real.pi), cf u

private lemma periodic_mul_integral (k : ℕ) (x : ℝ) :
    ∫ u in x..(x + (k : ℝ) * (2 * Real.pi)), cf u = (k : ℝ) * c_val := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [hstep]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (cont_cf.intervalIntegrable x (x + (k : ℝ) * (2 * Real.pi)))
      (cont_cf.intervalIntegrable (x + (k : ℝ) * (2 * Real.pi))
        ((x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi))]
    rw [ih, periodic_cf.intervalIntegral_add_eq (x + (k : ℝ) * (2 * Real.pi)) 0]
    simp only [zero_add]
    change (k : ℝ) * c_val + c_val = ((k + 1 : ℕ) : ℝ) * c_val
    push_cast; ring

private lemma primitive_ca_shift (t : ℝ) :
    primitive ca (t + 3 / 4) - primitive ca t = 60 * c_val := by
  unfold primitive
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (cont_ca.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    (cont_ca.intervalIntegrable (μ := MeasureTheory.volume) t (t + 3 / 4))
  have hsub : 2 * (∫ u in (0 : ℝ)..(t + 3 / 4), ca u) - 2 * (∫ u in (0 : ℝ)..t, ca u) =
      ∫ u in t..(t + 3 / 4), 2 * ca u := by
    rw [← hadj, intervalIntegral.integral_const_mul]; ring
  rw [hsub]
  have hca_eq : (fun u => 2 * ca u) = fun u => (2 * Real.pi * N) * cf (2 * Real.pi * N * u) := by
    ext u
    unfold ca cf cz θ
    ring
  rw [hca_eq, intervalIntegral.integral_const_mul]
  have hsmul : (2 * Real.pi * N) * ∫ u in t..(t + 3 / 4), cf (2 * Real.pi * N * u) =
      ∫ u in (2 * Real.pi * N * t)..(2 * Real.pi * N * (t + 3 / 4)), cf u := by
    have h := intervalIntegral.smul_integral_comp_mul_left (f := cf) (a := t) (b := t + 3 / 4)
      (2 * Real.pi * N)
    simpa only [smul_eq_mul] using h
  rw [hsmul]
  have hend : 2 * Real.pi * N * (t + 3 / 4) =
      2 * Real.pi * N * t + ((60 : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold N; push_cast; ring
  rw [hend, periodic_mul_integral 60 (2 * Real.pi * N * t)]
  norm_num

private lemma c_val_ge_one_sixth : (1 / 6 : ℝ) ≤ c_val := by
  unfold c_val
  have h1 : (∫ u in (0 : ℝ)..(2 * Real.pi), cf u) =
      (∫ u in (0 : ℝ)..Real.pi, cf u) + (∫ u in Real.pi..(2 * Real.pi), cf u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (cont_cf.intervalIntegrable 0 Real.pi)
      (cont_cf.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hsym : (∫ u in Real.pi..(2 * Real.pi), cf u) = ∫ u in (0 : ℝ)..Real.pi, cf u := by
    have hcomp := intervalIntegral.integral_comp_sub_left cf (2 * Real.pi) (a := 0) (b := Real.pi)
    have h2 : (fun u => cf (2 * Real.pi - u)) = cf := by
      ext u; unfold cf; rw [Real.cos_two_pi_sub]
    rw [h2] at hcomp
    have hsub1 : 2 * Real.pi - Real.pi = Real.pi := by ring
    have hsub2 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
    rw [hsub1, hsub2] at hcomp
    exact hcomp.symm
  have h2 : (∫ u in (0 : ℝ)..Real.pi, cf u) =
      (∫ u in (0 : ℝ)..(Real.pi / 2), cf u) + (∫ u in (Real.pi / 2)..Real.pi, cf u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (cont_cf.intervalIntegrable 0 (Real.pi / 2))
      (cont_cf.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  set cg : ℝ → ℝ := fun u => Real.cos u / Real.sqrt (3 + 2 * Real.cos u)
  have cont_cg : Continuous cg := by
    unfold cg
    refine Real.continuous_cos.div
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul Real.continuous_cos))) ?_
    intro u
    exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [Real.neg_one_le_cos u]))
  have hfold : (∫ u in (Real.pi / 2)..Real.pi, cf u) = -∫ u in (0 : ℝ)..(Real.pi / 2), cg u := by
    have hcomp := intervalIntegral.integral_comp_sub_left cf Real.pi (a := 0) (b := Real.pi / 2)
    have hcf_sub : (fun u => cf (Real.pi - u)) = fun u => -cg u := by
      ext u; unfold cf cg; rw [Real.cos_pi_sub, show 3 - 2 * -Real.cos u = 3 + 2 * Real.cos u by ring]; ring
    rw [hcf_sub, intervalIntegral.integral_neg] at hcomp
    have hsub1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have hsub2 : Real.pi - 0 = Real.pi := by ring
    rw [hsub1, hsub2] at hcomp
    exact hcomp.symm
  have hdiff : (∫ u in (0 : ℝ)..(Real.pi / 2), cf u) - (∫ u in (0 : ℝ)..(Real.pi / 2), cg u) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), (cf u - cg u) :=
    (intervalIntegral.integral_sub
      (cont_cf.intervalIntegrable 0 (Real.pi / 2))
      (cont_cg.intervalIntegrable 0 (Real.pi / 2))).symm
  have hsplit : (∫ u in (0 : ℝ)..(Real.pi / 2), (cf u - cg u)) =
      (∫ u in (0 : ℝ)..(Real.pi / 3), (cf u - cg u)) +
        (∫ u in (Real.pi / 3)..(Real.pi / 2), (cf u - cg u)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((cont_cf.sub cont_cg).intervalIntegrable 0 (Real.pi / 3))
      ((cont_cf.sub cont_cg).intervalIntegrable (Real.pi / 3) (Real.pi / 2))).symm
  have htail : 0 ≤ ∫ u in (Real.pi / 3)..(Real.pi / 2), (cf u - cg u) := by
    refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) ?_
    intro u hu
    have hcos_nn : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hle : Real.sqrt (3 - 2 * Real.cos u) ≤ Real.sqrt (3 + 2 * Real.cos u) :=
      Real.sqrt_le_sqrt (by linarith)
    have hpos : 0 < Real.sqrt (3 - 2 * Real.cos u) :=
      Real.sqrt_pos.mpr (by linarith [rad_ge_one u])
    unfold cf cg
    have hdiv : Real.cos u / Real.sqrt (3 + 2 * Real.cos u) ≤
        Real.cos u / Real.sqrt (3 - 2 * Real.cos u) :=
      div_le_div_of_nonneg_left hcos_nn hpos hle
    linarith
  have hhead : Real.pi / 36 ≤ ∫ u in (0 : ℝ)..(Real.pi / 3), (cf u - cg u) := by
    calc Real.pi / 36 = ∫ _ in (0 : ℝ)..(Real.pi / 3), (1 / 12 : ℝ) := by
          rw [intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul]; ring
      _ ≤ ∫ u in (0 : ℝ)..(Real.pi / 3), (cf u - cg u) := by
          refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            intervalIntegrable_const ((cont_cf.sub cont_cg).intervalIntegrable 0 (Real.pi / 3)) ?_
          intro u hu
          have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos u := by
            rw [← Real.cos_pi_div_three]
            exact Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith [Real.pi_pos]) hu.2
          have hsq_le : Real.sqrt (3 - 2 * Real.cos u) ≤ 3 / 2 := by
            have hle : 3 - 2 * Real.cos u ≤ (3 / 2 : ℝ) ^ 2 := by linarith
            calc Real.sqrt (3 - 2 * Real.cos u) ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) :=
                  Real.sqrt_le_sqrt hle
              _ = 3 / 2 := Real.sqrt_sq (by norm_num)
          have hsq_ge : (2 : ℝ) ≤ Real.sqrt (3 + 2 * Real.cos u) := by
            calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt (3 + 2 * Real.cos u) := Real.sqrt_le_sqrt (by linarith)
          have hpos1 : 0 < Real.sqrt (3 - 2 * Real.cos u) :=
            Real.sqrt_pos.mpr (by linarith [rad_ge_one u])
          have h1 : (2 / 3 : ℝ) * Real.cos u ≤ Real.cos u / Real.sqrt (3 - 2 * Real.cos u) := by
            rw [le_div_iff₀ hpos1]; nlinarith
          have h2 : Real.cos u / Real.sqrt (3 + 2 * Real.cos u) ≤ (1 / 2 : ℝ) * Real.cos u := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.sqrt (3 + 2 * Real.cos u))]
            nlinarith
          unfold cf cg
          linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith

private lemma cont_primitive_of_cont {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (primitive g) := by
  unfold primitive
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t => ?_)
  exact (intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).continuousAt

private lemma cont_primitive_ca : Continuous (primitive ca) := cont_primitive_of_cont cont_ca

private lemma cont_primitive_cb : Continuous (primitive cb) := cont_primitive_of_cont cont_cb

end OMA.Mo465870Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_465870.main) := by
  intro hmain
  have hle := hmain OMA.Mo465870Disproof.ca OMA.Mo465870Disproof.cb
    OMA.Mo465870Disproof.cont_ca.continuousOn
    OMA.Mo465870Disproof.cont_cb.continuousOn
    OMA.Mo465870Disproof.cX OMA.Mo465870Disproof.isOrderedExp_cX
  have hdet : OMA.S_mo_465870.determinantIntegral OMA.Mo465870Disproof.cX ≤ 5 :=
    OMA.Mo465870Disproof.determinantIntegral_cX_le_five
  have hvb : 0 ≤ OMA.S_mo_465870.unitVariance (OMA.S_mo_465870.primitive OMA.Mo465870Disproof.cb) :=
    OMA.Mo465870Disproof.unitVariance_nonneg _ OMA.Mo465870Disproof.cont_primitive_cb
  have hva : (60 * OMA.Mo465870Disproof.c_val) ^ 2 / 8 ≤
      OMA.S_mo_465870.unitVariance (OMA.S_mo_465870.primitive OMA.Mo465870Disproof.ca) :=
    OMA.Mo465870Disproof.unitVariance_ge_shift _ OMA.Mo465870Disproof.cont_primitive_ca
      (60 * OMA.Mo465870Disproof.c_val) (fun t _ => OMA.Mo465870Disproof.primitive_ca_shift t)
  have hc : (1 / 6 : ℝ) ≤ OMA.Mo465870Disproof.c_val :=
    OMA.Mo465870Disproof.c_val_ge_one_sixth
  have hsc : OMA.S_mo_465870.secondCoefficient OMA.Mo465870Disproof.ca OMA.Mo465870Disproof.cb =
      OMA.S_mo_465870.unitVariance (OMA.S_mo_465870.primitive OMA.Mo465870Disproof.ca) +
      OMA.S_mo_465870.unitVariance (OMA.S_mo_465870.primitive OMA.Mo465870Disproof.cb) := rfl
  nlinarith
