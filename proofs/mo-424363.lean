import OMAStatements.S_mo_424363

namespace OMA.S_mo_424363

open MeasureTheory Real Set

theorem integrable_second {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) := by
  simpa only [Real.rpow_two] using
    integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)

theorem gaussian_second {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) =
      Real.sqrt (Real.pi / a) / (2 * a) := by
  let f : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-a * x ^ 2)
  have hneg : (∫ x : ℝ in Iic 0, f x) = ∫ x : ℝ in Ioi 0, f x := by
    simpa only [f, neg_sq, neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  have hhalf :
      (∫ x : ℝ in Ioi 0, f x) =
        a ^ (-(2 + 1) / 2 : ℝ) * (1 / 2) * Gamma ((2 + 1) / 2) := by
    simpa only [f, Real.rpow_two] using
      (integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (-1 : ℝ) < 2) ha)
  change (∫ x : ℝ, f x) = _
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi (integrable_second ha),
      compl_Ioi, hneg, hhalf]
  rw [show (-(2 + 1) / 2 : ℝ) = -1 + -(1 / 2) by ring,
      Real.rpow_add ha, Real.rpow_neg_one, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow,
      show ((2 + 1) / 2 : ℝ) = 1 / 2 + 1 by ring,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
      Real.sqrt_div Real.pi_pos.le]
  ring

theorem radial_eval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (radial a b) ∧
      (∫ z : ℝ × ℝ, radial a b z) =
        Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / b) * (2 / a + 2 / b - 2) := by
  have hia := integrable_second ha
  have hib := integrable_second hb
  have hea := gaussian_second ha
  have heb := gaussian_second hb
  let G (c x : ℝ) := Real.exp (-c * x ^ 2)
  let Q (c x : ℝ) := x ^ 2 * G c x
  let A (z : ℝ × ℝ) := Q a z.1 * G b z.2
  let B (z : ℝ × ℝ) := G a z.1 * Q b z.2
  let C (z : ℝ × ℝ) := G a z.1 * G b z.2
  have hA : Integrable A := hia.mul_prod (integrable_exp_neg_mul_sq hb)
  have hB : Integrable B := (integrable_exp_neg_mul_sq ha).mul_prod hib
  have hC : Integrable C :=
    (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq hb)
  have hrad : radial a b = fun z => 4 * (A z + B z) - 2 * C z := by
    funext z
    simp only [radial, A, B, C, Q, G, neg_add, Real.exp_add, neg_mul]
    ring
  rw [hrad]
  refine ⟨((hA.add hB).const_mul 4).sub (hC.const_mul 2), ?_⟩
  change (∫ z : ℝ × ℝ, 4 * (A + B) z - 2 * C z) = _
  rw [integral_sub ((hA.add hB).const_mul 4) (hC.const_mul 2),
    integral_const_mul, integral_const_mul]
  change 4 * (∫ z, A z + B z) - 2 * (∫ z, C z) = _
  rw [integral_add hA hB]
  simp only [A, B, C, Measure.volume_eq_prod ℝ ℝ, integral_prod_mul]
  change 4 * ((∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) *
      (∫ y : ℝ, Real.exp (-b * y ^ 2)) +
      (∫ x : ℝ, Real.exp (-a * x ^ 2)) *
      (∫ y : ℝ, y ^ 2 * Real.exp (-b * y ^ 2))) -
      2 * ((∫ x : ℝ, Real.exp (-a * x ^ 2)) * (∫ y : ℝ, Real.exp (-b * y ^ 2))) = _
  rw [hea, heb, integral_gaussian, integral_gaussian]
  ring

open Matrix
private theorem jacobian (S D : Mat) (hs : S.det ≠ 0) (hD : S ^ 2 = D)
    (f : Plane → ℂ) (hf : Measurable f) :
    (∫ r : Plane, f (S *ᵥ r)) = (Real.sqrt D.det)⁻¹ • (∫ ξ : Plane, f ξ) := by
  have hd : LinearMap.det (Matrix.toLin' S) ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact hs
  have hm : Measurable (Matrix.toLin' S) :=
    (Matrix.toLin' S).continuous_of_finiteDimensional.measurable
  simp_rw [← Matrix.toLin'_apply]
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), LinearMap.det_toLin', abs_inv, ← hD,
    Matrix.det_pow, Real.sqrt_sq_eq_abs]

private theorem divergent (m : ℝ × ℝ → ℝ) :
    ¬ Integrable (fun z => Real.exp (m z ^ 2)) := by
  intro h
  have h1 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) := by
    apply h.mono' aestronglyMeasurable_const
    filter_upwards with z
    simpa only [norm_one] using Real.one_le_exp (sq_nonneg (m z))
  have hf := (integrable_const_iff.mp h1).resolve_left one_ne_zero
  have hh := hf.measure_univ_lt_top
  simp [Measure.volume_eq_prod] at hh

private theorem obstruction :
    (form 2 2).det = (form 1 4).det ∧
      (∫ z : ℝ × ℝ, radial 2 2 z) ≠ (∫ z : ℝ × ℝ, radial 1 4 z) := by
  constructor
  · norm_num [form, Matrix.det_fin_two]
  · rw [(radial_eval (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)).2,
        (radial_eval (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 4)).2]
    norm_num
    positivity

end OMA.S_mo_424363

open OMA.S_mo_424363

theorem OMA.solution : type_of% @OMA.S_mo_424363.main := by
  exact ⟨jacobian, divergent, fun _ _ ha hb => radial_eval ha hb, obstruction⟩
