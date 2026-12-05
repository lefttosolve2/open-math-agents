import OMAStatements.S_arxiv_2002_01790

open OMA.S_arxiv_2002_01790 MeasureTheory ProbabilityTheory Real

namespace OMA.P_arxiv_2002_01790

lemma half_int : ∫ x in Set.Ioi (0:ℝ), x * Real.exp (-(1/2) * x ^ 2) = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have e : ∫ x in Set.Ioi (0:ℝ), x ^ (1:ℝ) * Real.exp (-(1/2) * x ^ (2:ℝ)) = ∫ x in Set.Ioi (0:ℝ), x * Real.exp (-(1/2) * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Real.rpow_one]
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [← e, h]
  norm_num

lemma abs_moment : ∫ x, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / π) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  have : (fun x : ℝ => (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * |x|) =
      fun x => (fun t : ℝ => (√(2 * π))⁻¹ * (t * rexp (-(1/2) * t ^ 2))) |x| := by
    funext x
    simp only [sq_abs]
    ring_nf
  rw [this, integral_comp_abs (f := fun t : ℝ => (√(2 * π))⁻¹ * (t * rexp (-(1/2) * t ^ 2))),
    integral_const_mul, half_int]
  rw [show 2 / π = (2 * (√(2*π))⁻¹) ^ 2 by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]; field_simp]
  rw [Real.sqrt_sq (by positivity)]
  ring

lemma prod_moment : ∫ p : ℝ × ℝ, |p.1 * p.2| ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 2 / π := by
  simp_rw [abs_mul]
  rw [integral_prod_mul (f := fun x : ℝ => |x|) (g := fun x : ℝ => |x|), abs_moment]
  rw [← sq, Real.sq_sqrt (by positivity)]

end OMA.P_arxiv_2002_01790

open OMA.P_arxiv_2002_01790

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790.main := by
  intro F _ _ _ K hK
  obtain ⟨b, hb⟩ := exists_ne (0 : F)
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have h := hK 1 (fun _ _ => b)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  let _ : Unique (Fin 1 × Fin 1) :=
    ⟨⟨(default, default)⟩, fun p => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have e1 := (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1 × Fin 1)).integral_comp'
    (fun x : ℝ => ‖x • b‖)
  have e2 := ((measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).prod
    (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1))).integral_comp'
    (f := (MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))
    (fun q : ℝ × ℝ => ‖(q.1 * q.2) • b‖)
  have e1' : (∫ g, ‖g (default, default) • b‖
      ∂(Measure.pi fun _ : Fin 1 × Fin 1 => gaussianReal 0 1)) = ∫ y, ‖y • b‖ ∂(gaussianReal 0 1) :=
    e1
  have e2' : (∫ p, ‖(p.1 default * p.2 default) • b‖
      ∂((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 => gaussianReal 0 1))) =
      ∫ y : ℝ × ℝ, ‖(y.1 * y.2) • b‖ ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    e2
  rw [e1', e2'] at h
  simp only [norm_smul, Real.norm_eq_abs] at h
  rw [integral_mul_const, integral_mul_const, abs_moment, prod_moment] at h
  have hpi := Real.pi_gt_three
  have h2 : Real.sqrt (2 / π) ≤ K * (2 / π) :=
    le_of_mul_le_mul_right (by nlinarith : Real.sqrt (2 / π) * ‖b‖ ≤ (K * (2 / π)) * ‖b‖) hb'
  constructor
  · have e : Real.sqrt (π / 2) = Real.sqrt (2 / π) / (2 / π) := by
      rw [show π / 2 = (Real.sqrt (2 / π) / (2 / π)) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp]
      rw [Real.sqrt_sq (by positivity)]
    rw [e, div_le_iff₀ (by positivity)]
    exact h2
  · rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
