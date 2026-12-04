import OMAStatements.S_mo_492695

open MeasureTheory Set OMA.S_mo_492695
open scoped RealInnerProductSpace

namespace OMA.X_mo_492695

theorem gauss_Ioi (q : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-x ^ 2) = (1 / 2) * Real.Gamma (((q : ℝ) + 1) / 2) := by
  have := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (q : ℝ)) (by norm_num)
    (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith)
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [Real.rpow_natCast]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem gauss_int (k : ℕ) : Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) (s := (k : ℝ))
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  simpa [Real.rpow_natCast] using this

theorem gauss1 (k : ℕ) : ∫ x : ℝ, x ^ k * Real.exp (-x ^ 2) = gaussianMoment k := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) (gauss_int k).integrableOn
    (gauss_int k).integrableOn]
  have h1 : ∫ x in Iic (0 : ℝ), x ^ k * Real.exp (-x ^ 2) =
      (-1) ^ k * ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x ^ 2) := by
    rw [← integral_const_mul]
    have := integral_comp_neg_Ioi (c := 0) (fun x : ℝ => x ^ k * Real.exp (-x ^ 2))
    rw [neg_zero] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    show (-x) ^ k * Real.exp (-(-x) ^ 2) = (-1) ^ k * (x ^ k * Real.exp (-x ^ 2))
    rw [neg_pow x k, neg_sq, mul_assoc]
  rw [h1, gauss_Ioi, gaussianMoment]
  ring

theorem gaussN {N : ℕ} (d : Fin N →₀ ℕ) :
    ∫ x : Space N, (∏ i, x i ^ d i) * Real.exp (-‖x‖ ^ 2) = ∏ i, gaussianMoment (d i) := by
  have e : ∀ x : Space N, (∏ i, x i ^ d i) * Real.exp (-‖x‖ ^ 2) =
      ∏ i, (x i ^ d i * Real.exp (-(x i) ^ 2)) := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
      ← Finset.prod_mul_distrib]
  simp_rw [e]
  have := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).integral_comp'
    (fun y : Fin N → ℝ => ∏ i, (y i ^ d i * Real.exp (-(y i) ^ 2)))
  refine this.trans ?_
  rw [integral_fintype_prod_volume_eq_prod (f := fun i (y : ℝ) => y ^ d i * Real.exp (-y ^ 2))]
  exact Finset.prod_congr rfl fun i _ => gauss1 (d i)

theorem radial (n s : ℕ) :
    ∫ r : Ioi (0 : ℝ), (r : ℝ) ^ s * Real.exp (-(r : ℝ) ^ 2) ∂(Measure.volumeIoiPow n) =
      (1 / 2) * Real.Gamma ((((n + s : ℕ) : ℝ) + 1) / 2) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ => Real.toNNReal (a ^ n) • (a ^ s * Real.exp (-a ^ 2))),
    ← gauss_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul, pow_add,
    mul_assoc]

theorem polar {N : ℕ} (hN : 0 < N) (d : Fin N →₀ ℕ) :
    ∫ x : Space N, (∏ i, x i ^ d i) * Real.exp (-‖x‖ ^ 2) =
      (∫ ω : UnitSphere N, ∏ i, (ω : Space N) i ^ d i ∂(volume : Measure (Space N)).toSphere) *
        ((1 / 2) * Real.Gamma (((N : ℝ) + ∑ i, (d i : ℝ)) / 2)) := by
  set F := fun x : Space N => (∏ i, x i ^ d i) * Real.exp (-‖x‖ ^ 2) with hF
  set s := ∑ i, d i with hs
  have hdim : Module.finrank ℝ (Space N) = N := finrank_euclideanSpace_fin
  have : Nontrivial (Space N) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; exact hN)
  calc ∫ x : Space N, F x
      = ∫ x : ({0}ᶜ : Set (Space N)), F x ∂((volume : Measure (Space N)).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ p : UnitSphere N × Ioi (0 : ℝ), (∏ i, (p.1 : Space N) i ^ d i) *
          ((p.2 : ℝ) ^ s * Real.exp (-(p.2 : ℝ) ^ 2))
          ∂((volume : Measure (Space N)).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ (Space N) - 1))) := by
        rw [← ((volume : Measure (Space N)).measurePreserving_homeomorphUnitSphereProd).integral_comp
          (Homeomorph.measurableEmbedding _)]
        congr 1; funext x
        obtain ⟨x, hx⟩ := x
        have hx0 : 0 < ‖x‖ := by simpa using hx
        simp only [homeomorphUnitSphereProd, homeomorphSphereProd_apply_fst_coe,
          homeomorphSphereProd_apply_snd_coe, one_smul, div_one, hF]
        have : ∀ i, (‖x‖⁻¹ • x) i = ‖x‖⁻¹ * x i := fun i => by simp
        simp only [this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hs]
        rw [show (‖x‖⁻¹) ^ s * (∏ i, x i ^ d i) * (‖x‖ ^ s * Real.exp (-‖x‖ ^ 2)) =
          ((‖x‖⁻¹) ^ s * ‖x‖ ^ s) * ((∏ i, x i ^ d i) * Real.exp (-‖x‖ ^ 2)) by ring,
          ← mul_pow, inv_mul_cancel₀ hx0.ne', one_pow, one_mul]
    _ = _ := by
        rw [integral_prod_mul (fun ω : UnitSphere N => ∏ i, (ω : Space N) i ^ d i)
          (fun r : Ioi (0 : ℝ) => (r : ℝ) ^ s * Real.exp (-(r : ℝ) ^ 2)), radial, hdim]
        congr 3
        rw [hs]; push_cast
        rw [Nat.cast_sub hN]; push_cast; ring

theorem sphere_mono {N : ℕ} (hN : 0 < N) (d : Fin N →₀ ℕ) :
    ∫ ω : UnitSphere N, ∏ i, (ω : Space N) i ^ d i ∂(volume : Measure (Space N)).toSphere =
      sphereMoment d := by
  have h := (polar hN d).symm.trans (gaussN d)
  have hpos : 0 < (1 / 2 : ℝ) * Real.Gamma (((N : ℝ) + ∑ i, (d i : ℝ)) / 2) := by
    apply mul_pos (by norm_num)
    apply Real.Gamma_pos_of_pos
    have : (0 : ℝ) < N := by exact_mod_cast hN
    have : (0 : ℝ) ≤ ∑ i, (d i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    positivity
  rw [sphereMoment]
  exact eq_div_of_mul_eq hpos.ne' h

theorem integrand_eq {N : ℕ} (u v x : Space N) (n m : ℕ) :
    (1 + ⟪u, x⟫) ^ n * (1 + ⟪v, x⟫) ^ m =
      ∑ d ∈ (integrandPolynomial u v n m).support,
        (integrandPolynomial u v n m).coeff d * ∏ i, x i ^ d i := by
  rw [← MvPolynomial.eval_eq']
  simp [integrandPolynomial, PiLp.inner_apply, mul_comm]

end OMA.X_mo_492695

open OMA.X_mo_492695 in
theorem OMA.solution : type_of% @OMA.S_mo_492695.main := by
  intro N hN u v n m p
  have hc : CompactSpace (UnitSphere N) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  simp_rw [integrand_eq]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, sphere_mono hN d]
  · intro d _
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    fun_prop
