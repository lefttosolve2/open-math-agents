import OMAStatements.S_arxiv_2108_11612

namespace OMA.P_arxiv_2108_11612

open OMA.S_arxiv_2108_11612 MeasureTheory ProbabilityTheory Set

theorem solution : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  -- Express integral wrt gaussianReal 0 1 as integral against gaussianPDFReal 0 1
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [smul_eq_mul, gaussianPDFReal_def]
  -- Simplify PDF: (√(2π))⁻¹ * exp(-x^2 / 2)
  have hpdf : ∀ x : ℝ, (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
      Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) * |x| ^ q =
      (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ q * Real.exp (-x ^ 2 / 2)) := by
    intro x
    simp only [NNReal.coe_one, mul_one, sub_zero]
    ring
  simp_rw [hpdf, integral_const_mul]
  -- Evenness: ∫ x : ℝ, |x|^q * exp(-x^2 / 2) = 2 * ∫ x in Ioi 0, x^q * exp(-x^2 / 2)
  have heven : (∫ x : ℝ, |x| ^ q * Real.exp (-x ^ 2 / 2)) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-x ^ 2 / 2) := by
    have hsplit : (∫ x : ℝ, |x| ^ q * Real.exp (-x ^ 2 / 2)) =
        (∫ x in Iic (0 : ℝ), |x| ^ q * Real.exp (-x ^ 2 / 2)) +
        (∫ x in Ioi (0 : ℝ), |x| ^ q * Real.exp (-x ^ 2 / 2)) := by
      have hint : Integrable (fun x : ℝ => |x| ^ q * Real.exp (-x ^ 2 / 2)) := by
        -- Dominate by 2 * (|x|^q * exp(-|x|)) or check via Ioi + symmetry
        have hdom_pos : IntegrableOn (fun x : ℝ => x ^ q * Real.exp (-x ^ 2 / 2)) (Ioi 0) := by
          have h1 : IntegrableOn (fun x : ℝ => x ^ q * Real.exp (-x)) (Ioi 0) := by
            have h := Real.GammaIntegral_convergent (s := q + 1) (by linarith)
            refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
            rw [add_sub_cancel_right, mul_comm]
          refine (h1.const_mul (Real.exp (1 / 2))).mono' ?_ ?_
          · exact ((ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (ne_of_gt ht)).mul
              (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)).continuousOn).aestronglyMeasurable
              measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) q) (Real.exp_pos _).le)]
            have hexp : -t ^ 2 / 2 ≤ 1 / 2 - t := by nlinarith [sq_nonneg (t - 1)]
            calc t ^ q * Real.exp (-t ^ 2 / 2)
                ≤ t ^ q * Real.exp (1 / 2 - t) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg (le_of_lt ht) q)
              _ = Real.exp (1 / 2) * (t ^ q * Real.exp (-t)) := by
                  rw [sub_eq_add_neg, Real.exp_add]; ring
        have hIoi : IntegrableOn (fun x : ℝ => |x| ^ q * Real.exp (-x ^ 2 / 2)) (Ioi 0) :=
          hdom_pos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
        have hIio : IntegrableOn (fun x : ℝ => |x| ^ q * Real.exp (-x ^ 2 / 2)) (Iio 0) := by
          have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
            (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 0) |>.mpr hIoi
          have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
            ext x; simp
          rw [hpre] at hcomp
          exact hcomp.congr_fun (fun x _ => by simp) measurableSet_Iio
        have hunion : IntegrableOn (fun x : ℝ => |x| ^ q * Real.exp (-x ^ 2 / 2)) (Iio 0 ∪ Ioi 0) :=
          hIio.union hIoi
        have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
          rw [ae_eq_set]
          refine ⟨by simp, ?_⟩
          have hdiff : (univ \ (Iio (0 : ℝ) ∪ Ioi 0) : Set ℝ) = {0} := by
            ext x; simp
          rw [hdiff, Real.volume_singleton]
        rw [← integrableOn_univ]
        exact hunion.congr_set_ae hae.symm
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
        Iic_union_Ioi, Measure.restrict_univ]
    have hIic : (∫ x in Iic (0 : ℝ), |x| ^ q * Real.exp (-x ^ 2 / 2)) =
        ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-x ^ 2 / 2) := by
      have h1 : (∫ x in Iic (0 : ℝ), |x| ^ q * Real.exp (-x ^ 2 / 2)) =
          ∫ x in Iio (0 : ℝ), |x| ^ q * Real.exp (-x ^ 2 / 2) :=
        setIntegral_congr_set Iio_ae_eq_Iic.symm
      rw [h1]
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [← hpre]
      have h2 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => |x| ^ q * Real.exp (-x ^ 2 / 2)) (Ioi 0)
      have hsymm : (∫ x in Neg.neg ⁻¹' Ioi (0 : ℝ), |x| ^ q * Real.exp (-x ^ 2 / 2)) =
          ∫ x in Neg.neg ⁻¹' Ioi (0 : ℝ), |-x| ^ q * Real.exp (-(-x) ^ 2 / 2) := by
        refine setIntegral_congr_fun (measurableSet_Ioi.preimage measurable_neg) fun x _ => ?_
        simp
      rw [hsymm, h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_pos hx]
    have hIoi : (∫ x in Ioi (0 : ℝ), |x| ^ q * Real.exp (-x ^ 2 / 2)) =
        ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-x ^ 2 / 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]
    rw [hsplit, hIic, hIoi, two_mul]
  rw [heven]
  -- Now change of variable u = x^2 / 2 on Ioi 0:
  -- Let g(x) = x^2 / 2, g'(x) = x > 0 on Ioi 0, g '' Ioi 0 = Ioi 0!
  -- By integral_image_eq_integral_abs_deriv_smul:
  -- ∫ u in Ioi 0, u ^ ((q - 1) / 2) * exp(-u) = ∫ x in Ioi 0, x * (x^2 / 2) ^ ((q - 1) / 2) * exp(-x^2 / 2)
  --   = 2 ^ (-(q - 1) / 2) * ∫ x in Ioi 0, x ^ q * exp(-x^2 / 2)!
  have hGamma : Real.Gamma ((q + 1) / 2) =
      ∫ u in Ioi (0 : ℝ), u ^ ((q - 1) / 2) * Real.exp (-u) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [mul_comm]
    congr 2
    ring
  have hcov : (∫ u in Ioi (0 : ℝ), u ^ ((q - 1) / 2) * Real.exp (-u)) =
      (2 : ℝ) ^ (-((q - 1) / 2)) * ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-x ^ 2 / 2) := by
    let g : ℝ → ℝ := fun x => x ^ 2 / 2
    have hg_img : g '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, g]
      constructor
      · rintro ⟨x, hx, rfl⟩; positivity
      · intro hu
        refine ⟨Real.sqrt (2 * u), Real.sqrt_pos.mpr (by positivity), ?_⟩
        rw [Real.sq_sqrt (by positivity)]; ring
    have hg_inj : InjOn g (Ioi 0) := fun x hx y hy hxy => by
      dsimp only [g] at hxy
      have hsq : x ^ 2 = y ^ 2 := by linarith
      nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
    have hg_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt g x (Ioi 0) x := fun x _ => by
      have h1 : HasDerivAt g x x := by
        have h := ((hasDerivAt_id x).fun_pow 2).div_const 2
        refine h.congr_deriv ?_
        norm_num
      exact h1.hasDerivWithinAt
    conv_lhs => rw [← hg_img]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_pos : 0 < x := hx
    simp only [smul_eq_mul, abs_of_pos hx_pos, g]
    have hrpow1 : (x ^ 2 / 2) ^ ((q - 1) / 2) = (x ^ 2) ^ ((q - 1) / 2) * (2 : ℝ) ^ (-((q - 1) / 2)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have hrpow2 : (x ^ 2) ^ ((q - 1) / 2) = x ^ (q - 1) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]
      congr 1
      norm_num
      ring
    have hrpow3 : x * x ^ (q - 1) = x ^ q := by
      calc x * x ^ (q - 1) = x ^ (1 : ℝ) * x ^ (q - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (q - 1)) := (Real.rpow_add hx_pos _ _).symm
        _ = x ^ q := by congr 1; ring
    rw [hrpow1, hrpow2]
    calc x * (x ^ (q - 1) * (2 : ℝ) ^ (-((q - 1) / 2)) * Real.exp (-(x ^ 2 / 2)))
        = (2 : ℝ) ^ (-((q - 1) / 2)) * ((x * x ^ (q - 1)) * Real.exp (-x ^ 2 / 2)) := by
            rw [neg_div]; ring
      _ = (2 : ℝ) ^ (-((q - 1) / 2)) * (x ^ q * Real.exp (-x ^ 2 / 2)) := by rw [hrpow3]
  have hI_val : (∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-x ^ 2 / 2)) =
      (2 : ℝ) ^ ((q - 1) / 2) * Real.Gamma ((q + 1) / 2) := by
    rw [hGamma, hcov, ← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hI_val]
  -- Simplify (√(2π))⁻¹ * (2 * (2 ^ ((q - 1)/2) * Γ((q+1)/2))) = 2^(q/2) / √π * Γ((q+1)/2)
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul two_pos.le Real.pi
  have h2_pow : (Real.sqrt 2)⁻¹ * (2 * (2 : ℝ) ^ ((q - 1) / 2)) = (2 : ℝ) ^ (q / 2) := by
    have h2_1 : (2 : ℝ) * (2 : ℝ) ^ ((q - 1) / 2) = (2 : ℝ) ^ ((q + 1) / 2) := by
      calc (2 : ℝ) * (2 : ℝ) ^ ((q - 1) / 2)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((q - 1) / 2) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + (q - 1) / 2) := (Real.rpow_add two_pos _ _).symm
        _ = (2 : ℝ) ^ ((q + 1) / 2) := by congr 1; ring
    rw [h2_1, Real.sqrt_eq_rpow, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
    congr 1; ring
  rw [hsqrt2pi, mul_inv, div_eq_mul_inv]
  calc (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * (2 * ((2 : ℝ) ^ ((q - 1) / 2) * Real.Gamma ((q + 1) / 2)))
      = ((Real.sqrt 2)⁻¹ * (2 * (2 : ℝ) ^ ((q - 1) / 2))) * (Real.sqrt Real.pi)⁻¹ * Real.Gamma ((q + 1) / 2) := by ring
    _ = (2 : ℝ) ^ (q / 2) * (Real.sqrt Real.pi)⁻¹ * Real.Gamma ((q + 1) / 2) := by rw [h2_pow]

end OMA.P_arxiv_2108_11612

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main :=
  OMA.P_arxiv_2108_11612.solution
