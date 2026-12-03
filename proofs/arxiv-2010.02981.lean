import OMAStatements.S_arxiv_2010_02981
import Mathlib

open MeasureTheory Set Complex

namespace OMA.P2010_02981

theorem beta_real (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
  rw [← ProbabilityTheory.beta, ProbabilityTheory.beta_eq_betaIntegralReal α β hα hβ, betaIntegral,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Ioc_eq_integral_Ioo,
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x ⟨hx1, hx₂⟩ ↦ ?_
    norm_cast
    rw [← Complex.ofReal_cpow, ← Complex.ofReal_cpow, RCLike.re_to_complex,
      Complex.re_mul_ofReal, Complex.ofReal_re]
    all_goals linarith
  convert! betaIntegral_convergent (u := α) (v := β) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp), IntegrableOn]

end OMA.P2010_02981

open MeasureTheory Set OMA.P2010_02981 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ _ _
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let f : ℝ → ℝ := fun y => OMA.S_arxiv_2010_02981.negativeMoment γ (y ^ 2)
  have h1 : (∫ p : EuclideanSpace ℝ (Fin d), OMA.S_arxiv_2010_02981.negativeMoment γ (‖p‖ ^ 2)) =
      d • (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) •
        ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) • f y := by
    have := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) f
    rw [finrank_euclideanSpace_fin] at this ⊢
    exact this
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      √Real.pi ^ d / Real.Gamma (d / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin]
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal]
    positivity
  let g : ℝ → ℝ := fun u => (1 / 2) * u ^ ((d : ℝ) / 2 - 1) *
    OMA.S_arxiv_2010_02981.negativeMoment γ u
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) • f y =
      ∫ y in Ioi (0 : ℝ), g y := by
    rw [← integral_comp_rpow_Ioi g (p := 2) (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : 0 < x := hx
    simp only [f, g, smul_eq_mul, finrank_euclideanSpace_fin]
    have e1 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_two x
    rw [e1]
    have e2 : (x ^ 2) ^ ((d : ℝ) / 2 - 1) = x ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
    have e3 : x ^ (d - 1) = x ^ ((2 : ℝ) - 1) * x ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_add hx, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    rw [e2, e3, abs_two]
    ring
  have h3 : ∫ y in Ioi (0 : ℝ), g y =
      (1 / 2) * ∫ y in Ioo (0 : ℝ) 1, y ^ ((d : ℝ) / 2 - 1) * (1 - y) ^ ((γ + 1) - 1) := by
    have : ∀ y ∈ Ioi (0 : ℝ), g y = (Ioo (0 : ℝ) 1).indicator
        (fun y => (1 / 2) * (y ^ ((d : ℝ) / 2 - 1) * (1 - y) ^ ((γ + 1) - 1))) y := by
      intro y hy
      have hy : 0 < y := hy
      by_cases hy1 : y < 1
      · rw [indicator_of_mem (show y ∈ Ioo (0 : ℝ) 1 from ⟨hy, hy1⟩)]
        simp only [g, OMA.S_arxiv_2010_02981.negativeMoment, if_pos hy1, add_sub_cancel_right]
        ring
      · rw [indicator_of_notMem (fun h => hy1 h.2)]
        simp [g, OMA.S_arxiv_2010_02981.negativeMoment, hy1]
    rw [setIntegral_congr_fun measurableSet_Ioi this, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self, integral_const_mul]
  rw [h1, h2, h3, hvol, beta_real _ _ (by positivity) (by linarith)]
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) = (d / 2) * Real.Gamma (d / 2) :=
    Real.Gamma_add_one (by positivity)
  have hGpos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : Real.pi ^ ((d : ℝ) / 2) = √Real.pi ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
  have hpi2 : Real.pi ^ d = (√Real.pi ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have hs : 0 < √Real.pi ^ d := by positivity
  have hG2 : 0 < Real.Gamma (γ + (d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [hpi, hG, mul_pow, hpi2, show (d : ℝ) / 2 + (γ + 1) = γ + d / 2 + 1 by ring, nsmul_eq_mul,
    smul_eq_mul]
  field_simp
