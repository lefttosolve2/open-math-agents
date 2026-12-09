import OMAReductions.R_arxiv_2611_27863_R1
import Mathlib

namespace SabotStepH1

open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology ENNReal NNReal BigOperators

/-! ### Module 1: Beta-prime and fractional-power integral identities -/

noncomputable def Z (p : ℝ) : ℝ := Real.Gamma p * Real.Gamma (1 - p)

lemma Z_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < Z p :=
  mul_pos (Real.Gamma_pos_of_pos hp0) (Real.Gamma_pos_of_pos (by linarith))

lemma integrableOn_rpow_neg_mul_one_add_rpow_neg {p s : ℝ} (hp1 : p < 1) (hs : 1 - p < s) :
    IntegrableOn (fun u : ℝ => u ^ (-p) * (1 + u) ^ (-s)) (Ioi 0) := by
  have hs0 : 0 < s := by linarith
  have h01 : IntegrableOn (fun u : ℝ => u ^ (-p) * (1 + u) ^ (-s)) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun u : ℝ => u ^ (-p)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -p)).1
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro u hu
      refine ContinuousAt.continuousWithinAt ?_
      exact (Real.continuousAt_rpow_const u (-p) (Or.inl hu.1.ne')).mul
        ((Real.continuousAt_rpow_const (1 + u) (-s) (Or.inl (by linarith [hu.1]))).comp
          (continuousAt_const.add continuousAt_id))
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => ?_)
      have h1u : 1 ≤ 1 + u := by linarith [hu.1]
      have hpows : (1 + u) ^ (-s) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1u hs0.le)
      have hnn : 0 ≤ u ^ (-p) * (1 + u) ^ (-s) :=
        mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (by linarith [hu.1]) _)
      rw [Real.norm_of_nonneg hnn]
      calc u ^ (-p) * (1 + u) ^ (-s) ≤ u ^ (-p) * 1 :=
            mul_le_mul_of_nonneg_left hpows (Real.rpow_nonneg hu.1.le _)
        _ = u ^ (-p) := mul_one _
  have h1inf : IntegrableOn (fun u : ℝ => u ^ (-p) * (1 + u) ^ (-s)) (Ioi 1) := by
    have hdom : IntegrableOn (fun u : ℝ => u ^ (-(p + s))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      have hu' : 1 < u := mem_Ioi.mp hu
      refine ContinuousAt.continuousWithinAt ?_
      exact (Real.continuousAt_rpow_const u (-p) (Or.inl (by linarith))).mul
        ((Real.continuousAt_rpow_const (1 + u) (-s) (Or.inl (by linarith))).comp
          (continuousAt_const.add continuousAt_id))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
      have hu' : 1 < u := mem_Ioi.mp hu
      have hnn : 0 ≤ u ^ (-p) * (1 + u) ^ (-s) :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
      rw [Real.norm_of_nonneg hnn]
      have h1u : (1 + u) ^ (-s) ≤ u ^ (-s) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith) s)
          (Real.rpow_pos_of_pos (by linarith) s)).mpr
          (Real.rpow_le_rpow (by linarith) (by linarith) hs0.le)
      calc u ^ (-p) * (1 + u) ^ (-s) ≤ u ^ (-p) * u ^ (-s) :=
            mul_le_mul_of_nonneg_left h1u (Real.rpow_nonneg (by linarith) _)
        _ = u ^ (-(p + s)) := by
            rw [← Real.rpow_add (by linarith)]; congr 1; ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1inf

theorem integral_rpow_neg_mul_one_add_rpow_neg {p s : ℝ} (hp1 : p < 1) (hs : 1 - p < s) :
    (∫ u in Ioi (0 : ℝ), u ^ (-p) * (1 + u) ^ (-s)) =
      Real.Gamma (1 - p) * Real.Gamma (s + p - 1) / Real.Gamma s := by
  have hs0 : 0 < s := by linarith
  have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs0
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ := fun u t => u ^ (-p) * Real.exp (-(1 + u) * t) * t ^ (s - 1)
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp [F, Function.uncurry]
    fun_prop
  have hint_prod : Integrable (Function.uncurry F) (μ.prod ν) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
      have hu' : 0 < u := mem_Ioi.mp hu
      have h1u : 0 < 1 + u := by linarith
      have hbase : IntegrableOn (fun t : ℝ => u ^ (-p) * (Real.exp (-(1 + u) * t) * t ^ (s - 1))) (Ioi 0) :=
        (OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow h1u hs0).const_mul (u ^ (-p))
      exact hbase.congr_fun (fun t _ => by dsimp [F]; ring) measurableSet_Ioi
    · have hnorm_eq : EqOn (fun u => ∫ t in Ioi (0 : ℝ), ‖F u t‖)
          (fun u => Real.Gamma s * (u ^ (-p) * (1 + u) ^ (-s))) (Ioi 0) := by
        intro u hu
        have hu' : 0 < u := mem_Ioi.mp hu
        have h1u : 0 < 1 + u := by linarith
        have heq1 : EqOn (fun t => ‖F u t‖)
            (fun t => u ^ (-p) * (Real.exp (-(1 + u) * t) * t ^ (s - 1))) (Ioi 0) := by
          intro t ht
          have ht' : 0 < t := mem_Ioi.mp ht
          dsimp [F]
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu'.le _)
            (Real.exp_pos _).le) (Real.rpow_nonneg ht'.le _)), mul_assoc]
        dsimp only
        rw [setIntegral_congr_fun measurableSet_Ioi heq1, integral_const_mul,
          OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow h1u hs0]
        ring
      have hdom : IntegrableOn (fun u : ℝ => Real.Gamma s * (u ^ (-p) * (1 + u) ^ (-s))) (Ioi 0) :=
        (integrableOn_rpow_neg_mul_one_add_rpow_neg hp1 hs).const_mul (Real.Gamma s)
      exact hdom.congr_fun (fun u hu => (hnorm_eq hu).symm) measurableSet_Ioi
  have hLHS :
      (∫ u in Ioi (0 : ℝ), u ^ (-p) * (1 + u) ^ (-s)) =
        (Real.Gamma s)⁻¹ * ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F u t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have h1u : 0 < 1 + u := by linarith [mem_Ioi.mp hu]
    have hint := OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow h1u hs0
    have hpull : (∫ t in Ioi (0 : ℝ), F u t) =
        u ^ (-p) * ∫ t in Ioi (0 : ℝ), Real.exp (-(1 + u) * t) * t ^ (s - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp [F]; ring
    rw [hpull, hint]
    field_simp [hGs.ne']
  rw [hLHS]
  change (Real.Gamma s)⁻¹ * ∫ u, ∫ t, F u t ∂ν ∂μ = _
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have hRHS_inner : EqOn (fun t => ∫ u in Ioi (0 : ℝ), F u t)
      (fun t => Real.Gamma (1 - p) * (Real.exp (-1 * t) * t ^ ((s + p - 1) - 1))) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := mem_Ioi.mp ht
    have heq_u : EqOn (fun u => F u t)
        (fun u => (Real.exp (-t) * t ^ (s - 1)) * (Real.exp (-t * u) * u ^ ((1 - p) - 1))) (Ioi 0) := by
      intro u _
      dsimp [F]
      rw [show -(1 + u) * t = -t + -t * u by ring, Real.exp_add, show (1 - p : ℝ) - 1 = -p by ring]
      ring
    dsimp only
    rw [setIntegral_congr_fun measurableSet_Ioi heq_u, integral_const_mul,
      OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow ht' (by linarith : 0 < 1 - p)]
    have hpow : t ^ (s - 1) * t ^ (-(1 - p)) = t ^ ((s + p - 1) - 1) := by
      rw [← Real.rpow_add ht']
      congr 1; ring
    calc Real.exp (-t) * t ^ (s - 1) * (t ^ (-(1 - p)) * Real.Gamma (1 - p))
        = Real.Gamma (1 - p) * (Real.exp (-1 * t) * (t ^ (s - 1) * t ^ (-(1 - p)))) := by
          rw [neg_one_mul]; ring
      _ = Real.Gamma (1 - p) * (Real.exp (-1 * t) * t ^ ((s + p - 1) - 1)) := by rw [hpow]
  change (Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), F u t = _
  rw [setIntegral_congr_fun measurableSet_Ioi hRHS_inner, integral_const_mul,
    OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow zero_lt_one (by linarith : 0 < s + p - 1),
    Real.one_rpow, one_mul]
  ring

theorem integral_rpow_neg_div_one_add {p : ℝ} (hp1 : p < 1) (hp0 : 0 < p) :
    (∫ u in Ioi (0 : ℝ), u ^ (-p) / (1 + u)) = Z p := by
  have heq : EqOn (fun u : ℝ => u ^ (-p) / (1 + u)) (fun u : ℝ => u ^ (-p) * (1 + u) ^ (-1 : ℝ)) (Ioi 0) := by
    intro u _
    dsimp only
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_rpow_neg_mul_one_add_rpow_neg hp1 (by linarith : 1 - p < 1)]
  simp only [add_sub_cancel_left, Real.Gamma_one, div_one, Z, mul_comm]

theorem rpow_neg_eq_integral_inv_add {p Q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hQ : 0 < Q) :
    Q ^ (-p) = (Z p)⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (-p) / (Q + s) := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi (fun s : ℝ => s ^ (-p) / (Q + s)) 0 hQ
  rw [mul_zero, smul_eq_mul] at hsub
  have heq : EqOn (fun u : ℝ => (Q * u) ^ (-p) / (Q + Q * u))
      (fun u : ℝ => Q ^ (-p - 1) * (u ^ (-p) / (1 + u))) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := mem_Ioi.mp hu
    dsimp only
    rw [Real.mul_rpow hQ.le hu'.le, show Q + Q * u = Q * (1 + u) by ring,
      show Q ^ (-p - 1) = Q ^ (-p) * Q⁻¹ by
        rw [sub_eq_add_neg, Real.rpow_add hQ, Real.rpow_neg_one]]
    field_simp [hQ.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_rpow_neg_div_one_add hp1 hp0] at hsub
  have hZ : 0 < Z p := Z_pos hp0 hp1
  have hQpow : Q * Q ^ (-p - 1) = Q ^ (-p) := by
    rw [sub_eq_add_neg, Real.rpow_add hQ, Real.rpow_neg_one]
    field_simp [hQ.ne']
  have hfinal : (Z p)⁻¹ * (Q * (Q ^ (-p - 1) * Z p)) = Q ^ (-p) := by
    calc (Z p)⁻¹ * (Q * (Q ^ (-p - 1) * Z p))
        = ((Z p)⁻¹ * Z p) * (Q * Q ^ (-p - 1)) := by ring
      _ = 1 * Q ^ (-p) := by rw [inv_mul_cancel₀ hZ.ne', hQpow]
      _ = Q ^ (-p) := one_mul _
  have hint_eq : Q * (Q ^ (-p - 1) * Z p) = ∫ s in Ioi (0 : ℝ), s ^ (-p) / (Q + s) := by
    calc Q * (Q ^ (-p - 1) * Z p)
        = Q * (Q⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (-p) / (Q + s)) := by rw [hsub]
      _ = ∫ s in Ioi (0 : ℝ), s ^ (-p) / (Q + s) := by
          rw [← mul_assoc Q Q⁻¹, mul_inv_cancel₀ hQ.ne', one_mul]
  rw [hint_eq] at hfinal
  exact hfinal.symm

lemma integrableOn_exp_neg_mul_rpow_one_sub_exp {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fun s : ℝ => s ^ (-p - 1) * (1 - Real.exp (-r * s))) (Ioi 0) := by
  have h01 : IntegrableOn (fun s : ℝ => s ^ (-p - 1) * (1 - Real.exp (-r * s))) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun s : ℝ => r * s ^ (-p)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -p)).1.const_mul r
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro s hs
      refine ContinuousAt.continuousWithinAt ?_
      exact (Real.continuousAt_rpow_const s (-p - 1) (Or.inl hs.1.ne')).mul
        (continuousAt_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs => ?_)
      have h1 : 1 - Real.exp (-r * s) ≤ r * s := by
        have := Real.add_one_le_exp (-r * s)
        linarith
      have h2 : 0 ≤ 1 - Real.exp (-r * s) := by
        rw [sub_nonneg]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hnn : 0 ≤ s ^ (-p - 1) * (1 - Real.exp (-r * s)) :=
        mul_nonneg (Real.rpow_nonneg hs.1.le _) h2
      rw [Real.norm_of_nonneg hnn]
      have hs_eq : s ^ (-p - 1) * (r * s) = r * s ^ (-p) := by
        calc s ^ (-p - 1) * (r * s)
            = r * (s ^ (-p - 1) * s ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = r * s ^ (-p) := by rw [← Real.rpow_add hs.1]; congr 2; ring
      calc s ^ (-p - 1) * (1 - Real.exp (-r * s))
          ≤ s ^ (-p - 1) * (r * s) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs.1.le _)
        _ = r * s ^ (-p) := hs_eq
  have h1inf : IntegrableOn (fun s : ℝ => s ^ (-p - 1) * (1 - Real.exp (-r * s))) (Ioi 1) := by
    have hdom : IntegrableOn (fun s : ℝ => s ^ (-p - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro s hs
      have hs' : 1 < s := mem_Ioi.mp hs
      refine ContinuousAt.continuousWithinAt ?_
      exact (Real.continuousAt_rpow_const s (-p - 1) (Or.inl (by linarith))).mul
        (continuousAt_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
      have hs' : 1 < s := mem_Ioi.mp hs
      have h2 : 0 ≤ 1 - Real.exp (-r * s) := by
        rw [sub_nonneg]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hnn : 0 ≤ s ^ (-p - 1) * (1 - Real.exp (-r * s)) :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) h2
      rw [Real.norm_of_nonneg hnn]
      calc s ^ (-p - 1) * (1 - Real.exp (-r * s))
          ≤ s ^ (-p - 1) * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-r * s)])
            (Real.rpow_nonneg (by linarith) _)
        _ = s ^ (-p - 1) := mul_one _
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1inf

theorem rpow_eq_integral_one_sub_exp {p y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hy : 0 < y) :
    y ^ p = (p / Real.Gamma (1 - p)) *
      ∫ s in Ioi (0 : ℝ), s ^ (-p - 1) * (1 - Real.exp (-s * y)) := by
  have hG1p : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure ℝ := volume.restrict (Ioc 0 y)
  let F : ℝ → ℝ → ℝ := fun s t => s ^ (-p) * Real.exp (-s * t)
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp [F, Function.uncurry]
    fun_prop
  have hint_prod : Integrable (Function.uncurry F) (μ.prod ν) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => ?_)
      have ht0 : 0 < t := ht.1
      have hbase : IntegrableOn (fun s : ℝ => Real.exp (-t * s) * s ^ ((1 - p) - 1)) (Ioi 0) :=
        OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow ht0 (by linarith : 0 < 1 - p)
      exact hbase.congr_fun
        (fun s _ => by dsimp [F]; rw [show (1 - p : ℝ) - 1 = -p by ring]; ring)
        measurableSet_Ioi
    · have hnorm_eq : EqOn (fun t => ∫ s in Ioi (0 : ℝ), ‖F s t‖)
          (fun t => Real.Gamma (1 - p) * t ^ (p - 1)) (Ioc 0 y) := by
        intro t ht
        have ht0 : 0 < t := ht.1
        have heq_s : EqOn (fun s => ‖F s t‖) (fun s => Real.exp (-t * s) * s ^ ((1 - p) - 1)) (Ioi 0) := by
          intro s hs
          have hs0 : 0 < s := mem_Ioi.mp hs
          dsimp [F]
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.exp_pos _).le),
            show (1 - p : ℝ) - 1 = -p by ring, mul_comm (Real.exp _), show -t * s = -s * t by ring]
        dsimp only
        rw [setIntegral_congr_fun measurableSet_Ioi heq_s,
          OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow ht0 (by linarith : 0 < 1 - p),
          show -(1 - p : ℝ) = p - 1 by ring, mul_comm]
      have hint_t : IntegrableOn (fun t : ℝ => Real.Gamma (1 - p) * t ^ (p - 1)) (Ioc 0 y) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 1)).1.const_mul _
      exact hint_t.congr_fun (fun t ht => (hnorm_eq ht).symm) measurableSet_Ioc
  have hLHS :
      (∫ s in Ioi (0 : ℝ), s ^ (-p - 1) * (1 - Real.exp (-s * y))) =
        ∫ s in Ioi (0 : ℝ), ∫ t in Ioc 0 y, F s t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hftc : (∫ t in (0 : ℝ)..y, s * Real.exp (-s * t)) = 1 - Real.exp (-s * y) := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) y, HasDerivAt (fun x : ℝ => -Real.exp (-s * x)) (s * Real.exp (-s * t)) t := by
        intro t _
        have hd := ((hasDerivAt_id t).const_mul (-s)).exp.neg
        change HasDerivAt (fun x : ℝ => -Real.exp (-s * x)) _ t at hd
        exact hd.congr_deriv (by dsimp; ring)
      have hint : IntervalIntegrable (fun t : ℝ => s * Real.exp (-s * t)) volume 0 y :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 y
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero]
      ring
    rw [intervalIntegral.integral_of_le hy.le] at hftc
    have hmul : s ^ (-p - 1) * (1 - Real.exp (-s * y)) =
        ∫ t in Ioc 0 y, s ^ (-p - 1) * (s * Real.exp (-s * t)) := by
      rw [← hftc, ← integral_const_mul]
    rw [hmul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    dsimp [F]
    have hs_eq : s ^ (-p - 1) * s = s ^ (-p) := by
      calc s ^ (-p - 1) * s = s ^ (-p - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ (-p) := by rw [← Real.rpow_add hs0]; congr 1; ring
    calc s ^ (-p - 1) * (s * Real.exp (-s * t))
        = (s ^ (-p - 1) * s) * Real.exp (-s * t) := by ring
      _ = s ^ (-p) * Real.exp (-s * t) := by rw [hs_eq]
  rw [hLHS]
  calc y ^ p
      = (p / Real.Gamma (1 - p)) * ((y ^ p / p) * Real.Gamma (1 - p)) := by
        field_simp [hG1p.ne', hp0.ne']
    _ = (p / Real.Gamma (1 - p)) *
          ((∫ t in (0 : ℝ)..y, t ^ (p - 1)) * Real.Gamma (1 - p)) := by
        rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)), Real.zero_rpow (by linarith),
          sub_zero, show p - 1 + 1 = p by ring]
    _ = (p / Real.Gamma (1 - p)) * ∫ t in Ioc 0 y, Real.Gamma (1 - p) * t ^ (p - 1) := by
        congr 1
        rw [intervalIntegral.integral_of_le hy.le, ← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => mul_comm _ _
    _ = (p / Real.Gamma (1 - p)) * ∫ t in Ioc 0 y, ∫ s in Ioi (0 : ℝ), F s t := by
        congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have ht0 : 0 < t := ht.1
        have heq_s : EqOn (fun s => F s t) (fun s => Real.exp (-t * s) * s ^ ((1 - p) - 1)) (Ioi 0) := by
          intro s _
          dsimp [F]
          rw [show (1 - p : ℝ) - 1 = -p by ring, mul_comm (Real.exp _), show -t * s = -s * t by ring]
        rw [setIntegral_congr_fun measurableSet_Ioi heq_s,
          OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow ht0 (by linarith : 0 < 1 - p),
          show -(1 - p : ℝ) = p - 1 by ring, mul_comm]
    _ = (p / Real.Gamma (1 - p)) * ∫ s in Ioi (0 : ℝ), ∫ t in Ioc 0 y, F s t := by
        congr 1
        change ∫ t, ∫ s, F s t ∂μ ∂ν = ∫ s, ∫ t, F s t ∂ν ∂μ
        exact (MeasureTheory.integral_integral_swap hint_prod).symm

theorem integral_exp_neg_mul_rpow_neg_three_halves_one_sub_exp {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-t * u))) =
      2 * Real.sqrt Real.pi * (Real.sqrt (r + t) - Real.sqrt r) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure ℝ := volume.restrict (Ioc r (r + t))
  let F : ℝ → ℝ → ℝ := fun u a => u ^ (-(1 / 2 : ℝ)) * Real.exp (-a * u)
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp [F, Function.uncurry]
    fun_prop
  have hint_prod : Integrable (Function.uncurry F) (μ.prod ν) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun a ha => ?_)
      have ha0 : 0 < a := lt_of_lt_of_le hr (le_of_lt ha.1)
      have hbase : IntegrableOn (fun u : ℝ => Real.exp (-a * u) * u ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) :=
        OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow ha0 (by norm_num : (0 : ℝ) < 1 / 2)
      exact hbase.congr_fun
        (fun u _ => by dsimp [F]; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, mul_comm])
        measurableSet_Ioi
    · have hnorm_eq : EqOn (fun a => ∫ u in Ioi (0 : ℝ), ‖F u a‖)
          (fun a => Real.sqrt Real.pi * a ^ (-(1 / 2 : ℝ))) (Ioc r (r + t)) := by
        intro a ha
        have ha0 : 0 < a := lt_of_lt_of_le hr (le_of_lt ha.1)
        have heq_u : EqOn (fun u => ‖F u a‖) (fun u => Real.exp (-a * u) * u ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) := by
          intro u hu
          have hu0 : 0 < u := mem_Ioi.mp hu
          dsimp [F]
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le),
            show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, mul_comm]
        dsimp only
        rw [setIntegral_congr_fun measurableSet_Ioi heq_u,
          OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow ha0 (by norm_num : (0 : ℝ) < 1 / 2),
          Real.Gamma_one_half_eq, mul_comm]
      have hcont : ContinuousOn (fun a : ℝ => Real.sqrt Real.pi * a ^ (-(1 / 2 : ℝ))) (Icc r (r + t)) := by
        intro a ha
        refine ContinuousAt.continuousWithinAt ?_
        exact continuousAt_const.mul (Real.continuousAt_rpow_const a _ (Or.inl (lt_of_lt_of_le hr ha.1).ne'))
      have hint_a : IntegrableOn (fun a : ℝ => Real.sqrt Real.pi * a ^ (-(1 / 2 : ℝ))) (Ioc r (r + t)) :=
        hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      exact hint_a.congr_fun (fun a ha => (hnorm_eq ha).symm) measurableSet_Ioc
  have hLHS :
      (∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-t * u))) =
        ∫ u in Ioi (0 : ℝ), ∫ a in Ioc r (r + t), F u a := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hftc : (∫ a in Ioc r (r + t), u * Real.exp (-a * u)) = Real.exp (-r * u) * (1 - Real.exp (-t * u)) := by
      have hderiv : ∀ a ∈ uIcc r (r + t), HasDerivAt (fun x : ℝ => -Real.exp (-x * u)) (u * Real.exp (-a * u)) a := by
        intro a _
        have hd := ((hasDerivAt_id a).neg.mul_const u).exp.neg
        change HasDerivAt (fun x : ℝ => -Real.exp (-x * u)) _ a at hd
        exact hd.congr_deriv (by dsimp; ring)
      have hint : IntervalIntegrable (fun a : ℝ => u * Real.exp (-a * u)) volume r (r + t) :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        show -(r + t) * u = -r * u + -t * u by ring, Real.exp_add]
      ring
    have hmul : Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-t * u)) =
        ∫ a in Ioc r (r + t), u ^ (-(3 / 2 : ℝ)) * (u * Real.exp (-a * u)) := by
      calc Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-t * u))
          = u ^ (-(3 / 2 : ℝ)) * (Real.exp (-r * u) * (1 - Real.exp (-t * u))) := by ring
        _ = u ^ (-(3 / 2 : ℝ)) * ∫ a in Ioc r (r + t), u * Real.exp (-a * u) := by rw [hftc]
        _ = ∫ a in Ioc r (r + t), u ^ (-(3 / 2 : ℝ)) * (u * Real.exp (-a * u)) := by
          rw [← integral_const_mul]
    rw [hmul]
    refine setIntegral_congr_fun measurableSet_Ioc fun a _ => ?_
    dsimp [F]
    have hu_eq : u ^ (-(3 / 2 : ℝ)) * u = u ^ (-(1 / 2 : ℝ)) := by
      calc u ^ (-(3 / 2 : ℝ)) * u = u ^ (-(3 / 2 : ℝ)) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hu0]; congr 1; ring
    calc u ^ (-(3 / 2 : ℝ)) * (u * Real.exp (-a * u))
        = (u ^ (-(3 / 2 : ℝ)) * u) * Real.exp (-a * u) := by ring
      _ = u ^ (-(1 / 2 : ℝ)) * Real.exp (-a * u) := by rw [hu_eq]
  rw [hLHS]
  change ∫ u, ∫ a, F u a ∂ν ∂μ = _
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have hRHS_inner : EqOn (fun a => ∫ u in Ioi (0 : ℝ), F u a)
      (fun a => Real.sqrt Real.pi * a ^ (-(1 / 2 : ℝ))) (Ioc r (r + t)) := by
    intro a ha
    have ha0 : 0 < a := lt_of_lt_of_le hr (le_of_lt ha.1)
    have heq_u : EqOn (fun u => F u a) (fun u => Real.exp (-a * u) * u ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) := by
      intro u _
      dsimp [F]; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, mul_comm]
    dsimp only
    rw [setIntegral_congr_fun measurableSet_Ioi heq_u,
      OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow ha0 (by norm_num : (0 : ℝ) < 1 / 2),
      Real.Gamma_one_half_eq, mul_comm]
  change ∫ a in Ioc r (r + t), ∫ u in Ioi (0 : ℝ), F u a = _
  rw [setIntegral_congr_fun measurableSet_Ioc hRHS_inner, integral_const_mul,
    ← intervalIntegral.integral_of_le (by linarith),
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hpow1 : (r + t) ^ (-(1 / 2 : ℝ) + 1) = Real.sqrt (r + t) := by
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.sqrt_eq_rpow]
  have hpow2 : r ^ (-(1 / 2 : ℝ) + 1) = Real.sqrt r := by
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.sqrt_eq_rpow]
  rw [hpow1, hpow2]
  norm_num
  ring

/-! ### Check Module 2: Cauchy kernel integral & Anderson representation -/

lemma integrable_inv_quad_mul_quad (a : ℝ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    Integrable (fun v : ℝ => (((v + a) ^ 2 + β ^ 2) * (v ^ 2 + γ ^ 2))⁻¹) := by
  have hbase : Integrable (fun v : ℝ => (1 + (v / γ) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hγ.ne'
  have hdom : Integrable (fun v : ℝ => (β⁻¹ ^ 2 * γ⁻¹ ^ 2) * (1 + (v / γ) ^ 2)⁻¹) :=
    hbase.const_mul _
  refine Integrable.mono' hdom ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.inv₀ ?_ ?_
    · fun_prop
    · intro v
      have h1 : 0 < (v + a) ^ 2 + β ^ 2 := by positivity
      have h2 : 0 < v ^ 2 + γ ^ 2 := by positivity
      exact mul_ne_zero h1.ne' h2.ne'
  · refine ae_of_all _ fun v => ?_
    have hpos1 : 0 < (v + a) ^ 2 + β ^ 2 := by positivity
    have hpos2 : 0 < v ^ 2 + γ ^ 2 := by positivity
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hpos1.le hpos2.le))]
    have hdom_eq : (β⁻¹ ^ 2 * γ⁻¹ ^ 2) * (1 + (v / γ) ^ 2)⁻¹ = β⁻¹ ^ 2 * (v ^ 2 + γ ^ 2)⁻¹ := by
      have hden1 : 1 + (v / γ) ^ 2 ≠ 0 := by positivity
      field_simp [hβ.ne', hγ.ne', hpos2.ne', hden1]
      ring
    rw [hdom_eq, mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hpos2.le)
    rw [inv_pow]
    exact inv_anti₀ (sq_pos_of_pos hβ) (by nlinarith [sq_nonneg (v + a)])

lemma tendsto_inv_quad_ratio_atTop (a β γ : ℝ) :
    Tendsto (fun v : ℝ => ((v + a) ^ 2 + β ^ 2) / (v ^ 2 + γ ^ 2)) atTop (𝓝 1) := by
  have htop : ∀ᶠ v : ℝ in atTop,
      ((v + a) ^ 2 + β ^ 2) / (v ^ 2 + γ ^ 2) =
        ((1 + a * v⁻¹) ^ 2 + (β * v⁻¹) ^ 2) / (1 + (γ * v⁻¹) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    have hv2 : v ^ 2 + γ ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + (γ * v⁻¹) ^ 2 ≠ 0 := by positivity
    field_simp [hv.ne', hv2, hd2]
  refine Tendsto.congr' (htop.mono fun _ h => h.symm) ?_
  have ht1 : Tendsto (fun v : ℝ => (1 + a * v⁻¹) ^ 2 + (β * v⁻¹) ^ 2) atTop
      (𝓝 ((1 + a * 0) ^ 2 + (β * 0) ^ 2)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).pow 2).add
      ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).pow 2)
  have ht2 : Tendsto (fun v : ℝ => 1 + (γ * v⁻¹) ^ 2) atTop (𝓝 (1 + (γ * 0) ^ 2)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).pow 2)
  have hdiv := ht1.div ht2 (by norm_num)
  dsimp only [Pi.div_def] at hdiv
  simpa using hdiv

lemma tendsto_inv_quad_ratio_atBot (a β γ : ℝ) :
    Tendsto (fun v : ℝ => ((v + a) ^ 2 + β ^ 2) / (v ^ 2 + γ ^ 2)) atBot (𝓝 1) := by
  have hbot : ∀ᶠ v : ℝ in atBot,
      ((v + a) ^ 2 + β ^ 2) / (v ^ 2 + γ ^ 2) =
        ((1 + a * v⁻¹) ^ 2 + (β * v⁻¹) ^ 2) / (1 + (γ * v⁻¹) ^ 2) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with v hv
    have hv2 : v ^ 2 + γ ^ 2 ≠ 0 := by nlinarith [sq_pos_of_neg hv, sq_nonneg γ]
    have hd2 : 1 + (γ * v⁻¹) ^ 2 ≠ 0 := by positivity
    field_simp [hv.ne, hv2, hd2]
  refine Tendsto.congr' (hbot.mono fun _ h => h.symm) ?_
  have ht1 : Tendsto (fun v : ℝ => (1 + a * v⁻¹) ^ 2 + (β * v⁻¹) ^ 2) atBot
      (𝓝 ((1 + a * 0) ^ 2 + (β * 0) ^ 2)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atBot_zero)).pow 2).add
      ((tendsto_const_nhds.mul tendsto_inv_atBot_zero).pow 2)
  have ht2 : Tendsto (fun v : ℝ => 1 + (γ * v⁻¹) ^ 2) atBot (𝓝 (1 + (γ * 0) ^ 2)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_inv_atBot_zero).pow 2)
  have hdiv := ht1.div ht2 (by norm_num)
  dsimp only [Pi.div_def] at hdiv
  simpa using hdiv

theorem integral_cauchy_kernel (a : ℝ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (∫ v : ℝ, (((v + a) ^ 2 + β ^ 2) * (v ^ 2 + γ ^ 2))⁻¹) =
      Real.pi * (β + γ) / (β * γ * (a ^ 2 + (β + γ) ^ 2)) := by
  have hint := integrable_inv_quad_mul_quad a hβ hγ
  by_cases hdeg : a = 0 ∧ β = γ
  · rcases hdeg with ⟨rfl, rfl⟩
    let F : ℝ → ℝ := fun v => (v / (v ^ 2 + β ^ 2) + Real.arctan (v / β) / β) / (2 * β ^ 2)
    have hderiv : ∀ v : ℝ, HasDerivAt F (((v ^ 2 + β ^ 2) * (v ^ 2 + β ^ 2))⁻¹) v := by
      intro v
      have hden : v ^ 2 + β ^ 2 ≠ 0 := by positivity
      have hd_den : HasDerivAt (fun x : ℝ => x ^ 2 + β ^ 2) (2 * v) v := by
        simpa using ((hasDerivAt_id v).pow 2).add_const (β ^ 2)
      have hd1 : HasDerivAt (fun x : ℝ => x / (x ^ 2 + β ^ 2))
          ((1 * (v ^ 2 + β ^ 2) - v * (2 * v)) / (v ^ 2 + β ^ 2) ^ 2) v :=
        (hasDerivAt_id v).div hd_den hden
      have hd2 : HasDerivAt (fun x : ℝ => Real.arctan (x / β) / β)
          ((1 / (1 + (v / β) ^ 2) * (1 / β)) / β) v := by
        have hlin : HasDerivAt (fun x : ℝ => x / β) (1 / β) v := by
          simpa using (hasDerivAt_id v).div_const β
        exact ((Real.hasDerivAt_arctan (v / β)).comp v hlin).div_const β
      have hsum := (hd1.add hd2).div_const (2 * β ^ 2)
      change HasDerivAt F _ v at hsum
      refine hsum.congr_deriv ?_
      have hden2 : 1 + (v / β) ^ 2 ≠ 0 := by positivity
      field_simp [hβ.ne', hden, hden2]
      ring
    have hzero_top : Tendsto (fun v : ℝ => v / (v ^ 2 + β ^ 2)) atTop (𝓝 0) := by
      have h1 : ∀ᶠ v : ℝ in atTop, v / (v ^ 2 + β ^ 2) = v⁻¹ / (1 + (β * v⁻¹) ^ 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
        have hv2 : v ^ 2 + β ^ 2 ≠ 0 := by positivity
        have hd2 : 1 + (β * v⁻¹) ^ 2 ≠ 0 := by positivity
        field_simp [hv.ne', hv2, hd2]
      refine Tendsto.congr' (h1.mono fun _ h => h.symm) ?_
      have ht : Tendsto (fun v : ℝ => v⁻¹ / (1 + (β * v⁻¹) ^ 2)) atTop (𝓝 (0 / (1 + (β * 0) ^ 2))) :=
        tendsto_inv_atTop_zero.div (tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).pow 2)) (by norm_num)
      simpa using ht
    have hzero_bot : Tendsto (fun v : ℝ => v / (v ^ 2 + β ^ 2)) atBot (𝓝 0) := by
      have h1 : ∀ᶠ v : ℝ in atBot, v / (v ^ 2 + β ^ 2) = v⁻¹ / (1 + (β * v⁻¹) ^ 2) := by
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with v hv
        have hv2 : v ^ 2 + β ^ 2 ≠ 0 := by nlinarith [sq_pos_of_neg hv, sq_nonneg β]
        have hd2 : 1 + (β * v⁻¹) ^ 2 ≠ 0 := by positivity
        field_simp [hv.ne, hv2, hd2]
      refine Tendsto.congr' (h1.mono fun _ h => h.symm) ?_
      have ht : Tendsto (fun v : ℝ => v⁻¹ / (1 + (β * v⁻¹) ^ 2)) atBot (𝓝 (0 / (1 + (β * 0) ^ 2))) :=
        tendsto_inv_atBot_zero.div (tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_inv_atBot_zero).pow 2)) (by norm_num)
      simpa using ht
    have harctan_top : Tendsto (fun v : ℝ => Real.arctan (v / β)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hβ)
    have harctan_bot : Tendsto (fun v : ℝ => Real.arctan (v / β)) atBot (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const hβ)
    have hF_top : Tendsto F atTop (𝓝 ((0 + (Real.pi / 2) / β) / (2 * β ^ 2))) :=
      (hzero_top.add (harctan_top.div_const β)).div_const (2 * β ^ 2)
    have hF_bot : Tendsto F atBot (𝓝 ((0 + (-(Real.pi / 2)) / β) / (2 * β ^ 2))) :=
      (hzero_bot.add (harctan_bot.div_const β)).div_const (2 * β ^ 2)
    have hint' : Integrable (fun v : ℝ => ((v ^ 2 + β ^ 2) * (v ^ 2 + β ^ 2))⁻¹) := by
      simpa using hint
    rw [show (∫ v : ℝ, (((v + 0) ^ 2 + β ^ 2) * (v ^ 2 + β ^ 2))⁻¹) =
        ∫ v : ℝ, ((v ^ 2 + β ^ 2) * (v ^ 2 + β ^ 2))⁻¹ by simp]
    rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint' hF_bot hF_top]
    simp only [zero_add]
    field_simp [hβ.ne']
    ring
  · have hdiff : a ^ 2 + (β - γ) ^ 2 ≠ 0 := by
      intro h0
      apply hdeg
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg (β - γ)]
      have hbg : β - γ = 0 := by nlinarith [sq_nonneg a, sq_nonneg (β - γ)]
      exact ⟨ha0, sub_eq_zero.mp hbg⟩
    let Δ : ℝ := (a ^ 2 + β ^ 2 - γ ^ 2) ^ 2 + 4 * a ^ 2 * γ ^ 2
    have hΔ_eq : Δ = (a ^ 2 + (β + γ) ^ 2) * (a ^ 2 + (β - γ) ^ 2) := by
      dsimp [Δ]; ring
    have hΔ_pos : 0 < Δ := by
      rw [hΔ_eq]
      exact mul_pos (by positivity) (lt_of_le_of_ne (by positivity) (Ne.symm hdiff))
    let A : ℝ := 2 * a / Δ
    let B₁ : ℝ := (a ^ 2 - β ^ 2 + γ ^ 2) / Δ
    let B₂ : ℝ := (a ^ 2 + β ^ 2 - γ ^ 2) / Δ
    let F : ℝ → ℝ := fun v =>
      (A / 2) * Real.log (((v + a) ^ 2 + β ^ 2) / (v ^ 2 + γ ^ 2)) +
      (B₁ / β) * Real.arctan ((v + a) / β) +
      (B₂ / γ) * Real.arctan (v / γ)
    have hderiv : ∀ v : ℝ, HasDerivAt F ((((v + a) ^ 2 + β ^ 2) * (v ^ 2 + γ ^ 2))⁻¹) v := by
      intro v
      have hnum_pos : 0 < (v + a) ^ 2 + β ^ 2 := by positivity
      have hden_pos : 0 < v ^ 2 + γ ^ 2 := by positivity
      have hr_ne : ((v + a) ^ 2 + β ^ 2) / (v ^ 2 + γ ^ 2) ≠ 0 := (div_pos hnum_pos hden_pos).ne'
      have hd_num : HasDerivAt (fun x : ℝ => (x + a) ^ 2 + β ^ 2) (2 * (v + a)) v := by
        simpa using (((hasDerivAt_id v).add_const a).pow 2).add_const (β ^ 2)
      have hd_den : HasDerivAt (fun x : ℝ => x ^ 2 + γ ^ 2) (2 * v) v := by
        simpa using ((hasDerivAt_id v).pow 2).add_const (γ ^ 2)
      have hd_log : HasDerivAt (fun x : ℝ => Real.log (((x + a) ^ 2 + β ^ 2) / (x ^ 2 + γ ^ 2)))
          ((2 * (v + a) * (v ^ 2 + γ ^ 2) - ((v + a) ^ 2 + β ^ 2) * (2 * v)) / (v ^ 2 + γ ^ 2) ^ 2 /
            (((v + a) ^ 2 + β ^ 2) / (v ^ 2 + γ ^ 2))) v :=
        (hd_num.div hd_den hden_pos.ne').log hr_ne
      have hd_at1 : HasDerivAt (fun x : ℝ => Real.arctan ((x + a) / β))
          (1 / (1 + ((v + a) / β) ^ 2) * (1 / β)) v := by
        have hlin : HasDerivAt (fun x : ℝ => (x + a) / β) (1 / β) v := by
          simpa using ((hasDerivAt_id v).add_const a).div_const β
        exact (Real.hasDerivAt_arctan ((v + a) / β)).comp v hlin
      have hd_at2 : HasDerivAt (fun x : ℝ => Real.arctan (x / γ))
          (1 / (1 + (v / γ) ^ 2) * (1 / γ)) v := by
        have hlin : HasDerivAt (fun x : ℝ => x / γ) (1 / γ) v := by
          simpa using (hasDerivAt_id v).div_const γ
        exact (Real.hasDerivAt_arctan (v / γ)).comp v hlin
      have htot := ((hd_log.const_mul (A / 2)).add (hd_at1.const_mul (B₁ / β))).add (hd_at2.const_mul (B₂ / γ))
      change HasDerivAt F _ v at htot
      refine htot.congr_deriv ?_
      dsimp [A, B₁, B₂]
      rw [hΔ_eq]
      have hden1 : 1 + ((v + a) / β) ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (v / γ) ^ 2 ≠ 0 := by positivity
      field_simp [hβ.ne', hγ.ne', hnum_pos.ne', hden_pos.ne', hden1, hden2, hdiff, (show a ^ 2 + (β + γ) ^ 2 ≠ 0 by positivity)]
      ring
    have harctan1_top : Tendsto (fun v : ℝ => Real.arctan ((v + a) / β)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (((tendsto_id.atTop_add (tendsto_const_nhds : Tendsto (fun _ => a) atTop (𝓝 a)))).atTop_div_const hβ)
    have harctan1_bot : Tendsto (fun v : ℝ => Real.arctan ((v + a) / β)) atBot (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (((tendsto_id.atBot_add (tendsto_const_nhds : Tendsto (fun _ => a) atBot (𝓝 a)))).atBot_div_const hβ)
    have harctan2_top : Tendsto (fun v : ℝ => Real.arctan (v / γ)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hγ)
    have harctan2_bot : Tendsto (fun v : ℝ => Real.arctan (v / γ)) atBot (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const hγ)
    have hlog_top : Tendsto (fun v : ℝ => Real.log (((v + a) ^ 2 + β ^ 2) / (v ^ 2 + γ ^ 2))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_inv_quad_ratio_atTop a β γ)
    have hlog_bot : Tendsto (fun v : ℝ => Real.log (((v + a) ^ 2 + β ^ 2) / (v ^ 2 + γ ^ 2))) atBot (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_inv_quad_ratio_atBot a β γ)
    have hF_top : Tendsto F atTop
        (𝓝 ((A / 2) * 0 + (B₁ / β) * (Real.pi / 2) + (B₂ / γ) * (Real.pi / 2))) :=
      ((hlog_top.const_mul (A / 2)).add (harctan1_top.const_mul (B₁ / β))).add (harctan2_top.const_mul (B₂ / γ))
    have hF_bot : Tendsto F atBot
        (𝓝 ((A / 2) * 0 + (B₁ / β) * (-(Real.pi / 2)) + (B₂ / γ) * (-(Real.pi / 2)))) :=
      ((hlog_bot.const_mul (A / 2)).add (harctan1_bot.const_mul (B₁ / β))).add (harctan2_bot.const_mul (B₂ / γ))
    rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hF_bot hF_top]
    dsimp [B₁, B₂]
    rw [hΔ_eq]
    field_simp [hβ.ne', hγ.ne', hdiff, (show a ^ 2 + (β + γ) ^ 2 ≠ 0 by positivity)]
    ring

/-! ### Module 2B: Anderson representation on a single site -/

noncomputable def chi (u : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 + u))

noncomputable def fU (p u : ℝ) : ℝ := (Z p)⁻¹ * u ^ (-p) / (1 + u)

lemma chi_pos {u : ℝ} (hu : 0 ≤ u) : 0 < chi u := by
  unfold chi; positivity

lemma chi_lt_one {u : ℝ} (hu : 0 < u) : chi u < 1 := by
  unfold chi
  have hsq : 1 < Real.sqrt (1 + u) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  rw [div_lt_one (by linarith)]
  linarith

lemma chi_le_one {u : ℝ} (hu : 0 ≤ u) : chi u ≤ 1 := by
  rcases eq_or_lt_of_le hu with rfl | hu'
  · norm_num [chi]
  · exact (chi_lt_one hu').le

lemma chi_mul_eq {u : ℝ} (hu : 0 < u) :
    u * chi u = 2 * (Real.sqrt (1 + u) - 1) := by
  unfold chi
  have hpos : 0 < 1 + Real.sqrt (1 + u) := by positivity
  have hsq : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  rw [show u * (2 / (1 + Real.sqrt (1 + u))) = (u * 2) / (1 + Real.sqrt (1 + u)) by ring,
    div_eq_iff hpos.ne']
  nlinarith

lemma rpow_neg_le_rpow_neg {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 ≤ p) :
    b ^ (-p) ≤ a ^ (-p) := by
  rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha p) (Real.rpow_le_rpow ha.le hab hp)

lemma integrableOn_fU {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fU p) (Ioi 0) := by
  have hbase : IntegrableOn (fun u : ℝ => (Z p)⁻¹ * (u ^ (-p) * (1 + u) ^ (-1 : ℝ))) (Ioi 0) :=
    (integrableOn_rpow_neg_mul_one_add_rpow_neg hp1 (by linarith : 1 - p < 1)).const_mul (Z p)⁻¹
  refine hbase.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp [fU]
  rw [Real.rpow_neg_one]
  ring

theorem integral_fU {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∫ u in Ioi (0 : ℝ), fU p u) = 1 := by
  have heq : EqOn (fU p) (fun u : ℝ => (Z p)⁻¹ * (u ^ (-p) / (1 + u))) (Ioi 0) := by
    intro u _; dsimp [fU]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_rpow_neg_div_one_add hp1 hp0, inv_mul_cancel₀ (Z_pos hp0 hp1).ne']

lemma integrableOn_rpow_neg_div_add {p Q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hQ : 0 < Q) :
    IntegrableOn (fun s : ℝ => s ^ (-p) / (Q + s)) (Ioi 0) := by
  have h0 : IntegrableOn (fun u : ℝ => u ^ (-p) * (1 + u) ^ (-1 : ℝ)) (Ioi 0) :=
    integrableOn_rpow_neg_mul_one_add_rpow_neg hp1 (by linarith : 1 - p < 1)
  have hscaled : IntegrableOn (fun u : ℝ => (Q ^ (-p - 1)) * (u ^ (-p) * (1 + u) ^ (-1 : ℝ))) (Ioi 0) :=
    h0.const_mul _
  have hcongr : IntegrableOn (fun u : ℝ => (Q * u) ^ (-p) / (Q + Q * u)) (Ioi 0) := by
    refine hscaled.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu0 : 0 < u := mem_Ioi.mp hu
    dsimp only
    rw [Real.rpow_neg_one, Real.mul_rpow hQ.le hu0.le, show Q + Q * u = Q * (1 + u) by ring,
      show Q ^ (-p - 1) = Q ^ (-p) * Q⁻¹ by
        rw [sub_eq_add_neg, Real.rpow_add hQ, Real.rpow_neg_one]]
    field_simp [hQ.ne']
  have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun s : ℝ => s ^ (-p) / (Q + s)) 0 hQ).mp
  rw [mul_zero] at hcomp
  exact hcomp hcongr

lemma integrableOn_g_s {p a ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) :
    let γ : ℝ := 1 / Real.sqrt 2
    let β : ℝ → ℝ := fun s => Real.sqrt (ε ^ 2 / 2 + s)
    IntegrableOn (fun s : ℝ => s ^ (-p) * ((β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2)))) (Ioi 0) := by
  intro γ β
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hβ_pos : ∀ s : ℝ, 0 ≤ s → 0 < β s := fun s hs => by
    dsimp [β]; exact Real.sqrt_pos.mpr (by positivity)
  have hβ_sq : ∀ s : ℝ, 0 ≤ s → β s ^ 2 = ε ^ 2 / 2 + s := fun s hs => by
    dsimp [β]; exact Real.sq_sqrt (by positivity)
  have h01 : IntegrableOn (fun s : ℝ => s ^ (-p) * ((β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2)))) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun s : ℝ => (2 / ε) * s ^ (-p)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -p)).1.const_mul (2 / ε)
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro s hs
      have hβc : ContinuousAt β s :=
        (continuous_const.add continuous_id : Continuous (fun t => ε ^ 2 / 2 + t)).sqrt.continuousAt
      have hpowc : ContinuousAt (fun t : ℝ => t ^ (-p)) s := Real.continuousAt_rpow_const s (-p) (Or.inl hs.1.ne')
      have hβne : β s ≠ 0 := (hβ_pos s hs.1.le).ne'
      have hden : β s * (a ^ 2 + (β s + γ) ^ 2) ≠ 0 := by positivity
      exact (hpowc.mul ((hβc.add continuousAt_const).div (hβc.mul (continuousAt_const.add ((hβc.add continuousAt_const).pow 2))) hden)).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs => ?_)
      have hs0 : 0 < s := hs.1
      have hβs := hβ_pos s hs0.le
      have hnn : 0 ≤ s ^ (-p) * ((β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2))) := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hβ_ge : ε / Real.sqrt 2 ≤ β s := by
        dsimp [β]
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have h1 : (β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2)) ≤ (β s + γ) / (β s * (β s + γ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg a]) hβs.le)
      have h2 : (β s + γ) / (β s * (β s + γ) ^ 2) = (β s * (β s + γ))⁻¹ := by
        have hsum : β s + γ ≠ 0 := by positivity
        field_simp [hβs.ne', hsum]
      have h3 : (β s * (β s + γ))⁻¹ ≤ ((ε / Real.sqrt 2) * γ)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (mul_le_mul hβ_ge (by linarith [hβs.le]) hγ.le (by positivity))
      have h4 : ((ε / Real.sqrt 2) * γ)⁻¹ = 2 / ε := by
        dsimp [γ]
        have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hε.ne']
        nlinarith [hsq2]
      have hfrac : (β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2)) ≤ 2 / ε := by linarith
      calc s ^ (-p) * ((β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2)))
          ≤ s ^ (-p) * (2 / ε) := mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg hs0.le _)
        _ = (2 / ε) * s ^ (-p) := mul_comm _ _
  have h1inf : IntegrableOn (fun s : ℝ => s ^ (-p) * ((β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2)))) (Ioi 1) := by
    have hdom : IntegrableOn (fun s : ℝ => (1 + ε⁻¹) * s ^ (-p - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (1 + ε⁻¹)
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro s hs
      have hs1 : 1 < s := mem_Ioi.mp hs
      have hβc : ContinuousAt β s :=
        (continuous_const.add continuous_id : Continuous (fun t => ε ^ 2 / 2 + t)).sqrt.continuousAt
      have hpowc : ContinuousAt (fun t : ℝ => t ^ (-p)) s := Real.continuousAt_rpow_const s (-p) (Or.inl (by linarith))
      have hβne : β s ≠ 0 := (hβ_pos s (by linarith)).ne'
      have hden : β s * (a ^ 2 + (β s + γ) ^ 2) ≠ 0 := by positivity
      exact (hpowc.mul ((hβc.add continuousAt_const).div (hβc.mul (continuousAt_const.add ((hβc.add continuousAt_const).pow 2))) hden)).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
      have hs1 : 1 < s := mem_Ioi.mp hs
      have hs0 : 0 < s := by linarith
      have hβs := hβ_pos s hs0.le
      have hnn : 0 ≤ s ^ (-p) * ((β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2))) := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hβ_ge : ε / Real.sqrt 2 ≤ β s := by
        dsimp [β]
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hγ_le : γ ≤ ε⁻¹ * β s := by
        have h1 : γ = ε⁻¹ * (ε / Real.sqrt 2) := by dsimp [γ]; field_simp [hε.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left hβ_ge (by positivity)
      have hnum : β s + γ ≤ (1 + ε⁻¹) * β s := by linarith
      have hden : s ≤ a ^ 2 + (β s + γ) ^ 2 := by
        have hβ2 : s ≤ β s ^ 2 := by rw [hβ_sq s hs0.le]; linarith [sq_nonneg ε]
        have hsum2 : β s ^ 2 ≤ (β s + γ) ^ 2 := pow_le_pow_left₀ hβs.le (le_add_of_nonneg_right hγ.le) 2
        linarith [sq_nonneg a]
      have h1 : (β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2)) ≤ ((1 + ε⁻¹) * β s) / (β s * s) :=
        div_le_div₀ (by positivity) hnum (mul_pos hβs hs0) (mul_le_mul_of_nonneg_left hden hβs.le)
      have h2 : ((1 + ε⁻¹) * β s) / (β s * s) = (1 + ε⁻¹) * s⁻¹ := by
        field_simp [hβs.ne', hs0.ne']
      have hfrac : (β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2)) ≤ (1 + ε⁻¹) * s⁻¹ := h1.trans_eq h2
      have hpow : s ^ (-p) * s⁻¹ = s ^ (-p - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hs0, sub_eq_add_neg]
      calc s ^ (-p) * ((β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2)))
          ≤ s ^ (-p) * ((1 + ε⁻¹) * s⁻¹) := mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg hs0.le _)
        _ = (1 + ε⁻¹) * (s ^ (-p) * s⁻¹) := by ring
        _ = (1 + ε⁻¹) * s ^ (-p - 1) := by rw [hpow]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1inf

theorem anderson_common_rep {p a ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) :
    let w : ℝ := (a ^ 2 + (1 + ε) ^ 2 / 2)⁻¹
    let x : ℝ := (1 + ε)⁻¹
    let R : ℝ := 2 / (w * (1 + ε) ^ 2)
    let μ := ProbabilityTheory.cauchyMeasure 0 (Real.toNNReal (1 / Real.sqrt 2))
    (∫ v : ℝ, (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p ∂μ) =
      (ε * w) ^ p * ∫ u in Ioi (0 : ℝ), fU p u * (1 - x * chi (R * u)) ^ (-p) := by
  intro w x R μ
  have hw : 0 < w := by dsimp [w]; positivity
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by dsimp [x]; rw [inv_lt_one_iff₀]; right; linarith
  have hR_ge : 1 ≤ R := by
    dsimp [R, w]
    rw [one_le_div (by positivity), inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg a]
  have hR : 0 < R := by linarith
  have hZ : 0 < Z p := Z_pos hp0 hp1
  let γ : ℝ := 1 / Real.sqrt 2
  have hγ : 0 < γ := by positivity
  let g : ℝ≥0 := Real.toNNReal γ
  have hg_coe : (g : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  have hg_ne : g ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hg_coe
    exact hγ.ne' hg_coe.symm
  let β : ℝ → ℝ := fun s => Real.sqrt (ε ^ 2 / 2 + s)
  have hβ_pos : ∀ s : ℝ, 0 ≤ s → 0 < β s := fun s hs => by
    dsimp [β]; exact Real.sqrt_pos.mpr (by positivity)
  have hβ_sq : ∀ s : ℝ, 0 ≤ s → β s ^ 2 = ε ^ 2 / 2 + s := fun s hs => by
    dsimp [β]; exact Real.sq_sqrt (by positivity)
  let F : ℝ → ℝ → ℝ := fun v s =>
    s ^ (-p) / (((v + a) ^ 2 + β s ^ 2) * (v ^ 2 + γ ^ 2))
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp [F, Function.uncurry, β]
    fun_prop
  have hdom_base : Integrable (fun v : ℝ => (1 + (v / γ) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hγ.ne'
  have hint_prod : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    constructor
    · refine ae_of_all _ fun v => ?_
      have hQ : 0 < (v + a) ^ 2 + ε ^ 2 / 2 := by positivity
      have hbase : IntegrableOn (fun s : ℝ => (v ^ 2 + γ ^ 2)⁻¹ * (s ^ (-p) / (((v + a) ^ 2 + ε ^ 2 / 2) + s))) (Ioi 0) :=
        (integrableOn_rpow_neg_div_add hp0 hp1 hQ).const_mul (v ^ 2 + γ ^ 2)⁻¹
      refine hbase.congr_fun (fun s hs => ?_) measurableSet_Ioi
      have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
      dsimp [F]
      have h1 : (v + a) ^ 2 + β s ^ 2 ≠ 0 := by positivity
      have h2 : v ^ 2 + γ ^ 2 ≠ 0 := by positivity
      rw [hβ_sq s hs0]
      have h1' : (v + a) ^ 2 + (ε ^ 2 / 2 + s) ≠ 0 := by positivity
      field_simp [h1', h2]
      ring
    · have hnorm_eq : ∀ v : ℝ,
          (∫ s in Ioi (0 : ℝ), ‖F v s‖) =
            (v ^ 2 + γ ^ 2)⁻¹ * Z p * ((v + a) ^ 2 + ε ^ 2 / 2) ^ (-p) := by
        intro v
        have hQ : 0 < (v + a) ^ 2 + ε ^ 2 / 2 := by positivity
        have heq_s : EqOn (fun s => ‖F v s‖)
            (fun s => (v ^ 2 + γ ^ 2)⁻¹ * (s ^ (-p) / (((v + a) ^ 2 + ε ^ 2 / 2) + s))) (Ioi 0) := by
          intro s hs
          have hs0 : 0 < s := mem_Ioi.mp hs
          dsimp [F]
          have hden1 : 0 < (v + a) ^ 2 + β s ^ 2 := by positivity
          have hden2 : 0 < v ^ 2 + γ ^ 2 := by positivity
          rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg hs0.le _) (mul_nonneg hden1.le hden2.le)),
            hβ_sq s hs0.le, div_eq_mul_inv, mul_inv]
          ring
        rw [setIntegral_congr_fun measurableSet_Ioi heq_s, integral_const_mul]
        have hrpow := rpow_neg_eq_integral_inv_add hp0 hp1 hQ
        have hZint : Z p * ((v + a) ^ 2 + ε ^ 2 / 2) ^ (-p) =
            ∫ s in Ioi (0 : ℝ), s ^ (-p) / (((v + a) ^ 2 + ε ^ 2 / 2) + s) := by
          rw [hrpow, ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
        rw [← hZint]
        ring
      have hdom : Integrable (fun v : ℝ => (Z p * (ε ^ 2 / 2) ^ (-p) * γ⁻¹ ^ 2) * (1 + (v / γ) ^ 2)⁻¹) :=
        hdom_base.const_mul _
      have hint_rhs : Integrable (fun v : ℝ => (v ^ 2 + γ ^ 2)⁻¹ * Z p * ((v + a) ^ 2 + ε ^ 2 / 2) ^ (-p)) := by
        refine Integrable.mono' hdom ?_ ?_
        · refine Continuous.aestronglyMeasurable ?_
          refine (Continuous.inv₀ (by fun_prop) (fun v => by positivity)).mul continuous_const |>.mul ?_
          refine Continuous.rpow (by fun_prop) continuous_const (fun v => Or.inl (by positivity))
        · refine ae_of_all _ fun v => ?_
          have hpos2 : 0 < v ^ 2 + γ ^ 2 := by positivity
          have hQ : 0 < (v + a) ^ 2 + ε ^ 2 / 2 := by positivity
          have heps : 0 < ε ^ 2 / 2 := by positivity
          have hnn : 0 ≤ (v ^ 2 + γ ^ 2)⁻¹ * Z p * ((v + a) ^ 2 + ε ^ 2 / 2) ^ (-p) :=
            mul_nonneg (mul_nonneg (inv_nonneg.mpr hpos2.le) hZ.le) (Real.rpow_nonneg hQ.le _)
          rw [Real.norm_of_nonneg hnn]
          have hpow_le : ((v + a) ^ 2 + ε ^ 2 / 2) ^ (-p) ≤ (ε ^ 2 / 2) ^ (-p) :=
            rpow_neg_le_rpow_neg heps (by nlinarith [sq_nonneg (v + a)]) hp0.le
          have hdom_eq : (Z p * (ε ^ 2 / 2) ^ (-p) * γ⁻¹ ^ 2) * (1 + (v / γ) ^ 2)⁻¹ =
              (v ^ 2 + γ ^ 2)⁻¹ * Z p * (ε ^ 2 / 2) ^ (-p) := by
            have hd : 1 + (v / γ) ^ 2 ≠ 0 := by positivity
            field_simp [hγ.ne', hpos2.ne', hd]
            ring
          rw [hdom_eq]
          exact mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (inv_nonneg.mpr hpos2.le) hZ.le)
      exact hint_rhs.congr (ae_of_all _ fun v => (hnorm_eq v).symm)
  let G_v : ℝ → ℝ := fun v => (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p
  have hG_meas : Measurable G_v := by dsimp [G_v]; fun_prop
  have hG_nn : ∀ v : ℝ, 0 ≤ G_v v := fun v => by dsimp [G_v]; positivity
  have hwd : (∫ v : ℝ, G_v v ∂μ) = ∫ v : ℝ, ProbabilityTheory.cauchyPDFReal 0 g v * G_v v := by
    dsimp [μ]
    rw [show Real.toNNReal (1 / Real.sqrt 2) = g by rfl,
      ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hg_ne,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG_nn) hG_meas.aestronglyMeasurable,
      lintegral_withDensity_eq_lintegral_mul₀ (ProbabilityTheory.measurable_cauchyPDF 0 g).aemeasurable
        hG_meas.ennreal_ofReal.aemeasurable]
    have hl_eq : ∀ v : ℝ, ProbabilityTheory.cauchyPDF 0 g v * ENNReal.ofReal (G_v v) =
        ENNReal.ofReal (ProbabilityTheory.cauchyPDFReal 0 g v * G_v v) := fun v => by
      rw [ProbabilityTheory.cauchyPDF_def,
        ENNReal.ofReal_mul (ProbabilityTheory.cauchyPDF_pos 0 hg_ne v).le]
    simp_rw [Pi.mul_apply, hl_eq]
    rw [← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun v => mul_nonneg (ProbabilityTheory.cauchyPDF_pos 0 hg_ne v).le (hG_nn v))
      ((ProbabilityTheory.measurable_cauchyPDFReal 0 g).mul hG_meas).aestronglyMeasurable]
  have hmeas_eq :
      (∫ v : ℝ, (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p ∂μ) =
        (ε ^ p / (Real.pi * Real.sqrt 2 * Z p)) *
          ∫ v : ℝ, ∫ s in Ioi (0 : ℝ), F v s := by
    change (∫ v : ℝ, G_v v ∂μ) = _
    rw [hwd, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp [G_v]
    rw [ProbabilityTheory.cauchyPDFReal_def, sub_zero, hg_coe]
    have hQ : 0 < (v + a) ^ 2 + ε ^ 2 / 2 := by positivity
    have heq_Q : (a + v) ^ 2 + ε ^ 2 / 2 = (v + a) ^ 2 + ε ^ 2 / 2 := by ring
    rw [heq_Q, Real.div_rpow hε.le hQ.le, div_eq_mul_inv, ← Real.rpow_neg hQ.le,
      rpow_neg_eq_integral_inv_add hp0 hp1 hQ]
    have hint_s : (∫ s in Ioi (0 : ℝ), F v s) =
        (v ^ 2 + γ ^ 2)⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (-p) / (((v + a) ^ 2 + ε ^ 2 / 2) + s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
      dsimp [F]
      rw [hβ_sq s hs0]
      have h1' : (v + a) ^ 2 + (ε ^ 2 / 2 + s) ≠ 0 := by positivity
      have h2 : v ^ 2 + γ ^ 2 ≠ 0 := by positivity
      field_simp [h1', h2]
      ring
    rw [hint_s]
    have hpos2 : 0 < v ^ 2 + γ ^ 2 := by positivity
    have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp [γ]
    field_simp [hγ.ne', hZ.ne', Real.pi_ne_zero, hsq2, hpos2.ne']
    ring
  rw [hmeas_eq]
  change (ε ^ p / (Real.pi * Real.sqrt 2 * Z p)) * (∫ v : ℝ, ∫ s : ℝ, F v s ∂(volume.restrict (Ioi 0))) = _
  rw [MeasureTheory.integral_integral_swap hint_prod]
  let g_s : ℝ → ℝ := fun s => s ^ (-p) * ((β s + γ) / (β s * (a ^ 2 + (β s + γ) ^ 2)))
  have hinner_eq :
      (ε ^ p / (Real.pi * Real.sqrt 2 * Z p)) * (∫ s in Ioi (0 : ℝ), ∫ v : ℝ, F v s) =
        (ε ^ p * (Z p)⁻¹) * ∫ s in Ioi (0 : ℝ), g_s s := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hpull : (∫ v : ℝ, F v s) =
        s ^ (-p) * ∫ v : ℝ, (((v + a) ^ 2 + β s ^ 2) * (v ^ 2 + γ ^ 2))⁻¹ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp [F]; ring
    rw [hpull, integral_cauchy_kernel a (hβ_pos s hs0.le) hγ]
    dsimp [g_s, γ]
    have hβ0 : β s ≠ 0 := (hβ_pos s hs0.le).ne'
    have hsq2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2_sq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden3 : a ^ 2 + (β s + 1 / Real.sqrt 2) ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hZ.ne', hβ0, hden3, hsq2_ne]
  rw [hinner_eq]
  let σ : ℝ → ℝ := fun u => (((1 + ε) * Real.sqrt (1 + R * u) - 1) ^ 2 - ε ^ 2) / 2
  let σ' : ℝ → ℝ := fun u =>
    (((1 + ε) * Real.sqrt (1 + R * u) - 1) * (1 + ε) * R) / (2 * Real.sqrt (1 + R * u))
  have hσ0 : σ 0 = 0 := by
    dsimp [σ]
    rw [mul_zero, add_zero, Real.sqrt_one]
    ring
  have hσ_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ σ u := by
    intro u hu
    dsimp [σ]
    have hS : 1 ≤ Real.sqrt (1 + R * u) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    have hlin : ε ≤ (1 + ε) * Real.sqrt (1 + R * u) - 1 := by nlinarith
    nlinarith [sq_nonneg ((1 + ε) * Real.sqrt (1 + R * u) - 1 - ε)]
  have hσ_pos : ∀ u : ℝ, 0 < u → 0 < σ u := by
    intro u hu
    dsimp [σ]
    have hS : 1 < Real.sqrt (1 + R * u) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    have hlin : ε < (1 + ε) * Real.sqrt (1 + R * u) - 1 := by nlinarith
    nlinarith
  have hσ_cont : ContinuousOn σ (Ici 0) := by
    intro u _
    refine ContinuousAt.continuousWithinAt ?_
    dsimp [σ]
    fun_prop
  have hσ_tend : Tendsto σ atTop atTop := by
    have hS : Tendsto (fun u : ℝ => Real.sqrt (1 + R * u)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1
        (tendsto_id.const_mul_atTop hR))
    have hlin : Tendsto (fun u : ℝ => (1 + ε) * Real.sqrt (1 + R * u) - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1 : ℝ) (hS.const_mul_atTop (by linarith))
    have hsq : Tendsto (fun u : ℝ => ((1 + ε) * Real.sqrt (1 + R * u) - 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hlin
    exact (tendsto_atTop_add_const_right atTop (-(ε ^ 2)) hsq).atTop_div_const (by norm_num)
  have hσ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt σ (σ' u) (Ioi u) u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have h1Ru : 0 < 1 + R * u := by positivity
    have hsq_d : HasDerivAt (fun t : ℝ => Real.sqrt (1 + R * t)) (R / (2 * Real.sqrt (1 + R * u))) u := by
      have harg : HasDerivAt (fun t : ℝ => 1 + R * t) R u := by
        simpa using ((hasDerivAt_id u).const_mul R).const_add (1 : ℝ)
      convert harg.sqrt h1Ru.ne' using 1
    have hlin_d : HasDerivAt (fun t : ℝ => (1 + ε) * Real.sqrt (1 + R * t) - 1)
        ((1 + ε) * (R / (2 * Real.sqrt (1 + R * u)))) u :=
      (hsq_d.const_mul (1 + ε)).sub_const 1
    have hpow_d := ((hlin_d.pow 2).sub_const (ε ^ 2)).div_const (2 : ℝ)
    change HasDerivAt σ _ u at hpow_d
    refine (hpow_d.congr_deriv ?_).hasDerivWithinAt
    ring
  have hg_sub_img : σ '' Ici 0 ⊆ Ici 0 := by
    rintro s ⟨u, hu, rfl⟩
    exact hσ_nonneg u hu
  have hg_int_Ioi : IntegrableOn g_s (Ioi 0) :=
    integrableOn_g_s hp0 hp1 hε
  have hg1 : IntegrableOn g_s (σ '' Ici 0) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hg_int_Ioi).mono_set hg_sub_img
  have hg_cont : ContinuousOn g_s (σ '' Ioi 0) := by
    intro s hs
    rcases hs with ⟨u, hu, rfl⟩
    have hsu := hσ_pos u (mem_Ioi.mp hu)
    have hβ_c : ContinuousAt β (σ u) :=
      (continuous_const.add continuous_id : Continuous (fun t => ε ^ 2 / 2 + t)).sqrt.continuousAt
    have hpow_c : ContinuousAt (fun t : ℝ => t ^ (-p)) (σ u) :=
      Real.continuousAt_rpow_const _ (-p) (Or.inl hsu.ne')
    have hβne : β (σ u) ≠ 0 := (hβ_pos (σ u) hsu.le).ne'
    have hden3 : β (σ u) * (a ^ 2 + (β (σ u) + γ) ^ 2) ≠ 0 := by positivity
    have hfrac_c : ContinuousAt (fun t : ℝ => (β t + γ) / (β t * (a ^ 2 + (β t + γ) ^ 2))) (σ u) :=
      (hβ_c.add continuousAt_const).div
        (hβ_c.mul (continuousAt_const.add ((hβ_c.add continuousAt_const).pow 2))) hden3
    exact (hpow_c.mul hfrac_c).continuousWithinAt
  have hcomp_eq : EqOn (fun u => g_s (σ u) * σ' u)
      (fun u => w ^ p * (u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p))) (Ioi 0) := by
    have hRw : R * (1 + ε) ^ 2 = 2 * w⁻¹ := by
      dsimp [R]
      have h1e2 : (1 + ε) ^ 2 ≠ 0 := by positivity
      field_simp [hw.ne', h1e2]
    have hw_inv : a ^ 2 + (1 + ε) ^ 2 / 2 = w⁻¹ := by
      dsimp [w]; rw [inv_inv]
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hRu : 0 < R * u := mul_pos hR hu0
    set S : ℝ := Real.sqrt (1 + R * u)
    have hS_pos : 0 < S := by dsimp [S]; positivity
    have hS_sq : S ^ 2 = 1 + R * u := Real.sq_sqrt (by linarith)
    have harg_lin : 0 < (1 + ε) * S - 1 := by
      have hS1 : 1 < S := by dsimp [S]; rw [Real.lt_sqrt (by norm_num)]; linarith
      nlinarith
    have hβ_val : β (σ u) = ((1 + ε) * S - 1) / Real.sqrt 2 := by
      dsimp [β, σ]
      have hid : ε ^ 2 / 2 + (((1 + ε) * S - 1) ^ 2 - ε ^ 2) / 2 =
          (((1 + ε) * S - 1) / Real.sqrt 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hid, Real.sqrt_sq (by positivity)]
    have hsum_val : β (σ u) + γ = (1 + ε) * S / Real.sqrt 2 := by
      rw [hβ_val]
      dsimp [γ]
      ring
    have hden_val : a ^ 2 + (β (σ u) + γ) ^ 2 = w⁻¹ * (1 + u) := by
      rw [hsum_val, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc a ^ 2 + ((1 + ε) * S) ^ 2 / 2
          = a ^ 2 + ((1 + ε) ^ 2 / 2) * S ^ 2 := by ring
        _ = a ^ 2 + ((1 + ε) ^ 2 / 2) * (1 + R * u) := by rw [hS_sq]
        _ = (a ^ 2 + (1 + ε) ^ 2 / 2) + (R * (1 + ε) ^ 2) * (u / 2) := by ring
        _ = w⁻¹ + (2 * w⁻¹) * (u / 2) := by rw [hw_inv, hRw]
        _ = w⁻¹ * (1 + u) := by ring
    have hσ_factor : σ u = (u / w) * (1 - x * chi (R * u)) := by
      have hchi_val : chi (R * u) = 2 * (S - 1) / (R * u) := by
        have h1 : R * u * chi (R * u) = 2 * (S - 1) := chi_mul_eq hRu
        rw [← h1]
        field_simp [hRu.ne']
      rw [hchi_val]
      dsimp [σ, x]
      have h1e : 1 + ε ≠ 0 := by positivity
      have hS_expand : (((1 + ε) * S - 1) ^ 2 - ε ^ 2) / 2 =
          ((1 + ε) ^ 2 * R * u) / 2 - (1 + ε) * (S - 1) := by
        calc (((1 + ε) * S - 1) ^ 2 - ε ^ 2) / 2
            = ((1 + ε) ^ 2 * S ^ 2 - 2 * (1 + ε) * S + 1 - ε ^ 2) / 2 := by ring
          _ = ((1 + ε) ^ 2 * (1 + R * u) - 2 * (1 + ε) * S + 1 - ε ^ 2) / 2 := by rw [hS_sq]
          _ = ((1 + ε) ^ 2 * R * u) / 2 - (1 + ε) * (S - 1) := by ring
      rw [hS_expand]
      have hterm1 : (1 + ε) ^ 2 * R * u / 2 = u / w := by
        calc (1 + ε) ^ 2 * R * u / 2
            = (R * (1 + ε) ^ 2) * (u / 2) := by ring
          _ = (2 * w⁻¹) * (u / 2) := by rw [hRw]
          _ = u / w := by ring
      have hterm2 : (1 + ε) * (S - 1) = (u / w) * ((1 + ε)⁻¹ * (2 * (S - 1) / (R * u))) := by
        have hmul : (u / w) * ((1 + ε)⁻¹ * (2 * (S - 1) / (R * u))) =
            ((2 * w⁻¹) * (R * (1 + ε) ^ 2)⁻¹) * ((1 + ε) * (S - 1)) := by
          field_simp [hw.ne', hR.ne', hu0.ne', h1e]
        rw [hmul, ← hRw, mul_inv_cancel₀ (by positivity), one_mul]
      rw [hterm1, hterm2]
      ring
    have h1mx_pos : 0 < 1 - x * chi (R * u) := by
      have hmul : x * chi (R * u) ≤ x * 1 := mul_le_mul_of_nonneg_left (chi_le_one hRu.le) hx0.le
      linarith only [hx1, hmul]
    have huw_pos : 0 < u / w := div_pos hu0 hw
    have hσ_rpow : (σ u) ^ (-p) = w ^ p * (u ^ (-p) * (1 - x * chi (R * u)) ^ (-p)) := by
      rw [hσ_factor, Real.mul_rpow huw_pos.le h1mx_pos.le,
        div_eq_mul_inv, Real.mul_rpow hu0.le (inv_nonneg.mpr hw.le),
        Real.inv_rpow hw.le, ← Real.rpow_neg_one (w ^ (-p)),
        ← Real.rpow_mul hw.le, show (-p) * (-1 : ℝ) = p by ring]
      ring
    have hfac_eq :
        ((β (σ u) + γ) / (β (σ u) * (a ^ 2 + (β (σ u) + γ) ^ 2))) * σ' u = (1 + u)⁻¹ := by
      rw [hden_val, hsum_val, hβ_val]
      change ((1 + ε) * S / Real.sqrt 2 / (((1 + ε) * S - 1) / Real.sqrt 2 * (w⁻¹ * (1 + u)))) *
        ((((1 + ε) * S - 1) * (1 + ε) * R) / (2 * S)) = (1 + u)⁻¹
      have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hwne : w ≠ 0 := hw.ne'
      have h1u : 1 + u ≠ 0 := by positivity
      have h1e : 1 + ε ≠ 0 := by positivity
      have hcomb : ((1 + ε) * S / Real.sqrt 2 / (((1 + ε) * S - 1) / Real.sqrt 2 * (w⁻¹ * (1 + u)))) *
          ((((1 + ε) * S - 1) * (1 + ε) * R) / (2 * S)) =
          (R * (1 + ε) ^ 2) * (w⁻¹ * 2)⁻¹ * (1 + u)⁻¹ := by
        field_simp [hsq2, hwne, h1u, h1e, harg_lin.ne', hS_pos.ne']
      rw [hcomb, hRw]
      field_simp [hwne, h1u]
    dsimp [g_s]
    calc (σ u) ^ (-p) * ((β (σ u) + γ) / (β (σ u) * (a ^ 2 + (β (σ u) + γ) ^ 2))) * σ' u
        = (σ u) ^ (-p) * (((β (σ u) + γ) / (β (σ u) * (a ^ 2 + (β (σ u) + γ) ^ 2))) * σ' u) := by ring
      _ = (w ^ p * (u ^ (-p) * (1 - x * chi (R * u)) ^ (-p))) * (1 + u)⁻¹ := by
          rw [hσ_rpow, hfac_eq]
      _ = w ^ p * (u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p)) := by ring
  have hg2 : IntegrableOn (fun u => (g_s ∘ σ) u * σ' u) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hdom : IntegrableOn (fun u : ℝ => (w ^ p * (1 - x) ^ (-p) * Z p) * fU p u) (Ioi 0) :=
      (integrableOn_fU hp0 hp1).const_mul _
    refine Integrable.mono' hdom ?_ ?_
    refine (ContinuousOn.mul ?_ ?_).aestronglyMeasurable measurableSet_Ioi
    · exact hg_cont.comp (hσ_cont.mono Ioi_subset_Ici_self) (mapsTo_image σ (Ioi 0))
    · intro u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hSc : ContinuousAt (fun t : ℝ => Real.sqrt (1 + R * t)) u :=
        (continuous_const.add (continuous_const.mul continuous_id)).sqrt.continuousAt
      have hden : (2 * Real.sqrt (1 + R * u)) ≠ 0 := by positivity
      exact ((((hSc.const_mul (1 + ε)).sub continuousAt_const).mul continuousAt_const |>.mul
        continuousAt_const).div (hSc.const_mul 2) hden).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
      have hu0 : 0 < u := mem_Ioi.mp hu
      change ‖(fun t => g_s (σ t) * σ' t) u‖ ≤ _
      rw [hcomp_eq hu]
      have hRu : 0 < R * u := mul_pos hR hu0
      have hcle : chi (R * u) ≤ 1 := chi_le_one hRu.le
      have hmul_x : x * chi (R * u) ≤ x * 1 := mul_le_mul_of_nonneg_left hcle hx0.le
      have h1mx : 1 - x ≤ 1 - x * chi (R * u) := by linarith only [hmul_x]
      have h1mx_pos : 0 < 1 - x * chi (R * u) := by linarith only [hx1, h1mx]
      have hnn : 0 ≤ w ^ p * (u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p)) :=
        mul_nonneg (Real.rpow_nonneg hw.le _)
          (mul_nonneg (div_nonneg (Real.rpow_nonneg hu0.le _) (by positivity))
            (Real.rpow_nonneg h1mx_pos.le _))
      rw [Real.norm_of_nonneg hnn]
      have hpow_le : (1 - x * chi (R * u)) ^ (-p) ≤ (1 - x) ^ (-p) :=
        rpow_neg_le_rpow_neg (by linarith only [hx1]) h1mx hp0.le
      have hconst : (w ^ p * (1 - x) ^ (-p) * Z p) * fU p u =
          w ^ p * (u ^ (-p) / (1 + u) * (1 - x) ^ (-p)) := by
        dsimp [fU]
        rw [show (w ^ p * (1 - x) ^ (-p) * Z p) * ((Z p)⁻¹ * u ^ (-p) / (1 + u)) =
            (Z p * (Z p)⁻¹) * (w ^ p * (u ^ (-p) / (1 + u) * (1 - x) ^ (-p))) by ring,
          mul_inv_cancel₀ hZ.ne', one_mul]
      rw [hconst]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow_le (div_nonneg (Real.rpow_nonneg hu0.le _) (by positivity)))
        (Real.rpow_nonneg hw.le _)
  have hsub := MeasureTheory.integral_comp_mul_deriv_Ioi hσ_cont hσ_tend hσ_deriv hg_cont hg1 hg2
  rw [hσ0] at hsub
  rw [← hsub]
  dsimp only [Function.comp_def]
  rw [setIntegral_congr_fun measurableSet_Ioi hcomp_eq, integral_const_mul]
  have hfinal_eq :
      (ε ^ p * (Z p)⁻¹) * (w ^ p * ∫ u in Ioi (0 : ℝ), u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p)) =
        (ε * w) ^ p * ∫ u in Ioi (0 : ℝ), fU p u * (1 - x * chi (R * u)) ^ (-p) := by
    have heq_fU :
        (Z p)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p) =
          ∫ u in Ioi (0 : ℝ), fU p u * (1 - x * chi (R * u)) ^ (-p) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      dsimp [fU]
      ring
    rw [← heq_fU, Real.mul_rpow hε.le hw.le]
    ring
  exact hfinal_eq


/-! ### Module 3: Glasser identity and sigma-model integral -/

lemma integrableOn_inv_gaussian {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (fun x : ℝ => Real.exp (-A * x - B / x) / Real.sqrt x) (Ioi 0) := by
  have h01 : IntegrableOn (fun x : ℝ => Real.exp (-A * x - B / x) / Real.sqrt x) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have hx0 : x ≠ 0 := hx.1.ne'
      have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
      fun_prop (disch := assumption)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_)
      have hx0 : 0 < x := hx.1
      have hnn : 0 ≤ Real.exp (-A * x - B / x) / Real.sqrt x := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hexp : Real.exp (-A * x - B / x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 < B / x := div_pos hB hx0
        nlinarith
      rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le]
      calc Real.exp (-A * x - B / x) * x ^ (-(1 / 2 : ℝ))
          ≤ 1 * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hx0.le _)
        _ = x ^ (-(1 / 2 : ℝ)) := one_mul _
  have h1inf : IntegrableOn (fun x : ℝ => Real.exp (-A * x - B / x) / Real.sqrt x) (Ioi 1) := by
    have hdom : IntegrableOn (fun x : ℝ => Real.exp (-A * x)) (Ioi 1) := by
      have h0 := (OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow hA zero_lt_one).mono_set
        (Ioi_subset_Ioi zero_le_one)
      refine h0.congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hx0 : 0 < x := lt_trans zero_lt_one (mem_Ioi.mp hx)
      refine ContinuousAt.continuousWithinAt ?_
      have hxne : x ≠ 0 := hx0.ne'
      have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      fun_prop (disch := assumption)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
      have hx1 : 1 < x := mem_Ioi.mp hx
      have hx0 : 0 < x := by linarith
      have hnn : 0 ≤ Real.exp (-A * x - B / x) / Real.sqrt x := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hsq1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1.le
      have hexp : Real.exp (-A * x - B / x) ≤ Real.exp (-A * x) :=
        Real.exp_le_exp.mpr (by linarith [div_pos hB hx0])
      calc Real.exp (-A * x - B / x) / Real.sqrt x
          ≤ Real.exp (-A * x - B / x) / 1 := div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one hsq1
        _ = Real.exp (-A * x - B / x) := div_one _
        _ ≤ Real.exp (-A * x) := hexp
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1inf

theorem integral_inv_gaussian {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-A * x - B / x) / Real.sqrt x) =
      Real.sqrt (Real.pi / A) * Real.exp (-2 * Real.sqrt (A * B)) := by
  let f : ℝ → ℝ := fun x => Real.exp (-A * x - B / x) / Real.sqrt x
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_inv_gaussian hA hB
  let Φ : ℝ → ℝ := fun y => (B / A) / y
  have hΦ_img : Φ '' Ioi 0 = Ioi 0 := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact div_pos (div_pos hB hA) hy
    · intro hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      refine ⟨(B / A) / x, div_pos (div_pos hB hA) hx0, ?_⟩
      dsimp [Φ]; field_simp [hx0.ne']
  have hΦ_inj : InjOn Φ (Ioi 0) := fun y₁ hy₁ y₂ hy₂ h => by
    dsimp [Φ] at h
    have h1 : (B / A) / y₁ * (y₁ * y₂) = (B / A) / y₂ * (y₁ * y₂) := congrArg (· * (y₁ * y₂)) h
    have hy₁' : y₁ ≠ 0 := (mem_Ioi.mp hy₁).ne'
    have hy₂' : y₂ ≠ 0 := (mem_Ioi.mp hy₂).ne'
    have hBA : B / A ≠ 0 := (div_pos hB hA).ne'
    field_simp [hy₁', hy₂'] at h1
    exact h1.symm
  have hΦ_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt Φ (-(B / A) / y ^ 2) (Ioi 0) y := by
    intro y hy
    have hy0 : y ≠ 0 := (mem_Ioi.mp hy).ne'
    have hd := ((hasDerivAt_id y).inv hy0).const_mul (B / A)
    change HasDerivAt Φ _ y at hd
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    simp [div_eq_mul_inv]
  have hswap_eq :
      (∫ x in Ioi (0 : ℝ), f x) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-A * y - B / y) * (Real.sqrt (B / A) / (y * Real.sqrt y)) := by
    have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hΦ_deriv hΦ_inj f
    rw [hΦ_img] at himg
    rw [himg]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hBA : 0 < B / A := div_pos hB hA
    have hneg : -(B / A) / y ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hBA.le) (sq_nonneg y)
    rw [smul_eq_mul, abs_of_nonpos hneg]
    dsimp [Φ, f]
    have hexp_eq : -A * (B / A / y) - B / (B / A / y) = -A * y - B / y := by
      field_simp [hA.ne', hB.ne', hy0.ne']
      ring
    rw [hexp_eq, Real.sqrt_div hBA.le]
    have hsy : (Real.sqrt y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
    have hsBA : (Real.sqrt (B / A) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hBA).ne'
    have hyy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
    have hBA_sq : Real.sqrt (B / A) * Real.sqrt (B / A) = B / A := Real.mul_self_sqrt hBA.le
    field_simp [hy0.ne', hsy, hsBA]
    rw [pow_two (Real.sqrt (B / A)), pow_two (Real.sqrt y), hBA_sq, hyy]
    field_simp [hA.ne']
  let f2 : ℝ → ℝ := fun y => Real.exp (-A * y - B / y) * (Real.sqrt (B / A) / (y * Real.sqrt y))
  have hf2_int : IntegrableOn f2 (Ioi 0) := by
    have himg_iff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hΦ_deriv hΦ_inj f
    rw [hΦ_img] at himg_iff
    have hraw := himg_iff.mp hf_int
    refine hraw.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hBA : 0 < B / A := div_pos hB hA
    have hneg : -(B / A) / y ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hBA.le) (sq_nonneg y)
    dsimp only
    rw [smul_eq_mul, abs_of_nonpos hneg]
    dsimp [Φ, f, f2]
    have hexp_eq : -A * (B / A / y) - B / (B / A / y) = -A * y - B / y := by
      field_simp [hA.ne', hB.ne', hy0.ne']
      ring
    rw [hexp_eq, Real.sqrt_div hBA.le]
    have hsy : (Real.sqrt y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
    have hsBA : (Real.sqrt (B / A) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hBA).ne'
    have hyy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
    have hBA_sq : Real.sqrt (B / A) * Real.sqrt (B / A) = B / A := Real.mul_self_sqrt hBA.le
    field_simp [hy0.ne', hsy, hsBA]
    rw [pow_two (Real.sqrt (B / A)), pow_two (Real.sqrt y), hBA_sq, hyy]
    field_simp [hA.ne']
  have h2I :
      2 * (∫ x in Ioi (0 : ℝ), f x) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-A * x - B / x) *
          (1 / Real.sqrt x + Real.sqrt (B / A) / (x * Real.sqrt x)) := by
    calc 2 * (∫ x in Ioi (0 : ℝ), f x)
        = (∫ x in Ioi (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f2 x := by rw [hswap_eq]; ring
      _ = ∫ x in Ioi (0 : ℝ), (f x + f2 x) := (integral_add hf_int hf2_int).symm
      _ = _ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          dsimp [f, f2]; ring
  let z : ℝ → ℝ := fun x => Real.sqrt A * Real.sqrt x - Real.sqrt B / Real.sqrt x
  let z' : ℝ → ℝ := fun x =>
    (Real.sqrt A / 2) * (1 / Real.sqrt x + Real.sqrt (B / A) / (x * Real.sqrt x))
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hz_img : z '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun y => ?_
    let t : ℝ := (y + Real.sqrt (y ^ 2 + 4 * Real.sqrt (A * B))) / (2 * Real.sqrt A)
    have hdisc : y ^ 2 < y ^ 2 + 4 * Real.sqrt (A * B) := by linarith [Real.sqrt_pos.mpr (mul_pos hA hB)]
    have hy_lt : |y| < Real.sqrt (y ^ 2 + 4 * Real.sqrt (A * B)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) hdisc
    have ht_pos : 0 < t := by
      dsimp [t]
      have hnum : 0 < y + Real.sqrt (y ^ 2 + 4 * Real.sqrt (A * B)) := by linarith [neg_abs_le y]
      exact div_pos hnum (by positivity)
    refine ⟨t ^ 2, sq_pos_of_pos ht_pos, ?_⟩
    dsimp [z]
    rw [Real.sqrt_sq ht_pos.le]
    have hsq_disc : Real.sqrt (y ^ 2 + 4 * Real.sqrt (A * B)) ^ 2 = y ^ 2 + 4 * Real.sqrt (A * B) :=
      Real.sq_sqrt (by positivity)
    have hsAB : Real.sqrt A * Real.sqrt B = Real.sqrt (A * B) := (Real.sqrt_mul hA.le B).symm
    have ht_eq : Real.sqrt A * t ^ 2 - y * t - Real.sqrt B = 0 := by
      dsimp [t]
      field_simp [hsA.ne']
      nlinarith [hsq_disc, hsAB]
    change Real.sqrt A * t - Real.sqrt B / t = y
    rw [sub_eq_iff_eq_add]
    field_simp [ht_pos.ne']
    linarith
  have hz_inj : InjOn z (Ioi 0) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : 0 < x₁ := mem_Ioi.mp hx₁
    have hx₂' : 0 < x₂ := mem_Ioi.mp hx₂
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · have hs_lt : Real.sqrt x₁ < Real.sqrt x₂ := Real.sqrt_lt_sqrt hx₁'.le hlt
      have h1 : Real.sqrt A * Real.sqrt x₁ < Real.sqrt A * Real.sqrt x₂ :=
        mul_lt_mul_of_pos_left hs_lt hsA
      have h2 : Real.sqrt B / Real.sqrt x₂ < Real.sqrt B / Real.sqrt x₁ :=
        div_lt_div_of_pos_left hsB (Real.sqrt_pos.mpr hx₁') hs_lt
      dsimp [z] at heq; linarith
    · rfl
    · have hs_lt : Real.sqrt x₂ < Real.sqrt x₁ := Real.sqrt_lt_sqrt hx₂'.le hgt
      have h1 : Real.sqrt A * Real.sqrt x₂ < Real.sqrt A * Real.sqrt x₁ :=
        mul_lt_mul_of_pos_left hs_lt hsA
      have h2 : Real.sqrt B / Real.sqrt x₁ < Real.sqrt B / Real.sqrt x₂ :=
        div_lt_div_of_pos_left hsB (Real.sqrt_pos.mpr hx₂') hs_lt
      dsimp [z] at heq; linarith
  have hz_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt z (z' x) (Ioi 0) x := by
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hd_sq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
      simpa using (hasDerivAt_id x).sqrt hx0.ne'
    have hd1 : HasDerivAt (fun t : ℝ => Real.sqrt A * Real.sqrt t) (Real.sqrt A * (1 / (2 * Real.sqrt x))) x :=
      hd_sq.const_mul (Real.sqrt A)
    have hd2 : HasDerivAt (fun t : ℝ => Real.sqrt B / Real.sqrt t)
        (-Real.sqrt B * (1 / (2 * Real.sqrt x)) / (Real.sqrt x) ^ 2) x := by
      have h := (hd_sq.inv hsqx.ne').const_mul (Real.sqrt B)
      change HasDerivAt (fun t : ℝ => Real.sqrt B / Real.sqrt t) _ x
      refine h.congr_deriv ?_
      simp [div_eq_mul_inv]
      ring
    have hd := hd1.sub hd2
    change HasDerivAt z _ x at hd
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp [z']
    have hsBA : Real.sqrt (B / A) = Real.sqrt B / Real.sqrt A := Real.sqrt_div hB.le A
    have hx_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    rw [hsBA]
    field_simp [hsA.ne', hsqx.ne', hx0.ne']
    nlinarith [hx_sq]
  let g : ℝ → ℝ := fun y => Real.exp (-2 * Real.sqrt (A * B) - y ^ 2)
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hz_deriv hz_inj g
  rw [hz_img, setIntegral_univ] at himg
  have hgauss : (∫ y : ℝ, g y) = Real.sqrt Real.pi * Real.exp (-2 * Real.sqrt (A * B)) := by
    have heq : (∫ y : ℝ, g y) = ∫ y : ℝ, Real.exp (-2 * Real.sqrt (A * B)) * Real.exp (-(1 : ℝ) * y ^ 2) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp [g]
      rw [← Real.exp_add]
      congr 1; ring
    rw [heq, integral_const_mul, integral_gaussian 1, div_one]
    ring
  have hlhs_eq :
      (∫ x in Ioi (0 : ℝ), |z' x| • g (z x)) =
        (Real.sqrt A / 2) * ∫ x in Ioi (0 : ℝ), Real.exp (-A * x - B / x) *
          (1 / Real.sqrt x + Real.sqrt (B / A) / (x * Real.sqrt x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hz'_pos : 0 ≤ z' x := by dsimp [z']; positivity
    rw [smul_eq_mul, abs_of_nonneg hz'_pos]
    dsimp [g, z, z']
    have hexp : -2 * Real.sqrt (A * B) - (Real.sqrt A * Real.sqrt x - Real.sqrt B / Real.sqrt x) ^ 2 =
        -A * x - B / x := by
      have hsx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
      have hsA2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
      have hsB2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
      have hsAB : Real.sqrt A * Real.sqrt B = Real.sqrt (A * B) := (Real.sqrt_mul hA.le B).symm
      have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      rw [sub_sq, mul_pow, div_pow, hsA2, hsB2, hsx2,
        show 2 * (Real.sqrt A * Real.sqrt x) * (Real.sqrt B / Real.sqrt x) =
          2 * (Real.sqrt A * Real.sqrt B) * (Real.sqrt x / Real.sqrt x) by ring,
        div_self hsqx, mul_one, hsAB]
      ring
    rw [hexp]
    ring
  have hcomb : (Real.sqrt A / 2) * (2 * ∫ x in Ioi (0 : ℝ), f x) =
      Real.sqrt Real.pi * Real.exp (-2 * Real.sqrt (A * B)) := by
    rw [h2I, ← hlhs_eq, ← himg, hgauss]
  have hpiA : Real.sqrt (Real.pi / A) = Real.sqrt Real.pi / Real.sqrt A := Real.sqrt_div Real.pi_pos.le A
  rw [hpiA]
  calc (∫ x in Ioi (0 : ℝ), f x)
      = ((Real.sqrt A / 2) * (2 * ∫ x in Ioi (0 : ℝ), f x)) / Real.sqrt A := by
        field_simp [hsA.ne']
    _ = (Real.sqrt Real.pi * Real.exp (-2 * Real.sqrt (A * B))) / Real.sqrt A := by rw [hcomb]
    _ = Real.sqrt Real.pi / Real.sqrt A * Real.exp (-2 * Real.sqrt (A * B)) := by ring


/-! ### Module 3B: Sigma-model representation -/

noncomputable def fT (p q u : ℝ) : ℝ :=
  (q ^ (1 - p) / Real.Gamma (1 - p)) * u ^ (-p) * Real.exp (-q * u)

lemma fT_pos {p q u : ℝ} (hp1 : p < 1) (hq : 0 < q) (hu : 0 < u) : 0 < fT p q u := by
  have hG : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  dsimp [fT]
  positivity

lemma integrableOn_fT {p q : ℝ} (hp1 : p < 1) (hq : 0 < q) :
    IntegrableOn (fT p q) (Ioi 0) := by
  have hbase : IntegrableOn (fun u : ℝ => Real.exp (-q * u) * u ^ ((1 - p) - 1)) (Ioi 0) :=
    OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow hq (by linarith : 0 < 1 - p)
  exact MeasureTheory.IntegrableOn.congr_fun (hbase.const_mul (q ^ (1 - p) / Real.Gamma (1 - p)))
    (fun u _ => by dsimp [fT]; rw [show (1 - p : ℝ) - 1 = -p by ring]; ring) measurableSet_Ioi

lemma integral_fT {p q : ℝ} (hp1 : p < 1) (hq : 0 < q) :
    (∫ u in Ioi (0 : ℝ), fT p q u) = 1 := by
  have hG : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  have heq : EqOn (fT p q)
      (fun u => (q ^ (1 - p) / Real.Gamma (1 - p)) * (Real.exp (-q * u) * u ^ ((1 - p) - 1))) (Ioi 0) := by
    intro u _
    dsimp [fT]
    rw [show (1 - p : ℝ) - 1 = -p by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow hq (by linarith : 0 < 1 - p)]
  have hpow : q ^ (1 - p) * q ^ (-(1 - p)) = 1 := by
    rw [← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero]
  calc (q ^ (1 - p) / Real.Gamma (1 - p)) * (q ^ (-(1 - p)) * Real.Gamma (1 - p))
      = (q ^ (1 - p) * q ^ (-(1 - p))) * (Real.Gamma (1 - p) / Real.Gamma (1 - p)) := by ring
    _ = 1 * 1 := by rw [hpow, div_self hG.ne']
    _ = 1 := one_mul 1

noncomputable def densC (c t : ℝ) : ℝ :=
  Real.exp (-t / 2 - c ^ 2 / (2 * t) + c) / Real.sqrt t

lemma densC_eq {c t : ℝ} :
    densC c t = Real.exp c * (Real.exp (-(1 / 2 : ℝ) * t - (c ^ 2 / 2) / t) / Real.sqrt t) := by
  dsimp [densC]
  have hexp : -t / 2 - c ^ 2 / (2 * t) + c = c + (-(1 / 2 : ℝ) * t - (c ^ 2 / 2) / t) := by ring
  rw [hexp, Real.exp_add]
  ring

lemma integrableOn_densC {c : ℝ} (hc : 0 < c) : IntegrableOn (densC c) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x - (c ^ 2 / 2) / x) / Real.sqrt x) (Ioi 0) :=
    integrableOn_inv_gaussian (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < c ^ 2 / 2)
  exact MeasureTheory.IntegrableOn.congr_fun (hbase.const_mul (Real.exp c)) (fun _ _ => densC_eq.symm) measurableSet_Ioi

lemma integral_densC {c : ℝ} (hc : 0 < c) :
    (∫ t in Ioi (0 : ℝ), densC c t) = Real.sqrt (2 * Real.pi) := by
  have heq : EqOn (densC c)
      (fun t => Real.exp c * (Real.exp (-(1 / 2 : ℝ) * t - (c ^ 2 / 2) / t) / Real.sqrt t)) (Ioi 0) :=
    fun _ _ => densC_eq
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_inv_gaussian (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < c ^ 2 / 2)]
  have hprod : (1 / 2 : ℝ) * (c ^ 2 / 2) = (c / 2) ^ 2 := by ring
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (c ^ 2 / 2)) = c / 2 := by
    rw [hprod, Real.sqrt_sq (by positivity)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hsq, hpi, show -2 * (c / 2) = -c by ring,
    show Real.exp c * (Real.sqrt (2 * Real.pi) * Real.exp (-c)) =
      Real.sqrt (2 * Real.pi) * (Real.exp c * Real.exp (-c)) by ring,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma integrableOn_inv_mul_densC {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => densC c t / t) (Ioi 0) := by
  have h01 : IntegrableOn (fun t : ℝ => densC c t / t) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun _ : ℝ => 16 * Real.exp c / c ^ 4) (Ioc 0 1) :=
      MeasureTheory.integrableOn_const (C := 16 * Real.exp c / c ^ 4) (hs := measure_Ioc_lt_top.ne)
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      have ht0 : t ≠ 0 := ht.1.ne'
      have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht0
      have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
      have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
      dsimp [densC]
      fun_prop (disch := assumption)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => ?_)
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hnn : 0 ≤ densC c t / t := by dsimp [densC]; positivity
      rw [Real.norm_of_nonneg hnn]
      set u : ℝ := c ^ 2 / (2 * t)
      have hu : 0 < u := by positivity
      have hexp_u : u ^ 2 / 4 ≤ Real.exp u := by
        have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
        have h2 : 0 ≤ u / 2 := by positivity
        have h3 : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := by nlinarith
        have h4 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
          rw [sq, ← Real.exp_add, show u / 2 + u / 2 = u by ring]
        linarith
      have hexp_neg_u : Real.exp (-u) ≤ 16 * t ^ 2 / c ^ 4 := by
        rw [Real.exp_neg]
        have hu4 : 0 < u ^ 2 / 4 := by positivity
        have hinv : (Real.exp u)⁻¹ ≤ (u ^ 2 / 4)⁻¹ := (inv_le_inv₀ (Real.exp_pos u) hu4).mpr hexp_u
        have hcalc : (u ^ 2 / 4)⁻¹ = 16 * t ^ 2 / c ^ 4 := by
          dsimp [u]
          field_simp [hc.ne', ht0.ne']
          ring
        exact hinv.trans_eq hcalc
      have hexp_t : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsq_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
      have hdens_eq : densC c t / t = Real.exp c * Real.exp (-t / 2) * Real.exp (-u) / (t * Real.sqrt t) := by
        dsimp [densC, u]
        have he : -t / 2 - c ^ 2 / (2 * t) + c = c + (-t / 2) + (-(c ^ 2 / (2 * t))) := by ring
        rw [he, Real.exp_add, Real.exp_add]
        ring
      have hpow_t : t ^ 2 / (t * Real.sqrt t) = Real.sqrt t := by
        have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
        have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
        field_simp [ht0.ne', hsq]
        nlinarith [hs2]
      calc densC c t / t
          = (Real.exp c * Real.exp (-t / 2)) * Real.exp (-u) / (t * Real.sqrt t) := hdens_eq
        _ ≤ (Real.exp c * 1) * (16 * t ^ 2 / c ^ 4) / (t * Real.sqrt t) := by
            gcongr
        _ = (16 * Real.exp c / c ^ 4) * (t ^ 2 / (t * Real.sqrt t)) := by ring
        _ = (16 * Real.exp c / c ^ 4) * Real.sqrt t := by rw [hpow_t]
        _ ≤ (16 * Real.exp c / c ^ 4) * 1 := by gcongr
        _ = 16 * Real.exp c / c ^ 4 := mul_one _
  have h1inf : IntegrableOn (fun t : ℝ => densC c t / t) (Ioi 1) := by
    have hdom : IntegrableOn (densC c) (Ioi 1) := (integrableOn_densC hc).mono_set (Ioi_subset_Ioi zero_le_one)
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one (mem_Ioi.mp ht)
      have htne : t ≠ 0 := ht0.ne'
      have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero htne
      have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
      have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      refine ContinuousAt.continuousWithinAt ?_
      dsimp [densC]
      fun_prop (disch := assumption)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
      have ht1 : 1 < t := mem_Ioi.mp ht
      have hnn : 0 ≤ densC c t / t := by dsimp [densC]; positivity
      rw [Real.norm_of_nonneg hnn]
      exact div_le_self (by dsimp [densC]; positivity) ht1.le
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1inf

lemma sigma_fubini_eq {p q w ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hw : 0 < w) (hε : 0 < ε) :
    let c : ℝ := q * ε * w
    let H : ℝ → ℝ := fun s => s - c + Real.sqrt (c ^ 2 + 2 * q * w * s)
    (∫ t in Ioi (0 : ℝ), (1 + q * w / t) ^ p * densC c t) =
      Real.sqrt (2 * Real.pi) * (p / Real.Gamma (1 - p)) *
        ∫ s in Ioi (0 : ℝ), s ^ (-p - 1) * (1 - Real.exp (-H s)) := by
  intro c H
  have hc : 0 < c := by dsimp [c]; positivity
  have hG : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ := fun s t => densC c t * (s ^ (-p - 1) * (1 - Real.exp (-s * (1 + q * w / t))))
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp [F, densC, Function.uncurry]
    fun_prop
  have hint_prod : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hy : 0 < 1 + q * w / t := by positivity
      have hbase : IntegrableOn (fun s => s ^ (-p - 1) * (1 - Real.exp (-(1 + q * w / t) * s))) (Ioi 0) :=
        integrableOn_exp_neg_mul_rpow_one_sub_exp hy hp0 hp1
      exact MeasureTheory.IntegrableOn.congr_fun (hbase.const_mul (densC c t))
        (fun s _ => by dsimp [F]; rw [show (-s) * (1 + q * w / t) = -(1 + q * w / t) * s by ring])
        measurableSet_Ioi
    · have hnorm_eq : EqOn (fun t => ∫ s in Ioi (0 : ℝ), ‖F s t‖)
          (fun t => (Real.Gamma (1 - p) / p) * (densC c t * (1 + q * w / t) ^ p)) (Ioi 0) := by
        intro t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        have hy : 0 < 1 + q * w / t := by positivity
        have heq_s : EqOn (fun s => ‖F s t‖)
            (fun s => densC c t * (s ^ (-p - 1) * (1 - Real.exp (-s * (1 + q * w / t))))) (Ioi 0) := by
          intro s hs
          have hs0 : 0 < s := mem_Ioi.mp hs
          have hnn : 0 ≤ F s t := by
            dsimp [F]
            have h1 : 0 ≤ densC c t := by dsimp [densC]; positivity
            have h2 : 0 ≤ s ^ (-p - 1) := Real.rpow_nonneg hs0.le _
            have h3 : 0 ≤ 1 - Real.exp (-s * (1 + q * w / t)) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
            exact mul_nonneg h1 (mul_nonneg h2 h3)
          exact Real.norm_of_nonneg hnn
        have hrpow := rpow_eq_integral_one_sub_exp hp0 hp1 hy
        dsimp only
        rw [setIntegral_congr_fun measurableSet_Ioi heq_s, integral_const_mul, hrpow]
        set J : ℝ := ∫ s in Ioi (0 : ℝ), s ^ (-p - 1) * (1 - Real.exp (-s * (1 + q * w / t)))
        field_simp [hG.ne', hp0.ne']
      have hdom : IntegrableOn
          (fun t : ℝ => (Real.Gamma (1 - p) / p) * (densC c t + (q * w) * (densC c t / t))) (Ioi 0) :=
        ((integrableOn_densC hc).add ((integrableOn_inv_mul_densC hc).const_mul (q * w))).const_mul _
      have hint_rhs : IntegrableOn (fun t => (Real.Gamma (1 - p) / p) * (densC c t * (1 + q * w / t) ^ p)) (Ioi 0) := by
        refine Integrable.mono' hdom ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          intro t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          have htne : t ≠ 0 := ht0.ne'
          have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero htne
          have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
          have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
          have hy : 1 + q * w / t ≠ 0 := by positivity
          have hdens_c : ContinuousAt (fun x => Real.exp (-x / 2 - c ^ 2 / (2 * x) + c) / Real.sqrt x) t := by
            fun_prop (disch := assumption)
          have hpow_c : ContinuousAt (fun x : ℝ => (1 + q * w / x) ^ p) t :=
            (ContinuousAt.rpow_const (by fun_prop (disch := assumption)) (Or.inl hy))
          exact (continuousAt_const.mul (hdens_c.mul hpow_c)).continuousWithinAt
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
          have ht0 : 0 < t := mem_Ioi.mp ht
          have hnn : 0 ≤ (Real.Gamma (1 - p) / p) * (densC c t * (1 + q * w / t) ^ p) := by
            have hd : 0 ≤ densC c t := by dsimp [densC]; positivity
            have hy : 0 ≤ 1 + q * w / t := by positivity
            exact mul_nonneg (div_nonneg hG.le hp0.le) (mul_nonneg hd (Real.rpow_nonneg hy _))
          rw [Real.norm_of_nonneg hnn]
          have hy1 : 1 ≤ 1 + q * w / t := by linarith [div_pos (mul_pos hq hw) ht0]
          have hpow_le : (1 + q * w / t) ^ p ≤ 1 + q * w / t := by
            calc (1 + q * w / t) ^ p ≤ (1 + q * w / t) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hy1 hp1.le
              _ = 1 + q * w / t := Real.rpow_one _
          have hd : 0 ≤ densC c t := by dsimp [densC]; positivity
          calc (Real.Gamma (1 - p) / p) * (densC c t * (1 + q * w / t) ^ p)
              ≤ (Real.Gamma (1 - p) / p) * (densC c t * (1 + q * w / t)) := by gcongr
            _ = (Real.Gamma (1 - p) / p) * (densC c t + (q * w) * (densC c t / t)) := by ring
      exact MeasureTheory.IntegrableOn.congr_fun hint_rhs (fun t ht => (hnorm_eq ht).symm) measurableSet_Ioi
  have hLHS :
      (∫ t in Ioi (0 : ℝ), (1 + q * w / t) ^ p * densC c t) =
        (p / Real.Gamma (1 - p)) * ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F s t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hy : 0 < 1 + q * w / t := by positivity
    rw [rpow_eq_integral_one_sub_exp hp0 hp1 hy]
    have hmul : densC c t * ∫ s in Ioi (0 : ℝ), s ^ (-p - 1) * (1 - Real.exp (-s * (1 + q * w / t))) =
        ∫ s in Ioi (0 : ℝ), F s t := (integral_const_mul (densC c t) _).symm
    rw [show (p / Real.Gamma (1 - p)) * (∫ s in Ioi 0, s ^ (-p - 1) * (1 - Real.exp (-s * (1 + q * w / t)))) * densC c t =
        (p / Real.Gamma (1 - p)) * (densC c t * ∫ s in Ioi 0, s ^ (-p - 1) * (1 - Real.exp (-s * (1 + q * w / t)))) by ring,
      hmul]
  have hRHS_s : ∀ s ∈ Ioi (0 : ℝ),
      (∫ t in Ioi (0 : ℝ), F s t) = Real.sqrt (2 * Real.pi) * (s ^ (-p - 1) * (1 - Real.exp (-H s))) := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hpull : (∫ t in Ioi (0 : ℝ), F s t) =
        s ^ (-p - 1) * ∫ t in Ioi (0 : ℝ), (densC c t - Real.exp (-s + c) * (Real.exp (-(1 / 2 : ℝ) * t - (c ^ 2 / 2 + q * w * s) / t) / Real.sqrt t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      have he1 : (-t / 2 - c ^ 2 / (2 * t) + c) + (-s * (1 + q * w / t)) =
          (-s + c) + (-(1 / 2 : ℝ) * t - (c ^ 2 / 2 + q * w * s) / t) := by
        field_simp [ht0.ne']; ring
      have hexp_eq : densC c t * Real.exp (-s * (1 + q * w / t)) =
          Real.exp (-s + c) * (Real.exp (-(1 / 2 : ℝ) * t - (c ^ 2 / 2 + q * w * s) / t) / Real.sqrt t) := by
        dsimp [densC]
        calc Real.exp (-t / 2 - c ^ 2 / (2 * t) + c) / Real.sqrt t * Real.exp (-s * (1 + q * w / t))
            = (Real.exp (-t / 2 - c ^ 2 / (2 * t) + c) * Real.exp (-s * (1 + q * w / t))) / Real.sqrt t := by ring
          _ = Real.exp ((-t / 2 - c ^ 2 / (2 * t) + c) + (-s * (1 + q * w / t))) / Real.sqrt t := by
              rw [← Real.exp_add]
          _ = Real.exp ((-s + c) + (-(1 / 2 : ℝ) * t - (c ^ 2 / 2 + q * w * s) / t)) / Real.sqrt t := by
              rw [he1]
          _ = (Real.exp (-s + c) * Real.exp (-(1 / 2 : ℝ) * t - (c ^ 2 / 2 + q * w * s) / t)) / Real.sqrt t := by
              rw [Real.exp_add]
          _ = Real.exp (-s + c) * (Real.exp (-(1 / 2 : ℝ) * t - (c ^ 2 / 2 + q * w * s) / t) / Real.sqrt t) := by ring
      dsimp [F]
      calc densC c t * (s ^ (-p - 1) * (1 - Real.exp (-s * (1 + q * w / t))))
          = s ^ (-p - 1) * (densC c t - densC c t * Real.exp (-s * (1 + q * w / t))) := by ring
        _ = s ^ (-p - 1) * (densC c t - Real.exp (-s + c) * (Real.exp (-(1 / 2 : ℝ) * t - (c ^ 2 / 2 + q * w * s) / t) / Real.sqrt t)) := by
            rw [hexp_eq]
    have hint1 : IntegrableOn (densC c) (Ioi 0) := integrableOn_densC hc
    have hint2 : IntegrableOn (fun t => Real.exp (-s + c) * (Real.exp (-(1 / 2 : ℝ) * t - (c ^ 2 / 2 + q * w * s) / t) / Real.sqrt t)) (Ioi 0) :=
      (integrableOn_inv_gaussian (by norm_num : (0 : ℝ) < 1 / 2) (by positivity)).const_mul _
    have hsub := integral_sub hint1 hint2
    rw [hpull, hsub, integral_densC hc, integral_const_mul,
      integral_inv_gaussian (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < c ^ 2 / 2 + q * w * s)]
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    have hsq : 2 * Real.sqrt ((1 / 2 : ℝ) * (c ^ 2 / 2 + q * w * s)) = Real.sqrt (c ^ 2 + 2 * q * w * s) := by
      have harg : (1 / 2 : ℝ) * (c ^ 2 / 2 + q * w * s) = (c ^ 2 + 2 * q * w * s) / 4 := by ring
      rw [harg, Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num]
      ring
    rw [hpi, show -2 * Real.sqrt ((1 / 2 : ℝ) * (c ^ 2 / 2 + q * w * s)) = -Real.sqrt (c ^ 2 + 2 * q * w * s) by linarith,
      show Real.exp (-s + c) * (Real.sqrt (2 * Real.pi) * Real.exp (-Real.sqrt (c ^ 2 + 2 * q * w * s))) =
        Real.sqrt (2 * Real.pi) * (Real.exp (-s + c) * Real.exp (-Real.sqrt (c ^ 2 + 2 * q * w * s))) by ring,
      ← Real.exp_add, show -s + c + -Real.sqrt (c ^ 2 + 2 * q * w * s) = -H s by dsimp [H]; ring]
    ring
  have hswap : (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F s t) =
      ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F s t := by
    change ∫ t, ∫ s, F s t ∂μ ∂μ = ∫ s, ∫ t, F s t ∂μ ∂μ
    exact (MeasureTheory.integral_integral_swap hint_prod).symm
  rw [hLHS, hswap, setIntegral_congr_fun measurableSet_Ioi hRHS_s, integral_const_mul]
  ring

lemma sigma_H_deriv {q w c : ℝ} (hq : 0 < q) (hw : 0 < w) (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun t : ℝ => t - c + Real.sqrt (c ^ 2 + 2 * q * w * t))
      (1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * s)) s := by
  have hrad : 0 < c ^ 2 + 2 * q * w * s := by positivity
  have hd_lin : HasDerivAt (fun t : ℝ => t - c) 1 s := (hasDerivAt_id s).sub_const c
  have hd_in : HasDerivAt (fun t : ℝ => c ^ 2 + 2 * q * w * t) (2 * q * w) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * q * w)).const_add (c ^ 2)
  have hd_sq : HasDerivAt (fun t : ℝ => Real.sqrt (c ^ 2 + 2 * q * w * t))
      ((2 * q * w) / (2 * Real.sqrt (c ^ 2 + 2 * q * w * s))) s := hd_in.sqrt hrad.ne'
  have htot := hd_lin.add hd_sq
  refine htot.congr_deriv ?_
  have hs0 : Real.sqrt (c ^ 2 + 2 * q * w * s) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  field_simp [hs0]

lemma integrableOn_sigma_H {p q w c : ℝ} (hp1 : p < 1) (hq : 0 < q) (hw : 0 < w) (hc : 0 < c) :
    IntegrableOn (fun s : ℝ =>
      (1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * s)) *
        Real.exp (-(s - c + Real.sqrt (c ^ 2 + 2 * q * w * s))) * s ^ (-p)) (Ioi 0) := by
  have hdom : IntegrableOn (fun s : ℝ => (1 + q * w / c) * (Real.exp (-1 * s) * s ^ ((1 - p) - 1))) (Ioi 0) :=
    (OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow zero_lt_one (by linarith : 0 < 1 - p)).const_mul
      (1 + q * w / c)
  refine Integrable.mono' hdom ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hs_ne : s ≠ 0 := hs0.ne'
    have hsq : Real.sqrt (c ^ 2 + 2 * q * w * s) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hc1 : ContinuousAt (fun t : ℝ => 1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * t)) s := by
      fun_prop (disch := assumption)
    have hc2 : ContinuousAt (fun t : ℝ => Real.exp (-(t - c + Real.sqrt (c ^ 2 + 2 * q * w * t)))) s := by
      fun_prop
    have hc3 : ContinuousAt (fun t : ℝ => t ^ (-p)) s :=
      Real.continuousAt_rpow_const s (-p) (Or.inl hs_ne)
    exact ((hc1.mul hc2).mul hc3).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hS : c ≤ Real.sqrt (c ^ 2 + 2 * q * w * s) :=
      Real.le_sqrt_of_sq_le (by linarith [mul_pos (mul_pos hq hw) hs0])
    have hnn : 0 ≤ (1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * s)) *
        Real.exp (-(s - c + Real.sqrt (c ^ 2 + 2 * q * w * s))) * s ^ (-p) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hH1 : 1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * s) ≤ 1 + q * w / c := by
      gcongr
    have hHs : s ≤ s - c + Real.sqrt (c ^ 2 + 2 * q * w * s) := by linarith
    have hexp : Real.exp (-(s - c + Real.sqrt (c ^ 2 + 2 * q * w * s))) ≤ Real.exp (-s) :=
      Real.exp_le_exp.mpr (by linarith)
    calc (1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * s)) *
          Real.exp (-(s - c + Real.sqrt (c ^ 2 + 2 * q * w * s))) * s ^ (-p)
        ≤ (1 + q * w / c) * Real.exp (-s) * s ^ (-p) := by gcongr
      _ = (1 + q * w / c) * (Real.exp (-1 * s) * s ^ ((1 - p) - 1)) := by
          rw [show (1 - p : ℝ) - 1 = -p by ring, show (-1 : ℝ) * s = -s by ring]
          ring

lemma sigma_ibp_eq {p q w c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hw : 0 < w) (hc : 0 < c) :
    let H : ℝ → ℝ := fun s => s - c + Real.sqrt (c ^ 2 + 2 * q * w * s)
    let H' : ℝ → ℝ := fun s => 1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * s)
    (p / Real.Gamma (1 - p)) * ∫ s in Ioi (0 : ℝ), s ^ (-p - 1) * (1 - Real.exp (-H s)) =
      (Real.Gamma (1 - p))⁻¹ * ∫ s in Ioi (0 : ℝ), H' s * Real.exp (-H s) * s ^ (-p) := by
  intro H H'
  let u : ℝ → ℝ := fun s => 1 - Real.exp (-H s)
  let u' : ℝ → ℝ := fun s => H' s * Real.exp (-H s)
  let v : ℝ → ℝ := fun s => -p⁻¹ * s ^ (-p)
  let v' : ℝ → ℝ := fun s => s ^ (-p - 1)
  have hu : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt u (u' s) s := by
    intro s hs
    have hdH := sigma_H_deriv hq hw hc s (mem_Ioi.mp hs).le
    have hd := (hdH.neg.exp).const_sub (1 : ℝ)
    change HasDerivAt u _ s at hd
    refine hd.congr_deriv ?_
    dsimp [u', H']
    ring
  have hv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt v (v' s) s := by
    intro s hs
    have hd := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl (mem_Ioi.mp hs).ne')).const_mul (-p⁻¹)
    change HasDerivAt v _ s at hd
    refine hd.congr_deriv ?_
    dsimp [v']
    field_simp [hp0.ne']
  have hH_bounds : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ H s ∧ H s ≤ (1 + q * w / c) * s := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hS1 : c ≤ Real.sqrt (c ^ 2 + 2 * q * w * s) :=
      Real.le_sqrt_of_sq_le (by linarith [mul_pos (mul_pos hq hw) hs0])
    have hS2 : Real.sqrt (c ^ 2 + 2 * q * w * s) - c ≤ (q * w / c) * s := by
      have hsum : 0 < Real.sqrt (c ^ 2 + 2 * q * w * s) + c := by linarith
      have hsq : Real.sqrt (c ^ 2 + 2 * q * w * s) ^ 2 = c ^ 2 + 2 * q * w * s :=
        Real.sq_sqrt (by positivity)
      have hnum : (Real.sqrt (c ^ 2 + 2 * q * w * s) - c) * (Real.sqrt (c ^ 2 + 2 * q * w * s) + c) =
          2 * q * w * s := by nlinarith
      have hfrac : Real.sqrt (c ^ 2 + 2 * q * w * s) - c =
          (2 * q * w * s) / (Real.sqrt (c ^ 2 + 2 * q * w * s) + c) := by
        rw [eq_div_iff hsum.ne']; exact hnum
      rw [hfrac]
      calc (2 * q * w * s) / (Real.sqrt (c ^ 2 + 2 * q * w * s) + c)
          ≤ (2 * q * w * s) / (c + c) := by gcongr
        _ = (q * w / c) * s := by field_simp [hc.ne']; ring
    constructor
    · dsimp [H]; linarith
    · dsimp [H]; linarith
  have huv' : IntegrableOn (u * v') (Ioi 0) := by
    have h01 : IntegrableOn (u * v') (Ioc 0 1) := by
      have hdom : IntegrableOn (fun s : ℝ => (1 + q * w / c) * s ^ (-p)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -p)).1.const_mul _
      refine Integrable.mono' hdom ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro s hs
        have hs0 : s ≠ 0 := hs.1.ne'
        have hc_u : ContinuousAt u s := by dsimp [u, H]; fun_prop
        have hc_v : ContinuousAt v' s := Real.continuousAt_rpow_const s (-p - 1) (Or.inl hs0)
        exact (hc_u.mul hc_v).continuousWithinAt
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs => ?_)
        have hs0 : 0 < s := hs.1
        obtain ⟨hH0, hHs⟩ := hH_bounds s hs0
        have hu0 : 0 ≤ u s := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        have hu_le : u s ≤ H s := by linarith [Real.add_one_le_exp (-H s)]
        have hnn : 0 ≤ (u * v') s := mul_nonneg hu0 (Real.rpow_nonneg hs0.le _)
        rw [Real.norm_of_nonneg hnn]
        have hpow : s * s ^ (-p - 1) = s ^ (-p) := by
          calc s * s ^ (-p - 1) = s ^ (1 : ℝ) * s ^ (-p - 1) := by rw [Real.rpow_one]
            _ = s ^ (1 + (-p - 1)) := (Real.rpow_add hs0 1 (-p - 1)).symm
            _ = s ^ (-p) := by rw [show (1 : ℝ) + (-p - 1) = -p by ring]
        change u s * v' s ≤ _
        calc u s * v' s ≤ ((1 + q * w / c) * s) * s ^ (-p - 1) := by
                gcongr; exact hu_le.trans hHs
          _ = (1 + q * w / c) * (s * s ^ (-p - 1)) := by ring
          _ = (1 + q * w / c) * s ^ (-p) := by rw [hpow]
    have h1inf : IntegrableOn (u * v') (Ioi 1) := by
      have hdom : IntegrableOn (fun s : ℝ => s ^ (-p - 1)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine Integrable.mono' hdom ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro s hs
        have hs0 : s ≠ 0 := (lt_trans zero_lt_one (mem_Ioi.mp hs)).ne'
        have hc_u : ContinuousAt u s := by dsimp [u, H]; fun_prop
        have hc_v : ContinuousAt v' s := Real.continuousAt_rpow_const s (-p - 1) (Or.inl hs0)
        exact (hc_u.mul hc_v).continuousWithinAt
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
        have hs0 : 0 < s := lt_trans zero_lt_one (mem_Ioi.mp hs)
        obtain ⟨hH0, _⟩ := hH_bounds s hs0
        have hu0 : 0 ≤ u s := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        have hu1 : u s ≤ 1 := by linarith [Real.exp_pos (-H s)]
        change ‖u s * s ^ (-p - 1)‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg hu0, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hs0.le _) hu1
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h01.union h1inf
  have hu'v : IntegrableOn (u' * v) (Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun ((integrableOn_sigma_H hp1 hq hw hc).const_mul (-p⁻¹))
      (fun s _ => by change -p⁻¹ * (H' s * Real.exp (-H s) * s ^ (-p)) = (u' * v) s; dsimp [u', v]; ring)
      measurableSet_Ioi
  have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun s : ℝ => p⁻¹ * (1 + q * w / c) * s ^ (1 - p)) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun s : ℝ => p⁻¹ * (1 + q * w / c) * s ^ (1 - p)) (𝓝 0) (𝓝 0) := by
        have h0 := ((Real.continuousAt_rpow_const 0 (1 - p) (Or.inr (by linarith : 0 ≤ 1 - p))).tendsto.const_mul
          (p⁻¹ * (1 + q * w / c)))
        rwa [Real.zero_rpow (by linarith), mul_zero] at h0
      exact ht0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hup
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    obtain ⟨hH0, hHs⟩ := hH_bounds s hs0
    have hu0 : 0 ≤ u s := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hu_le : u s ≤ (1 + q * w / c) * s := (by linarith [Real.add_one_le_exp (-H s)] : u s ≤ H s).trans hHs
    change ‖u s * (-p⁻¹ * s ^ (-p))‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hu0,
      Real.norm_of_nonneg (inv_nonneg.mpr hp0.le), Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have hpow : s * s ^ (-p) = s ^ (1 - p) := by
      calc s * s ^ (-p) = s ^ (1 : ℝ) * s ^ (-p) := by rw [Real.rpow_one]
        _ = s ^ (1 - p) := by rw [← Real.rpow_add hs0, sub_eq_add_neg]
    calc u s * (p⁻¹ * s ^ (-p)) ≤ ((1 + q * w / c) * s) * (p⁻¹ * s ^ (-p)) := by gcongr
      _ = p⁻¹ * (1 + q * w / c) * (s * s ^ (-p)) := by ring
      _ = p⁻¹ * (1 + q * w / c) * s ^ (1 - p) := by rw [hpow]
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    have hup : Tendsto (fun s : ℝ => p⁻¹ * s ^ (-p)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hp0).const_mul p⁻¹
    refine squeeze_zero_norm' ?_ hup
    refine eventually_atTop.mpr ⟨1, fun s hs1 => ?_⟩
    have hs0 : 0 < s := by linarith
    obtain ⟨hH0, _⟩ := hH_bounds s hs0
    have hu0 : 0 ≤ u s := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hu1 : u s ≤ 1 := by linarith [Real.exp_pos (-H s)]
    change ‖u s * (-p⁻¹ * s ^ (-p))‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hu0,
      Real.norm_of_nonneg (inv_nonneg.mpr hp0.le), Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    exact mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hp0.le) (Real.rpow_nonneg hs0.le _)) hu1
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  have hswap_l : (∫ s in Ioi (0 : ℝ), s ^ (-p - 1) * (1 - Real.exp (-H s))) =
      ∫ s in Ioi (0 : ℝ), u s * v' s :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ => by dsimp [u, v']; ring
  have hswap_r : (∫ s in Ioi (0 : ℝ), u' s * v s) =
      (-p⁻¹) * ∫ s in Ioi (0 : ℝ), H' s * Real.exp (-H s) * s ^ (-p) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by dsimp [u', v]; ring
  rw [hswap_l, hibp, hswap_r]
  field_simp [hp0.ne']
  ring

theorem sigma_common_rep {p q w ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hw : 0 < w) (hε : 0 < ε) :
    let x : ℝ := (1 + ε)⁻¹
    let R : ℝ := 2 / (w * (1 + ε) ^ 2)
    let dens_q : ℝ → ℝ := fun t =>
      Real.exp (-t / 2 - (q * ε * w) ^ 2 / (2 * t) + q * ε * w) / Real.sqrt t
    (∫ t in Ioi (0 : ℝ), (ε * w + w * (q * ε * w / t)) ^ p * dens_q t) /
        (∫ t in Ioi (0 : ℝ), dens_q t) =
      (ε * w) ^ p * ∫ u in Ioi (0 : ℝ), fT p q u * (1 - x * chi (R * u)) ^ (-p) := by
  intro x R dens_q
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by dsimp [x]; rw [inv_lt_one_iff₀]; right; linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hc : 0 < q * ε * w := by positivity
  have hG : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  set c : ℝ := q * ε * w
  have hdens_eq : (dens_q : ℝ → ℝ) = densC c := rfl
  have hden_int : (∫ t in Ioi (0 : ℝ), dens_q t) = Real.sqrt (2 * Real.pi) :=
    integral_densC hc
  have hnum_eq :
      (∫ t in Ioi (0 : ℝ), (ε * w + w * (q * ε * w / t)) ^ p * dens_q t) =
        (ε * w) ^ p * ∫ t in Ioi (0 : ℝ), (1 + q * w / t) ^ p * densC c t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hfac : ε * w + w * (q * ε * w / t) = (ε * w) * (1 + q * w / t) := by ring
    rw [hfac, Real.mul_rpow (by positivity) (by positivity)]
    dsimp [dens_q, densC, c]
    ring
  rw [hnum_eq, hden_int, sigma_fubini_eq hp0 hp1 hq hw hε]
  have hcancel (I : ℝ) :
      ((ε * w) ^ p * (Real.sqrt (2 * Real.pi) * (p / Real.Gamma (1 - p)) * I)) / Real.sqrt (2 * Real.pi) =
        (ε * w) ^ p * ((p / Real.Gamma (1 - p)) * I) := by
    have hpi0 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpi0]
  rw [hcancel _, sigma_ibp_eq hp0 hp1 hq hw hc]
  let H : ℝ → ℝ := fun s => s - c + Real.sqrt (c ^ 2 + 2 * q * w * s)
  let H' : ℝ → ℝ := fun s => 1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * s)
  let g : ℝ → ℝ := fun s => H' s * Real.exp (-H s) * s ^ (-p)
  let τ : ℝ → ℝ := fun u => q * u - q * w * (1 + ε) * (Real.sqrt (1 + R * u) - 1)
  let τ' : ℝ → ℝ := fun u => q * (1 - x / Real.sqrt (1 + R * u))
  have hτ0 : τ 0 = 0 := by dsimp [τ]; simp
  have hτ_cont : ContinuousOn τ (Ici 0) := by
    dsimp [τ]
    exact ((continuous_const.mul continuous_id).sub
      (continuous_const.mul (((continuous_const.add (continuous_const.mul continuous_id)).sqrt).sub
        continuous_const))).continuousOn
  have hτ_chi : ∀ u ∈ Ioi (0 : ℝ), τ u = q * u * (1 - x * chi (R * u)) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hRu : 0 < R * u := mul_pos hR hu0
    have hcm := chi_mul_eq hRu
    have hRu_eq : Real.sqrt (1 + R * u) - 1 = (R * u / 2) * chi (R * u) := by linarith
    dsimp [τ]
    rw [hRu_eq]
    have hcoeff : q * w * (1 + ε) * (R / 2) = q * x := by
      dsimp [R, x]
      field_simp [hw.ne', (show 1 + ε ≠ 0 by linarith)]
    calc q * u - q * w * (1 + ε) * (R * u / 2 * chi (R * u))
        = q * u - (q * w * (1 + ε) * (R / 2)) * (u * chi (R * u)) := by ring
      _ = q * u - (q * x) * (u * chi (R * u)) := by rw [hcoeff]
      _ = q * u * (1 - x * chi (R * u)) := by ring
  have hτ_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < τ u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [hτ_chi u hu]
    have hcle : chi (R * u) ≤ 1 := chi_le_one (mul_pos hR hu0).le
    have h1mx : 0 < 1 - x * chi (R * u) := by nlinarith
    exact mul_pos (mul_pos hq hu0) h1mx
  have hτ_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ τ u := fun u hu => by
    rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu0
    · rw [hτ0]
    · exact (hτ_pos u hu0).le
  have hτ_tend : Tendsto τ atTop atTop := by
    have hlin : Tendsto (fun u : ℝ => q * (1 - x) * u) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    refine tendsto_atTop_mono' atTop ?_ hlin
    refine eventually_atTop.mpr ⟨1, fun u hu1 => ?_⟩
    have hu0 : 0 < u := by linarith
    rw [hτ_chi u hu0]
    have hcle : chi (R * u) ≤ 1 := chi_le_one (mul_pos hR hu0).le
    have h1mx : 1 - x ≤ 1 - x * chi (R * u) := by nlinarith
    have hqu : 0 ≤ q * u := by positivity
    calc q * (1 - x) * u = (q * u) * (1 - x) := by ring
      _ ≤ (q * u) * (1 - x * chi (R * u)) := by gcongr
  have hτ_hasDeriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt τ (τ' u) u := by
    intro u hu
    have hrad : 0 < 1 + R * u := by linarith [mul_nonneg hR.le (mem_Ici.mp hu)]
    have hd1 : HasDerivAt (fun t : ℝ => q * t) q u := by
      simpa using (hasDerivAt_id u).const_mul q
    have hd_in : HasDerivAt (fun t : ℝ => 1 + R * t) R u := by
      simpa using ((hasDerivAt_id u).const_mul R).const_add (1 : ℝ)
    have hd_sq : HasDerivAt (fun t : ℝ => Real.sqrt (1 + R * t) - 1)
        (R / (2 * Real.sqrt (1 + R * u))) u := (hd_in.sqrt hrad.ne').sub_const 1
    have htot := hd1.sub (hd_sq.const_mul (q * w * (1 + ε)))
    change HasDerivAt τ _ u at htot
    refine htot.congr_deriv ?_
    dsimp [τ', R, x]
    have hsq : Real.sqrt (1 + 2 / (w * (1 + ε) ^ 2) * u) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    field_simp [hw.ne', (show 1 + ε ≠ 0 by linarith), hsq]
  have hτ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt τ (τ' u) (Ioi u) u :=
    fun u hu => (hτ_hasDeriv u (Ioi_subset_Ici_self hu)).hasDerivWithinAt
  have hHτ : ∀ u ∈ Ici (0 : ℝ), H (τ u) = q * u := by
    intro u hu
    have hRu : 0 ≤ 1 + R * u := by linarith [mul_nonneg hR.le (mem_Ici.mp hu)]
    set S : ℝ := Real.sqrt (1 + R * u)
    have hS1 : 1 ≤ S := Real.one_le_sqrt.mpr (by linarith [mul_nonneg hR.le (mem_Ici.mp hu)])
    have hS_sq : S ^ 2 = 1 + R * u := Real.sq_sqrt hRu
    have hdiff_nn : 0 ≤ q * w * (1 + ε) * S - q * w := by
      have h1 : q * w ≤ q * w * (1 + ε) := by nlinarith
      have h2 : q * w * (1 + ε) * 1 ≤ q * w * (1 + ε) * S :=
        mul_le_mul_of_nonneg_left hS1 (by positivity)
      linarith
    have hdiff_eq : q * u + c - τ u = q * w * (1 + ε) * S - q * w := by
      dsimp [τ, c]
      change q * u + q * ε * w - (q * u - q * w * (1 + ε) * (S - 1)) = q * w * (1 + ε) * S - q * w
      ring
    have hrad_sq : c ^ 2 + 2 * q * w * τ u = (q * u + c - τ u) ^ 2 := by
      rw [hdiff_eq]
      have hRw : R * (w * (1 + ε) ^ 2) = 2 := by
        dsimp [R]; field_simp [hw.ne', (show 1 + ε ≠ 0 by linarith)]
      have hτS : τ u = q * u - q * w * (1 + ε) * (S - 1) := rfl
      rw [hτS]
      dsimp [c]
      calc (q * ε * w) ^ 2 + 2 * q * w * (q * u - q * w * (1 + ε) * (S - 1))
          = q ^ 2 * w ^ 2 * (ε ^ 2 + 2 * ε + 2) + 2 * q ^ 2 * w * u - 2 * q ^ 2 * w ^ 2 * (1 + ε) * S := by ring
        _ = q ^ 2 * w ^ 2 * ((1 + ε) ^ 2 + 1) + q ^ 2 * w ^ 2 * (1 + ε) ^ 2 * (R * u) -
              2 * q ^ 2 * w ^ 2 * (1 + ε) * S := by
            have h2u : 2 * q ^ 2 * w * u = q ^ 2 * w ^ 2 * (1 + ε) ^ 2 * (R * u) := by
              calc 2 * q ^ 2 * w * u = q ^ 2 * w * (2 * u) := by ring
                _ = q ^ 2 * w * (R * (w * (1 + ε) ^ 2) * u) := by rw [hRw]
                _ = q ^ 2 * w ^ 2 * (1 + ε) ^ 2 * (R * u) := by ring
            rw [h2u]; ring
        _ = q ^ 2 * w ^ 2 * (1 + ε) ^ 2 * (1 + R * u) - 2 * q ^ 2 * w ^ 2 * (1 + ε) * S + q ^ 2 * w ^ 2 := by ring
        _ = q ^ 2 * w ^ 2 * (1 + ε) ^ 2 * S ^ 2 - 2 * q ^ 2 * w ^ 2 * (1 + ε) * S + q ^ 2 * w ^ 2 := by rw [hS_sq]
        _ = (q * w * (1 + ε) * S - q * w) ^ 2 := by ring
    dsimp [H]
    rw [hrad_sq, Real.sqrt_sq (hdiff_eq ▸ hdiff_nn)]
    ring
  have hderiv_chain : ∀ u ∈ Ioi (0 : ℝ), H' (τ u) * τ' u = q := by
    intro u hu
    have hu_ici : u ∈ Ici 0 := Ioi_subset_Ici_self hu
    have hdH := sigma_H_deriv hq hw hc (τ u) (hτ_nonneg u hu_ici)
    have hd_comp : HasDerivAt (fun t : ℝ => H (τ t)) (H' (τ u) * τ' u) u :=
      HasDerivAt.comp u hdH (hτ_hasDeriv u hu_ici)
    have hd_lin : HasDerivAt (fun t : ℝ => q * t) q u := by
      simpa using (hasDerivAt_id u).const_mul q
    have h_ev : (fun t : ℝ => H (τ t)) =ᶠ[𝓝 u] (fun t : ℝ => q * t) := by
      filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hu)] with t ht
      exact hHτ t (Ioi_subset_Ici_self ht)
    exact (hd_comp.congr_of_eventuallyEq h_ev.symm).unique hd_lin
  have hg_cont : ContinuousOn g (τ '' Ioi 0) := by
    rintro s ⟨u, hu, rfl⟩
    have hs0 : 0 < τ u := hτ_pos u hu
    have hs_ne : (τ u) ≠ 0 := hs0.ne'
    have hsq : Real.sqrt (c ^ 2 + 2 * q * w * τ u) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith [mul_pos (mul_pos hq hw) hs0, sq_pos_of_pos hc])).ne'
    have hc1 : ContinuousAt H' (τ u) := by dsimp [H']; fun_prop (disch := assumption)
    have hc2 : ContinuousAt (fun s => Real.exp (-H s)) (τ u) := by dsimp [H]; fun_prop
    have hc3 : ContinuousAt (fun s : ℝ => s ^ (-p)) (τ u) :=
      Real.continuousAt_rpow_const (τ u) (-p) (Or.inl hs_ne)
    exact ((hc1.mul hc2).mul hc3).continuousWithinAt
  have hg1 : IntegrableOn g (τ '' Ici 0) := by
    have hsub : τ '' Ici 0 ⊆ Ici (0 : ℝ) := by
      rintro s ⟨u, hu, rfl⟩
      exact hτ_nonneg u hu
    exact ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_sigma_H hp1 hq hw hc)).mono_set hsub
  have heq_fT : EqOn (fun u => (g ∘ τ) u * τ' u)
      (fun u => Real.Gamma (1 - p) * (fT p q u * (1 - x * chi (R * u)) ^ (-p))) (Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hRu : 0 < R * u := mul_pos hR hu0
    have h1mx_pos : 0 < 1 - x * chi (R * u) := by
      have hcle : chi (R * u) ≤ 1 := chi_le_one hRu.le
      nlinarith
    have hrpow : (q * u * (1 - x * chi (R * u))) ^ (-p) =
        q ^ (-p) * u ^ (-p) * (1 - x * chi (R * u)) ^ (-p) := by
      rw [Real.mul_rpow (mul_pos hq hu0).le h1mx_pos.le, Real.mul_rpow hq.le hu0.le]
    have hqpow : q * q ^ (-p) = q ^ (1 - p) := by
      calc q * q ^ (-p) = q ^ (1 : ℝ) * q ^ (-p) := by rw [Real.rpow_one]
        _ = q ^ (1 - p) := by rw [← Real.rpow_add hq, sub_eq_add_neg]
    calc (g ∘ τ) u * τ' u
        = (H' (τ u) * τ' u) * Real.exp (-H (τ u)) * (τ u) ^ (-p) := by
            dsimp only [Function.comp_def, g]; ring
      _ = q * Real.exp (-(q * u)) * (q * u * (1 - x * chi (R * u))) ^ (-p) := by
            rw [hderiv_chain u hu, hHτ u (Ioi_subset_Ici_self hu), hτ_chi u hu]
      _ = q * Real.exp (-(q * u)) * (q ^ (-p) * u ^ (-p) * (1 - x * chi (R * u)) ^ (-p)) := by
            rw [hrpow]
      _ = (q * q ^ (-p)) * u ^ (-p) * Real.exp (-q * u) * (1 - x * chi (R * u)) ^ (-p) := by ring
      _ = q ^ (1 - p) * u ^ (-p) * Real.exp (-q * u) * (1 - x * chi (R * u)) ^ (-p) := by rw [hqpow]
      _ = Real.Gamma (1 - p) * (fT p q u * (1 - x * chi (R * u)) ^ (-p)) := by
            dsimp [fT]; field_simp [hG.ne']
  have hg2_ioi : IntegrableOn (fun u => (g ∘ τ) u * τ' u) (Ioi 0) := by
    have hdom : IntegrableOn (fun u => (Real.Gamma (1 - p) * (1 - x) ^ (-p)) * fT p q u) (Ioi 0) :=
      (integrableOn_fT hp1 hq).const_mul _
    have hint_rhs : IntegrableOn (fun u => Real.Gamma (1 - p) * (fT p q u * (1 - x * chi (R * u)) ^ (-p))) (Ioi 0) := by
      refine Integrable.mono' hdom ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro u hu
        have hu0 : 0 < u := mem_Ioi.mp hu
        have hRu : 0 < R * u := mul_pos hR hu0
        have h1mx_pos : 0 < 1 - x * chi (R * u) := by
          have hcle : chi (R * u) ≤ 1 := chi_le_one hRu.le
          nlinarith
        have hune : u ≠ 0 := hu0.ne'
        have hchi_den : 1 + Real.sqrt (1 + R * u) ≠ 0 := by positivity
        have h1mx_ne : 1 - x * chi (R * u) ≠ 0 := h1mx_pos.ne'
        have hcfT : ContinuousAt (fT p q) u := by
          unfold fT
          exact ((continuousAt_const.mul (Real.continuousAt_rpow_const u (-p) (Or.inl hune))).mul (by fun_prop))
        have hcchi : ContinuousAt (fun t => (1 - x * chi (R * t)) ^ (-p)) u :=
          ContinuousAt.rpow_const
            (by unfold chi; fun_prop (disch := assumption)) (Or.inl h1mx_ne)
        exact (continuousAt_const.mul (hcfT.mul hcchi)).continuousWithinAt
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
        have hu0 : 0 < u := mem_Ioi.mp hu
        have hRu : 0 < R * u := mul_pos hR hu0
        have hcle : chi (R * u) ≤ 1 := chi_le_one hRu.le
        have h1mx : 1 - x ≤ 1 - x * chi (R * u) := by nlinarith
        have hpow_le : (1 - x * chi (R * u)) ^ (-p) ≤ (1 - x) ^ (-p) :=
          rpow_neg_le_rpow_neg (by linarith) h1mx hp0.le
        have h1mx_pos : 0 < 1 - x * chi (R * u) := by linarith
        have hfTu : 0 ≤ fT p q u := (fT_pos hp1 hq hu0).le
        have hnn : 0 ≤ Real.Gamma (1 - p) * (fT p q u * (1 - x * chi (R * u)) ^ (-p)) :=
          mul_nonneg hG.le (mul_nonneg hfTu (Real.rpow_nonneg h1mx_pos.le _))
        rw [Real.norm_of_nonneg hnn]
        calc Real.Gamma (1 - p) * (fT p q u * (1 - x * chi (R * u)) ^ (-p))
            ≤ Real.Gamma (1 - p) * (fT p q u * (1 - x) ^ (-p)) := by gcongr
          _ = (Real.Gamma (1 - p) * (1 - x) ^ (-p)) * fT p q u := by ring
    exact MeasureTheory.IntegrableOn.congr_fun hint_rhs (fun u hu => (heq_fT hu).symm) measurableSet_Ioi
  have hg2 : IntegrableOn (fun u => (g ∘ τ) u * τ' u) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hg2_ioi
  have hsub := MeasureTheory.integral_comp_mul_deriv_Ioi hτ_cont hτ_tend hτ_deriv hg_cont hg1 hg2
  rw [hτ0] at hsub
  rw [← hsub]
  rw [setIntegral_congr_fun measurableSet_Ioi heq_fT, integral_const_mul]
  field_simp [hG.ne']


lemma integrableOn_chi_mul_fU {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fun u : ℝ => chi u * fU p u) (Ioi 0) := by
  have hZ := Z_pos hp0 hp1
  refine Integrable.mono' (integrableOn_fU hp0 hp1) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have h1u : 1 + u ≠ 0 := by linarith
    have hsq : 1 + Real.sqrt (1 + u) ≠ 0 := by positivity
    have hc1 : ContinuousAt chi u := by unfold chi; fun_prop (disch := assumption)
    have hc2 : ContinuousAt (fU p) u := by
      unfold fU
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const u (-p) (Or.inl hu0.ne'))).div
        (continuousAt_const.add continuousAt_id) h1u
    exact (hc1.mul hc2).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hfU0 : 0 ≤ fU p u := by unfold fU; positivity
    have hc0 : 0 ≤ chi u := (chi_pos hu0.le).le
    have hc1 : chi u ≤ 1 := chi_le_one hu0.le
    rw [Real.norm_of_nonneg (mul_nonneg hc0 hfU0)]
    exact mul_le_of_le_one_left hfU0 hc1

lemma integrableOn_chi_mul_fT {p q : ℝ} (hp1 : p < 1) (hq : 0 < q) :
    IntegrableOn (fun u : ℝ => chi u * fT p q u) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_fT hp1 hq) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hsq : 1 + Real.sqrt (1 + u) ≠ 0 := by positivity
    have hc1 : ContinuousAt chi u := by unfold chi; fun_prop (disch := assumption)
    have hc2 : ContinuousAt (fT p q) u := by
      unfold fT
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const u (-p) (Or.inl hu0.ne'))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    exact (hc1.mul hc2).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hfT0 : 0 ≤ fT p q u := (fT_pos hp1 hq hu0).le
    have hc0 : 0 ≤ chi u := (chi_pos hu0.le).le
    have hc1 : chi u ≤ 1 := chi_le_one hu0.le
    rw [Real.norm_of_nonneg (mul_nonneg hc0 hfT0)]
    exact mul_le_of_le_one_left hfT0 hc1

theorem moment_fT {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) :
    (∫ u in Ioi (0 : ℝ), chi u * fT p r u) =
      (2 / p) * OMA.S_arxiv_2611_27863.onePointIntegral p r := by
  have hG : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ := fun u t =>
    (u ^ (-p - 1) * Real.exp (-r * u) * (1 - Real.exp (-t * u))) *
      (Real.exp (-t) * t ^ (-(3 / 2 : ℝ)))
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp [F, Function.uncurry]
    fun_prop
  have h_inner_t : ∀ t : ℝ, 0 < t →
      (∫ u in Ioi (0 : ℝ), F u t) = (Real.Gamma (1 - p) / p) * r ^ p *
        (Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * ((1 + t / r) ^ p - 1)) := by
    intro t ht0
    have heq_u : EqOn (fun u => F u t)
        (fun u => (Real.exp (-t) * t ^ (-(3 / 2 : ℝ))) *
          (u ^ (-p - 1) * (1 - Real.exp (-u * (r + t))) - u ^ (-p - 1) * (1 - Real.exp (-u * r)))) (Ioi 0) := by
      intro u _
      dsimp [F]
      have hexp : Real.exp (-r * u) * Real.exp (-t * u) = Real.exp (-u * (r + t)) := by
        rw [← Real.exp_add, show -r * u + -t * u = -u * (r + t) by ring]
      rw [show -u * r = -r * u by ring]
      calc (u ^ (-p - 1) * Real.exp (-r * u) * (1 - Real.exp (-t * u))) * (Real.exp (-t) * t ^ (-(3 / 2 : ℝ)))
          = (Real.exp (-t) * t ^ (-(3 / 2 : ℝ))) *
              (u ^ (-p - 1) * (1 - Real.exp (-r * u) * Real.exp (-t * u)) - u ^ (-p - 1) * (1 - Real.exp (-r * u))) := by ring
        _ = _ := by rw [hexp]
    have hi1 := integrableOn_exp_neg_mul_rpow_one_sub_exp (by positivity : 0 < r + t) hp0 hp1
    have hi2 := integrableOn_exp_neg_mul_rpow_one_sub_exp hr hp0 hp1
    have hhi1 : IntegrableOn (fun u => u ^ (-p - 1) * (1 - Real.exp (-u * (r + t)))) (Ioi 0) :=
      MeasureTheory.IntegrableOn.congr_fun hi1 (fun u _ => by rw [show -(r + t) * u = -u * (r + t) by ring]) measurableSet_Ioi
    have hhi2 : IntegrableOn (fun u => u ^ (-p - 1) * (1 - Real.exp (-u * r))) (Ioi 0) :=
      MeasureTheory.IntegrableOn.congr_fun hi2 (fun u _ => by rw [show -r * u = -u * r by ring]) measurableSet_Ioi
    have hsub := integral_sub hhi1 hhi2
    have heq_sub (y : ℝ) (hy : 0 < y) :
        (∫ u in Ioi (0 : ℝ), u ^ (-p - 1) * (1 - Real.exp (-u * y))) = (Real.Gamma (1 - p) / p) * y ^ p := by
      have hr_y := rpow_eq_integral_one_sub_exp hp0 hp1 hy
      set J := ∫ u in Ioi (0 : ℝ), u ^ (-p - 1) * (1 - Real.exp (-u * y))
      rw [hr_y]
      field_simp [hG.ne', hp0.ne']
    have hsplit : (r + t) ^ p - r ^ p = r ^ p * ((1 + t / r) ^ p - 1) := by
      have hmul : r + t = r * (1 + t / r) := by field_simp [hr.ne']
      rw [hmul, Real.mul_rpow hr.le (by positivity : 0 ≤ 1 + t / r)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq_u, integral_const_mul, hsub,
      heq_sub (r + t) (by positivity), heq_sub r hr, ← mul_sub, hsplit]
    ring
  have hint_prod : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
      have ht0 : 0 < t := mem_Ioi.mp ht
      have h1 := integrableOn_exp_neg_mul_rpow_one_sub_exp (by positivity : 0 < r + t) hp0 hp1
      have h2 := integrableOn_exp_neg_mul_rpow_one_sub_exp hr hp0 hp1
      have hdiff := (h1.sub h2).const_mul (Real.exp (-t) * t ^ (-(3 / 2 : ℝ)))
      refine MeasureTheory.IntegrableOn.congr_fun hdiff (fun u _ => ?_) measurableSet_Ioi
      dsimp [F]
      have hexp : Real.exp (-(r + t) * u) = Real.exp (-r * u) * Real.exp (-t * u) := by
        rw [← Real.exp_add, show -r * u + -t * u = -(r + t) * u by ring]
      rw [hexp]
      ring
    · have hnorm_eq : EqOn (fun t => ∫ u in Ioi (0 : ℝ), ‖F u t‖)
          (fun t => (Real.Gamma (1 - p) / p) * r ^ p *
            (Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * ((1 + t / r) ^ p - 1))) (Ioi 0) := by
        intro t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        have heq_norm : EqOn (fun u => ‖F u t‖) (fun u => F u t) (Ioi 0) := by
          intro u hu
          have hu0 : 0 < u := mem_Ioi.mp hu
          have hnn : 0 ≤ F u t := by
            dsimp [F]
            have h1 : 0 ≤ 1 - Real.exp (-t * u) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
            positivity
          exact Real.norm_of_nonneg hnn
        dsimp only
        rw [setIntegral_congr_fun measurableSet_Ioi heq_norm]
        exact h_inner_t t ht0
      have hdom : IntegrableOn
          (fun t : ℝ => ((Real.Gamma (1 - p) / p) * r ^ p * r⁻¹) *
            (Real.exp (-1 * t) * t ^ ((1 / 2 : ℝ) - 1))) (Ioi 0) :=
        (OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow zero_lt_one
          (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
      have hint_rhs : IntegrableOn
          (fun t => (Real.Gamma (1 - p) / p) * r ^ p *
            (Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * ((1 + t / r) ^ p - 1))) (Ioi 0) := by
        refine Integrable.mono' hdom ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          intro t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          have htne : t ≠ 0 := ht0.ne'
          have h1tr : 1 + t / r ≠ 0 := by positivity
          have hc1 : ContinuousAt (fun x => Real.exp (-x)) t := by fun_prop
          have hc2 : ContinuousAt (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) t :=
            Real.continuousAt_rpow_const t (-(3 / 2 : ℝ)) (Or.inl htne)
          have hc3_arg : ContinuousAt (fun x : ℝ => 1 + x / r) t := by fun_prop
          have hc3 : ContinuousAt (fun x : ℝ => (1 + x / r) ^ p - 1) t :=
            (hc3_arg.rpow_const (Or.inl h1tr)).sub continuousAt_const
          exact (continuousAt_const.mul ((hc1.mul hc2).mul hc3)).continuousWithinAt
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
          have ht0 : 0 < t := mem_Ioi.mp ht
          have h1tr : 1 ≤ 1 + t / r := by linarith [div_pos ht0 hr]
          have hpow1 : 1 ≤ (1 + t / r) ^ p := Real.one_le_rpow h1tr hp0.le
          have hpow2 : (1 + t / r) ^ p ≤ 1 + t / r := by
            calc (1 + t / r) ^ p ≤ (1 + t / r) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h1tr hp1.le
              _ = 1 + t / r := Real.rpow_one _
          have hnn : 0 ≤ (Real.Gamma (1 - p) / p) * r ^ p *
              (Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * ((1 + t / r) ^ p - 1)) := by
            have h1 : 0 ≤ (1 + t / r) ^ p - 1 := sub_nonneg.mpr hpow1
            positivity
          rw [Real.norm_of_nonneg hnn]
          have ht_pow : t ^ (-(3 / 2 : ℝ)) * t = t ^ ((1 / 2 : ℝ) - 1) := by
            calc t ^ (-(3 / 2 : ℝ)) * t = t ^ (-(3 / 2 : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = t ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add ht0 (-(3 / 2 : ℝ)) 1).symm
              _ = t ^ ((1 / 2 : ℝ) - 1) := by rw [show -(3 / 2 : ℝ) + 1 = (1 / 2 : ℝ) - 1 by ring]
          calc (Real.Gamma (1 - p) / p) * r ^ p *
                (Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * ((1 + t / r) ^ p - 1))
              ≤ (Real.Gamma (1 - p) / p) * r ^ p *
                  (Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * (t / r)) := by
                  gcongr; linarith
            _ = ((Real.Gamma (1 - p) / p) * r ^ p * r⁻¹) *
                  (Real.exp (-1 * t) * (t ^ (-(3 / 2 : ℝ)) * t)) := by
                  rw [show (-1 : ℝ) * t = -t by ring]; ring
            _ = ((Real.Gamma (1 - p) / p) * r ^ p * r⁻¹) *
                  (Real.exp (-1 * t) * t ^ ((1 / 2 : ℝ) - 1)) := by rw [ht_pow]
      exact MeasureTheory.IntegrableOn.congr_fun hint_rhs (fun t ht => (hnorm_eq ht).symm) measurableSet_Ioi
  have hLHS :
      (∫ u in Ioi (0 : ℝ), chi u * fT p r u) =
        (r ^ (1 - p) / (Real.Gamma (1 - p) * Real.sqrt Real.pi)) *
          ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F u t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hchi_eq : chi u = 2 * (Real.sqrt (1 + u) - 1) * u⁻¹ := by
      have hm := chi_mul_eq hu0
      field_simp [hu0.ne'] at hm ⊢
      linarith
    have hupow : u⁻¹ * u ^ (-p) = u ^ (-p - 1) := by
      calc u⁻¹ * u ^ (-p) = u ^ (-1 : ℝ) * u ^ (-p) := by rw [Real.rpow_neg_one]
        _ = u ^ (-1 + -p) := (Real.rpow_add hu0 (-1) (-p)).symm
        _ = u ^ (-p - 1) := by rw [show (-1 : ℝ) + -p = -p - 1 by ring]
    have hsqrt_int := integral_exp_neg_mul_rpow_neg_three_halves_one_sub_exp zero_lt_one hu0
    have hsqrt_eq : Real.sqrt (1 + u) - 1 =
        (2 * Real.sqrt Real.pi)⁻¹ *
          ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-t * u)) := by
      have hcon : (∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-u * t))) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-t * u)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => by
          rw [show (-1 : ℝ) * t = -t by ring, show -u * t = -t * u by ring]
      rw [hcon] at hsqrt_int
      rw [hsqrt_int, Real.sqrt_one]
      field_simp [hpi.ne']
    have hpull : (u ^ (-p - 1) * Real.exp (-r * u)) *
          ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-t * u)) =
        ∫ t in Ioi (0 : ℝ), F u t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp [F]; ring
    rw [hchi_eq]
    unfold fT
    calc (2 * (Real.sqrt (1 + u) - 1) * u⁻¹) *
          (r ^ (1 - p) / Real.Gamma (1 - p) * u ^ (-p) * Real.exp (-r * u))
        = (2 * (r ^ (1 - p) / Real.Gamma (1 - p))) *
            ((u⁻¹ * u ^ (-p)) * Real.exp (-r * u) * (Real.sqrt (1 + u) - 1)) := by ring
      _ = (2 * (r ^ (1 - p) / Real.Gamma (1 - p))) *
            (u ^ (-p - 1) * Real.exp (-r * u) * (Real.sqrt (1 + u) - 1)) := by rw [hupow]
      _ = (2 * (r ^ (1 - p) / Real.Gamma (1 - p))) * (2 * Real.sqrt Real.pi)⁻¹ *
            ((u ^ (-p - 1) * Real.exp (-r * u)) *
              ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-t * u))) := by
            rw [hsqrt_eq]; ring
      _ = (r ^ (1 - p) / (Real.Gamma (1 - p) * Real.sqrt Real.pi)) *
            ∫ t in Ioi (0 : ℝ), F u t := by
            rw [hpull]; field_simp [hG.ne', hpi.ne']
  have hswap : (∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F u t) =
      ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), F u t := by
    change ∫ u, ∫ t, F u t ∂μ ∂μ = ∫ t, ∫ u, F u t ∂μ ∂μ
    exact MeasureTheory.integral_integral_swap hint_prod
  have hRHS_inner : EqOn (fun t => ∫ u in Ioi (0 : ℝ), F u t)
      (fun t => (Real.Gamma (1 - p) / p) * r ^ p *
        (Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * ((1 + t / r) ^ p - 1))) (Ioi 0) :=
    fun t ht => h_inner_t t (mem_Ioi.mp ht)
  rw [hLHS, hswap, setIntegral_congr_fun measurableSet_Ioi hRHS_inner, integral_const_mul]
  have hrpow : r ^ (1 - p) * r ^ p = r := by
    calc r ^ (1 - p) * r ^ p = r ^ ((1 - p) + p) := (Real.rpow_add hr (1 - p) p).symm
      _ = r ^ (1 : ℝ) := by rw [show (1 - p : ℝ) + p = 1 by ring]
      _ = r := Real.rpow_one r
  have hmove_r : r * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-(3 / 2 : ℝ)) * ((1 + t / r) ^ p - 1) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (r * ((1 + v / r) ^ p - 1)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ => by ring
  have hconst :
      (r ^ (1 - p) / (Real.Gamma (1 - p) * Real.sqrt Real.pi)) * (Real.Gamma (1 - p) / p * r ^ p) =
        (2 / p) * (1 / (2 * Real.sqrt Real.pi)) * r := by
    calc (r ^ (1 - p) / (Real.Gamma (1 - p) * Real.sqrt Real.pi)) * (Real.Gamma (1 - p) / p * r ^ p)
        = ((1 / (p * Real.sqrt Real.pi)) * (Real.Gamma (1 - p) / Real.Gamma (1 - p))) * (r ^ (1 - p) * r ^ p) := by ring
      _ = ((1 / (p * Real.sqrt Real.pi)) * 1) * r := by rw [div_self hG.ne', hrpow]
      _ = (2 / p) * (1 / (2 * Real.sqrt Real.pi)) * r := by ring
  rw [OMA.R_arxiv_2611_27863_R1.onePointIntegral_eq_rescaled (p := p) hr, ← hmove_r,
    ← mul_assoc (r ^ (1 - p) / (Real.Gamma (1 - p) * Real.sqrt Real.pi)), hconst]
  ring

theorem moment_fU {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∫ u in Ioi (0 : ℝ), chi u * fU p u) =
      (2 / p) * OMA.S_arxiv_2611_27863.onePointTarget p := by
  have hZ := Z_pos hp0 hp1
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp0
  have hG1p : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let g : ℝ → ℝ := fun u => (1 + u) ^ (-(1 / 2 : ℝ)) - (1 + u) ^ (-1 : ℝ)
  let g' : ℝ → ℝ := fun u => -(1 / 2 : ℝ) * (1 + u) ^ (-(3 / 2 : ℝ)) + (1 + u) ^ (-2 : ℝ)
  let v : ℝ → ℝ := fun u => -p⁻¹ * u ^ (-p)
  let v' : ℝ → ℝ := fun u => u ^ (-p - 1)
  have hg_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (g' u) u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have h1u : 1 + u ≠ 0 := by linarith
    have hd_in : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
    have hd1 := hd_in.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1u)
    have hd2 := hd_in.rpow_const (p := (-1 : ℝ)) (Or.inl h1u)
    have hsub := hd1.sub hd2
    change HasDerivAt g _ u at hsub
    refine hsub.congr_deriv ?_
    dsimp [g']
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring, show (-1 : ℝ) - 1 = -2 by ring]
    ring
  have hv_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt v (v' u) u := by
    intro u hu
    have hd := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl (mem_Ioi.mp hu).ne')).const_mul (-p⁻¹)
    change HasDerivAt v _ u at hd
    refine hd.congr_deriv ?_
    dsimp [v']
    field_simp [hp0.ne']
  have heq_integrand : EqOn (fun u => chi u * fU p u) (fun u => (2 / Z p) * (g u * v' u)) (Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have h1u : 0 < 1 + u := by linarith
    set S : ℝ := Real.sqrt (1 + u)
    have hS : 0 < S := Real.sqrt_pos.mpr h1u
    have hS_sq : S ^ 2 = 1 + u := Real.sq_sqrt h1u.le
    have hS_rpow : (1 + u) ^ (-(1 / 2 : ℝ)) = S⁻¹ := by
      rw [Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow]
    have hg_eq : g u = (S - 1) / (1 + u) := by
      dsimp [g]
      rw [hS_rpow, Real.rpow_neg_one]
      field_simp [hS.ne', h1u.ne']
      nlinarith [hS_sq]
    have hchi_eq : chi u = 2 * (S - 1) / u := by
      have hm := chi_mul_eq hu0
      change u * chi u = 2 * (S - 1) at hm
      field_simp [hu0.ne'] at hm ⊢
      exact hm
    have hupow : u⁻¹ * u ^ (-p) = u ^ (-p - 1) := by
      calc u⁻¹ * u ^ (-p) = u ^ (-1 : ℝ) * u ^ (-p) := by rw [Real.rpow_neg_one]
        _ = u ^ (-1 + -p) := (Real.rpow_add hu0 (-1) (-p)).symm
        _ = u ^ (-p - 1) := by rw [show (-1 : ℝ) + -p = -p - 1 by ring]
    dsimp only
    rw [hchi_eq, hg_eq]
    unfold fU
    dsimp [v']
    calc (2 * (S - 1) / u) * ((Z p)⁻¹ * u ^ (-p) / (1 + u))
        = (2 / Z p) * (((S - 1) / (1 + u)) * (u⁻¹ * u ^ (-p))) := by ring
      _ = (2 / Z p) * ((S - 1) / (1 + u) * u ^ (-p - 1)) := by rw [hupow]
  have hgv'_int : IntegrableOn (g * v') (Ioi 0) := by
    have hscaled := (integrableOn_chi_mul_fU hp0 hp1).const_mul (Z p / 2)
    refine MeasureTheory.IntegrableOn.congr_fun hscaled (fun u hu => ?_) measurableSet_Ioi
    have he := heq_integrand hu
    dsimp only at he
    change Z p / 2 * (chi u * fU p u) = g u * v' u
    rw [he]
    field_simp [hZ.ne']
  have hg'v_int : IntegrableOn (g' * v) (Ioi 0) := by
    have hi1 := integrableOn_rpow_neg_mul_one_add_rpow_neg hp1 (by linarith : 1 - p < 3 / 2)
    have hi2 := integrableOn_rpow_neg_mul_one_add_rpow_neg hp1 (by linarith : 1 - p < 2)
    have hcomb := ((hi1.const_mul (-(1 / 2 : ℝ))).add hi2).const_mul (-p⁻¹)
    refine MeasureTheory.IntegrableOn.congr_fun hcomb (fun u _ => ?_) measurableSet_Ioi
    change -p⁻¹ * (-(1 / 2 : ℝ) * (u ^ (-p) * (1 + u) ^ (-(3 / 2 : ℝ))) + u ^ (-p) * (1 + u) ^ (-(2 : ℝ))) = g' u * v u
    dsimp [g', v]
    ring
  have hg_bounds : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u ∧ g u ≤ 1 ∧ g u ≤ u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have h1u : 0 < 1 + u := by linarith
    set S : ℝ := Real.sqrt (1 + u)
    have hS1 : 1 ≤ S := Real.one_le_sqrt.mpr (by linarith)
    have hS_sq : S ^ 2 = 1 + u := Real.sq_sqrt h1u.le
    have hS_rpow : (1 + u) ^ (-(1 / 2 : ℝ)) = S⁻¹ := by
      rw [Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow]
    have hg_eq : g u = (S - 1) / (1 + u) := by
      dsimp [g]
      rw [hS_rpow, Real.rpow_neg_one]
      field_simp [(by linarith : S ≠ 0), h1u.ne']
      nlinarith [hS_sq]
    have hSu : S - 1 ≤ u := by
      have hSle : S ≤ 1 + u := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      linarith
    have hS1u : S - 1 ≤ 1 + u := by linarith
    rw [hg_eq]
    refine ⟨div_nonneg (by linarith) h1u.le, (div_le_one h1u).mpr hS1u, ?_⟩
    exact (div_le_self (by linarith) (by linarith : 1 ≤ 1 + u)).trans hSu
  have h_zero : Tendsto (g * v) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun u : ℝ => p⁻¹ * u ^ (1 - p)) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun u : ℝ => p⁻¹ * u ^ (1 - p)) (𝓝 0) (𝓝 0) := by
        have h0 := (Real.continuousAt_rpow_const 0 (1 - p) (Or.inr (by linarith : 0 ≤ 1 - p))).tendsto.const_mul p⁻¹
        rwa [Real.zero_rpow (by linarith), mul_zero] at h0
      exact ht0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hup
    refine eventually_nhdsWithin_of_forall fun u hu => ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    obtain ⟨hg0, _, hgu⟩ := hg_bounds u hu0
    change ‖g u * (-p⁻¹ * u ^ (-p))‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hg0,
      Real.norm_of_nonneg (inv_nonneg.mpr hp0.le), Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
    have hpow : u * u ^ (-p) = u ^ (1 - p) := by
      calc u * u ^ (-p) = u ^ (1 : ℝ) * u ^ (-p) := by rw [Real.rpow_one]
        _ = u ^ (1 - p) := by rw [← Real.rpow_add hu0 1 (-p), sub_eq_add_neg]
    calc g u * (p⁻¹ * u ^ (-p)) ≤ u * (p⁻¹ * u ^ (-p)) := by gcongr
      _ = p⁻¹ * (u * u ^ (-p)) := by ring
      _ = p⁻¹ * u ^ (1 - p) := by rw [hpow]
  have h_infty : Tendsto (g * v) atTop (𝓝 0) := by
    have hup : Tendsto (fun u : ℝ => p⁻¹ * u ^ (-p)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hp0).const_mul p⁻¹
    refine squeeze_zero_norm' ?_ hup
    refine eventually_atTop.mpr ⟨1, fun u hu1 => ?_⟩
    have hu0 : 0 < u := by linarith
    obtain ⟨hg0, hg1, _⟩ := hg_bounds u hu0
    change ‖g u * (-p⁻¹ * u ^ (-p))‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hg0,
      Real.norm_of_nonneg (inv_nonneg.mpr hp0.le), Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
    exact mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hp0.le) (Real.rpow_nonneg hu0.le _)) hg1
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hg_deriv hv_deriv hgv'_int hg'v_int h_zero h_infty
  have hi1 := integrableOn_rpow_neg_mul_one_add_rpow_neg hp1 (by linarith : 1 - p < 3 / 2)
  have hi2 := integrableOn_rpow_neg_mul_one_add_rpow_neg hp1 (by linarith : 1 - p < 2)
  have hswap_r : (∫ u in Ioi (0 : ℝ), g' u * v u) =
      (-p⁻¹) * ((∫ u in Ioi (0 : ℝ), u ^ (-p) * (1 + u) ^ (-(2 : ℝ))) -
        (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), u ^ (-p) * (1 + u) ^ (-(3 / 2 : ℝ))) := by
    have heq_gv : EqOn (fun u => g' u * v u)
        (fun u => (-p⁻¹) * (u ^ (-p) * (1 + u) ^ (-(2 : ℝ)) - (1 / 2 : ℝ) * (u ^ (-p) * (1 + u) ^ (-(3 / 2 : ℝ))))) (Ioi 0) := by
      intro u _; dsimp [g', v]; ring
    have hsub := integral_sub hi2 (hi1.const_mul (1 / 2 : ℝ))
    rw [setIntegral_congr_fun measurableSet_Ioi heq_gv, integral_const_mul, hsub, integral_const_mul]
  have hint2 := integral_rpow_neg_mul_one_add_rpow_neg hp1 (by linarith : 1 - p < 2)
  have hint32 := integral_rpow_neg_mul_one_add_rpow_neg hp1 (by linarith : 1 - p < 3 / 2)
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hGp1 : Real.Gamma (2 + p - 1) = p * Real.Gamma p := by
    rw [show (2 : ℝ) + p - 1 = p + 1 by ring, Real.Gamma_add_one hp0.ne']
  have hGp12 : Real.Gamma (3 / 2 + p - 1) = Real.Gamma (p + 1 / 2) := by
    rw [show (3 / 2 : ℝ) + p - 1 = p + 1 / 2 by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi heq_integrand, integral_const_mul]
  change (2 / Z p) * (∫ u in Ioi (0 : ℝ), g u * v' u) = _
  rw [hibp, hswap_r, hint2, hint32, hG2, hG32, hGp1, hGp12]
  dsimp [Z, OMA.S_arxiv_2611_27863.onePointTarget]
  field_simp [hGp.ne', hG1p.ne', hpi.ne', hp0.ne']
  ring


noncomputable def kR (R y : ℝ) : ℝ :=
  2 * y / (y + Real.sqrt (y ^ 2 + 4 * R * (1 - y)))

noncomputable def psi (t : ℝ) : ℝ := t * (1 - t) / (2 - t)

lemma chi_comp_kR {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) :
    kR R (chi u) = chi (R * u) := by
  dsimp [kR, chi]
  set U : ℝ := Real.sqrt (1 + u)
  have hU : 1 < U := by dsimp [U]; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hU_sq : U ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hU1 : 0 < 1 + U := by linarith
  set y : ℝ := 2 / (1 + U)
  have h_disc : y ^ 2 + 4 * R * (1 - y) = (2 * Real.sqrt (1 + R * u) / (1 + U)) ^ 2 := by
    have hRu : 0 ≤ 1 + R * u := by positivity
    have hsq : Real.sqrt (1 + R * u) ^ 2 = 1 + R * u := Real.sq_sqrt hRu
    dsimp [y]
    rw [div_pow, div_pow, mul_pow, hsq]
    field_simp [hU1.ne']
    nlinarith [hU_sq]
  have hsqrt_disc :
      Real.sqrt (y ^ 2 + 4 * R * (1 - y)) = 2 * Real.sqrt (1 + R * u) / (1 + U) := by
    rw [h_disc, Real.sqrt_sq (by positivity)]
  change 2 * y / (y + Real.sqrt (y ^ 2 + 4 * R * (1 - y))) = 2 / (1 + Real.sqrt (1 + R * u))
  rw [hsqrt_disc]
  dsimp [y]
  have hden : 1 + Real.sqrt (1 + R * u) ≠ 0 := by positivity
  field_simp [hU1.ne', hden]

lemma kR_bounds {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Ioo 0 1) :
    0 < kR R y ∧ kR R y ≤ y ∧ y ^ 2 + 4 * R * (1 - y) > 0 := by
  have hy0 : 0 < y := hy.1
  have hy1 : y < 1 := hy.2
  have hdisc : 0 < y ^ 2 + 4 * R * (1 - y) := by positivity
  have hS_ge : 2 - y ≤ Real.sqrt (y ^ 2 + 4 * R * (1 - y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sub_nonneg.mpr hy1.le, sub_nonneg.mpr hR]
  have hden : 2 ≤ y + Real.sqrt (y ^ 2 + 4 * R * (1 - y)) := by linarith
  have hk0 : 0 < kR R y := by dsimp [kR]; positivity
  have hky : kR R y ≤ y := by
    dsimp [kR]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨hk0, hky, hdisc⟩

lemma convexOn_comp_kR {R x p : ℝ} (hR : 1 ≤ R) (hx0 : 0 < x) (hx1 : x < 1) (hp0 : 0 < p) :
    ConvexOn ℝ (Ioo 0 1) (fun y : ℝ => (1 - x * kR R y) ^ (-p)) := by
  let k' : ℝ → ℝ := fun y => psi (kR R y) / psi y
  have hk_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (kR R) (k' y) y := by
    intro y hy
    obtain ⟨hk0, hky, hdisc⟩ := kR_bounds hR hy
    have hy0 : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    have hk1 : kR R y < 1 := lt_of_le_of_lt hky hy1
    set S : ℝ := Real.sqrt (y ^ 2 + 4 * R * (1 - y))
    have hS : 0 < S := Real.sqrt_pos.mpr hdisc
    have hS_sq : S ^ 2 = y ^ 2 + 4 * R * (1 - y) := Real.sq_sqrt hdisc.le
    have harg_d : HasDerivAt (fun t : ℝ => t ^ 2 + 4 * R * (1 - t)) (2 * y - 4 * R) y := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y)
      have h2 : HasDerivAt (fun t : ℝ => 4 * R * (1 - t)) (-4 * R) y := by
        have ht := ((hasDerivAt_id y).const_sub (1 : ℝ)).const_mul (4 * R)
        exact ht.congr_deriv (by ring)
      have hadd := h1.add h2
      change HasDerivAt (fun t : ℝ => t ^ 2 + 4 * R * (1 - t)) _ y at hadd
      exact hadd.congr_deriv (by ring)
    have hS_d : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 4 * R * (1 - t)))
        ((2 * y - 4 * R) / (2 * S)) y := by
      convert harg_d.sqrt hdisc.ne' using 1
    have hden_d : HasDerivAt (fun t : ℝ => t + Real.sqrt (t ^ 2 + 4 * R * (1 - t)))
        (1 + (2 * y - 4 * R) / (2 * S)) y :=
      (hasDerivAt_id y).add hS_d
    have hnum_d : HasDerivAt (fun t : ℝ => 2 * t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    have hden_pos : 0 < y + S := by positivity
    have hq_d := hnum_d.div hden_d hden_pos.ne'
    have hq_d' : HasDerivAt (kR R) (4 * R * (2 - y) / (S * (y + S) ^ 2)) y := by
      have h1 : ((2 * (y + S) - 2 * y * (1 + (2 * y - 4 * R) / (2 * S))) / (y + S) ^ 2) =
          4 * R * (2 - y) / (S * (y + S) ^ 2) := by
        field_simp [hS.ne', hden_pos.ne']
        nlinarith [hS_sq]
      change HasDerivAt (kR R) _ y at hq_d
      exact hq_d.congr_deriv h1
    refine hq_d'.congr_deriv ?_
    have hk_eq : kR R y = 2 * y / (y + S) := rfl
    have hy1_ne : 1 - y ≠ 0 := by linarith
    have hy2_ne : 2 - y ≠ 0 := by linarith
    have h2k_ne : 2 - kR R y ≠ 0 := by linarith
    dsimp [k', psi]
    rw [hk_eq] at h2k_ne ⊢
    field_simp [hy0.ne', hy1_ne, hy2_ne, hS.ne', hden_pos.ne', h2k_ne]
    nlinarith [hS_sq]
  have hk_mono : MonotoneOn (kR R) (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · intro y hy
      obtain ⟨_, _, hdisc⟩ := kR_bounds hR hy
      refine ContinuousAt.continuousWithinAt ?_
      have hyS : y + Real.sqrt (y ^ 2 + 4 * R * (1 - y)) ≠ 0 := by
        have := Real.sqrt_pos.mpr hdisc; linarith [hy.1]
      exact ((continuous_const.mul continuous_id).continuousAt.div
        (continuous_id.continuousAt.add
          ((continuous_pow 2).add (continuous_const.mul (continuous_const.sub continuous_id))).sqrt.continuousAt)
        hyS)
    · exact fun y hy => (hk_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      rw [(hk_deriv y hy').deriv]
      obtain ⟨hk0, hky, _⟩ := kR_bounds hR hy'
      have hk1 : kR R y < 1 := lt_of_le_of_lt hky hy'.2
      dsimp [k', psi]
      have h1 : 0 < kR R y * (1 - kR R y) / (2 - kR R y) :=
        div_pos (mul_pos hk0 (by linarith)) (by linarith)
      have h2 : 0 < y * (1 - y) / (2 - y) :=
        div_pos (mul_pos hy'.1 (by linarith [hy'.2])) (by linarith [hy'.2])
      exact (div_pos h1 h2).le
  have hpsi_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt psi (1 - 2 / (2 - t) ^ 2) t := by
    intro t ht
    have h2t : 2 - t ≠ 0 := by linarith [ht.2]
    have hd_num : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t := by
      have h1 := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub (1 : ℝ))
      change HasDerivAt (fun s : ℝ => s * (1 - s)) _ t at h1
      exact h1.congr_deriv (by dsimp; ring)
    have hd_den : HasDerivAt (fun s : ℝ => 2 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (2 : ℝ)
    have hq := hd_num.div hd_den h2t
    change HasDerivAt psi _ t at hq
    refine hq.congr_deriv ?_
    field_simp [h2t]
    ring
  have hk'_mono : MonotoneOn k' (Ioo 0 1) := by
    let k'' : ℝ → ℝ := fun y =>
      psi (kR R y) * ((1 - 2 / (2 - kR R y) ^ 2) - (1 - 2 / (2 - y) ^ 2)) / psi y ^ 2
    have hk'_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt k' (k'' y) (Ioo 0 1) y := by
      intro y hy
      obtain ⟨hk0, hky, _⟩ := kR_bounds hR hy
      have hk1 : kR R y < 1 := lt_of_le_of_lt hky hy.2
      have hk_mem : kR R y ∈ Ioo (0 : ℝ) 1 := ⟨hk0, hk1⟩
      have hpsi_y : 0 < psi y := by dsimp [psi]; exact div_pos (mul_pos hy.1 (by linarith [hy.2])) (by linarith [hy.2])
      have hd1 : HasDerivAt (fun s => psi (kR R s)) ((1 - 2 / (2 - kR R y) ^ 2) * k' y) y :=
        (hpsi_deriv (kR R y) hk_mem).comp y (hk_deriv y hy)
      have hd2 : HasDerivAt psi (1 - 2 / (2 - y) ^ 2) y := hpsi_deriv y hy
      have hq := hd1.div hd2 hpsi_y.ne'
      change HasDerivAt k' _ y at hq
      refine (hq.congr_deriv ?_).hasDerivWithinAt
      dsimp [k'', k']
      field_simp [hpsi_y.ne']
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1) (f' := k'') ?_ ?_ ?_
    · intro y hy
      exact (hk'_deriv y hy).continuousWithinAt
    · exact fun y hy => (hk'_deriv y (interior_subset hy)).mono interior_subset
    · intro y hy
      have hy' := interior_subset hy
      obtain ⟨hk0, hky, _⟩ := kR_bounds hR hy'
      have hk1 : kR R y < 1 := lt_of_le_of_lt hky hy'.2
      have hpsi_k : 0 < psi (kR R y) := by dsimp [psi]; exact div_pos (mul_pos hk0 (by linarith)) (by linarith)
      have h2y_pos : 0 < 2 - y := by linarith [hy'.2]
      have h2k_ge : 2 - y ≤ 2 - kR R y := by linarith
      have hsq_le : (2 - y) ^ 2 ≤ (2 - kR R y) ^ 2 := pow_le_pow_left₀ h2y_pos.le h2k_ge 2
      have hdiv_le : 2 / (2 - kR R y) ^ 2 ≤ 2 / (2 - y) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h2y_pos) hsq_le
      dsimp [k'']
      exact div_nonneg (mul_nonneg hpsi_k.le (by linarith)) (sq_nonneg _)
  let h : ℝ → ℝ := fun y => (1 - x * kR R y) ^ (-p)
  let h' : ℝ → ℝ := fun y => (p * x) * (1 - x * kR R y) ^ (-p - 1) * k' y
  have hh_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' y) y := by
    intro y hy
    obtain ⟨hk0, hky, _⟩ := kR_bounds hR hy
    have hk1 : kR R y < 1 := lt_of_le_of_lt hky hy.2
    have h1mx_pos : 0 < 1 - x * kR R y := by nlinarith
    have hd_arg : HasDerivAt (fun s : ℝ => 1 - x * kR R s) (-x * k' y) y := by
      have h1 := ((hk_deriv y hy).const_mul x).const_sub (1 : ℝ)
      exact h1.congr_deriv (by ring)
    have hd := hd_arg.rpow_const (p := -p) (Or.inl h1mx_pos.ne')
    change HasDerivAt h _ y at hd
    refine hd.congr_deriv ?_
    dsimp [h']
    ring
  have hh'_mono : MonotoneOn h' (Ioo 0 1) := by
    intro y₁ hy₁ y₂ hy₂ hle
    obtain ⟨hk0₁, hky₁, _⟩ := kR_bounds hR hy₁
    obtain ⟨hk0₂, hky₂, _⟩ := kR_bounds hR hy₂
    have hk_le : kR R y₁ ≤ kR R y₂ := hk_mono hy₁ hy₂ hle
    have hk'_le : k' y₁ ≤ k' y₂ := hk'_mono hy₁ hy₂ hle
    have h1mx₂ : 0 < 1 - x * kR R y₂ := by nlinarith [hy₂.2]
    have h1mx_le : 1 - x * kR R y₂ ≤ 1 - x * kR R y₁ := by nlinarith
    have hpow_le : (1 - x * kR R y₁) ^ (-p - 1) ≤ (1 - x * kR R y₂) ^ (-p - 1) := by
      rw [show (-p - 1 : ℝ) = -(p + 1) by ring,
        Real.rpow_neg (by linarith), Real.rpow_neg h1mx₂.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1mx₂ (p + 1))
        (Real.rpow_le_rpow h1mx₂.le h1mx_le (by linarith))
    have hk'₁_nn : 0 ≤ k' y₁ := by
      have hk1₁ : kR R y₁ < 1 := lt_of_le_of_lt hky₁ hy₁.2
      dsimp [k', psi]
      exact div_nonneg (div_nonneg (mul_nonneg hk0₁.le (by linarith)) (by linarith))
        (div_nonneg (mul_nonneg hy₁.1.le (by linarith [hy₁.2])) (by linarith [hy₁.2]))
    have hpow₁_nn : 0 ≤ (1 - x * kR R y₁) ^ (-p - 1) := Real.rpow_nonneg (by linarith) _
    dsimp [h']
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hk'_le hk'₁_nn (by positivity)
  refine MonotoneOn.convexOn_of_deriv (convex_Ioo 0 1) ?_ ?_ ?_
  · intro y hy; exact (hh_deriv y hy).continuousAt.continuousWithinAt
  · exact fun y hy => (hh_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro y₁ hy₁ y₂ hy₂ hle
    rw [(hh_deriv y₁ hy₁).deriv, (hh_deriv y₂ hy₂).deriv]
    exact hh'_mono hy₁ hy₂ hle


lemma strictAntiOn_chi : StrictAntiOn chi (Ici 0) := by
  intro u hu v hv huv
  unfold chi
  refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
  have h1u : 0 ≤ 1 + u := by linarith [mem_Ici.mp hu]
  linarith [Real.sqrt_lt_sqrt h1u (by linarith : 1 + u < 1 + v)]

lemma one_lt_Gamma_of_le_half {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    1 < Real.Gamma p := by
  rcases eq_or_lt_of_le hp1 with rfl | hplt
  · rw [Real.Gamma_one_half_eq, Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  · have hhalf : 1 < Real.Gamma (1 / 2 : ℝ) := by
      rw [Real.Gamma_one_half_eq, Real.lt_sqrt (by norm_num)]
      linarith [Real.pi_gt_three]
    have hlog_half : 0 < Real.log (Real.Gamma (1 / 2 : ℝ)) := Real.log_pos hhalf
    have hslope := OMA.R_arxiv_2611_27863_R1.slope_mono_log_Gamma hp0 hplt (by norm_num : (1 / 2 : ℝ) < 1)
    rw [Real.Gamma_one, Real.log_one, zero_sub] at hslope
    have hneg : -Real.log (Real.Gamma (1 / 2 : ℝ)) / (1 - 1 / 2) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos hlog_half) (by norm_num)
    have h1 : (Real.log (Real.Gamma (1 / 2 : ℝ)) - Real.log (Real.Gamma p)) / (1 / 2 - p) < 0 :=
      lt_of_le_of_lt hslope hneg
    have hnum_neg : Real.log (Real.Gamma (1 / 2 : ℝ)) - Real.log (Real.Gamma p) < 0 := by
      have hd : 0 < 1 / 2 - p := by linarith
      exact (div_neg_iff.mp h1).elim (fun ⟨_, h⟩ => absurd h hd.not_gt) (fun ⟨hn, _⟩ => hn)
    have hlog_pos : 0 < Real.log (Real.Gamma p) := by linarith
    exact (Real.log_pos_iff (Real.Gamma_pos_of_pos hp0).le).mp hlog_pos

lemma rho_deriv (c r u : ℝ) :
    HasDerivAt (fun t : ℝ => c * (1 + t) * Real.exp (-r * t))
      (c * (1 - r - r * u) * Real.exp (-r * u)) u := by
  have h1 : HasDerivAt (fun t : ℝ => c * (1 + t)) c u := by
    have h := ((hasDerivAt_id u).const_add (1 : ℝ)).const_mul c
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-r * t)) (-r * Real.exp (-r * u)) u := by
    have h := ((hasDerivAt_id u).const_mul (-r)).exp
    exact h.congr_deriv (by dsimp; ring)
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  ring

lemma rho_tendsto_zero {c r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => c * (1 + t) * Real.exp (-r * t)) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun t : ℝ => Real.exp (-(r * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr))
  have ht2 : Tendsto (fun t : ℝ => r * t * Real.exp (-(r * t))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hr)
    simpa [Function.comp_def] using h
  have hcomb : Tendsto (fun t : ℝ => c * (Real.exp (-(r * t)) + r⁻¹ * (r * t * Real.exp (-(r * t))))) atTop
      (𝓝 (c * (0 + r⁻¹ * 0))) :=
    tendsto_const_nhds.mul (ht1.add (tendsto_const_nhds.mul ht2))
  simp only [mul_zero, add_zero] at hcomb
  refine hcomb.congr (fun t => ?_)
  field_simp [hr.ne']

lemma secant_ineq_of_convexOn {s : Set ℝ} {h : ℝ → ℝ} (hconv : ConvexOn ℝ s h)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s) (hy12 : y₁ < y₂) :
    let m : ℝ := (h y₂ - h y₁) / (y₂ - y₁)
    let ell : ℝ → ℝ := fun y => h y₁ + m * (y - y₁)
    (∀ y ∈ Icc y₁ y₂, h y ≤ ell y) ∧
    (∀ y ∈ s, y ≤ y₁ → ell y ≤ h y) ∧
    (∀ y ∈ s, y₂ ≤ y → ell y ≤ h y) := by
  intro m ell
  have hdy : 0 < y₂ - y₁ := by linarith
  have hslope := (convexOn_iff_slope_mono_adjacent.mp hconv).2
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    let t : ℝ := (y - y₁) / (y₂ - y₁)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hy.1]) hdy.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp [t]; rw [sub_nonneg, div_le_one hdy]; linarith [hy.2]
    have hsum : (1 - t) + t = 1 := by ring
    have hpt : (1 - t) * y₁ + t * y₂ = y := by
      dsimp [t]; field_simp [hdy.ne']; ring
    have hc := hconv.2 hy₁ hy₂ ht1 ht0 hsum
    simp only [smul_eq_mul, hpt] at hc
    have hell : ell y = (1 - t) * h y₁ + t * h y₂ := by
      dsimp [ell, m, t]; field_simp [hdy.ne']; ring
    linarith
  · intro y hys hy
    rcases eq_or_lt_of_le hy with rfl | hlt
    · dsimp [ell]; linarith
    · have hs := hslope hys hy₂ hlt hy12
      rw [div_le_div_iff₀ (by linarith : 0 < y₁ - y) hdy] at hs
      have hm : (h y₁ - h y) * (y₂ - y₁) ≤ (h y₂ - h y₁) * (y₁ - y) := hs
      have hdiv : h y₁ - h y ≤ m * (y₁ - y) := by
        dsimp [m]
        rw [div_mul_eq_mul_div, le_div_iff₀ hdy]
        exact hm
      dsimp [ell]
      linarith
  · intro y hys hy
    rcases eq_or_lt_of_le hy with rfl | hlt
    · dsimp [ell, m]; rw [div_mul_cancel₀ _ hdy.ne']; linarith
    · have hs := hslope hy₁ hys hy12 hlt
      rw [div_le_div_iff₀ hdy (by linarith : 0 < y - y₂)] at hs
      have hs' : m * (y - y₂) ≤ h y - h y₂ := by
        dsimp [m]
        rw [div_mul_eq_mul_div, div_le_iff₀ hdy]
        exact hs
      have hell : ell y = h y₂ + m * (y - y₂) := by
        dsimp [ell, m]; field_simp [hdy.ne']; ring
      linarith

lemma upper_bound_integral {p R x : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hR0 : 0 < R) (hx0 : 0 < x) (hx1 : x < 1)
    {fT1 fU : ℝ → ℝ}
    (hfT1_def : ∀ u ∈ Ioi (0 : ℝ), fT1 u = Real.Gamma p * (1 + u) * Real.exp (-u) * fU u)
    (hfU_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < fU u)
    (hfT1_int : IntegrableOn fT1 (Ioi 0))
    (hfU_int : IntegrableOn fU (Ioi 0))
    (heq_mass : (∫ u in Ioi (0 : ℝ), fT1 u) = ∫ u in Ioi (0 : ℝ), fU u)
    (hG_int1 : IntegrableOn (fun u => fT1 u * (1 - x * chi (R * u)) ^ (-p)) (Ioi 0))
    (hG_intU : IntegrableOn (fun u => fU u * (1 - x * chi (R * u)) ^ (-p)) (Ioi 0)) :
    (∫ u in Ioi (0 : ℝ), fU u * (1 - x * chi (R * u)) ^ (-p)) ≤
      ∫ u in Ioi (0 : ℝ), fT1 u * (1 - x * chi (R * u)) ^ (-p) := by
  let ρ₁ : ℝ → ℝ := fun u => Real.Gamma p * (1 + u) * Real.exp (-u)
  have hGp1 : 1 < Real.Gamma p := one_lt_Gamma_of_le_half hp0 hp1
  have hρ0 : 1 < ρ₁ 0 := by
    dsimp [ρ₁]; rw [add_zero, neg_zero, Real.exp_zero, mul_one, mul_one]; exact hGp1
  have hρ_deriv : ∀ u : ℝ, HasDerivAt ρ₁ (-Real.Gamma p * u * Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => Real.Gamma p * (1 + t)) (Real.Gamma p) u := by
      have h := ((hasDerivAt_id u).const_add (1 : ℝ)).const_mul (Real.Gamma p)
      exact h.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
      have h := ((hasDerivAt_id u).neg).exp
      change HasDerivAt (fun t : ℝ => Real.exp (-t)) _ u at h
      exact h.congr_deriv (by dsimp; ring)
    have hprod := h1.mul h2
    change HasDerivAt ρ₁ _ u at hprod
    refine hprod.congr_deriv ?_
    ring
  have hρ_anti : StrictAntiOn ρ₁ (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
    · exact ((continuous_const.mul (continuous_const.add continuous_id)).mul
        (Real.continuous_exp.comp continuous_neg)).continuousOn
    · intro u hu
      have hu0 : 0 < u := by simpa [interior_Ici] using hu
      rw [(hρ_deriv u).deriv]
      have hGp0 : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp0
      have hexp : 0 < Real.exp (-u) := Real.exp_pos _
      nlinarith [mul_pos hGp0 hu0]
  have hρ_tend : Tendsto ρ₁ atTop (𝓝 0) := by
    simpa [ρ₁, one_mul] using rho_tendsto_zero (c := Real.Gamma p) zero_lt_one
  have h_ev : ∀ᶠ M : ℝ in atTop, ρ₁ M < 1 / 2 ∧ 0 < M :=
    (hρ_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_gt_atTop 0)
  obtain ⟨M, hM_lt, hM0⟩ := h_ev.exists
  have hρ_cont : ContinuousOn ρ₁ (Icc 0 M) :=
    ((continuous_const.mul (continuous_const.add continuous_id)).mul
      (Real.continuous_exp.comp continuous_neg)).continuousOn
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc' hM0.le hρ_cont ⟨by linarith, hρ0.le⟩
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_mem.1 (by
    intro h0; rw [← h0] at hu₀_eq; linarith)
  let G : ℝ → ℝ := fun u => (1 - x * chi (R * u)) ^ (-p)
  have hG_anti : AntitoneOn G (Ici 0) := by
    intro u hu v hv huv
    dsimp [G]
    have hRu : 0 ≤ R * u := mul_nonneg hR0.le hu
    have hRv : 0 ≤ R * v := mul_nonneg hR0.le hv
    have hchi_le : chi (R * v) ≤ chi (R * u) := by
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · exact (strictAntiOn_chi hRu hRv (mul_lt_mul_of_pos_left hlt hR0)).le
    have hcle : chi (R * u) ≤ 1 := by
      rcases eq_or_lt_of_le hRu with h0 | hpos
      · rw [← h0]; norm_num [chi]
      · exact (chi_lt_one hpos).le
    have h1u : 0 < 1 - x * chi (R * u) := by
      have hm := mul_le_mul_of_nonneg_left hcle hx0.le
      linarith only [hx1, hm]
    have h1uv : 1 - x * chi (R * u) ≤ 1 - x * chi (R * v) := by
      have hm := mul_le_mul_of_nonneg_left hchi_le hx0.le
      linarith only [hm]
    rw [Real.rpow_neg (h1u.le.trans h1uv), Real.rpow_neg h1u.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1u p) (Real.rpow_le_rpow h1u.le h1uv hp0.le)
  let diff : ℝ → ℝ := fun u => (G u - G u₀) * (fT1 u - fU u)
  have hdiff_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ diff u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hfU0 := (hfU_pos u hu).le
    dsimp [diff]
    rw [hfT1_def u hu]
    have hfac : (G u - G u₀) * (ρ₁ u * fU u - fU u) = ((G u - G u₀) * (ρ₁ u - 1)) * fU u := by ring
    change (G u - G u₀) * (ρ₁ u * fU u - fU u) ≥ 0
    rw [hfac]
    refine mul_nonneg ?_ hfU0
    rcases le_or_gt u u₀ with hle | hgt
    · have hG1 : G u₀ ≤ G u := hG_anti (mem_Ici.mpr hu0.le) (mem_Ici.mpr hu₀_pos.le) hle
      have hρ1 : 1 ≤ ρ₁ u := by
        rw [← hu₀_eq]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hρ_anti (mem_Ici.mpr hu0.le) (mem_Ici.mpr hu₀_pos.le) hlt).le
      exact mul_nonneg (by linarith) (by linarith)
    · have hG1 : G u ≤ G u₀ := hG_anti (mem_Ici.mpr hu₀_pos.le) (mem_Ici.mpr hu0.le) hgt.le
      have hρ1 : ρ₁ u ≤ 1 := by
        rw [← hu₀_eq]
        exact (hρ_anti (mem_Ici.mpr hu₀_pos.le) (mem_Ici.mpr hu0.le) hgt).le
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hdiff_int : IntegrableOn diff (Ioi 0) := by
    have hsub1 : IntegrableOn (fun u => G u * (fT1 u - fU u)) (Ioi 0) := by
      have heq : (fun u => G u * (fT1 u - fU u)) = fun u => fT1 u * G u - fU u * G u := by
        ext u; ring
      rw [heq]
      exact hG_int1.sub hG_intU
    have hsub2 : IntegrableOn (fun u => G u₀ * (fT1 u - fU u)) (Ioi 0) :=
      (hfT1_int.sub hfU_int).const_mul (G u₀)
    have hsub12 := hsub1.sub hsub2
    refine hsub12.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp [diff]; ring
  have h0_le : 0 ≤ ∫ u in Ioi (0 : ℝ), diff u :=
    setIntegral_nonneg measurableSet_Ioi hdiff_nn
  have hdiff_eq : (∫ u in Ioi (0 : ℝ), diff u) =
      (∫ u in Ioi (0 : ℝ), fT1 u * G u) - ∫ u in Ioi (0 : ℝ), fU u * G u := by
    have heq : EqOn diff (fun u => (fT1 u * G u - fU u * G u) - G u₀ * (fT1 u - fU u)) (Ioi 0) := by
      intro u _; dsimp [diff]; ring
    have hsub_1 : (∫ u in Ioi (0 : ℝ), fT1 u * G u - fU u * G u) =
        (∫ u in Ioi (0 : ℝ), fT1 u * G u) - ∫ u in Ioi (0 : ℝ), fU u * G u :=
      integral_sub hG_int1 hG_intU
    have hsub_2 : (∫ u in Ioi (0 : ℝ), G u₀ * (fT1 u - fU u)) =
        G u₀ * ((∫ u in Ioi (0 : ℝ), fT1 u) - ∫ u in Ioi (0 : ℝ), fU u) := by
      rw [integral_const_mul]
      exact congrArg (G u₀ * ·) (integral_sub hfT1_int hfU_int)
    have hsub_all : (∫ u in Ioi (0 : ℝ), (fT1 u * G u - fU u * G u) - G u₀ * (fT1 u - fU u)) =
        (∫ u in Ioi (0 : ℝ), fT1 u * G u - fU u * G u) -
          ∫ u in Ioi (0 : ℝ), G u₀ * (fT1 u - fU u) :=
      integral_sub (hG_int1.sub hG_intU) ((hfT1_int.sub hfU_int).const_mul (G u₀))
    rw [setIntegral_congr_fun measurableSet_Ioi heq, hsub_all, hsub_1, hsub_2, heq_mass, sub_self,
      mul_zero, sub_zero]
  change (∫ u in Ioi (0 : ℝ), fU u * G u) ≤ ∫ u in Ioi (0 : ℝ), fT1 u * G u
  linarith only [h0_le, hdiff_eq]

lemma lower_bound_integral {p r : ℝ} (hp0 : 0 < p) (hr0 : 0 < r) (hr1 : r < 1)
    {h fTr fU : ℝ → ℝ}
    (hfTr_def : ∀ u ∈ Ioi (0 : ℝ),
      fTr u = Real.Gamma p * r ^ (1 - p) * (1 + u) * Real.exp (-r * u) * fU u)
    (hfU_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < fU u)
    (hfTr_int : IntegrableOn fTr (Ioi 0))
    (hfU_int : IntegrableOn fU (Ioi 0))
    (hchiTr_int : IntegrableOn (fun u => chi u * fTr u) (Ioi 0))
    (hchiU_int : IntegrableOn (fun u => chi u * fU u) (Ioi 0))
    (hm0 : (∫ u in Ioi (0 : ℝ), fTr u) = ∫ u in Ioi (0 : ℝ), fU u)
    (hm1 : (∫ u in Ioi (0 : ℝ), chi u * fTr u) = ∫ u in Ioi (0 : ℝ), chi u * fU u)
    (h_conv : ConvexOn ℝ (Ioo 0 1) h)
    (hh_intTr : IntegrableOn (fun u => fTr u * h (chi u)) (Ioi 0))
    (hh_intU : IntegrableOn (fun u => fU u * h (chi u)) (Ioi 0)) :
    (∫ u in Ioi (0 : ℝ), fTr u * h (chi u)) ≤
      ∫ u in Ioi (0 : ℝ), fU u * h (chi u) := by
  let c : ℝ := Real.Gamma p * r ^ (1 - p)
  have hc : 0 < c := mul_pos (Real.Gamma_pos_of_pos hp0) (Real.rpow_pos_of_pos hr0 _)
  let ρ : ℝ → ℝ := fun u => c * (1 + u) * Real.exp (-r * u)
  let um : ℝ := 1 / r - 1
  have hum : 0 < um := by dsimp [um]; rw [sub_pos, one_lt_div hr0]; exact hr1
  have hρ_cont : Continuous ρ :=
    (continuous_const.mul (continuous_const.add continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hρ_deriv : ∀ u : ℝ, HasDerivAt ρ (c * (1 - r - r * u) * Real.exp (-r * u)) u :=
    rho_deriv c r
  have hρ_mono : StrictMonoOn ρ (Icc 0 um) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 um) hρ_cont.continuousOn ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hρ_deriv u).deriv]
    have hfac : 0 < 1 - r - r * u := by
      have hru : r * u < r * um := mul_lt_mul_of_pos_left hu.2 hr0
      have hrum : r * um = 1 - r := by dsimp [um]; field_simp [hr0.ne']
      linarith
    exact mul_pos (mul_pos hc hfac) (Real.exp_pos _)
  have hρ_anti : StrictAntiOn ρ (Ici um) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici um) hρ_cont.continuousOn ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hρ_deriv u).deriv]
    have hfac : 1 - r - r * u < 0 := by
      have hru : r * um < r * u := mul_lt_mul_of_pos_left hu hr0
      have hrum : r * um = 1 - r := by dsimp [um]; field_simp [hr0.ne']
      linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hfac) (Real.exp_pos _)
  have hρ_tend : Tendsto ρ atTop (𝓝 0) := rho_tendsto_zero hr0
  have hum_gt_one : 1 < ρ um := by
    by_contra! hle
    let d0 : ℝ := 0
    have hd_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ fU u - fTr u := by
      intro u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hρ_le : ρ u ≤ 1 := by
        rcases le_or_gt u um with h1 | h2
        · exact (hρ_mono.monotoneOn ⟨hu0.le, h1⟩ ⟨hum.le, le_rfl⟩ h1).trans hle
        · exact (hρ_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr h2.le) h2).le.trans hle
      rw [hfTr_def u hu]
      have hsub_le : ρ u * fU u ≤ 1 * fU u := mul_le_mul_of_nonneg_right hρ_le (hfU_pos u hu).le
      dsimp [ρ, c] at hsub_le
      linarith
    have hpos_int : 0 < ∫ u in Ioi (0 : ℝ), (fU u - fTr u) := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hd_nn)) (hfU_int.sub hfTr_int)]
      have hsub : Ioo (0 : ℝ) um ⊆ Function.support (fun u => fU u - fTr u) ∩ Ioi 0 := by
        intro u hu
        have hlt : ρ u < 1 :=
          lt_of_lt_of_le (hρ_mono ⟨hu.1.le, hu.2.le⟩ ⟨hum.le, le_rfl⟩ hu.2) hle
        have hpos_diff : 0 < fU u - fTr u := by
          rw [hfTr_def u hu.1]
          have hlt2 : ρ u * fU u < 1 * fU u := mul_lt_mul_of_pos_right hlt (hfU_pos u hu.1)
          dsimp [ρ, c] at hlt2
          linarith
        exact ⟨hpos_diff.ne', hu.1⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]
      simp [hum]
    rw [integral_sub hfU_int hfTr_int, hm0, sub_self] at hpos_int
    exact lt_irrefl 0 hpos_int
  have hρ0_lt_one : ρ 0 < 1 := by
    by_contra! hge
    have h_ev : ∀ᶠ M : ℝ in atTop, ρ M < 1 / 2 ∧ um < M :=
      (hρ_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_gt_atTop um)
    obtain ⟨M, hM_lt, hM_gt⟩ := h_ev.exists
    obtain ⟨ustar, hustar_mem, hustar_eq⟩ :=
      intermediate_value_Icc' hM_gt.le hρ_cont.continuousOn ⟨by linarith, hum_gt_one.le⟩
    have hustar_gt : um < ustar := lt_of_le_of_ne hustar_mem.1 (by
      intro h0; rw [← h0] at hustar_eq; linarith)
    have hustar_pos : 0 < ustar := hum.trans hustar_gt
    let q : ℝ → ℝ := fun u => (chi u - chi ustar) * (fTr u - fU u)
    have hq_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ q u := by
      intro u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hfU0 := (hfU_pos u hu).le
      dsimp [q]
      rw [hfTr_def u hu]
      have hfac : (chi u - chi ustar) * (Real.Gamma p * r ^ (1 - p) * (1 + u) * Real.exp (-r * u) * fU u - fU u) =
          ((chi u - chi ustar) * (ρ u - 1)) * fU u := by dsimp [ρ, c]; ring
      rw [hfac]
      refine mul_nonneg ?_ hfU0
      rcases le_or_gt u ustar with hle | hgt
      · have hchi1 : chi ustar ≤ chi u := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact (strictAntiOn_chi (mem_Ici.mpr hu0.le) (mem_Ici.mpr hustar_pos.le) hlt).le
        have hρ1 : 1 ≤ ρ u := by
          rcases le_or_gt u um with hu_le | hu_gt
          · exact hge.trans (hρ_mono.monotoneOn ⟨le_rfl, hum.le⟩ ⟨hu0.le, hu_le⟩ hu0.le)
          · rw [← hustar_eq]
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · exact (hρ_anti (mem_Ici.mpr hu_gt.le) (mem_Ici.mpr hustar_gt.le) hlt).le
        exact mul_nonneg (by linarith) (by linarith)
      · have hchi1 : chi u ≤ chi ustar :=
          (strictAntiOn_chi (mem_Ici.mpr hustar_pos.le) (mem_Ici.mpr hu0.le) hgt).le
        have hρ1 : ρ u ≤ 1 := by
          rw [← hustar_eq]
          exact (hρ_anti (mem_Ici.mpr hustar_gt.le) (mem_Ici.mpr (hustar_gt.trans hgt).le) hgt).le
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hq_int : IntegrableOn q (Ioi 0) := by
      have h1 := (hchiTr_int.sub hchiU_int).sub ((hfTr_int.sub hfU_int).const_mul (chi ustar))
      refine h1.congr_fun (fun u _ => ?_) measurableSet_Ioi
      dsimp [q]; ring
    have hq_pos : 0 < ∫ u in Ioi (0 : ℝ), q u := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hq_nn)) hq_int]
      have hsub : Ioo (0 : ℝ) um ⊆ Function.support q ∩ Ioi 0 := by
        intro u hu
        have hchi_gt : chi ustar < chi u :=
          strictAntiOn_chi (mem_Ici.mpr hu.1.le) (mem_Ici.mpr hustar_pos.le) (hu.2.trans hustar_gt)
        have hρ_gt : 1 < ρ u :=
          lt_of_le_of_lt hge (hρ_mono ⟨le_rfl, hum.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1)
        have hval : 0 < q u := by
          dsimp [q]; rw [hfTr_def u hu.1]
          have hfac : (chi u - chi ustar) * (Real.Gamma p * r ^ (1 - p) * (1 + u) * Real.exp (-r * u) * fU u - fU u) =
              ((chi u - chi ustar) * (ρ u - 1)) * fU u := by dsimp [ρ, c]; ring
          rw [hfac]
          exact mul_pos (mul_pos (by linarith) (by linarith)) (hfU_pos u hu.1)
        exact ⟨hval.ne', hu.1⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]
      simp [hum]
    have hq_zero : (∫ u in Ioi (0 : ℝ), q u) = 0 := by
      have heq : EqOn q (fun u => (chi u * fTr u - chi u * fU u) - chi ustar * (fTr u - fU u)) (Ioi 0) := by
        intro u _; dsimp [q]; ring
      have hsub_1 := integral_sub hchiTr_int hchiU_int
      have hsub_2 : (∫ u in Ioi (0 : ℝ), chi ustar * (fTr u - fU u)) =
          chi ustar * ((∫ u in Ioi (0 : ℝ), fTr u) - ∫ u in Ioi (0 : ℝ), fU u) := by
        rw [integral_const_mul]
        exact congrArg (chi ustar * ·) (integral_sub hfTr_int hfU_int)
      have hsub_all : (∫ u in Ioi (0 : ℝ), (chi u * fTr u - chi u * fU u) - chi ustar * (fTr u - fU u)) =
          (∫ u in Ioi (0 : ℝ), chi u * fTr u - chi u * fU u) - ∫ u in Ioi (0 : ℝ), chi ustar * (fTr u - fU u) :=
        integral_sub (hchiTr_int.sub hchiU_int) ((hfTr_int.sub hfU_int).const_mul (chi ustar))
      rw [setIntegral_congr_fun measurableSet_Ioi heq, hsub_all, hsub_1, hsub_2, hm1, hm0,
        sub_self, sub_self, mul_zero, sub_zero]
    linarith
  obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ :=
    intermediate_value_Icc hum.le hρ_cont.continuousOn ⟨hρ0_lt_one.le, hum_gt_one.le⟩
  have hu₁_pos : 0 < u₁ := lt_of_le_of_ne hu₁_mem.1 (by
    intro h0; rw [← h0] at hu₁_eq; linarith)
  have hu₁_lt : u₁ < um := lt_of_le_of_ne hu₁_mem.2 (by
    intro hm; rw [hm] at hu₁_eq; linarith)
  have h_ev2 : ∀ᶠ M : ℝ in atTop, ρ M < 1 / 2 ∧ um < M :=
    (hρ_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_gt_atTop um)
  obtain ⟨M₂, hM₂_lt, hM₂_gt⟩ := h_ev2.exists
  obtain ⟨u₂, hu₂_mem, hu₂_eq⟩ :=
    intermediate_value_Icc' hM₂_gt.le hρ_cont.continuousOn ⟨by linarith, hum_gt_one.le⟩
  have hu₂_gt : um < u₂ := lt_of_le_of_ne hu₂_mem.1 (by
    intro hm; rw [← hm] at hu₂_eq; linarith)
  have hu₁₂ : u₁ < u₂ := hu₁_lt.trans hu₂_gt
  have hu₂_pos : 0 < u₂ := hu₁_pos.trans hu₁₂
  let y₁ : ℝ := chi u₂
  let y₂ : ℝ := chi u₁
  have hy₁_mem : y₁ ∈ Ioo (0 : ℝ) 1 := ⟨chi_pos hu₂_pos.le, chi_lt_one hu₂_pos⟩
  have hy₂_mem : y₂ ∈ Ioo (0 : ℝ) 1 := ⟨chi_pos hu₁_pos.le, chi_lt_one hu₁_pos⟩
  have hy₁₂ : y₁ < y₂ := strictAntiOn_chi (mem_Ici.mpr hu₁_pos.le) (mem_Ici.mpr hu₂_pos.le) hu₁₂
  obtain ⟨hle_cc, hge_left, hge_right⟩ := secant_ineq_of_convexOn h_conv hy₁_mem hy₂_mem hy₁₂
  let m : ℝ := (h y₂ - h y₁) / (y₂ - y₁)
  let ell : ℝ → ℝ := fun y => h y₁ + m * (y - y₁)
  let diff : ℝ → ℝ := fun u => (h (chi u) - ell (chi u)) * (fU u - fTr u)
  have hdiff_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ diff u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hfU0 := (hfU_pos u hu).le
    have hyu : chi u ∈ Ioo (0 : ℝ) 1 := ⟨chi_pos hu0.le, chi_lt_one hu0⟩
    dsimp [diff]
    rw [hfTr_def u hu]
    have hfac : (h (chi u) - ell (chi u)) * (fU u - Real.Gamma p * r ^ (1 - p) * (1 + u) * Real.exp (-r * u) * fU u) =
        ((h (chi u) - ell (chi u)) * (1 - ρ u)) * fU u := by dsimp [ρ, c]; ring
    rw [hfac]
    refine mul_nonneg ?_ hfU0
    rcases le_or_gt u u₁ with hu_le1 | hu_gt1
    · have hchi_ge : y₂ ≤ chi u := by
        dsimp [y₂]
        rcases eq_or_lt_of_le hu_le1 with rfl | hlt
        · exact le_rfl
        · exact (strictAntiOn_chi (mem_Ici.mpr hu0.le) (mem_Ici.mpr hu₁_pos.le) hlt).le
      have hρ_le : ρ u ≤ 1 := by
        rw [← hu₁_eq]
        exact hρ_mono.monotoneOn ⟨hu0.le, hu_le1.trans hu₁_lt.le⟩ ⟨hu₁_pos.le, hu₁_lt.le⟩ hu_le1
      exact mul_nonneg (by linarith [hge_right (chi u) hyu hchi_ge]) (by linarith)
    · rcases le_or_gt u u₂ with hu_le2 | hu_gt2
      · have hchi_ge : y₁ ≤ chi u := by
          dsimp [y₁]
          rcases eq_or_lt_of_le hu_le2 with rfl | hlt
          · exact le_rfl
          · exact (strictAntiOn_chi (mem_Ici.mpr hu0.le) (mem_Ici.mpr hu₂_pos.le) hlt).le
        have hchi_le : chi u ≤ y₂ := by
          dsimp [y₂]
          exact (strictAntiOn_chi (mem_Ici.mpr hu₁_pos.le) (mem_Ici.mpr hu0.le) hu_gt1).le
        have hρ_ge : 1 ≤ ρ u := by
          rcases le_or_gt u um with hu_lem | hu_gtm
          · rw [← hu₁_eq]
            exact hρ_mono.monotoneOn ⟨hu₁_pos.le, hu₁_lt.le⟩ ⟨hu0.le, hu_lem⟩ hu_gt1.le
          · rw [← hu₂_eq]
            exact hρ_anti.antitoneOn (mem_Ici.mpr hu_gtm.le) (mem_Ici.mpr hu₂_gt.le) hu_le2
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hle_cc (chi u) ⟨hchi_ge, hchi_le⟩]) (by linarith)
      · have hchi_le : chi u ≤ y₁ := by
          dsimp [y₁]
          exact (strictAntiOn_chi (mem_Ici.mpr hu₂_pos.le) (mem_Ici.mpr hu0.le) hu_gt2).le
        have hρ_le : ρ u ≤ 1 := by
          rw [← hu₂_eq]
          exact hρ_anti.antitoneOn (mem_Ici.mpr hu₂_gt.le) (mem_Ici.mpr (hu₂_gt.trans hu_gt2).le) hu_gt2.le
        exact mul_nonneg (by linarith [hge_left (chi u) hyu hchi_le]) (by linarith)
  have hdiff_int : IntegrableOn diff (Ioi 0) := by
    have h1 : IntegrableOn (fun u => fU u * h (chi u) - fTr u * h (chi u)) (Ioi 0) :=
      hh_intU.sub hh_intTr
    have h2 : IntegrableOn (fun u => (h y₁ - m * y₁) * (fU u - fTr u)) (Ioi 0) :=
      (hfU_int.sub hfTr_int).const_mul _
    have h3 : IntegrableOn (fun u => m * (chi u * fU u - chi u * fTr u)) (Ioi 0) :=
      (hchiU_int.sub hchiTr_int).const_mul m
    have hcomb := (h1.sub h2).sub h3
    refine hcomb.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp [diff, ell]
    ring
  have h0_le : 0 ≤ ∫ u in Ioi (0 : ℝ), diff u :=
    setIntegral_nonneg measurableSet_Ioi hdiff_nn
  have hdiff_eq : (∫ u in Ioi (0 : ℝ), diff u) =
      (∫ u in Ioi (0 : ℝ), fU u * h (chi u)) - ∫ u in Ioi (0 : ℝ), fTr u * h (chi u) := by
    have heq : EqOn diff (fun u => (fU u * h (chi u) - fTr u * h (chi u)) -
        ((h y₁ - m * y₁) * (fU u - fTr u) + m * (chi u * fU u - chi u * fTr u))) (Ioi 0) := by
      intro u _; dsimp [diff, ell]; ring
    have h1 : IntegrableOn (fun u => fU u * h (chi u) - fTr u * h (chi u)) (Ioi 0) :=
      hh_intU.sub hh_intTr
    have h2 : IntegrableOn (fun u => (h y₁ - m * y₁) * (fU u - fTr u)) (Ioi 0) :=
      (hfU_int.sub hfTr_int).const_mul _
    have h3 : IntegrableOn (fun u => m * (chi u * fU u - chi u * fTr u)) (Ioi 0) :=
      (hchiU_int.sub hchiTr_int).const_mul m
    have hsub_1 := integral_sub hh_intU hh_intTr
    have hsub_2 : (∫ u in Ioi (0 : ℝ), (h y₁ - m * y₁) * (fU u - fTr u)) =
        (h y₁ - m * y₁) * ((∫ u in Ioi (0 : ℝ), fU u) - ∫ u in Ioi (0 : ℝ), fTr u) := by
      rw [integral_const_mul]
      exact congrArg ((h y₁ - m * y₁) * ·) (integral_sub hfU_int hfTr_int)
    have hsub_3 : (∫ u in Ioi (0 : ℝ), m * (chi u * fU u - chi u * fTr u)) =
        m * ((∫ u in Ioi (0 : ℝ), chi u * fU u) - ∫ u in Ioi (0 : ℝ), chi u * fTr u) := by
      rw [integral_const_mul]
      exact congrArg (m * ·) (integral_sub hchiU_int hchiTr_int)
    have hadd_23 : (∫ u in Ioi (0 : ℝ), (h y₁ - m * y₁) * (fU u - fTr u) + m * (chi u * fU u - chi u * fTr u)) =
        (∫ u in Ioi (0 : ℝ), (h y₁ - m * y₁) * (fU u - fTr u)) + ∫ u in Ioi (0 : ℝ), m * (chi u * fU u - chi u * fTr u) :=
      integral_add h2 h3
    have hsub_all : (∫ u in Ioi (0 : ℝ), (fU u * h (chi u) - fTr u * h (chi u)) -
          ((h y₁ - m * y₁) * (fU u - fTr u) + m * (chi u * fU u - chi u * fTr u))) =
        (∫ u in Ioi (0 : ℝ), fU u * h (chi u) - fTr u * h (chi u)) -
          ∫ u in Ioi (0 : ℝ), (h y₁ - m * y₁) * (fU u - fTr u) + m * (chi u * fU u - chi u * fTr u) :=
      integral_sub h1 (h2.add h3)
    rw [setIntegral_congr_fun measurableSet_Ioi heq, hsub_all, hadd_23, hsub_1, hsub_2, hsub_3,
      hm0, hm1, sub_self, sub_self, mul_zero, mul_zero, add_zero, sub_zero]
  linarith only [h0_le, hdiff_eq]


/-! ### Module 4D: Kernel integrability & final theorem assembly -/

lemma integrableOn_fU_mul_ker {p R x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 0 < R) (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (fun u : ℝ => fU p u * (1 - x * chi (R * u)) ^ (-p)) (Ioi 0) := by
  have hZ := Z_pos hp0 hp1
  have hdom : IntegrableOn (fun u : ℝ => (1 - x) ^ (-p) * fU p u) (Ioi 0) :=
    (integrableOn_fU hp0 hp1).const_mul _
  refine Integrable.mono' hdom ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hRu : 0 < R * u := mul_pos hR hu0
    have h1mx_pos : 0 < 1 - x * chi (R * u) := by
      have hcle : chi (R * u) ≤ 1 := chi_le_one hRu.le
      nlinarith
    have hune : u ≠ 0 := hu0.ne'
    have h1u : 1 + u ≠ 0 := by linarith
    have hchi_den : 1 + Real.sqrt (1 + R * u) ≠ 0 := by positivity
    have hcfU : ContinuousAt (fU p) u := by
      unfold fU
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const u (-p) (Or.inl hune))).div
        (continuousAt_const.add continuousAt_id) h1u
    have hcchi : ContinuousAt (fun t => (1 - x * chi (R * t)) ^ (-p)) u :=
      ContinuousAt.rpow_const (by unfold chi; fun_prop (disch := assumption)) (Or.inl h1mx_pos.ne')
    exact (hcfU.mul hcchi).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hRu : 0 < R * u := mul_pos hR hu0
    have hcle : chi (R * u) ≤ 1 := chi_le_one hRu.le
    have h1mx : 1 - x ≤ 1 - x * chi (R * u) := by nlinarith
    have hpow_le : (1 - x * chi (R * u)) ^ (-p) ≤ (1 - x) ^ (-p) :=
      rpow_neg_le_rpow_neg (by linarith) h1mx hp0.le
    have h1mx_pos : 0 < 1 - x * chi (R * u) := by linarith
    have hfUu : 0 ≤ fU p u := by unfold fU; positivity
    have hnn : 0 ≤ fU p u * (1 - x * chi (R * u)) ^ (-p) :=
      mul_nonneg hfUu (Real.rpow_nonneg h1mx_pos.le _)
    rw [Real.norm_of_nonneg hnn]
    calc fU p u * (1 - x * chi (R * u)) ^ (-p)
        ≤ fU p u * (1 - x) ^ (-p) := by gcongr
      _ = (1 - x) ^ (-p) * fU p u := mul_comm _ _

lemma integrableOn_fT_mul_ker {p q R x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hR : 0 < R) (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (fun u : ℝ => fT p q u * (1 - x * chi (R * u)) ^ (-p)) (Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ => (1 - x) ^ (-p) * fT p q u) (Ioi 0) :=
    (integrableOn_fT hp1 hq).const_mul _
  refine Integrable.mono' hdom ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hRu : 0 < R * u := mul_pos hR hu0
    have h1mx_pos : 0 < 1 - x * chi (R * u) := by
      have hcle : chi (R * u) ≤ 1 := chi_le_one hRu.le
      nlinarith
    have hune : u ≠ 0 := hu0.ne'
    have hchi_den : 1 + Real.sqrt (1 + R * u) ≠ 0 := by positivity
    have hcfT : ContinuousAt (fT p q) u := by
      unfold fT
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const u (-p) (Or.inl hune))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    have hcchi : ContinuousAt (fun t => (1 - x * chi (R * t)) ^ (-p)) u :=
      ContinuousAt.rpow_const (by unfold chi; fun_prop (disch := assumption)) (Or.inl h1mx_pos.ne')
    exact (hcfT.mul hcchi).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hRu : 0 < R * u := mul_pos hR hu0
    have hcle : chi (R * u) ≤ 1 := chi_le_one hRu.le
    have h1mx : 1 - x ≤ 1 - x * chi (R * u) := by nlinarith
    have hpow_le : (1 - x * chi (R * u)) ^ (-p) ≤ (1 - x) ^ (-p) :=
      rpow_neg_le_rpow_neg (by linarith) h1mx hp0.le
    have h1mx_pos : 0 < 1 - x * chi (R * u) := by linarith
    have hfTu : 0 ≤ fT p q u := (fT_pos hp1 hq hu0).le
    have hnn : 0 ≤ fT p q u * (1 - x * chi (R * u)) ^ (-p) :=
      mul_nonneg hfTu (Real.rpow_nonneg h1mx_pos.le _)
    rw [Real.norm_of_nonneg hnn]
    calc fT p q u * (1 - x * chi (R * u)) ^ (-p)
        ≤ fT p q u * (1 - x) ^ (-p) := by gcongr
      _ = (1 - x) ^ (-p) * fT p q u := mul_comm _ _

end SabotStepH1

theorem OMA.solution : OMA.R_arxiv_2611_27863_R1.H1 := by
  intro p r a ε hp0 hp_half hr0 hr1 h_eq hε w μ dens
  have hp1 : p < 1 := by linarith
  have hw : 0 < w := by dsimp [w]; positivity
  let x : ℝ := (1 + ε)⁻¹
  let R : ℝ := 2 / (w * (1 + ε) ^ 2)
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by dsimp [x]; rw [inv_lt_one_iff₀]; right; linarith
  have hR_ge : 1 ≤ R := by
    dsimp [R, w]
    rw [one_le_div (by positivity), inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg a]
  have hR0 : 0 < R := by linarith
  have hrew1 :
      (∫ t in Set.Ioi (0 : ℝ), (ε * w + w * (ε * w / t)) ^ p * dens 1 t) =
        ∫ t in Set.Ioi (0 : ℝ), (ε * w + w * (1 * ε * w / t)) ^ p * dens 1 t :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [one_mul]
  have hrep_r := SabotStepH1.sigma_common_rep hp0 hp1 hr0 hw hε
  have hrep_1 := SabotStepH1.sigma_common_rep hp0 hp1 zero_lt_one hw hε
  have hrep_U := SabotStepH1.anderson_common_rep (a := a) hp0 hp1 hε
  dsimp only at hrep_r hrep_1 hrep_U
  change _ = (ε * w) ^ p * ∫ u in Set.Ioi (0 : ℝ), SabotStepH1.fT p r u * (1 - x * SabotStepH1.chi (R * u)) ^ (-p) at hrep_r
  change _ = (ε * w) ^ p * ∫ u in Set.Ioi (0 : ℝ), SabotStepH1.fT p 1 u * (1 - x * SabotStepH1.chi (R * u)) ^ (-p) at hrep_1
  change _ = (ε * w) ^ p * ∫ u in Set.Ioi (0 : ℝ), SabotStepH1.fU p u * (1 - x * SabotStepH1.chi (R * u)) ^ (-p) at hrep_U
  have hew_nn : 0 ≤ (ε * w) ^ p := Real.rpow_nonneg (by positivity) p
  have hfU_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < SabotStepH1.fU p u := fun u hu => by
    have hZ := SabotStepH1.Z_pos hp0 hp1
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    unfold SabotStepH1.fU
    positivity
  have hfU_int := SabotStepH1.integrableOn_fU hp0 hp1
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp0
  have hG1p : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  have hfTr_def : ∀ u ∈ Set.Ioi (0 : ℝ),
      SabotStepH1.fT p r u = Real.Gamma p * r ^ (1 - p) * (1 + u) * Real.exp (-r * u) * SabotStepH1.fU p u := by
    intro u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    unfold SabotStepH1.fT SabotStepH1.fU SabotStepH1.Z
    field_simp [hGp.ne', hG1p.ne', (show 1 + u ≠ 0 by linarith)]
  have hfT1_def : ∀ u ∈ Set.Ioi (0 : ℝ),
      SabotStepH1.fT p 1 u = Real.Gamma p * (1 + u) * Real.exp (-u) * SabotStepH1.fU p u := by
    intro u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    unfold SabotStepH1.fT SabotStepH1.fU SabotStepH1.Z
    rw [Real.one_rpow, show (-1 : ℝ) * u = -u by ring]
    field_simp [hGp.ne', hG1p.ne', (show 1 + u ≠ 0 by linarith)]
  have hm0_r : (∫ u in Set.Ioi (0 : ℝ), SabotStepH1.fT p r u) =
      ∫ u in Set.Ioi (0 : ℝ), SabotStepH1.fU p u := by
    rw [SabotStepH1.integral_fT hp1 hr0, SabotStepH1.integral_fU hp0 hp1]
  have hm0_1 : (∫ u in Set.Ioi (0 : ℝ), SabotStepH1.fT p 1 u) =
      ∫ u in Set.Ioi (0 : ℝ), SabotStepH1.fU p u := by
    rw [SabotStepH1.integral_fT hp1 zero_lt_one, SabotStepH1.integral_fU hp0 hp1]
  have hm1_r : (∫ u in Set.Ioi (0 : ℝ), SabotStepH1.chi u * SabotStepH1.fT p r u) =
      ∫ u in Set.Ioi (0 : ℝ), SabotStepH1.chi u * SabotStepH1.fU p u := by
    rw [SabotStepH1.moment_fT hp0 hp1 hr0, SabotStepH1.moment_fU hp0 hp1, h_eq]
  have hker_r := SabotStepH1.integrableOn_fT_mul_ker hp0 hp1 hr0 hR0 hx0 hx1
  have hker_1 := SabotStepH1.integrableOn_fT_mul_ker hp0 hp1 zero_lt_one hR0 hx0 hx1
  have hker_U := SabotStepH1.integrableOn_fU_mul_ker hp0 hp1 hR0 hx0 hx1
  let h : ℝ → ℝ := fun y => (1 - x * SabotStepH1.kR R y) ^ (-p)
  have h_conv : ConvexOn ℝ (Set.Ioo 0 1) h := SabotStepH1.convexOn_comp_kR hR_ge hx0 hx1 hp0
  have hchi_eq_r : Set.EqOn (fun u => SabotStepH1.fT p r u * h (SabotStepH1.chi u))
      (fun u => SabotStepH1.fT p r u * (1 - x * SabotStepH1.chi (R * u)) ^ (-p)) (Set.Ioi 0) := by
    intro u hu
    dsimp [h]
    rw [SabotStepH1.chi_comp_kR hR0.le (Set.mem_Ioi.mp hu)]
  have hchi_eq_U : Set.EqOn (fun u => SabotStepH1.fU p u * h (SabotStepH1.chi u))
      (fun u => SabotStepH1.fU p u * (1 - x * SabotStepH1.chi (R * u)) ^ (-p)) (Set.Ioi 0) := by
    intro u hu
    dsimp [h]
    rw [SabotStepH1.chi_comp_kR hR0.le (Set.mem_Ioi.mp hu)]
  have hh_intTr : MeasureTheory.IntegrableOn (fun u => SabotStepH1.fT p r u * h (SabotStepH1.chi u)) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun hker_r (fun u hu => (hchi_eq_r hu).symm) measurableSet_Ioi
  have hh_intU : MeasureTheory.IntegrableOn (fun u => SabotStepH1.fU p u * h (SabotStepH1.chi u)) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun hker_U (fun u hu => (hchi_eq_U hu).symm) measurableSet_Ioi
  have hlower := SabotStepH1.lower_bound_integral hp0 hr0 hr1 hfTr_def hfU_pos
    (SabotStepH1.integrableOn_fT hp1 hr0) hfU_int
    (SabotStepH1.integrableOn_chi_mul_fT hp1 hr0) (SabotStepH1.integrableOn_chi_mul_fU hp0 hp1)
    hm0_r hm1_r h_conv hh_intTr hh_intU
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hchi_eq_r,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hchi_eq_U] at hlower
  have hupper := SabotStepH1.upper_bound_integral hp0 hp_half hR0 hx0 hx1 hfT1_def hfU_pos
    (SabotStepH1.integrableOn_fT hp1 zero_lt_one) hfU_int hm0_1 hker_1 hker_U
  rw [hrew1, hrep_r, hrep_1, hrep_U]
  exact ⟨mul_le_mul_of_nonneg_left hlower hew_nn, mul_le_mul_of_nonneg_left hupper hew_nn⟩
