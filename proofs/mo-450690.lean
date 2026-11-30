import OMAStatements.S_mo_450690
import Mathlib

open MeasureTheory

namespace OMA.S_mo_450690

private def aC : Bool → Fin 1 → ℝ := fun b _ => if b then 30 else 0

private lemma integral_cube1 (g : ℝ → ℝ) :
    (∫ w in cube 1, g (w 0)) = ∫ t in (0 : ℝ)..1, g t := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (0 : ℝ) 1 = cube 1 := by
    ext w
    simp only [Set.mem_preimage, Set.mem_Icc, cube, MeasurableEquiv.funUnique_apply]
    constructor
    · intro h
      exact ⟨fun i => by fin_cases i; exact h.1, fun i => by fin_cases i; exact h.2⟩
    · intro h
      exact ⟨h.1 0, h.2 0⟩
  rw [← hpre]
  have hset := hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    g (Set.Icc (0 : ℝ) 1)
  simpa only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] using hset

private lemma int_exp30 :
    ∫ t in (0 : ℝ)..1, Real.exp (-30 * t) = (1 - Real.exp (-30)) / 30 := by
  let F : ℝ → ℝ := fun t => -(1 / 30) * Real.exp (-30 * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (-30 * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => -30 * s) (-30) t := by
      simpa using (hasDerivAt_id t).const_mul (-30 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-30 * s)) (Real.exp (-30 * t) * (-30)) t :=
      h1.exp
    have h3 : HasDerivAt F (-(1 / 30) * (Real.exp (-30 * t) * (-30))) t :=
      h2.const_mul (-(1 / 30 : ℝ))
    have hval : -(1 / 30 : ℝ) * (Real.exp (-30 * t) * (-30)) = Real.exp (-30 * t) := by ring
    rwa [hval] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp [F]
  simp only [mul_zero, mul_one, Real.exp_zero]
  ring

private lemma int_t_exp30 :
    ∫ t in (0 : ℝ)..1, (30 * t) * Real.exp (-30 * t) = (1 - 31 * Real.exp (-30)) / 30 := by
  let F : ℝ → ℝ := fun t => -(t + 1 / 30) * Real.exp (-30 * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((30 * t) * Real.exp (-30 * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => -(s + 1 / 30)) (-1) t :=
      ((hasDerivAt_id t).add_const (1 / 30 : ℝ)).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-30 * s)) (Real.exp (-30 * t) * (-30)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-30 : ℝ)).exp
    have h3 : HasDerivAt F ((-1) * Real.exp (-30 * t) +
        -(t + 1 / 30) * (Real.exp (-30 * t) * (-30))) t := h1.mul h2
    have hval : (-1 : ℝ) * Real.exp (-30 * t) +
        -(t + 1 / 30) * (Real.exp (-30 * t) * (-30)) = (30 * t) * Real.exp (-30 * t) := by ring
    rwa [hval] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp [F]
  simp only [mul_zero, mul_one, Real.exp_zero]
  ring

private lemma int_t_exp60 :
    ∫ t in (0 : ℝ)..1, (30 * t) * Real.exp (-60 * t) = (1 - 61 * Real.exp (-60)) / 120 := by
  let F : ℝ → ℝ := fun t => -(t / 2 + 1 / 120) * Real.exp (-60 * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((30 * t) * Real.exp (-60 * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => -(s / 2 + 1 / 120)) (-(1 / 2)) t :=
      (((hasDerivAt_id t).div_const (2 : ℝ)).add_const (1 / 120 : ℝ)).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-60 * s)) (Real.exp (-60 * t) * (-60)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-60 : ℝ)).exp
    have h3 : HasDerivAt F ((-(1 / 2)) * Real.exp (-60 * t) +
        -(t / 2 + 1 / 120) * (Real.exp (-60 * t) * (-60))) t := h1.mul h2
    have hval : (-(1 / 2 : ℝ)) * Real.exp (-60 * t) +
        -(t / 2 + 1 / 120) * (Real.exp (-60 * t) * (-60)) = (30 * t) * Real.exp (-60 * t) := by ring
    rwa [hval] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp [F]
  simp only [mul_zero, mul_one, Real.exp_zero]
  ring

private lemma exp_neg30_le : Real.exp (-30) ≤ 1 / 100000 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h30 : (2 : ℝ) ^ 30 ≤ Real.exp 30 := by
    calc (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h2 30
      _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
  have hbig : (100000 : ℝ) ≤ Real.exp 30 := le_trans (by norm_num) h30
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos 30) (by norm_num)).mpr (by simpa using hbig)

private lemma Z_val (w : Fin 1 → ℝ) : Z aC 1 w = 1 + Real.exp (-30 * w 0) := by
  unfold Z J aC
  simp [Fintype.sum_bool, add_comm]

private lemma EZ_val : ∫ v in cube 1, Z aC 1 v = 1 + (1 - Real.exp (-30)) / 30 := by
  have h1 : (∫ v in cube 1, Z aC 1 v) = ∫ t in (0 : ℝ)..1, (1 + Real.exp (-30 * t)) := by
    simpa only [Z_val] using integral_cube1 (fun t => 1 + Real.exp (-30 * t))
  rw [h1, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, int_exp30]

private lemma Ha_eq :
    Ha aC 1 = Real.log (1 + (1 - Real.exp (-30)) / 30) +
      ((1 - 31 * Real.exp (-30)) / 30) / (1 + (1 - Real.exp (-30)) / 30) := by
  set EZ : ℝ := 1 + (1 - Real.exp (-30)) / 30
  have hEZpos : 0 < EZ := by
    have hlt : Real.exp (-30) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [EZ]; linarith
  have hEZeq : ∫ v in cube 1, Z aC 1 v = EZ := EZ_val
  have hintegrand : ∀ w : Fin 1 → ℝ,
      (∑ x : Bool, (gibbs aC 1 x w * nu aC 1 w) * Real.log (gibbs aC 1 x w * nu aC 1 w)) =
      -((1 + Real.exp (-30 * w 0)) / EZ * Real.log EZ +
        ((30 * w 0) * Real.exp (-30 * w 0)) / EZ) := by
    intro w
    have hZpos : 0 < Z aC 1 w := by rw [Z_val]; positivity
    have hgn : ∀ x : Bool, gibbs aC 1 x w * nu aC 1 w = Real.exp (-1 * J aC x w) / EZ := by
      intro x
      unfold gibbs nu
      rw [hEZeq]
      field_simp [ne_of_gt hZpos, ne_of_gt hEZpos]
    simp_rw [hgn]
    rw [Fintype.sum_bool]
    have hJ0 : J aC false w = 0 := by simp [J, aC]
    have hJ1 : J aC true w = 30 * w 0 := by simp [J, aC]
    rw [hJ0, hJ1, mul_zero, Real.exp_zero, Real.log_div one_ne_zero (ne_of_gt hEZpos),
      Real.log_one, zero_sub, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hEZpos),
      Real.log_exp]
    ring
  unfold Ha
  simp_rw [hintegrand]
  rw [integral_neg, neg_neg]
  have hcube := integral_cube1 (fun t =>
    (1 + Real.exp (-30 * t)) / EZ * Real.log EZ + ((30 * t) * Real.exp (-30 * t)) / EZ)
  rw [hcube, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_div, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, int_exp30, int_t_exp30]
  have hdiv : (1 + (1 - Real.exp (-30)) / 30) / EZ = 1 := div_self (ne_of_gt hEZpos)
  rw [hdiv, one_mul]

private lemma Hq_le :
    Hq aC 1 ≤ (1 - Real.exp (-30)) / 30 + (1 - 31 * Real.exp (-30)) / 30 -
      (1 / 2) * ((1 - 61 * Real.exp (-60)) / 120) := by
  have hintegrand : ∀ w : Fin 1 → ℝ,
      -(∑ x : Bool, gibbs aC 1 x w * Real.log (gibbs aC 1 x w)) =
      Real.log (1 + Real.exp (-30 * w 0)) +
        (30 * w 0) * Real.exp (-30 * w 0) / (1 + Real.exp (-30 * w 0)) := by
    intro w
    have hZeq : Z aC 1 w = 1 + Real.exp (-30 * w 0) := Z_val w
    have hZpos : 0 < 1 + Real.exp (-30 * w 0) := by positivity
    rw [Fintype.sum_bool]
    unfold gibbs
    rw [hZeq]
    have hJ0 : J aC false w = 0 := by simp [J, aC]
    have hJ1 : J aC true w = 30 * w 0 := by simp [J, aC]
    rw [hJ0, hJ1, mul_zero, Real.exp_zero, Real.log_div one_ne_zero (ne_of_gt hZpos),
      Real.log_one, zero_sub, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZpos),
      Real.log_exp]
    field_simp [ne_of_gt hZpos]
    ring
  unfold Hq
  rw [← integral_neg]
  simp_rw [hintegrand]
  rw [integral_cube1 (fun t =>
    Real.log (1 + Real.exp (-30 * t)) + (30 * t) * Real.exp (-30 * t) / (1 + Real.exp (-30 * t)))]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.log (1 + Real.exp (-30 * t)) +
        (30 * t) * Real.exp (-30 * t) / (1 + Real.exp (-30 * t)) ≤
      Real.exp (-30 * t) + (30 * t) * Real.exp (-30 * t) -
        (1 / 2) * ((30 * t) * Real.exp (-60 * t)) := by
    intro t ht
    set y := Real.exp (-30 * t)
    have hypos : 0 < y := Real.exp_pos _
    have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hlog : Real.log (1 + y) ≤ y := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + y)]
    have hfrac : 1 / (1 + y) ≤ 1 - y / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + y)]
      nlinarith
    have hmul : (30 * t) * y / (1 + y) ≤ (30 * t) * y * (1 - y / 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hfrac (by nlinarith [ht.1])
    have hsq : y * y = Real.exp (-60 * t) := by
      dsimp [y]
      rw [← Real.exp_add]
      congr 1; ring
    rw [← hsq]
    nlinarith
  have hle : (∫ t in (0 : ℝ)..1,
      (Real.log (1 + Real.exp (-30 * t)) +
        (30 * t) * Real.exp (-30 * t) / (1 + Real.exp (-30 * t)))) ≤
      ∫ t in (0 : ℝ)..1,
        (Real.exp (-30 * t) + (30 * t) * Real.exp (-30 * t) -
          (1 / 2) * ((30 * t) * Real.exp (-60 * t))) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · apply ContinuousOn.intervalIntegrable
      apply Continuous.continuousOn
      fun_prop (disch := intro t; positivity)
    · exact Continuous.intervalIntegrable (by fun_prop) 0 1
    · exact hpt
  refine le_trans hle ?_
  rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, int_exp30, int_t_exp30, int_t_exp60]

end OMA.S_mo_450690

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450690.main) := by
  intro hmain
  have hJnn : ∀ (x : Bool) (w : Fin 1 → ℝ), w ∈ OMA.S_mo_450690.cube 1 →
      0 ≤ OMA.S_mo_450690.J OMA.S_mo_450690.aC x w := by
    intro x w hw
    have hw0 : 0 ≤ w 0 := hw.1 0
    cases x <;> simp [OMA.S_mo_450690.J, OMA.S_mo_450690.aC] <;> linarith
  have hineq := hmain Bool 1 OMA.S_mo_450690.aC hJnn 1 zero_le_one
  rw [OMA.S_mo_450690.Ha_eq] at hineq
  have hle := le_trans hineq OMA.S_mo_450690.Hq_le
  set e30 := Real.exp (-30)
  have he30_pos : 0 < e30 := Real.exp_pos _
  have he30_le : e30 ≤ 1 / 100000 := OMA.S_mo_450690.exp_neg30_le
  have he60_le : Real.exp (-60) ≤ 1 / 100000 := by
    have : Real.exp (-60) ≤ Real.exp (-30) := Real.exp_le_exp.mpr (by norm_num)
    exact le_trans this he30_le
  set r := (1 - e30) / 30
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have hlog_ge : r / (1 + r) ≤ Real.log (1 + r) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1r_pos)
    rw [Real.log_inv] at h1
    have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by
      field_simp [ne_of_gt h1r_pos]; ring
    linarith
  have hHa_lb : (2 - 32 * e30) / (30 * (1 + r)) ≤
      Real.log (1 + r) + ((1 - 31 * e30) / 30) / (1 + r) := by
    have heq : r / (1 + r) + ((1 - 31 * e30) / 30) / (1 + r) = (2 - 32 * e30) / (30 * (1 + r)) := by
      dsimp [r]; field_simp [ne_of_gt h1r_pos]; ring
    linarith
  have hHa_num : (64 / 1000 : ℝ) ≤ (2 - 32 * e30) / (30 * (1 + r)) := by
    rw [le_div_iff₀ (by positivity)]
    dsimp [r]; linarith
  have hHq_num : r + (1 - 31 * e30) / 30 -
      (1 / 2) * ((1 - 61 * Real.exp (-60)) / 120) ≤ 63 / 1000 := by
    dsimp [r]; linarith
  linarith
