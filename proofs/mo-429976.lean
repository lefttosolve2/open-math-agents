import OMAStatements.S_mo_429976
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.PSeries

namespace OMA.P_mo_429976

open Filter Topology

/-- Auxiliary real function whose values at `n⁻¹` give a counterexample sequence `b n`. -/
noncomputable def a (x : ℝ) : ℝ :=
  (Real.sqrt (1 + (4 / 3 : ℝ) * x) - 2 * Real.sqrt (1 + (1 / 3 : ℝ) * x)) /
    (4 * Real.sqrt (1 - (2 / 3 : ℝ) * x))

/-- The sequence `b n = a (n⁻¹)` (with `b 0 = a 0 = -1/4`). -/
noncomputable def b (n : ℕ) : ℝ := a ((n : ℝ)⁻¹)

lemma b_zero : b 0 = -1 / 4 := by
  simp [b, a]
  ring

lemma four_mul_neg_a_ge_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 1 ≤ -4 * a x := by
  have hden_pos : 0 < Real.sqrt (1 - (2 / 3 : ℝ) * x) :=
    Real.sqrt_pos.mpr (by linarith)
  have h1 : 0 ≤ 1 - (2 / 3 : ℝ) * x := by linarith
  have h2 : 0 ≤ 1 + (4 / 3 : ℝ) * x := by linarith
  have h3 : 0 ≤ 1 + (1 / 3 : ℝ) * x := by linarith
  have hsq : Real.sqrt (1 - (2 / 3 : ℝ) * x) + Real.sqrt (1 + (4 / 3 : ℝ) * x) ≤
      2 * Real.sqrt (1 + (1 / 3 : ℝ) * x) := by
    have hprod : Real.sqrt ((1 - (2 / 3 : ℝ) * x) * (1 + (4 / 3 : ℝ) * x)) ≤ 1 + (1 / 3 : ℝ) * x := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [sq_nonneg x]
    have hmul := Real.sqrt_mul h1 (1 + (4 / 3 : ℝ) * x)
    have hs1 : Real.sqrt (1 - (2 / 3 : ℝ) * x) ^ 2 = 1 - (2 / 3 : ℝ) * x := Real.sq_sqrt h1
    have hs2 : Real.sqrt (1 + (4 / 3 : ℝ) * x) ^ 2 = 1 + (4 / 3 : ℝ) * x := Real.sq_sqrt h2
    have hs3 : Real.sqrt (1 + (1 / 3 : ℝ) * x) ^ 2 = 1 + (1 / 3 : ℝ) * x := Real.sq_sqrt h3
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← abs_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)), ← sq_le_sq]
    nlinarith
  have hval : -4 * a x = (2 * Real.sqrt (1 + (1 / 3 : ℝ) * x) - Real.sqrt (1 + (4 / 3 : ℝ) * x)) /
      Real.sqrt (1 - (2 / 3 : ℝ) * x) := by
    rw [a]
    field_simp [hden_pos.ne']
    ring
  rw [hval, one_le_div hden_pos]
  linarith

lemma b_ne_zero (n : ℕ) : b n ≠ 0 := by
  have hx0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hx1 : (n : ℝ)⁻¹ ≤ 1 := by
    rcases n with _ | n
    · norm_num
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
  have h := four_mul_neg_a_ge_one hx0 hx1
  intro h0
  change a (n : ℝ)⁻¹ = 0 at h0
  rw [h0] at h
  linarith

lemma convergentPair_snd_eq (n : ℕ) :
    (OMA.S_mo_429976.convergentPair b n).2 = Real.sqrt (3 * (n : ℝ) + 1) / (2 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [OMA.S_mo_429976.convergentPair]
    · simp [OMA.S_mo_429976.convergentPair]
      norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num]
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      simp only [OMA.S_mo_429976.convergentPair]
      rw [ih1, ih0]
      set m : ℝ := (n : ℝ) + 1
      have hm_pos : 0 < m := by positivity
      have hm_ne : m ≠ 0 := hm_pos.ne'
      have h3m_pos : 0 < 3 * m := by positivity
      have hsub1 : (1 + (4 / 3 : ℝ) * m⁻¹) = (3 * ((n + 2 : ℕ) : ℝ) + 1) / (3 * m) := by
        dsimp only [m]
        push_cast
        field_simp
        ring
      have hsub2 : (1 + (1 / 3 : ℝ) * m⁻¹) = (3 * ((n + 1 : ℕ) : ℝ) + 1) / (3 * m) := by
        dsimp only [m]
        push_cast
        field_simp
      have hsub3 : (1 - (2 / 3 : ℝ) * m⁻¹) = (3 * (n : ℝ) + 1) / (3 * m) := by
        dsimp only [m]
        field_simp
        ring
      have hs_m : Real.sqrt (3 * m) ≠ 0 := (Real.sqrt_pos.mpr h3m_pos).ne'
      have hs_n : Real.sqrt (3 * (n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hb_val : b (n + 1) =
          (Real.sqrt (3 * ((n + 2 : ℕ) : ℝ) + 1) - 2 * Real.sqrt (3 * ((n + 1 : ℕ) : ℝ) + 1)) /
            (4 * Real.sqrt (3 * (n : ℝ) + 1)) := by
        have hb_eq : b (n + 1) = a m⁻¹ := by
          dsimp only [b, m]
          push_cast
          rfl
        rw [hb_eq, a, hsub1, hsub2, hsub3]
        rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_div (by positivity)]
        field_simp [hs_m, hs_n]
      rw [hb_val]
      push_cast
      field_simp [hs_n]
      ring

lemma convergentPair_snd_ne_zero (n : ℕ) : (OMA.S_mo_429976.convergentPair b n).2 ≠ 0 := by
  rw [convergentPair_snd_eq]
  have hs : 0 < Real.sqrt (3 * (n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  positivity

private lemma analyticAt_sqrt_one_add_mul (c : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => Real.sqrt (1 + c * x)) 0 := by
  have h0 : AnalyticAt ℝ (fun y : ℝ => (1 + y) ^ (1 / 2 : ℝ)) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := 1 / 2)).analyticAt
  have h1 : AnalyticAt ℝ (fun x : ℝ => (1 + c * x) ^ (1 / 2 : ℝ)) 0 := by
    simpa [Function.comp_def] using h0.comp_of_eq (f := fun x : ℝ => c * x) (y := 0)
      (by fun_prop) (by simp)
  refine h1.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < (|c| + 1)⁻¹)] with x hx
  have hxlt : |x| < (|c| + 1)⁻¹ := by simpa [Real.dist_eq] using hx
  have hnonneg : 0 ≤ 1 + c * x := by
    have hmul : |c * x| < 1 := by
      rw [abs_mul]
      have h1 : |c| < |c| + 1 := lt_add_one _
      calc |c| * |x| ≤ |c| * (|c| + 1)⁻¹ := mul_le_mul_of_nonneg_left hxlt.le (abs_nonneg _)
        _ < (|c| + 1) * (|c| + 1)⁻¹ :=
          mul_lt_mul_of_pos_right h1 (inv_pos.mpr (by positivity))
        _ = 1 := mul_inv_cancel₀ (by positivity)
    linarith [neg_abs_le (c * x)]
  rw [Real.sqrt_eq_rpow]

lemma a_analyticAt : AnalyticAt ℝ a 0 := by
  have h1 : AnalyticAt ℝ (fun x : ℝ => Real.sqrt (1 + (4 / 3 : ℝ) * x)) 0 :=
    analyticAt_sqrt_one_add_mul (4 / 3)
  have h2 : AnalyticAt ℝ (fun x : ℝ => Real.sqrt (1 + (1 / 3 : ℝ) * x)) 0 :=
    analyticAt_sqrt_one_add_mul (1 / 3)
  have h3 : AnalyticAt ℝ (fun x : ℝ => Real.sqrt (1 - (2 / 3 : ℝ) * x)) 0 := by
    have h := analyticAt_sqrt_one_add_mul (-(2 / 3 : ℝ))
    convert h using 2
    ring
  exact (h1.fun_sub (analyticAt_const.fun_mul h2)).fun_div (analyticAt_const.fun_mul h3)
    (by norm_num)

private lemma sqrt_one_add_quad_approx {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.sqrt (1 + u) - (1 + u / 2 - u ^ 2 / 8)| ≤ |u| ^ 3 := by
  have h1 := abs_le.mp hu
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have habs3 : |u| ^ 3 ≤ 1 / 8 := by
    calc |u| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
      _ = 1 / 8 := by norm_num
  have habs6 : |u| ^ 6 ≤ (1 / 8) * |u| ^ 3 := by
    calc |u| ^ 6 = |u| ^ 3 * |u| ^ 3 := by ring
      _ ≤ (1 / 8) * |u| ^ 3 := mul_le_mul_of_nonneg_right habs3 (pow_nonneg (abs_nonneg u) 3)
  have hu3_bnd : -|u| ^ 3 ≤ u ^ 3 ∧ u ^ 3 ≤ |u| ^ 3 := by
    rw [← abs_pow]
    exact abs_le.mp le_rfl
  have hu4_le : u ^ 4 ≤ (1 / 2) * |u| ^ 3 := by
    calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
      _ = |u| ^ 2 * |u| ^ 2 := by rw [sq_abs]
      _ = |u| * |u| ^ 3 := by ring
      _ ≤ (1 / 2) * |u| ^ 3 := mul_le_mul_of_nonneg_right hu (pow_nonneg (abs_nonneg u) 3)
  set q : ℝ := 1 + u / 2 - u ^ 2 / 8
  have hq_ge : (23 / 32 : ℝ) ≤ q := by
    dsimp only [q]
    linarith
  have hq_prod : (23 / 16 : ℝ) * |u| ^ 3 ≤ 2 * q * |u| ^ 3 := by
    nlinarith [pow_nonneg (abs_nonneg u) 3]
  have hlo : q - |u| ^ 3 ≤ Real.sqrt (1 + u) := by
    apply Real.le_sqrt_of_sq_le
    have hid : (1 + u) - (q - |u| ^ 3) ^ 2 =
        u ^ 3 / 8 - u ^ 4 / 64 + 2 * q * |u| ^ 3 - |u| ^ 6 := by
      dsimp only [q]
      ring
    linarith [hu3_bnd.1, hu4_le, habs6, hq_prod]
  have hhi : Real.sqrt (1 + u) ≤ q + |u| ^ 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith [pow_nonneg (abs_nonneg u) 3], ?_⟩
    have hid : (q + |u| ^ 3) ^ 2 - (1 + u) =
        -u ^ 3 / 8 + u ^ 4 / 64 + 2 * q * |u| ^ 3 + |u| ^ 6 := by
      dsimp only [q]
      ring
    have hu4_nonneg : 0 ≤ u ^ 4 := by positivity
    have habs6_nonneg : 0 ≤ |u| ^ 6 := by positivity
    linarith [hu3_bnd.2, hu4_nonneg, habs6_nonneg, hq_prod]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma a_cubic_numer_bound {x : ℝ} (hx : |x| ≤ 1 / 4) :
    |Real.sqrt (1 + (4 / 3 : ℝ) * x) - 2 * Real.sqrt (1 + (1 / 3 : ℝ) * x) +
      (1 + x ^ 2 / 4) * Real.sqrt (1 - (2 / 3 : ℝ) * x)| ≤ 10 * |x| ^ 3 := by
  have hx_bnd := abs_le.mp hx
  have hu1 : |(4 / 3 : ℝ) * x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    linarith
  have hu2 : |(1 / 3 : ℝ) * x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith
  have hu3 : |-(2 / 3 : ℝ) * x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_neg (by norm_num : -(2 / 3 : ℝ) < 0)]
    linarith
  have e1 := sqrt_one_add_quad_approx hu1
  have e2 := sqrt_one_add_quad_approx hu2
  have e3 : |Real.sqrt (1 - (2 / 3 : ℝ) * x) - (1 - x / 3 - x ^ 2 / 18)| ≤ |-(2 / 3 : ℝ) * x| ^ 3 := by
    have h := sqrt_one_add_quad_approx hu3
    convert h using 2 <;> ring_nf
  have ha1 : |(4 / 3 : ℝ) * x| ^ 3 ≤ 3 * |x| ^ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), mul_pow]
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  have ha2 : |(1 / 3 : ℝ) * x| ^ 3 ≤ |x| ^ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), mul_pow]
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  have ha3 : |-(2 / 3 : ℝ) * x| ^ 3 ≤ |x| ^ 3 := by
    rw [abs_mul, abs_of_neg (by norm_num : -(2 / 3 : ℝ) < 0), mul_pow]
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  set s1 := Real.sqrt (1 + (4 / 3 : ℝ) * x)
  set s2 := Real.sqrt (1 + (1 / 3 : ℝ) * x)
  set s3 := Real.sqrt (1 - (2 / 3 : ℝ) * x)
  set p1 := 1 + (4 / 3 : ℝ) * x / 2 - ((4 / 3 : ℝ) * x) ^ 2 / 8
  set p2 := 1 + (1 / 3 : ℝ) * x / 2 - ((1 / 3 : ℝ) * x) ^ 2 / 8
  set p3 := 1 - x / 3 - x ^ 2 / 18
  have h123 : s1 - 2 * s2 + (1 + x ^ 2 / 4) * s3 =
      (s1 - p1) - 2 * (s2 - p2) + (1 + x ^ 2 / 4) * (s3 - p3) +
        (p1 - 2 * p2 + (1 + x ^ 2 / 4) * p3) := by ring
  have hpoly : p1 - 2 * p2 + (1 + x ^ 2 / 4) * p3 = -x ^ 3 / 12 - x ^ 4 / 72 := by
    dsimp only [p1, p2, p3]
    ring
  have hx4 : x ^ 4 ≤ |x| ^ 3 := by
    calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ = |x| ^ 2 * |x| ^ 2 := by rw [sq_abs]
      _ = |x| * |x| ^ 3 := by ring
      _ ≤ (1 / 4) * |x| ^ 3 := mul_le_mul_of_nonneg_right hx (pow_nonneg (abs_nonneg x) 3)
      _ ≤ |x| ^ 3 := by linarith [pow_nonneg (abs_nonneg x) 3]
  have hpoly_bnd : |p1 - 2 * p2 + (1 + x ^ 2 / 4) * p3| ≤ |x| ^ 3 := by
    rw [hpoly]
    have hx3_bnd : |x ^ 3| = |x| ^ 3 := abs_pow x 3
    have hx4_nonneg : 0 ≤ x ^ 4 := by positivity
    have hx4_abs : |x ^ 4| ≤ |x| ^ 3 := by rwa [abs_of_nonneg hx4_nonneg]
    calc |-x ^ 3 / 12 - x ^ 4 / 72|
        ≤ |-x ^ 3 / 12| + |x ^ 4 / 72| := abs_sub _ _
      _ = |x ^ 3| / 12 + |x ^ 4| / 72 := by
          rw [neg_div, abs_neg, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12),
            abs_of_pos (by norm_num : (0 : ℝ) < 72)]
      _ ≤ |x| ^ 3 / 12 + |x| ^ 3 / 72 := by linarith
      _ ≤ |x| ^ 3 := by linarith [pow_nonneg (abs_nonneg x) 3]
  have h1x2 : |1 + x ^ 2 / 4| ≤ 2 := by
    have hpos : 0 ≤ 1 + x ^ 2 / 4 := by positivity
    rw [abs_of_nonneg hpos]
    nlinarith
  have hterm3 : |(1 + x ^ 2 / 4) * (s3 - p3)| ≤ 2 * |x| ^ 3 := by
    rw [abs_mul]
    exact mul_le_mul h1x2 (e3.trans ha3) (abs_nonneg _) (by positivity)
  rw [h123]
  calc |((s1 - p1) - 2 * (s2 - p2) + (1 + x ^ 2 / 4) * (s3 - p3)) +
          (p1 - 2 * p2 + (1 + x ^ 2 / 4) * p3)|
      ≤ |(s1 - p1) - 2 * (s2 - p2) + (1 + x ^ 2 / 4) * (s3 - p3)| +
          |p1 - 2 * p2 + (1 + x ^ 2 / 4) * p3| := abs_add_le _ _
    _ ≤ (|(s1 - p1) - 2 * (s2 - p2)| + |(1 + x ^ 2 / 4) * (s3 - p3)|) +
          |p1 - 2 * p2 + (1 + x ^ 2 / 4) * p3| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|s1 - p1| + |2 * (s2 - p2)|) + |(1 + x ^ 2 / 4) * (s3 - p3)|) +
          |p1 - 2 * p2 + (1 + x ^ 2 / 4) * p3| := by gcongr; exact abs_sub _ _
    _ = |s1 - p1| + 2 * |s2 - p2| + |(1 + x ^ 2 / 4) * (s3 - p3)| +
          |p1 - 2 * p2 + (1 + x ^ 2 / 4) * p3| := by
          have h2 : |2 * (s2 - p2)| = 2 * |s2 - p2| := by rw [abs_mul, abs_of_pos zero_lt_two]
          rw [h2]
    _ ≤ 10 * |x| ^ 3 := by
          linarith [e1.trans ha1, e2.trans ha2, hterm3, hpoly_bnd, pow_nonneg (abs_nonneg x) 3]

lemma a_cubic_bound {x : ℝ} (hx : |x| ≤ 1 / 4) :
    |a x + 1 / 4 + x ^ 2 / 16| ≤ 5 * |x| ^ 3 := by
  have hx_bnd := abs_le.mp hx
  set s1 := Real.sqrt (1 + (4 / 3 : ℝ) * x)
  set s2 := Real.sqrt (1 + (1 / 3 : ℝ) * x)
  set s3 := Real.sqrt (1 - (2 / 3 : ℝ) * x)
  have hcomb : |s1 - 2 * s2 + (1 + x ^ 2 / 4) * s3| ≤ 10 * |x| ^ 3 :=
    a_cubic_numer_bound hx
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by linarith)
  have hs3_ge : (1 : ℝ) / 2 ≤ s3 := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hid : 4 * s3 * (a x + 1 / 4 + x ^ 2 / 16) = s1 - 2 * s2 + (1 + x ^ 2 / 4) * s3 := by
    have ha : a x = (s1 - 2 * s2) / (4 * s3) := rfl
    rw [ha, mul_add, mul_add, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hs3_pos.ne')]
    ring
  have hs3_abs_ge : (1 : ℝ) / 2 ≤ |s3| := by
    rw [abs_of_pos hs3_pos]
    exact hs3_ge
  have hmul_abs : 2 * |a x + 1 / 4 + x ^ 2 / 16| ≤ |s1 - 2 * s2 + (1 + x ^ 2 / 4) * s3| := by
    rw [← hid, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have : 2 ≤ 4 * |s3| := by linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  linarith

lemma b_cubic_asymptotic :
    ∃ c : ℝ, Tendsto (fun n : ℕ =>
      (n : ℝ) ^ 3 * (b n + 1 / 4 + 1 / (16 * (n : ℝ) ^ 2))) atTop (𝓝 c) := by
  let f : ℝ → ℝ := fun x => a x + 1 / 4 + x ^ 2 / 16
  have hf_ana : AnalyticAt ℝ f 0 :=
    (a_analyticAt.fun_add analyticAt_const).fun_add
      ((analyticAt_id.pow 2).fun_div analyticAt_const (by norm_num))
  obtain ⟨F, hFa, hF⟩ := hf_ana.exists_eventuallyEq_sum_add_pow_mul 3
  set c0 := iteratedDeriv 0 f 0 / (0 : ℕ).factorial
  set c1 := iteratedDeriv 1 f 0 / (1 : ℕ).factorial
  set c2 := iteratedDeriv 2 f 0 / (2 : ℕ).factorial
  have hF_eval : ∀ᶠ x in 𝓝 (0 : ℝ), f x = c0 + c1 * x + c2 * x ^ 2 + x ^ 3 * F x := by
    filter_upwards [hF] with x hx
    rw [hx, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, smul_eq_mul, c0, c1, c2]
    ring
  have hF_bound : ∀ᶠ x in 𝓝 (0 : ℝ), |f x| ≤ 5 * |x| ^ 3 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    exact a_cubic_bound hx.le
  have hc0 : c0 = 0 := by
    have h0 := hF_eval.self_of_nhds
    have hb0 := hF_bound.self_of_nhds
    simp only [mul_zero, add_zero, zero_pow (by decide : 3 ≠ 0), abs_zero] at h0 hb0
    have : f 0 = 0 := abs_eq_zero.mp (le_antisymm hb0 (abs_nonneg _))
    linarith
  have hF_cont : ContinuousAt F 0 := hFa.continuousAt
  have hc1 : c1 = 0 := by
    have hlim : Tendsto (fun x : ℝ => (f x) / x) (𝓝[≠] 0) (𝓝 c1) := by
      have hsub : ∀ᶠ x in 𝓝[≠] (0 : ℝ), (f x) / x = c1 + c2 * x + x ^ 2 * F x := by
        filter_upwards [nhdsWithin_le_nhds hF_eval, self_mem_nhdsWithin] with x hx hne
        change x ≠ 0 at hne
        rw [hx, hc0]
        field_simp
        ring
      have ht : Tendsto (fun x : ℝ => c1 + c2 * x + x ^ 2 * F x) (𝓝[≠] 0) (𝓝 c1) := by
        have hct : Tendsto (fun x : ℝ => c1 + c2 * x + x ^ 2 * F x) (𝓝 0)
            (𝓝 (c1 + c2 * 0 + 0 ^ 2 * F 0)) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)).add
            ((tendsto_id.pow 2).mul hF_cont.tendsto)
        simpa using hct.mono_left nhdsWithin_le_nhds
      exact ht.congr' (by filter_upwards [hsub] with x hx; exact hx.symm)
    have hlim0 : Tendsto (fun x : ℝ => (f x) / x) (𝓝[≠] 0) (𝓝 0) := by
      have hb_div : ∀ᶠ x in 𝓝[≠] (0 : ℝ), ‖(f x) / x‖ ≤ 5 * x ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds hF_bound, self_mem_nhdsWithin] with x hx hne
        rw [Real.norm_eq_abs, abs_div]
        have hxpos : 0 < |x| := abs_pos.mpr hne
        rw [div_le_iff₀ hxpos]
        calc |f x| ≤ 5 * |x| ^ 3 := hx
          _ = 5 * x ^ 2 * |x| := by rw [pow_succ', sq_abs]; ring
      have hct : Tendsto (fun x : ℝ => (5 : ℝ) * x ^ 2) (𝓝 0) (𝓝 ((5 : ℝ) * 0 ^ 2)) :=
        tendsto_const_nhds.mul (tendsto_id.pow 2)
      have hz : Tendsto (fun x : ℝ => (5 : ℝ) * x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hct.mono_left nhdsWithin_le_nhds
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb_div hz)
    exact tendsto_nhds_unique hlim hlim0
  have hc2 : c2 = 0 := by
    have hlim : Tendsto (fun x : ℝ => (f x) / x ^ 2) (𝓝[≠] 0) (𝓝 c2) := by
      have hsub : ∀ᶠ x in 𝓝[≠] (0 : ℝ), (f x) / x ^ 2 = c2 + x * F x := by
        filter_upwards [nhdsWithin_le_nhds hF_eval, self_mem_nhdsWithin] with x hx hne
        change x ≠ 0 at hne
        rw [hx, hc0, hc1]
        field_simp
        ring
      have ht : Tendsto (fun x : ℝ => c2 + x * F x) (𝓝[≠] 0) (𝓝 c2) := by
        have hct : Tendsto (fun x : ℝ => c2 + x * F x) (𝓝 0) (𝓝 (c2 + 0 * F 0)) :=
          tendsto_const_nhds.add (tendsto_id.mul hF_cont.tendsto)
        simpa using hct.mono_left nhdsWithin_le_nhds
      exact ht.congr' (by filter_upwards [hsub] with x hx; exact hx.symm)
    have hlim0 : Tendsto (fun x : ℝ => (f x) / x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have hb_div : ∀ᶠ x in 𝓝[≠] (0 : ℝ), ‖(f x) / x ^ 2‖ ≤ 5 * |x| := by
        filter_upwards [nhdsWithin_le_nhds hF_bound, self_mem_nhdsWithin] with x hx hne
        rw [Real.norm_eq_abs, abs_div, abs_pow]
        have hx2pos : 0 < |x| ^ 2 := pow_pos (abs_pos.mpr hne) 2
        rw [div_le_iff₀ hx2pos]
        calc |f x| ≤ 5 * |x| ^ 3 := hx
          _ = 5 * |x| * |x| ^ 2 := by ring
      have hct : Tendsto (fun x : ℝ => (5 : ℝ) * |x|) (𝓝 0) (𝓝 ((5 : ℝ) * |0|)) :=
        tendsto_const_nhds.mul continuous_abs.continuousAt.tendsto
      have hz : Tendsto (fun x : ℝ => (5 : ℝ) * |x|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hct.mono_left nhdsWithin_le_nhds
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb_div hz)
    exact tendsto_nhds_unique hlim hlim0
  refine ⟨F 0, ?_⟩
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hF_nat : Tendsto (fun n : ℕ => F ((n : ℝ)⁻¹)) atTop (𝓝 (F 0)) :=
    hF_cont.tendsto.comp hinv
  refine hF_nat.congr' ?_
  have htail : ∀ᶠ n : ℕ in atTop,
      f ((n : ℝ)⁻¹) = ((n : ℝ)⁻¹) ^ 3 * F ((n : ℝ)⁻¹) := by
    filter_upwards [hinv.eventually hF_eval] with n hn
    simpa [hc0, hc1, hc2] using hn
  filter_upwards [htail, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (n : ℝ) ≠ 0 := by positivity
  simp only [f] at hn
  have heq : (n : ℝ) ^ 3 * (b n + 1 / 4 + 1 / (16 * (n : ℝ) ^ 2)) =
      (n : ℝ) ^ 3 * (a ((n : ℝ)⁻¹) + 1 / 4 + ((n : ℝ)⁻¹) ^ 2 / 16) := by
    dsimp only [b]
    field_simp [hn_pos]
  rw [heq, hn]
  field_simp [hn_pos]

noncomputable def wronskian (n : ℕ) : ℝ :=
  (OMA.S_mo_429976.convergentPair b (n + 1)).1 * (OMA.S_mo_429976.convergentPair b n).2 -
    (OMA.S_mo_429976.convergentPair b n).1 * (OMA.S_mo_429976.convergentPair b (n + 1)).2

lemma wronskian_bound (n : ℕ) : 1 ≤ (4 : ℝ) ^ (n + 1) * (-wronskian n) := by
  induction n with
  | zero =>
    simp [wronskian, OMA.S_mo_429976.convergentPair, b_zero]
    norm_num
  | succ n ih =>
    have hrec : wronskian (n + 1) = -b (n + 1) * wronskian n := by
      simp only [wronskian, OMA.S_mo_429976.convergentPair]
      ring
    have hx0 : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hx1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
    have hb := four_mul_neg_a_ge_one hx0 hx1
    change 1 ≤ -4 * b (n + 1) at hb
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (-4 * b (n + 1)) * ((4 : ℝ) ^ (n + 1) * (-wronskian n)) :=
        mul_le_mul hb ih (by norm_num) (by linarith)
      _ = (4 : ℝ) ^ (n + 1 + 1) * (-wronskian (n + 1)) := by
        rw [hrec, pow_succ]
        ring

lemma convergent_ratio_step (n : ℕ) :
    1 / (8 * ((n : ℝ) + 1)) ≤
      (OMA.S_mo_429976.convergentPair b n).1 / (OMA.S_mo_429976.convergentPair b n).2 -
        (OMA.S_mo_429976.convergentPair b (n + 1)).1 /
          (OMA.S_mo_429976.convergentPair b (n + 1)).2 := by
  set p := fun k => (OMA.S_mo_429976.convergentPair b k).1
  set q := fun k => (OMA.S_mo_429976.convergentPair b k).2
  have hqn : q n ≠ 0 := convergentPair_snd_ne_zero n
  have hqn1 : q (n + 1) ≠ 0 := convergentPair_snd_ne_zero (n + 1)
  have hdiff : p n / q n - p (n + 1) / q (n + 1) = -wronskian n / (q n * q (n + 1)) := by
    rw [wronskian]
    field_simp [hqn, hqn1]
    ring
  rw [hdiff]
  have hq0 := convergentPair_snd_eq n
  have hq1 := convergentPair_snd_eq (n + 1)
  have hqprod : q n * q (n + 1) =
      2 * Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * ((n + 1 : ℕ) : ℝ) + 1) /
        (4 : ℝ) ^ (n + 1) := by
    change (OMA.S_mo_429976.convergentPair b n).2 *
        (OMA.S_mo_429976.convergentPair b (n + 1)).2 = _
    rw [hq0, hq1]
    have hp : (2 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) = (4 : ℝ) ^ (n + 1) / 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ]
      ring
    rw [div_mul_div_comm, hp]
    ring
  have hs_le : Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * ((n + 1 : ℕ) : ℝ) + 1) ≤
      4 * ((n : ℝ) + 1) := by
    push_cast
    have hs1 : Real.sqrt (3 * (n : ℝ) + 1) ≤ Real.sqrt (3 * ((n : ℝ) + 1) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hs2 : Real.sqrt (3 * ((n : ℝ) + 1) + 1) ^ 2 = 3 * ((n : ℝ) + 1) + 1 :=
      Real.sq_sqrt (by positivity)
    have hmul : Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * ((n : ℝ) + 1) + 1) ≤
        3 * ((n : ℝ) + 1) + 1 := by
      calc Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * ((n : ℝ) + 1) + 1)
          ≤ Real.sqrt (3 * ((n : ℝ) + 1) + 1) * Real.sqrt (3 * ((n : ℝ) + 1) + 1) :=
            mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _)
        _ = 3 * ((n : ℝ) + 1) + 1 := by rw [← sq, hs2]
    linarith
  have hden_pos : 0 < q n * q (n + 1) := by
    change 0 < (OMA.S_mo_429976.convergentPair b n).2 *
      (OMA.S_mo_429976.convergentPair b (n + 1)).2
    rw [hq0, hq1]
    positivity
  have h_eq : -wronskian n / (q n * q (n + 1)) =
      ((4 : ℝ) ^ (n + 1) * (-wronskian n)) /
        (2 * Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * ((n + 1 : ℕ) : ℝ) + 1)) := by
    rw [hqprod]
    field_simp
  rw [h_eq]
  have hs_pos : 0 < Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * ((n + 1 : ℕ) : ℝ) + 1) := by
    have ha : 0 < Real.sqrt (3 * (n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < Real.sqrt (3 * ((n + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    positivity
  calc 1 / (8 * ((n : ℝ) + 1))
      = 1 / (2 * (4 * ((n : ℝ) + 1))) := by ring
    _ ≤ 1 / (2 * (Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * ((n + 1 : ℕ) : ℝ) + 1))) := by
        gcongr
    _ = 1 / (2 * Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * ((n + 1 : ℕ) : ℝ) + 1)) := by ring
    _ ≤ ((4 : ℝ) ^ (n + 1) * (-wronskian n)) /
          (2 * Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * ((n + 1 : ℕ) : ℝ) + 1)) := by
        gcongr
        exact wronskian_bound n

/-- Counterexample to `OMA.S_mo_429976.main`: choosing `b n = a (n⁻¹)` with
`a x = (√(1 + 4x/3) - 2√(1 + x/3)) / (4√(1 - 2x/3))` yields a real-analytic function at `0` with
`b n + 1/4 + 1/(16n²) = O(n⁻³)` and `q_n = √(3n + 1) / 2^n > 0` for all `n`, forcing the
convergents `p_n / q_n` to decrease at harmonic rate and diverge to `-∞`. -/
theorem disproof_main : ¬ (type_of% @OMA.S_mo_429976.main) := by
  intro hmain
  have hL := hmain b b_ne_zero convergentPair_snd_ne_zero ⟨a, a_analyticAt, fun _ => rfl⟩
    b_cubic_asymptotic
  obtain ⟨L, hconv⟩ := hL
  set c : ℕ → ℝ := fun n =>
    (OMA.S_mo_429976.convergentPair b n).1 / (OMA.S_mo_429976.convergentPair b n).2
  have hsub_tend : Tendsto (fun N : ℕ => c 0 - c N) atTop (𝓝 (c 0 - L)) :=
    tendsto_const_nhds.sub hconv
  have hsum_tend : Tendsto (fun N : ℕ => (1 / 8 : ℝ) * ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)))
      atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hle : ∀ N : ℕ, (1 / 8 : ℝ) * ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) ≤ c 0 - c N := by
    intro N
    calc (1 / 8 : ℝ) * ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1))
        = ∑ n ∈ Finset.range N, (1 / (8 * ((n : ℝ) + 1))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          field_simp
      _ ≤ ∑ n ∈ Finset.range N, (c n - c (n + 1)) :=
          Finset.sum_le_sum fun n _ => convergent_ratio_step n
      _ = c 0 - c N := by
          simpa using (Finset.sum_range_sub' c N)
  have hatTop : Tendsto (fun N : ℕ => c 0 - c N) atTop atTop :=
    tendsto_atTop_mono hle hsum_tend
  exact not_tendsto_atTop_of_tendsto_nhds hsub_tend hatTop

end OMA.P_mo_429976

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429976.main) :=
  OMA.P_mo_429976.disproof_main
