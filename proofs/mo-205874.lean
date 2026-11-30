import OMAStatements.S_mo_205874
import Mathlib

open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_205874.main := by
  intro n p hp f _ ⟨C1, hC1⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (r t : ℝ), 0 < r → 0 < t →
      r ^ (-((n : ℝ) / p)) *
        (t * (volume (ball x r ∩ {y | t < |f y|})).toReal ^ (1 / p)) ≤ C :=
    ⟨|C1|, abs_nonneg _, fun x r t hr ht => (hC1 x r t hr ht).trans (le_abs_self C1)⟩
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume with hμ
  set v : ℝ := (μ (ball 0 1)).toReal with hv
  have hvfin : μ (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hvpos : 0 < v := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' hvfin
  -- the weak Morrey bound, with the powers removed
  have key : ∀ (x : EuclideanSpace ℝ (Fin n)) (r t : ℝ), 0 < r → 0 < t →
      (μ (ball x r ∩ {y | t < |f y|})).toReal ≤ (C / t) ^ p * r ^ n := by
    intro x r t hr ht
    have h := hC x r t hr ht
    set m := (μ (ball x r ∩ {y | t < |f y|})).toReal with hm
    have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
    have hrp : 0 < r ^ ((n : ℝ) / p) := Real.rpow_pos_of_pos hr _
    rw [Real.rpow_neg hr.le] at h
    have h2 : m ^ (1 / p) ≤ C / t * r ^ ((n : ℝ) / p) := by
      have h4 : t * m ^ (1 / p) ≤ C * r ^ ((n : ℝ) / p) := by
        have h5 := mul_le_mul_of_nonneg_left h hrp.le
        rwa [← mul_assoc, mul_inv_cancel₀ hrp.ne', one_mul, mul_comm (r ^ _) C] at h5
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      linarith
    have h3 : 0 ≤ m ^ (1 / p) := Real.rpow_nonneg hm0 _
    have hCt : 0 ≤ C / t := div_nonneg hC0 ht.le
    calc m = (m ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hm0, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
      _ ≤ (C / t * r ^ ((n : ℝ) / p)) ^ p := Real.rpow_le_rpow h3 h2 hp0.le
      _ = (C / t) ^ p * r ^ n := by
          rw [Real.mul_rpow hCt hrp.le, ← Real.rpow_mul hr.le, div_mul_cancel₀ _ hp0.ne',
            Real.rpow_natCast]
  -- a large level t
  set s : ℝ := 1 / ((2 : ℝ) ^ n / v + 1) with hs
  have hden : 0 < (2 : ℝ) ^ n / v + 1 := by positivity
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hden]
    have : 0 ≤ (2 : ℝ) ^ n / v := by positivity
    linarith
  set t : ℝ := (C + 1) * ((2 : ℝ) ^ n / v + 1) with ht
  have ht0 : 0 < t := by positivity
  have hCt0 : 0 ≤ C / t := div_nonneg hC0 ht0.le
  have hCts : C / t ≤ s := by
    rw [hs, ht, div_le_div_iff₀ ht0 hden]
    nlinarith
  set K : ℝ := (C / t) ^ p with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg hCt0 _
  have hKs : K ≤ s := (Real.rpow_le_self_of_le_one hCt0 (hCts.trans hs1) hp).trans hCts
  set q : ℝ := K * 2 ^ n / v with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hvpos]
    have h1 : K * 2 ^ n ≤ s * 2 ^ n := mul_le_mul_of_nonneg_right hKs (by positivity)
    have h2 : s * 2 ^ n < v := by
      rw [hs, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hden]
      have : v * ((2 : ℝ) ^ n / v + 1) = 2 ^ n + v := by field_simp
      linarith
    linarith
  set S : Set (EuclideanSpace ℝ (Fin n)) := {y | t < |f y|} with hS
  have hratio : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      μ (S ∩ closedBall x r) / μ (closedBall x r) ≤ ENNReal.ofReal q := by
    intro x r hr
    have h1 : μ (S ∩ closedBall x r) ≤ ENNReal.ofReal (K * (2 * r) ^ n) := by
      calc μ (S ∩ closedBall x r) ≤ μ (ball x (2 * r) ∩ S) :=
            measure_mono (fun y hy => ⟨closedBall_subset_ball (by linarith) hy.2, hy.1⟩)
        _ = ENNReal.ofReal (μ (ball x (2 * r) ∩ S)).toReal :=
            (ENNReal.ofReal_toReal (ne_top_of_le_ne_top measure_ball_lt_top.ne
              (measure_mono Set.inter_subset_left))).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (key x (2 * r) t (by linarith) ht0)
    have h2 : μ (closedBall x r) = ENNReal.ofReal (r ^ n) * ENNReal.ofReal v := by
      rw [Measure.addHaar_closedBall μ x hr.le, hv, ENNReal.ofReal_toReal hvfin]
      simp
    rw [h2]
    apply ENNReal.div_le_of_le_mul
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hq0]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : q * (r ^ n * v) = K * (2 * r) ^ n := by
      rw [hq]
      field_simp
      ring
    rw [h3]
  have hae := Besicovitch.ae_tendsto_measure_inter_div μ S
  have hfalse : ∀ᵐ x ∂μ.restrict S, False := by
    filter_upwards [hae] with x hx
    have h1 := le_of_tendsto hx (eventually_nhdsWithin_of_forall fun r hr => hratio x r hr)
    exact absurd h1 (not_le.mpr (ENNReal.ofReal_lt_one.mpr hq1))
  have hS0 : μ S = 0 := by
    have h1 : μ.restrict S = 0 := by simpa using hfalse
    exact Measure.restrict_eq_zero.mp h1
  refine ⟨t, ?_⟩
  rw [ae_iff]
  have h1 : {a | ¬ |f a| ≤ t} = S := by
    ext y
    simp [hS, not_le]
  rw [h1]
  exact hS0
