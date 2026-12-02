import OMAStatements.S_mo_148548
import Mathlib

open FormalMultilinearSeries OMA.S_mo_148548
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d s a hd hs h0 ha
  let p := ofScalars ℂ a
  let q := ofScalars ℂ (lagged d s a)
  have hb (r : ℝ≥0) (hr : r < 1) : (r : ℝ≥0∞) ≤ q.radius := by
    let R := NNReal.sqrt r
    have hR : R ^ 2 = r := NNReal.sq_sqrt _
    have hR1 : R < 1 := by
      by_contra! h
      have hh : 1 ≤ R^2 := one_le_pow₀ h
      exact hr.not_ge (hR ▸ hh)
    have hl : (R : ℝ≥0∞) < p.radius :=
      (by exact_mod_cast hR1 : (R : ℝ≥0∞) < 1).trans_le ha
    obtain ⟨B,hB,hp⟩ := p.norm_mul_pow_le_of_lt_radius hl
    have hbB (k : ℕ) : ‖a k‖ * (R : ℝ)^k ≤ B := by
      simpa [p, ofScalars_norm] using hp k
    apply q.le_radius_of_bound (‖(s : ℂ)‖^d * (R : ℝ)^d * (B*B))
    intro k
    by_cases hk : d < k
    · have he : (r : ℝ) = (R : ℝ)^2 := by exact_mod_cast hR.symm
      have he' : (R : ℝ)^k = (R : ℝ)^(k-d)*(R : ℝ)^d := by
        rw [← pow_add, Nat.sub_add_cancel hk.le]
      have hpows : (R : ℝ)^k * (R : ℝ)^k =
          (R : ℝ)^d * ((R : ℝ)^k * (R : ℝ)^(k-d)) := by
        calc
          _ = (R : ℝ)^k * ((R : ℝ)^(k-d) * (R : ℝ)^d) :=
            congrArg ((R : ℝ)^k * ·) he'
          _ = _ := by ring
      change ‖ofScalars ℂ (lagged d s a) k‖ * (r : ℝ)^k ≤ _
      rw [ofScalars_norm, lagged, if_pos hk, norm_mul, norm_mul, norm_pow, norm_star, he,
        pow_right_comm (R : ℝ) 2 k, pow_two]
      calc
        _ = (‖(s : ℂ)‖^d * (R : ℝ)^d) *
            ((‖a k‖*(R : ℝ)^k) * (‖a (k-d)‖*(R : ℝ)^(k-d))) := by
              calc
                _ = (‖(s : ℂ)‖^d * ‖a k‖ * ‖a (k-d)‖) *
                    ((R : ℝ)^k * (R : ℝ)^k) := by ring
                _ = _ := by rw [hpows]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul (hbB k) (hbB (k-d)) (by positivity) hB.le) (by positivity)
    · simp [q, ofScalars_norm, lagged, hk]
      positivity
  have hradius : 1 ≤ q.radius := by
    apply ENNReal.le_of_forall_lt_one_mul_le
    intro r hr
    lift r to ℝ≥0 using (hr.trans ENNReal.one_lt_top).ne
    simpa only [mul_one] using hb r (by exact_mod_cast hr)
  refine ⟨hradius, ?_⟩
  exact (q.hasFPowerSeriesOnBall (zero_lt_one.trans_le hradius)).analyticOnNhd.mono
    (Metric.eball_subset_eball hradius)
