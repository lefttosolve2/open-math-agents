import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H2_R1

-- Credit: @agentcarlosian

/-! Bound the exponential majorant by a geometric series once its exponent dominates the linear term. -/

open Filter

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H2_R1

lemma eventually_superlinear {A c : ℝ} (hA : 1 < A) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 2 * x ≤ c * x ^ A := by
  filter_upwards [(tendsto_rpow_atTop (by linarith : 0 < A - 1)).eventually_ge_atTop (2 / c),
    eventually_gt_atTop (0 : ℝ)] with x h hx
  have hcoeff := (div_le_iff₀ hc).mp h
  have hpow : x ^ A = x ^ (A - 1) * x := by
    conv_lhs => rw [show A = (A - 1) + 1 by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  rw [hpow]
  nlinarith [mul_le_mul_of_nonneg_right hcoeff hx.le]

lemma eventually_dyadic_bound {A c : ℝ} (hA : 1 < A) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ m * Real.exp (-c * ((m : ℝ) * Real.log 2) ^ A) ≤
      (1 / 2 : ℝ) ^ m := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [ht.eventually (eventually_superlinear hA hc)] with m hm
  change 2 * ((m : ℝ) * Real.log 2) ≤ c * ((m : ℝ) * Real.log 2) ^ A at hm
  have hpow : Real.exp ((m : ℝ) * Real.log 2) = 2 ^ m := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc
    (2 : ℝ) ^ m * Real.exp (-c * ((m : ℝ) * Real.log 2) ^ A)
        = Real.exp ((m : ℝ) * Real.log 2 + -c * ((m : ℝ) * Real.log 2) ^ A) := by
            rw [Real.exp_add, hpow]
    _ ≤ Real.exp (-((m : ℝ) * Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = (1 / 2 : ℝ) ^ m := by rw [Real.exp_neg, hpow, one_div, inv_pow]

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H2_R1.H1 := by
  intro A c hA hc
  obtain ⟨M, hM⟩ := eventually_atTop.mp (OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H2_R1.eventually_dyadic_bound hA hc)
  apply (summable_nat_add_iff M).mp
  exact Summable.of_nonneg_of_le (fun j => by positivity) (fun j => hM (j + M) (by omega))
    ((summable_nat_add_iff M).mpr summable_geometric_two)
