import OMAStatements.S_mo_437442
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_437442.main := by
  intro hs
  apply Nat.Primes.not_summable_one_div
  have hc : (0:ℝ) < Real.log 2 / Real.exp 1 :=
    div_pos (Real.log_pos (by norm_num)) (Real.exp_pos 1)
  have hg : Summable (fun p : Nat.Primes => Real.log 2 / Real.exp 1 * (1 / (p:ℝ))) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hs
    · have : (0:ℝ) < p := by exact_mod_cast p.2.pos
      positivity
    · have hp2 : (2:ℝ) ≤ p := by exact_mod_cast p.2.two_le
      have he : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have hu2 : (2:ℝ) ≤ Real.exp 1 * p := by nlinarith
      set u := Real.exp 1 * (p:ℝ) with hu
      have hsq1 : 1 < Real.sqrt u := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
      have hsqle : Real.sqrt u ≤ u := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
      have hsqpos : 0 < Real.sqrt u := by linarith
      set t := 1 / Real.sqrt u with ht
      have htpos : 0 < t := by positivity
      have htlt : t < 1 := by rw [ht, div_lt_one hsqpos]; exact hsq1
      have htu : 1 / u ≤ t := one_div_le_one_div_of_le hsqpos hsqle
      have hlog : Real.log (1 - t) ≤ -t := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
        linarith
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
      calc Real.log 2 / Real.exp 1 * (1 / (p:ℝ)) = 1 / u * Real.log 2 := by
            rw [hu]; field_simp
        _ ≤ t * Real.log p := mul_le_mul htu hlp hl2.le htpos.le
        _ ≤ -Real.log (1 - t) * Real.log p := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact (summable_mul_left_iff hc.ne').mp hg
