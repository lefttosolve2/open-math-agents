import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1
import Mathlib

/-!
Proof of step `Erdos661.erdos_661.R1.H1.R1.H1`:
dyadic logarithm discrete budget implies continuous square-root logarithm bound.
-/

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1.H1 := by
  intro ε hε
  let k : ℕ := ⌈ε⁻¹⌉₊ + 1
  refine ⟨k, Nat.succ_pos _, fun n d hn2 hbud => ?_⟩
  have hke : 1 ≤ (k : ℝ) * ε := by
    have h1 : ε⁻¹ ≤ (k : ℝ) :=
      (Nat.le_ceil ε⁻¹).trans (by exact_mod_cast Nat.le_succ ⌈ε⁻¹⌉₊)
    calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right h1 hε.le
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  let m : ℕ := Nat.log 2 n + 1
  have hn_pow : (n : ℝ) ≤ (2 : ℝ) ^ m := by
    have hlt : n < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    exact_mod_cast hlt.le
  have hlog_le : Real.log (n : ℝ) ≤ (m : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hn0 hn_pow
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.log_pow] at h1
    nlinarith
  have hbud_r : ((k : ℝ) * (d : ℝ)) ^ 2 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h : (((k * d) ^ 2 * m : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hbud
    simpa [pow_two, mul_assoc] using h
  have hd_le : (d : ℝ) ≤ ((k : ℝ) * ε) * (d : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hd_sq : (d : ℝ) ^ 2 ≤ ε ^ 2 * ((k : ℝ) * (d : ℝ)) ^ 2 := by
    calc (d : ℝ) ^ 2 ≤ (((k : ℝ) * ε) * (d : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le 2
      _ = ε ^ 2 * ((k : ℝ) * (d : ℝ)) ^ 2 := by ring
  have hsq : ((d : ℝ) * (Real.log (n : ℝ)).sqrt) ^ 2 ≤ (ε * (n : ℝ)) ^ 2 := by
    calc ((d : ℝ) * (Real.log (n : ℝ)).sqrt) ^ 2
        = (d : ℝ) ^ 2 * ((Real.log (n : ℝ)).sqrt) ^ 2 := mul_pow _ _ 2
      _ = (d : ℝ) ^ 2 * Real.log (n : ℝ) := by rw [Real.sq_sqrt hlog_pos.le]
      _ ≤ (d : ℝ) ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)
      _ ≤ (ε ^ 2 * ((k : ℝ) * (d : ℝ)) ^ 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hd_sq (Nat.cast_nonneg m)
      _ = ε ^ 2 * (((k : ℝ) * (d : ℝ)) ^ 2 * (m : ℝ)) := by ring
      _ ≤ ε ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hbud_r (sq_nonneg ε)
      _ = (ε * (n : ℝ)) ^ 2 := by ring
  have hprod : (d : ℝ) * (Real.log (n : ℝ)).sqrt ≤ ε * (n : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)).mpr hprod
