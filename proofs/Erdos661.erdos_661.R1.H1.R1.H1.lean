import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1
import Mathlib

/-! The ordinary logarithmic bound follows from the dyadic integer budget. -/

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (1 / ε))
  have hkR : (0 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hkN : 0 < k := by exact_mod_cast hkR
  have hkε : (1 : ℝ) ≤ (k : ℝ) * ε :=
    ((div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hk)).le
  refine ⟨k, hkN, fun n d hn hd => ?_⟩
  let j := Nat.log 2 n + 1
  let X := Real.log (n : ℝ)
  have hgt : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hX : 0 < X := Real.log_pos hgt
  have hnR : (0 : ℝ) < n := by linarith
  have hj : (n : ℝ) ≤ (2 : ℝ) ^ j := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hXj : X ≤ (j : ℝ) := by
    calc
      X ≤ Real.log ((2 : ℝ) ^ j) := Real.log_le_log hnR hj
      _ = (j : ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ (j : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)
      _ = _ := mul_one _
  have hdR : ((k : ℝ) * (d : ℝ)) ^ 2 * (j : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (show (k * d) ^ 2 * j ≤ n ^ 2 from hd)
  have hsq : ((k : ℝ) * (d : ℝ) * X.sqrt) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hX.le]
    exact (mul_le_mul_of_nonneg_left hXj (sq_nonneg _)).trans hdR
  have hlin : (k : ℝ) * (d : ℝ) * X.sqrt ≤ n := by
    by_contra! h
    exact hsq.not_gt (pow_lt_pow_left₀ h hnR.le (by decide : (2 : ℕ) ≠ 0))
  have hs : 0 < X.sqrt := Real.sqrt_pos.2 hX
  apply le_of_mul_le_mul_left _ hkR
  calc
    (k : ℝ) * (d : ℝ) ≤ (n : ℝ) / X.sqrt := (le_div_iff₀ hs).2 hlin
    _ = 1 * ((n : ℝ) / X.sqrt) := by rw [one_mul]
    _ ≤ (↑k * ε) * ((n : ℝ) / X.sqrt) := mul_le_mul_of_nonneg_right hkε (by positivity)
    _ = _ := mul_assoc _ _ _
