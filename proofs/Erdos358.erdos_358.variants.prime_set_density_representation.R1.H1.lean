import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1.H1 := by
  intro s
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hP : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hNc : ((16 * (s + 1) * 2 ^ s : ℕ) : ℝ) = 16 * ((s : ℝ) + 1) * 2 ^ s := by push_cast; ring
  have hN16 : (16 : ℝ) ≤ ((16 * (s + 1) * 2 ^ s : ℕ) : ℝ) := by rw [hNc]; nlinarith
  have hA : 0 < ((s : ℝ) + 1) * Real.log 2 := by positivity
  have hAl : Real.log 2 ≤ ((s : ℝ) + 1) * Real.log 2 := by nlinarith
  have hL : Real.log ((16 * (s + 1) * 2 ^ s : ℕ) : ℝ) ≤ 4 * (((s : ℝ) + 1) * Real.log 2) := by
    rw [hNc, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have hs1 : Real.log ((s : ℝ) + 1) ≤ s := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s + 1 by positivity); linarith
    have := mul_le_mul_of_nonneg_left hlog2.le hs0
    rw [h16]; nlinarith
  have hLpos : 0 < Real.log ((16 * (s + 1) * 2 ^ s : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hN1 : Real.log (((16 * (s + 1) * 2 ^ s : ℕ) : ℝ) + 1) ≤
      Real.log 2 + Real.log ((16 * (s + 1) * 2 ^ s : ℕ) : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h1 := Chebyshev.psi_ge (16 * (s + 1) * 2 ^ s)
  have h2 := Chebyshev.psi_le_primeCounting_mul_log (16 * (s + 1) * 2 ^ s)
  have hNl : ((16 * (s + 1) * 2 ^ s : ℕ) : ℝ) * Real.log 2 = 16 * (2 ^ s * (((s : ℝ) + 1) * Real.log 2)) := by
    rw [hNc]; ring
  have hPA : ((s : ℝ) + 1) * Real.log 2 ≤ 2 ^ s * (((s : ℝ) + 1) * Real.log 2) := by nlinarith
  have hPL : (2 : ℝ) ^ s * Real.log ((16 * (s + 1) * 2 ^ s : ℕ) : ℝ) ≤
      2 ^ s * (4 * (((s : ℝ) + 1) * Real.log 2)) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hmain : (2 : ℝ) ^ s * Real.log ((16 * (s + 1) * 2 ^ s : ℕ) : ℝ) <
      (Nat.primeCounting (16 * (s + 1) * 2 ^ s) : ℝ) * Real.log ((16 * (s + 1) * 2 ^ s : ℕ) : ℝ) := by
    linarith
  have h3 : (2 : ℝ) ^ s < (Nat.primeCounting (16 * (s + 1) * 2 ^ s) : ℝ) :=
    lt_of_mul_lt_mul_right hmain hLpos.le
  have h4 : 2 ^ s < Nat.primeCounting (16 * (s + 1) * 2 ^ s) := by exact_mod_cast h3
  have h6 : 2 ^ s < Nat.count Nat.Prime (16 * (s + 1) * 2 ^ s + 1) := by
    simpa [Nat.primeCounting, Nat.primeCounting'] using h4
  have h5 := Nat.nth_lt_of_lt_count h6
  omega
