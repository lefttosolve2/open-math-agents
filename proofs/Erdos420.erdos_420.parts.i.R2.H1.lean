import OMAReductions.R_Erdos420_erdos_420_parts_i_R2
import Mathlib

open Filter
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R2.H1 := by
  rintro ⟨C₀, hC₀⟩
  rw [eventually_atTop]
  refine ⟨2 * C₀, fun C hC => ?_⟩
  have hmono : ∀ a b : ℕ, a ≤ b → σ 0 a.factorial ≤ σ 0 b.factorial := by
    intro a b hab
    rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply]
    exact Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.factorial_ne_zero b)
      (Nat.factorial_dvd_factorial hab))
  have hpos : ∀ a : ℕ, 0 < σ 0 a.factorial := by
    intro a
    rw [ArithmeticFunction.sigma_zero_apply]
    exact Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (Nat.factorial_ne_zero a)⟩
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := hC₀ M
  refine ⟨max N 8, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hln : 3 * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_rpow (by norm_num)]
    apply Real.log_le_log (by norm_num)
    have : (8:ℝ) ≤ n := by exact_mod_cast hn8
    norm_num
    linarith
  have hln1 : 1 ≤ Real.log n := by linarith
  have hL : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log n / Real.log 2 := by
    have := Real.natLog_le_logb n 2
    simpa [Real.logb] using this
  have hL2 : Real.log n / Real.log 2 ≤ Real.log n ^ 2 := by
    rw [div_le_iff₀ hl2, sq]
    have : 1 ≤ Real.log n * Real.log 2 := by nlinarith
    nlinarith
  have hpowC : ((Nat.log 2 n : ℕ) : ℝ) ^ C₀ ≤ Real.log n ^ C := by
    calc ((Nat.log 2 n : ℕ) : ℝ) ^ C₀ ≤ (Real.log n ^ 2) ^ C₀ :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hL.trans hL2) C₀
      _ = Real.log n ^ ((2 * C₀ : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]
      _ ≤ Real.log n ^ C := Real.rpow_le_rpow_of_exponent_le hln1 (by push_cast; linarith)
  have hfloor : (Nat.log 2 n) ^ C₀ ≤ ⌊Real.log n ^ C⌋₊ := Nat.le_floor (by exact_mod_cast hpowC)
  have h1 := hN n hnN
  have h2 := hmono _ _ (Nat.add_le_add_left hfloor n)
  unfold Erdos420.F
  have hp : (0:ℝ) < σ 0 n.factorial := by exact_mod_cast hpos n
  rw [le_div_iff₀ hp]
  calc b * (σ 0 n.factorial : ℝ) ≤ M * σ 0 n.factorial :=
        mul_le_mul_of_nonneg_right hM hp.le
    _ ≤ σ 0 (n + (Nat.log 2 n) ^ C₀).factorial := by exact_mod_cast h1
    _ ≤ σ 0 (n + ⌊Real.log n ^ C⌋₊).factorial := by exact_mod_cast h2
