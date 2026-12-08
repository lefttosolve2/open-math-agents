import OMAStatements.S_mse_2327510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2327510.main := by
  have hpair : ∀ x : ℝ, (2 : ℝ) / ((4 : ℝ) ^ x + 2) + 2 / ((4 : ℝ) ^ (1 - x) + 2) = 1 := by
    intro x
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
    have ha' : (4 : ℝ) ^ x ≠ 0 := by positivity
    have hb' : (4 : ℝ) ^ x + 2 ≠ 0 := by positivity
    have hc' : (4 : ℝ) / (4 : ℝ) ^ x + 2 ≠ 0 := by positivity
    have hinv : (4 : ℝ) ^ x * ((4 : ℝ) ^ x)⁻¹ = 1 := mul_inv_cancel₀ ha'
    rw [div_add_div _ _ hb' hc', div_eq_one_iff_eq (mul_ne_zero hb' hc')]
    linear_combination (-4 : ℝ) * hinv
  have hT : ∑ i ∈ Finset.Icc (1 : ℕ) 2000, (2 : ℝ) / ((4 : ℝ) ^ ((i : ℝ) / 2001) + 2) = ∑ i ∈ Finset.Icc (1 : ℕ) 2000, (2 : ℝ) / ((4 : ℝ) ^ (1 - (i : ℝ) / 2001) + 2) := by
    apply Finset.sum_nbij' (fun i => 2001 - i) (fun i => 2001 - i)
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [Nat.cast_sub (by omega), show (1 : ℝ) - (((2001 : ℕ) : ℝ) - (i : ℝ)) / 2001 = (i : ℝ) / 2001 by push_cast; ring]
  have h2T : ∑ i ∈ Finset.Icc (1 : ℕ) 2000, (2 : ℝ) / ((4 : ℝ) ^ ((i : ℝ) / 2001) + 2) + ∑ i ∈ Finset.Icc (1 : ℕ) 2000, (2 : ℝ) / ((4 : ℝ) ^ (1 - (i : ℝ) / 2001) + 2) = 2000 := by
    rw [← Finset.sum_add_distrib]
    simp only [hpair]
    simp
  have hlast : (2 : ℝ) / ((4 : ℝ) ^ (((2000 + 1 : ℕ) : ℝ) / 2001) + 2) = 1 / 3 := by
    norm_num
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2000 + 1)]
  linarith [hT, h2T, hlast]
