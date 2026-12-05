import OMAStatements.S_mse_3189700
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3189700.main := by
  have lip : ∀ x y : ℝ, x ≤ y → Real.sin y - Real.sin x ≤ y - x := by
    intro x y hxy
    rw [Real.sin_sub_sin]
    have hd : 0 ≤ (y - x) / 2 := by linarith
    rcases le_or_gt 1 ((y - x) / 2) with h1 | h1
    · nlinarith [sq_nonneg (Real.sin ((y - x) / 2) - Real.cos ((y + x) / 2)), Real.sin_sq_add_cos_sq ((y - x) / 2), Real.sin_sq_add_cos_sq ((y + x) / 2)]
    · have hs0 : 0 ≤ Real.sin ((y - x) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [Real.pi_gt_three])
      have hs1 : Real.sin ((y - x) / 2) ≤ (y - x) / 2 := Real.sin_le hd
      nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one ((y + x) / 2)) hs0]
  constructor
  · intro x y h
    simp only at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have c3 : x ^ 3 < y ^ 3 := by
        first | exact Odd.strictMono_pow (by decide) hl | exact Odd.strictMono_pow ⟨1, by norm_num⟩ hl | nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y, mul_pos (sub_pos.mpr hl) (sub_pos.mpr hl)]
      linarith [lip x y hl.le]
    · have c3 : y ^ 3 < x ^ 3 := by
        first | exact Odd.strictMono_pow (by decide) hl | exact Odd.strictMono_pow ⟨1, by norm_num⟩ hl | nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y, mul_pos (sub_pos.mpr hl) (sub_pos.mpr hl)]
      linarith [lip y x hl.le]
  · intro t
    have hc : Continuous (fun x : ℝ => x ^ 3 + x - Real.sin x) := by fun_prop
    have hM : (0 : ℝ) ≤ |t| := abs_nonneg t
    have h1 : (-(|t| + 2)) ^ 3 + (-(|t| + 2)) - Real.sin (-(|t| + 2)) ≤ t := by
      nlinarith [Real.sin_le_one (-(|t| + 2)), Real.neg_one_le_sin (-(|t| + 2)), neg_abs_le t, pow_nonneg (by linarith : (0 : ℝ) ≤ |t| + 2) 3]
    have h2 : t ≤ (|t| + 2) ^ 3 + (|t| + 2) - Real.sin (|t| + 2) := by
      nlinarith [Real.sin_le_one (|t| + 2), Real.neg_one_le_sin (|t| + 2), le_abs_self t, pow_nonneg (by linarith : (0 : ℝ) ≤ |t| + 2) 3]
    have hmem : t ∈ Set.Icc ((fun x : ℝ => x ^ 3 + x - Real.sin x) (-(|t| + 2))) ((fun x : ℝ => x ^ 3 + x - Real.sin x) (|t| + 2)) := ⟨h1, h2⟩
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -(|t| + 2) ≤ |t| + 2) hc.continuousOn hmem
    exact ⟨x, hx⟩
