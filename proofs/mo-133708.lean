import OMAStatements.S_mo_133708
import Mathlib

/-! For `n ≥ 1`, `n! ≥ 2^(n-1)`, so `1 / (n!)^s ≤ 2^s · (2^(-s))^n`, a convergent geometric
series because `2^(-s) < 1` for `s > 0`. -/

theorem OMA.solution : type_of% @OMA.S_mo_133708.main := by
  intro s hs
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-s) := by positivity
  have hr1 : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg : Summable (fun n : ℕ => (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
  have hfac : (2 : ℝ) ^ ((n : ℝ) - 1) ≤ (Nat.factorial n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h1 : (2 : ℝ) ^ (n - 1) ≤ (Nat.factorial n : ℝ) := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have := Nat.factorial_mul_pow_le_factorial (m := 1) (n := k)
        simp only [Nat.factorial_one, one_mul, Nat.reduceAdd, add_comm 1 k] at this
        simp only [Nat.add_sub_cancel]
        exact_mod_cast this
      have h2 : (2 : ℝ) ^ ((n : ℝ) - 1) = (2 : ℝ) ^ (n - 1) := by
        rw [← Real.rpow_natCast]
        congr 1
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [h2]; exact h1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) - 1) := by positivity
  have hpow : ((2 : ℝ) ^ ((n : ℝ) - 1)) ^ s ≤ (Nat.factorial n : ℝ) ^ s :=
    Real.rpow_le_rpow hpos.le hfac hs.le
  have hkey : (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ n = 1 / ((2 : ℝ) ^ ((n : ℝ) - 1)) ^ s := by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), one_div, ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  rw [hkey]
  exact one_div_le_one_div_of_le (by positivity) hpow
