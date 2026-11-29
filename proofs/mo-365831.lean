import OMAStatements.S_mo_365831
import Mathlib

open OMA.S_mo_365831

theorem OMA.solution : type_of% @OMA.S_mo_365831.main := by
  intro X Y hX hY
  have hsum : Summable (fun n : ℕ => X ^ (2 ^ n) / (2 - Y ^ (2 ^ n))) := by
    have hg : Summable (fun n : ℕ => ‖X‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg _) hX
    refine Summable.of_norm_bounded hg (fun n => ?_)
    have h1 : (1 : ℝ) ≤ ‖(2 : ℂ) - Y ^ (2 ^ n)‖ := by
      have := norm_sub_norm_le (2 : ℂ) (Y ^ (2 ^ n))
      rw [norm_pow, hY, one_pow] at this
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      linarith
    rw [norm_div, norm_pow]
    calc ‖X‖ ^ (2 ^ n) / ‖(2 : ℂ) - Y ^ (2 ^ n)‖ ≤ ‖X‖ ^ (2 ^ n) / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos h1
      _ = ‖X‖ ^ (2 ^ n) := div_one _
      _ ≤ ‖X‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) hX.le (Nat.lt_two_pow_self).le
  have h0 := hsum.tsum_eq_zero_add
  unfold f
  have e : ∀ n : ℕ, (X ^ 2) ^ (2 ^ n) / (2 - (Y ^ 2) ^ (2 ^ n))
      = X ^ (2 ^ (n + 1)) / (2 - Y ^ (2 ^ (n + 1))) := by
    intro n
    rw [← pow_mul, ← pow_mul, pow_succ, mul_comm (2 ^ n) 2]
  simp only [e]
  rw [h0]
  simp
