import OMAReductions.R_erdos_576_R2
import Mathlib

/-!
# Proof of `erdos-576.R2.H1`

Bridge: take fifth roots of the natural-number bounds, using `(n ^ (8/5)) ^ 5 = n ^ 8`.
-/

theorem OMA.solution : OMA.R_erdos_576_R2.H1 := by
  rintro ⟨a, b, ha, h⟩
  have hpow : ∀ n : ℕ, ((n:ℝ) ^ ((8:ℝ)/5)) ^ (5:ℕ) = (n:ℝ) ^ (8:ℕ) := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  refine ⟨1 / a, by positivity, (b:ℝ) + 1, by positivity, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨h1, h2⟩ := hn
  have hx : 0 ≤ (n:ℝ) ^ ((8:ℝ)/5) := by positivity
  have he : (0:ℝ) ≤ OMA.S_erdos_576.ex n := Nat.cast_nonneg _
  have h1' : ((n:ℝ) ^ ((8:ℝ)/5)) ^ 5 ≤ ((a:ℝ) * OMA.S_erdos_576.ex n) ^ 5 := by
    rw [hpow, mul_pow]; exact_mod_cast h1
  have h2' : ((OMA.S_erdos_576.ex n : ℝ)) ^ 5 ≤ ((b:ℝ) * (n:ℝ) ^ ((8:ℝ)/5)) ^ 5 := by
    rw [mul_pow, hpow]; exact_mod_cast h2
  have l1 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1'
  have l2 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2'
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ haR]; linarith
  · nlinarith
