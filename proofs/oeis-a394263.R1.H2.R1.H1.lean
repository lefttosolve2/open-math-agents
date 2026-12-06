import OMAReductions.R_oeis_a394263_R1_H2_R1
import Mathlib

/-!
If `10` does not divide `k ≥ 1`, then the squared Euclidean distance `dist2 k`
from the digit frequencies of the first `k` decimal digits of `π` to the
uniform vector `(1 / 10, ..., 1 / 10)` cannot vanish: vanishing forces the
term for digit `0` to be `0`, giving `10 * freq k 0 = k`.
-/

open OMA.S_oeis_a394263

theorem OMA.solution : OMA.R_oeis_a394263_R1_H2_R1.H1 := by
  intro k hk hndvd hz
  have hsum : ∑ i ∈ Finset.range 10, ((freq k i : ℝ) / k - 1 / 10) ^ 2 = 0 := hz
  have hterm : ((freq k 0 : ℝ) / k - 1 / 10) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum 0 (by decide)
  have hdiff : (freq k 0 : ℝ) / k = 1 / 10 := sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (freq k 0 : ℝ) * 10 = (k : ℝ) := by
    rw [div_eq_div_iff hk_ne (by norm_num : (10 : ℝ) ≠ 0), one_mul] at hdiff
    exact hdiff
  have hcast : ((10 * freq k 0 : ℕ) : ℝ) = (k : ℝ) := by push_cast; linarith
  exact hndvd ⟨freq k 0, (Nat.cast_injective hcast).symm⟩
