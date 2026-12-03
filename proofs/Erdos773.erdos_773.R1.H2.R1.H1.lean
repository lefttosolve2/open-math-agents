import OMAReductions.R_Erdos773_erdos_773_R1_H2_R1
import Mathlib

-- Step Erdos773.erdos_773.R1.H2.R1.H1: hypothesis H1 of reduction Erdos773.erdos_773.R1.H2.R1

/-!
Bridge. Given `ε > 0`, pick `m ≥ 2` with `1 / m ≤ ε`. For large `k` the hypothesis gives `A` with
`X ^ (m - 1) ≤ |A| ^ m`, where `X = 2 ^ k ≥ 1`. Taking `m`-th roots, `|A| ≥ X ^ ((m - 1) / m)`,
and `X ^ (1 - ε) ≤ X ^ (1 - 1 / m)` because `X ≥ 1`.
-/

theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos773_erdos_773_R1_H2_R1.H1
  intro h ε hε
  set m : ℕ := max 2 ⌈1 / ε⌉₊ with hmdef
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmε : 1 / ε ≤ (m : ℝ) := by
    calc 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (m : ℝ) := by exact_mod_cast le_max_right _ _
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hinv : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hmpos]
    rw [div_le_iff₀ hε] at hmε
    linarith
  obtain ⟨K, hK⟩ := h m hm2
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨A, hA, hcard, hsum⟩ := hK k hk
  refine ⟨A, hA, ?_, hsum⟩
  set X : ℝ := ((2 ^ k : ℕ) : ℝ) with hX
  have hX1 : 1 ≤ X := by
    rw [hX]; exact_mod_cast Nat.one_le_two_pow
  have hc : X ^ (m - 1) ≤ (A.card : ℝ) ^ m := by
    rw [hX]; exact_mod_cast hcard
  have hroot : (X ^ (m - 1)) ^ (1 / (m : ℝ)) ≤ ((A.card : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hc (by positivity)
  have hr1 : ((A.card : ℝ) ^ m) ^ (1 / (m : ℝ)) = (A.card : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show (m : ℝ) * (1 / (m : ℝ)) = 1 by field_simp, Real.rpow_one]
  have hr2 : (X ^ (m - 1)) ^ (1 / (m : ℝ)) = X ^ (1 - 1 / (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul, mul_one_div_cancel hmpos.ne']
  rw [hr1, hr2] at hroot
  calc X ^ (1 - ε) ≤ X ^ (1 - 1 / (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    _ ≤ (A.card : ℝ) := hroot
