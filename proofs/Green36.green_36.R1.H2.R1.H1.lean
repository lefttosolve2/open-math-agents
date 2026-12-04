import OMAReductions.R_Green36_green_36_R1_H2_R1

open Filter
open scoped Pointwise Classical

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro h d N hd
  obtain ⟨n, hnN, hn1, H, hAdd, hFin, A, B, hHpow, hABpow, hprop⟩ := h d N hd
  refine ⟨n, hnN, hn1, H, hAdd, hFin, A, B, ?_, ?_, hprop⟩
  · have hnat : (((Nat.card H) ^ d : ℕ) : ℝ) ≤ ((n ^ (2 * d + 1) : ℕ) : ℝ) := by
      exact_mod_cast hHpow
    push_cast at hnat
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow : ((n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) ^ (2 * d + 1) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) d, ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hexp : (2 + (1 : ℝ) / (d : ℝ)) * (d : ℝ) = ((2 * d + 1 : ℕ) : ℝ) := by
        field_simp
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    have hpow : (Nat.card H : ℝ) ^ d ≤ ((n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ))) ^ d := by
      rw [hrpow]
      exact hnat
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
  · intro i
    have hnat : ((n ^ (2 * d - 1) : ℕ) : ℝ) ≤ ((((A i).card * (B i).card) ^ d : ℕ) : ℝ) := by
      exact_mod_cast hABpow i
    push_cast at hnat
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow : ((n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) ^ (2 * d - 1) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) d, ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hexp : (2 - (1 : ℝ) / (d : ℝ)) * (d : ℝ) = ((2 * d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * d), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp
      rw [hexp, Real.rpow_natCast]
    have hpow : ((n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ))) ^ d ≤ (((A i).card : ℝ) * ((B i).card : ℝ)) ^ d := by
      rw [hrpow]
      exact hnat
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
