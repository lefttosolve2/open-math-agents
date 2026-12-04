import OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1_H2_R1
import Mathlib

/-!
# Step `LennonPittel.lennon_pittel_conjecture.R2.H2.R1.H2.R1.H1`

`2 ^ Nat.log 2 m ≤ m` gives `Nat.log 2 m * log 2 ≤ log m`, so
`K ((n+2) Nat.log 2 (n+2))^2 ≤ (K / (log 2)^2) ((n+2) log (n+2))^2`.
-/

namespace OMAStepLennonPittelH1

theorem nat_log_le (m : ℕ) (hm : m ≠ 0) :
    ((Nat.log 2 m : ℕ) : ℝ) ≤ Real.log m / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
  have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.log m :=
    Real.log_le_log (by positivity) (by exact_mod_cast h1)
  rw [Real.log_pow] at h2
  exact h2

end OMAStepLennonPittelH1

theorem OMA.solution : OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K : ℝ) / Real.log 2 ^ 2, fun n => le_trans (hK n) ?_⟩
  have hL := OMAStepLennonPittelH1.nat_log_le (n + 2) (by omega)
  have hx : (0 : ℝ) ≤ (((n + 2) * Nat.log 2 (n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hxy : (((n + 2) * Nat.log 2 (n + 2) : ℕ) : ℝ) ≤
      ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) / Real.log 2 := by
    push_cast at hL ⊢
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  have hsq : (((n + 2) * Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 ≤
      (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) / Real.log 2) ^ 2 :=
    pow_le_pow_left₀ hx hxy 2
  calc (K : ℝ) * (((n + 2) * Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2
      ≤ (K : ℝ) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) / Real.log 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    _ = (K : ℝ) / Real.log 2 ^ 2 * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by
        field_simp
