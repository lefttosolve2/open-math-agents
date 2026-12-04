import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1
import Mathlib

/-!
# A positive integral power beats any real power margin, uniformly

Proves `H1` of `Erdos687.erdos_687.parts.iii.R2.H2.R1`: for every `ε > 0` there is `k ≥ 1` such
that for all `x B : ℕ`, the real-power bound `x ^ (1 + ε) ≤ B` forces `x ^ (k + 1) ≤ B ^ k`.

Take `k = ⌈ε⁻¹⌉`, so that `k * ε ≥ 1` and hence `k + 1 ≤ k * (1 + ε)`. For `x = 0` the claim is
trivial; for `x ≥ 1`, monotonicity of the real power in the exponent gives
`x ^ (k + 1) ≤ x ^ (k * (1 + ε)) = (x ^ (1 + ε)) ^ k ≤ B ^ k`.
-/

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  set k : ℕ := Nat.ceil ε⁻¹ with hk
  have hkpos : 0 < k := by
    rw [hk]
    exact Nat.ceil_pos.mpr (inv_pos.mpr hε)
  refine ⟨k, hkpos, ?_⟩
  intro x B h
  have hle : ε⁻¹ ≤ (k : ℝ) := by
    rw [← hk]
    exact Nat.le_ceil ε⁻¹
  have hkR : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (inv_pos.mpr hε) hle
  have hkε : (1 : ℝ) ≤ (k : ℝ) * ε := by
    calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ (ne_of_gt hε)).symm
      _ ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hle (le_of_lt hε)
  have hexp : (k : ℝ) + 1 ≤ (k : ℝ) * (1 + ε) := by nlinarith
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : 0 ^ (k + 1) = 0 := Nat.zero_pow (by omega)
    rw [h0]
    exact Nat.zero_le _
  · have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by
      have hone : (1 : ℕ) ≤ x := Nat.one_le_iff_ne_zero.mpr hx
      exact_mod_cast hone
    have key : (x : ℝ) ^ (k + 1) ≤ (B : ℝ) ^ k := by
      calc (x : ℝ) ^ (k + 1)
          = (x : ℝ) ^ ((k : ℝ) + 1) := by
              rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        _ ≤ (x : ℝ) ^ ((k : ℝ) * (1 + ε)) :=
              Real.rpow_le_rpow_of_exponent_le hx1 hexp
        _ = ((x : ℝ) ^ (1 + ε)) ^ (k : ℝ) := by
              rw [mul_comm (k : ℝ) (1 + ε), Real.rpow_mul hx0]
        _ ≤ (B : ℝ) ^ (k : ℝ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hx0 _) h (le_of_lt hkR)
        _ = (B : ℝ) ^ k := Real.rpow_natCast (B : ℝ) k
    have key' : ((x ^ (k + 1) : ℕ) : ℝ) ≤ ((B ^ k : ℕ) : ℝ) := by
      push_cast
      exact key
    exact_mod_cast key'
