import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1_H1_R1
import Mathlib

-- READY step Erdos366.erdos_366.variants.weaker.R2.H1.R1.H1.R1.H1 | PR 125027 | by LB3 (claude-code, claude-opus-5-5)


theorem LB3k.dual_inv : ∀ K u n : ℕ, 1 < K → 0 < u → 2 ∣ u →
    ((K * u ^ 3 - 2) * (2 * n + 1)) ^ 2 + 27 * K ^ 2 * u ^ 6 = 4 * (K * u ^ 3 + 1) ^ 3 →
    (K * n) ^ 2 + K * (K * n) = (K * u) ^ 3 := by
  intro K u n hK hu hu2 h
  have h2u : 2 ≤ u := by
    obtain ⟨m, rfl⟩ := hu2
    omega
  have hK2 : 2 ≤ K := by omega
  have h8 : 2 ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left h2u 3
  have ha : 16 ≤ K * u ^ 3 := le_trans (by norm_num : (16:ℕ) ≤ 2 * 2 ^ 3) (Nat.mul_le_mul hK2 h8)
  obtain ⟨b, hb⟩ : ∃ b, K * u ^ 3 = b + 2 := ⟨K * u ^ 3 - 2, by omega⟩
  have hsub : K * u ^ 3 - 2 = b := by omega
  have h27 : 27 * K ^ 2 * u ^ 6 = 27 * (K * u ^ 3) ^ 2 := by ring
  rw [h27, hsub, hb] at h
  have hz : ((b:ℤ) * (2 * (n:ℤ) + 1)) ^ 2 + 27 * ((b:ℤ) + 2) ^ 2 = 4 * ((b:ℤ) + 2 + 1) ^ 3 := by
    exact_mod_cast h
  have hb0 : (b:ℤ) ≠ 0 := by omega
  have hfac : (b:ℤ) ^ 2 * ((2 * (n:ℤ) + 1) ^ 2 - (4 * ((b:ℤ) + 2) + 1)) = 0 := by
    linear_combination hz
  have hsq : (2 * (n:ℤ) + 1) ^ 2 - (4 * ((b:ℤ) + 2) + 1) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hb0)
  have hkey4 : 4 * ((n:ℤ) ^ 2 + n) = 4 * ((b:ℤ) + 2) := by
    linear_combination hsq
  have hkeyz : (n:ℤ) ^ 2 + n = (b:ℤ) + 2 := by linarith
  have hkey : n ^ 2 + n = b + 2 := by exact_mod_cast hkeyz
  calc (K * n) ^ 2 + K * (K * n) = K ^ 2 * (n ^ 2 + n) := by ring
    _ = K ^ 2 * (b + 2) := by rw [hkey]
    _ = (K * u) ^ 3 := by rw [← hb]; ring


theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1_H1_R1.H1 := LB3k.dual_inv
