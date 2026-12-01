import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1
import Mathlib

/-!
# Erdos687.erdos_687.parts.iii.R2.H2.R1.H1: a real power margin gives an integral one

Take k with 1/k ≤ ε. For x ≥ 1, x^(k+1) = (x^(1+1/k))^k ≤ (x^(1+ε))^k ≤ B^k; for x = 0 both sides are trivial.
-/

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hkpos : 0 < k := by exact_mod_cast hk0
  have hkε : 1 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk0]
    rw [div_lt_iff₀ hε] at hk
    linarith
  refine ⟨k, hkpos, ?_⟩
  intro x B h
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx; simp
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have h1 : (x : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ B :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) h
  have h2 : ((x : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (x : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) by
      push_cast; field_simp]
    rw [Real.rpow_natCast]
  have h3 : ((x : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤ (B : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  rw [h2] at h3
  exact_mod_cast h3
