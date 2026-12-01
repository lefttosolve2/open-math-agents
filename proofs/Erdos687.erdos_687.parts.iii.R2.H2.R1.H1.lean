import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1
import Mathlib

/-!
# Clearing a real power margin with a single positive integer exponent

Given `ε > 0`, choosing `k = max 1 ⌈1 / ε⌉₊` gives `1 / k ≤ ε`. For all natural numbers `x, B`,
`(x : ℝ) ^ (1 + ε) ≤ B` implies `x ^ (k + 1) ≤ B ^ k`.
-/

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  let k : ℕ := max 1 ⌈1 / ε⌉₊
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have h1k_le : 1 / (k : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (k : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast le_max_right 1 ⌈1 / ε⌉₊)
    have h2 : 1 ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp h1
    exact (div_le_iff₀ hkR_pos).mpr (by linarith)
  refine ⟨k, hk_pos, fun x B hxB => ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · simp [Nat.zero_pow (Nat.succ_pos k)]
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_pos
  have hmono : (x : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (B : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hxB
  have hpow : ((x : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤ (B : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hmono k
  have hlhs : ((x : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (x : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]
    have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hkR_pos.ne']
    rw [hexp, Real.rpow_natCast]
  rw [hlhs] at hpow
  exact_mod_cast hpow
