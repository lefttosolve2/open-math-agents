import OMAReductions.R_Erdos410_erdos_410_R2
import Mathlib

open ArithmeticFunction Filter

theorem OMA.solution : OMA.R_Erdos410_erdos_410_R2.H1 := by
  intro h2 n hn
  rw [tendsto_atTop]
  intro b
  obtain ⟨K, hK⟩ := h2 n hn ⌈b⌉₊
  rw [eventually_atTop]
  refine ⟨max K 1, fun k hk => ?_⟩
  have hkK : K ≤ k := le_of_max_le_left hk
  have hk1 : 1 ≤ k := le_of_max_le_right hk
  have hR : ((⌈b⌉₊ : ℕ) : ℝ) ^ k ≤ (((sigma 1)^[k] n : ℕ) : ℝ) := by exact_mod_cast hK k hkK
  calc b ≤ ((⌈b⌉₊ : ℕ) : ℝ) := Nat.le_ceil b
    _ = (((⌈b⌉₊ : ℕ) : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
    _ ≤ (((sigma 1)^[k] n : ℕ) : ℝ) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hR (by positivity)
