import OMAReductions.R_Green43_green_43_R1
import Mathlib

open Filter

open Classical in
theorem OMA.solution : OMA.R_Green43_green_43_R1.H1 := by
  intro hcore ε hε
  obtain ⟨k, hk0, hkε⟩ : ∃ k : ℕ, 0 < k ∧ (1 : ℝ) / k ≤ ε := by
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
    refine ⟨k, by exact_mod_cast hk0, ?_⟩
    rw [div_le_iff₀ hk0]
    rw [div_lt_iff₀ hε] at hk
    linarith
  filter_upwards [hcore k hk0, eventually_ge_atTop 1] with N hN hN1 a
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) ≤ N := by linarith
  -- the sieved sets coincide
  have hpow : ((N : ℝ) ^ (0.51 : ℝ)) ^ (100 : ℕ) = (N : ℝ) ^ (51 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hlo : ∀ p : ℕ, ((N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ↔ N ^ 51 ≤ p ^ 100) := by
    intro p
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hN0 _) (Nat.cast_nonneg p) (by norm_num : (100:ℕ) ≠ 0),
      hpow]
    exact_mod_cast Iff.rfl
  have hhi : ∀ p : ℕ, ((p : ℝ) < 2 * (N : ℝ) ^ (0.51 : ℝ) ↔ p ^ 100 < 2 ^ 100 * N ^ 51) := by
    intro p
    rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg p) (by positivity) (by norm_num : (100:ℕ) ≠ 0),
      mul_pow, hpow]
    exact_mod_cast Iff.rfl
  have hset : Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) (2 * (N : ℝ) ^ (0.51 : ℝ)) =
      ((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
        N ^ 51 ≤ p ^ 100 ∧ p ^ 100 < 2 ^ 100 * N ^ 51 ∧ (p : ℤ) ∣ (n - a p)).card := by
    unfold Green43.sievedCard Green43.sievedSet
    congr 1
    apply Finset.filter_congr
    intro n _
    simp only [hlo, hhi]
  have aux : ∀ c : ℕ, N ^ (k - 1) ≤ c ^ k → (N : ℝ) ^ (1 - ε) ≤ (c : ℝ) := by
    intro c hN
    have hk : (0 : ℝ) < k := by exact_mod_cast hk0
    have hNc : ((N : ℝ)) ^ (k - 1 : ℕ) ≤ (c : ℝ) ^ k := by exact_mod_cast hN
    calc (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 - 1 / (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
      _ = ((N : ℝ) ^ (k - 1 : ℕ)) ^ (1 / (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
          congr 1
          rw [Nat.cast_sub (by omega)]
          field_simp
          push_cast; ring
      _ ≤ ((c : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hNc (by positivity)
      _ = c := by
          rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg c) (by omega)]
  show (N : ℝ) ^ (1 - ε) ≤ (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) (2 * (N : ℝ) ^ (0.51 : ℝ)) : ℝ)
  rw [hset]
  exact aux _ (hN a)
