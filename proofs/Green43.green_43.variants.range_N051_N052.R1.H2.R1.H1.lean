import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1

/-!
Bridge from the integer-exponent form to the epsilon form. The colliding-pair sets agree because
`N ^ 0.51 ≤ p ↔ N ^ 51 ≤ p ^ 100` and `q < N ^ 0.52 ↔ q ^ 100 < N ^ 52` (raise to the 100th
power). Given `ε > 0`, pick `m ≥ 1` with `1 / m ≤ ε`; then `N ^ (1 + ε) < C` gives
`N ^ (m + 1) < C ^ m`, the premise gives `N ^ (m - 1) ≤ S ^ m`, and taking `m`-th roots gives
`N ^ (1 - ε) ≤ N ^ ((m - 1) / m) ≤ S`.
-/

namespace Green43BridgeH1

lemma pow100 (N : ℕ) (r : ℝ) (k : ℕ) (hk : r * 100 = k) :
    ((N : ℝ) ^ r) ^ (100 : ℕ) = ((N ^ k : ℕ) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  push_cast
  rw [hk, Real.rpow_natCast]

lemma lo_iff (N p : ℕ) : (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ↔ N ^ 51 ≤ p ^ 100 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ (0.51 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← pow_le_pow_iff_left₀ h0 (Nat.cast_nonneg _) (by norm_num : (100 : ℕ) ≠ 0),
    pow100 N 0.51 51 (by norm_num)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma hi_iff (N q : ℕ) : (q : ℝ) < (N : ℝ) ^ (0.52 : ℝ) ↔ q ^ 100 < N ^ 52 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ (0.52 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) h0 (by norm_num : (100 : ℕ) ≠ 0),
    pow100 N 0.52 52 (by norm_num)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

end Green43BridgeH1

open Filter in
theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1.H1 := by
  intro hP ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; linarith [one_div_pos.mpr hε]
    · exact h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmε : 1 ≤ (m : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hm; linarith
  obtain ⟨N₀, hN₀⟩ := hP m hm1
  rw [eventually_atTop]
  refine ⟨max N₀ 1, fun N hN a hC => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  set S := Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))
  have hset : {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        (N : ℝ) ^ (0.51 : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.2 : ℝ) < (N : ℝ) ^ (0.52 : ℝ) ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2} =
      {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2} := by
    ext pq
    simp only [Set.mem_ofPred_eq, Green43BridgeH1.lo_iff, Green43BridgeH1.hi_iff]
  rw [hset] at hC
  set C := {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2}.ncard
  -- integer form of the hypothesis
  have hint : N ^ (m + 1) < C ^ m := by
    have h1 : ((N : ℝ) ^ (1 + ε)) ^ (m : ℕ) < (C : ℝ) ^ (m : ℕ) :=
      pow_lt_pow_left₀ hC (Real.rpow_nonneg hNpos.le _) (by omega)
    have h2 : ((N : ℝ) ^ (1 + ε)) ^ (m : ℕ) = (N : ℝ) ^ ((1 + ε) * m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    have h3 : (N : ℝ) ^ ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 + ε) * m) := by
      apply Real.rpow_le_rpow_of_exponent_le hNR
      push_cast; nlinarith
    rw [Real.rpow_natCast] at h3
    have : ((N ^ (m + 1) : ℕ) : ℝ) < ((C ^ m : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hS : N ^ (m - 1) ≤ S ^ m := hN₀ N hN0 a hint
  have hSR : ((N : ℝ) ^ ((m - 1 : ℕ) : ℝ)) ≤ ((S : ℝ) ^ (m : ℝ)) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]; exact_mod_cast hS
  -- take m-th roots
  have hroot : (N : ℝ) ^ (((m - 1 : ℕ) : ℝ) / m) ≤ (S : ℝ) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hSR
      (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    rw [← Real.rpow_mul hNpos.le, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hmR.ne', Real.rpow_one, mul_one_div] at this
    exact this
  refine le_trans ?_ hroot
  apply Real.rpow_le_rpow_of_exponent_le hNR
  rw [Nat.cast_sub hm1, le_div_iff₀ hmR]
  push_cast
  nlinarith
