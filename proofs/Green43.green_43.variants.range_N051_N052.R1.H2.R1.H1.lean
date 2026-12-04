import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1

open Filter Real

private lemma rpow_le_iff_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k d : ℕ} (hd : 0 < d) :
    a ^ ((k : ℝ) / (d : ℝ)) ≤ b ↔ a ^ k ≤ b ^ d := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlhs : 0 ≤ a ^ ((k : ℝ) / (d : ℝ)) := rpow_nonneg ha _
  have hpow : (a ^ ((k : ℝ) / (d : ℝ))) ^ d = a ^ k := by
    rw [← rpow_natCast, ← rpow_mul ha, div_mul_cancel₀ _ hdpos.ne', rpow_natCast]
  constructor
  · intro h
    rw [← hpow]
    exact pow_le_pow_left₀ hlhs h d
  · intro h
    rw [← hpow] at h
    exact le_of_pow_le_pow_left₀ hd.ne' hb h

private lemma lt_rpow_iff_pow_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k d : ℕ} (hd : 0 < d) :
    b < a ^ ((k : ℝ) / (d : ℝ)) ↔ b ^ d < a ^ k := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrhs : 0 ≤ a ^ ((k : ℝ) / (d : ℝ)) := rpow_nonneg ha _
  have hpow : (a ^ ((k : ℝ) / (d : ℝ))) ^ d = a ^ k := by
    rw [← rpow_natCast, ← rpow_mul ha, div_mul_cancel₀ _ hdpos.ne', rpow_natCast]
  constructor
  · intro h
    rw [← hpow]
    exact pow_lt_pow_left₀ h hb hd.ne'
  · intro h
    rw [← hpow] at h
    exact lt_of_pow_lt_pow_left₀ d hrhs h

theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  set m : ℕ := k + 1
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmeps : 1 / (m : ℝ) ≤ ε := by
    have hm_cast : (m : ℝ) = (k : ℝ) + 1 := by simp [m]
    rw [hm_cast]
    exact hk.le
  obtain ⟨N₀, hN₀⟩ := h m hm1
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun N hN a hcard => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN0R : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have h51 : (0.51 : ℝ) = (51 : ℝ) / (100 : ℝ) := by norm_num
  have h52 : (0.52 : ℝ) = (52 : ℝ) / (100 : ℝ) := by norm_num
  have hset : {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
      (N : ℝ) ^ (0.51 : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.2 : ℝ) < (N : ℝ) ^ (0.52 : ℝ) ∧
      ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
        (pq.2 : ℤ) ∣ n - a pq.2} =
    {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
      N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
      ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
        (pq.2 : ℤ) ∣ n - a pq.2} := by
    ext pq
    simp only [Set.mem_setOf_eq]
    have h1 : (N : ℝ) ^ (0.51 : ℝ) ≤ (pq.1 : ℝ) ↔ N ^ 51 ≤ pq.1 ^ 100 := by
      rw [h51, show (51 : ℝ) / (100 : ℝ) = ((51 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num,
        rpow_le_iff_pow_le hN0R (Nat.cast_nonneg _) (by decide : 0 < 100)]
      exact_mod_cast Iff.rfl
    have h2 : (pq.2 : ℝ) < (N : ℝ) ^ (0.52 : ℝ) ↔ pq.2 ^ 100 < N ^ 52 := by
      rw [h52, show (52 : ℝ) / (100 : ℝ) = ((52 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num,
        lt_rpow_iff_pow_lt hN0R (Nat.cast_nonneg _) (by decide : 0 < 100)]
      exact_mod_cast Iff.rfl
    rw [h1, h2]
  rw [hset] at hcard
  set C : ℕ := {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
      N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
      ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
        (pq.2 : ℤ) ∣ n - a pq.2}.ncard
  have hC_real : (N : ℝ) ^ ((m + 1 : ℕ) / (m : ℝ)) < (C : ℝ) := by
    have hdiv : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
      push_cast; field_simp
    rw [hdiv]
    calc (N : ℝ) ^ (1 + 1 / (m : ℝ))
        ≤ (N : ℝ) ^ (1 + ε) := rpow_le_rpow_of_exponent_le hN1R (by linarith)
      _ < (C : ℝ) := hcard
  have hC_nat : N ^ (m + 1) < C ^ m := by
    have hpow : ((N : ℝ) ^ ((m + 1 : ℕ) / (m : ℝ))) ^ m < (C : ℝ) ^ m :=
      pow_lt_pow_left₀ hC_real (rpow_nonneg hN0R _) (by omega)
    rw [← rpow_natCast, ← rpow_mul hN0R, div_mul_cancel₀ _ hmpos.ne', rpow_natCast] at hpow
    exact_mod_cast hpow
  have hS_nat := hN₀ N hN0 a hC_nat
  set S : ℕ := Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))
  have hS_real : (N : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤ (S : ℝ) := by
    rw [rpow_le_iff_pow_le hN0R (Nat.cast_nonneg _) (by omega : 0 < m)]
    exact_mod_cast hS_nat
  have hsub_eq : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
    field_simp
  rw [hsub_eq] at hS_real
  calc (N : ℝ) ^ (1 - ε)
      ≤ (N : ℝ) ^ (1 - 1 / (m : ℝ)) := rpow_le_rpow_of_exponent_le hN1R (by linarith)
    _ ≤ (S : ℝ) := hS_real
