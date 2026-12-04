import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1
import Mathlib

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hjR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hkε : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hjR]
    have := (div_lt_iff₀ hε).mp hm
    push_cast; nlinarith
  obtain ⟨K, hK⟩ := hcore (m + 1) (Nat.succ_pos m)
  refine ⟨(K : ℝ) + 1, fun a b c ha hb hc hcop habc => ?_⟩
  have hlt := hK a b c ha hb hc hcop habc
  set r : ℕ := ABC.radical (a * b * c) with hr
  have hr1 : 1 ≤ r := by
    rw [hr, ABC.radical]
    apply Nat.one_le_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrp : (0 : ℝ) < r := by linarith
  set e : ℝ := 1 + 1 / ((m + 1 : ℕ) : ℝ) with he
  have e2 : ((r : ℝ) ^ e) ^ (m + 1) = (r : ℝ) ^ (m + 1 + 1) := by
    rw [← Real.rpow_natCast ((r : ℝ) ^ e), ← Real.rpow_mul hrp.le,
      ← Real.rpow_natCast (r : ℝ) (m + 1 + 1)]
    congr 1
    rw [he]; push_cast; field_simp; try ring
  have hK1 : (K : ℝ) ≤ ((K : ℝ) + 1) ^ (m + 1) := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    calc (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
      _ = ((K : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((K : ℝ) + 1) ^ (m + 1) := pow_le_pow_right₀ h1 (by omega)
  have hlt' : (c : ℝ) ^ (m + 1) < (K : ℝ) * (r : ℝ) ^ (m + 1 + 1) := by exact_mod_cast hlt
  have hrpow : (0 : ℝ) ≤ (r : ℝ) ^ (m + 1 + 1) := by positivity
  have hlt2 : (c : ℝ) ^ (m + 1) < (((K : ℝ) + 1) * (r : ℝ) ^ e) ^ (m + 1) := by
    rw [mul_pow, e2]
    calc (c : ℝ) ^ (m + 1) < (K : ℝ) * (r : ℝ) ^ (m + 1 + 1) := hlt'
      _ ≤ ((K : ℝ) + 1) ^ (m + 1) * (r : ℝ) ^ (m + 1 + 1) :=
          mul_le_mul_of_nonneg_right hK1 hrpow
  have hroot : (c : ℝ) < ((K : ℝ) + 1) * (r : ℝ) ^ e := by
    by_contra h
    push_neg at h
    have := pow_le_pow_left₀ (by positivity) h (m + 1)
    linarith
  have hmono : (r : ℝ) ^ e ≤ (r : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hr1R (by rw [he]; linarith)
  have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  calc (c : ℝ) < ((K : ℝ) + 1) * (r : ℝ) ^ e := hroot
    _ ≤ ((K : ℝ) + 1) * (r : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hmono hK0
