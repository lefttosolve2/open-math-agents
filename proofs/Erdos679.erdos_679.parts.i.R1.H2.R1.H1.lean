import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1

/-!
# Erdos679 step `parts.i.R2.H1`: the binary-log power comparison implies the log bound.

The hypothesis gives, for large `k`, the strict power comparison
`(Nat.log 2 k + 1) ^ (m * c) < k ^ (m + 1)`, where `c` is the number of distinct prime
factors of `n - k`. Taking base-`e` logarithms turns it into
`m * c * log (Nat.log 2 k + 1) < (m + 1) * log k`, hence `c * log (Nat.log 2 k + 1)` is at
most `(1 + 1/m) * log k`. Finally `log (Nat.log 2 k + 1) >= log (log k)` because
`k < 2 ^ (Nat.log 2 k + 1)`, so `log k < (Nat.log 2 k + 1) * log 2 <= Nat.log 2 k + 1`.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1.H1 := by
  intro h2 m hm
  obtain ⟨K, hK3, hK⟩ := h2 m hm
  refine ⟨K, hK3, fun N => ?_⟩
  obtain ⟨n, hnN, hkn⟩ := hK N
  refine ⟨n, hnN, fun k hkK hknlt => ?_⟩
  have hk4 : 4 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hp := hkn k hkK hknlt
  have hpR : ((Nat.log 2 k : ℝ) + 1) ^ (m * (n - k).primeFactors.card)
      < (k : ℝ) ^ (m + 1) := by
    have h := hp
    exact_mod_cast h
  have hApos : (0 : ℝ) < (Nat.log 2 k : ℝ) + 1 := by positivity
  have hloglt : ((m * (n - k).primeFactors.card : ℕ) : ℝ) * Real.log ((Nat.log 2 k : ℝ) + 1)
      < ((m + 1 : ℕ) : ℝ) * Real.log (k : ℝ) := by
    have h := Real.log_lt_log (pow_pos hApos (m * (n - k).primeFactors.card)) hpR
    rw [Real.log_pow, Real.log_pow] at h
    simpa using h
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hc0 : (0 : ℝ) ≤ ((n - k).primeFactors.card : ℝ) := by positivity
  have hlogL : Real.log (Real.log (k : ℝ)) ≤ Real.log ((Nat.log 2 k : ℝ) + 1) := by
    have hkL : Real.log (k : ℝ) ≤ (Nat.log 2 k : ℝ) + 1 := by
      have hlt : k < 2 ^ (Nat.log 2 k).succ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
      have hcast : (k : ℝ) < (2 : ℝ) ^ ((Nat.log 2 k).succ) := by exact_mod_cast hlt
      have hlog := Real.log_lt_log hkpos hcast
      rw [Real.log_pow] at hlog
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hsucc : (((Nat.log 2 k).succ : ℕ) : ℝ) = (Nat.log 2 k : ℝ) + 1 := by push_cast; ring
      have hlog2' : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    exact Real.log_le_log (Real.log_pos hk1) hkL
  have step1 : ((n - k).primeFactors.card : ℝ) * Real.log (Real.log (k : ℝ))
      ≤ ((n - k).primeFactors.card : ℝ) * Real.log ((Nat.log 2 k : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hlogL hc0
  have step2 : ((n - k).primeFactors.card : ℝ) * Real.log ((Nat.log 2 k : ℝ) + 1)
      < (1 + 1 / (m : ℝ)) * Real.log (k : ℝ) := by
    have h := hloglt
    push_cast at h
    have hY : (((m : ℝ) + 1) / (m : ℝ)) * Real.log (k : ℝ)
        = ((m : ℝ) + 1) * Real.log (k : ℝ) / (m : ℝ) := by ring
    have h2' : ((n - k).primeFactors.card : ℝ) * Real.log ((Nat.log 2 k : ℝ) + 1)
        < (((m : ℝ) + 1) / (m : ℝ)) * Real.log (k : ℝ) := by
      rw [hY, lt_div_iff₀ hmR]
      nlinarith [h]
    have h3 : (((m : ℝ) + 1) / (m : ℝ)) = 1 + 1 / (m : ℝ) := by
      field_simp
    rw [h3] at h2'
    exact h2'
  linarith [step1, step2]



