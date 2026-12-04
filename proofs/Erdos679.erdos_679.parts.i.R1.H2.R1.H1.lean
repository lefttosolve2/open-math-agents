import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1
import Mathlib

/-!
# Erdős 679, step R1.H2.R1.H1: taking logarithms of the power comparison

`H1` of the merged reduction `Erdos679.erdos_679.parts.i.R1.H2.R1` asks: from the power
comparison `(log₂ k + 1) ^ (m · ω(n - k)) < k ^ (m + 1)` deduce the logarithmic form
`ω(n - k) · log log k < (1 + 1/m) · log k`.

Here `log₂ k` is `Nat.log 2 k`, the *floor* of the binary logarithm. The content is the
elementary inequality `log k < log₂ k + 1` for `k ≥ 4`: `k < 2 ^ (log₂ k + 1)` gives
`log k < (log₂ k + 1) · log 2 ≤ log₂ k + 1` because `log 2 ≤ 1`. Monotonicity of `log` then
transfers it to `log log k < log (log₂ k + 1)`, and taking logarithms of the power comparison
gives `m · ω · log (log₂ k + 1) < (m + 1) · log k`, so multiplying by `ω ≥ 0` and dividing by
`m > 0` yields the claim.
-/

namespace A4Erdos679H2R1H1

open Real

/-- `log k < log₂ k + 1` for `k ≥ 4`, where `log₂` is the floor of the binary logarithm. -/
theorem log_lt_log2_add_one {k : ℕ} (hk : 4 ≤ k) :
    Real.log (k : ℝ) < (Nat.log 2 k : ℝ) + 1 := by
  have hlt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h1 : Real.log (k : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 k + 1)) := by
    apply Real.log_lt_log
    · exact_mod_cast (by omega : 0 < k)
    · exact_mod_cast hlt
  rw [Real.log_pow] at h1
  have h2 : ((Nat.log 2 k + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) := by positivity
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    nlinarith
  calc Real.log (k : ℝ) < ((Nat.log 2 k + 1 : ℕ) : ℝ) * Real.log 2 := h1
    _ ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) := h2
    _ = (Nat.log 2 k : ℝ) + 1 := by push_cast; ring

end A4Erdos679H2R1H1

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1.H1 := by
  intro H m hm
  obtain ⟨K, hK, H'⟩ := H m hm
  refine ⟨K, hK, fun N => ?_⟩
  obtain ⟨n, hn, P⟩ := H' N
  refine ⟨n, hn, fun k hk1 hk2 => ?_⟩
  have hk4 : 4 ≤ k := by omega
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlog2k : Real.log (k : ℝ) < (Nat.log 2 k : ℝ) + 1 :=
    A4Erdos679H2R1H1.log_lt_log2_add_one hk4
  have hloglog : Real.log (Real.log (k : ℝ)) < Real.log ((Nat.log 2 k : ℝ) + 1) :=
    Real.log_lt_log hlogk hlog2k
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  by_cases h0 : (n - k).primeFactors.card = 0
  · rw [h0]
    have hpos : (0 : ℝ) < (1 + 1 / (m : ℝ)) * Real.log (k : ℝ) := by
      have h1 : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
      exact mul_pos h1 hlogk
    simpa using hpos
  · have hc : (0 : ℝ) < (((n - k).primeFactors.card : ℕ) : ℝ) := by
      have := Nat.pos_of_ne_zero h0
      exact_mod_cast this
    have hp : (((Nat.log 2 k + 1 : ℕ) : ℝ)) ^ (m * (n - k).primeFactors.card)
        < ((k : ℝ)) ^ (m + 1) := by exact_mod_cast P k hk1 hk2
    have hlog := Real.log_lt_log (by positivity) hp
    rw [Real.log_pow, Real.log_pow] at hlog
    have hbase_eq : ((Nat.log 2 k + 1 : ℕ) : ℝ) = (Nat.log 2 k : ℝ) + 1 := by
      push_cast; ring
    rw [hbase_eq] at hlog
    have stepA : (m : ℝ) * ((((n - k).primeFactors.card : ℕ) : ℝ) * Real.log (Real.log (k : ℝ)))
        < (m : ℝ) * ((((n - k).primeFactors.card : ℕ) : ℝ) * Real.log ((Nat.log 2 k : ℝ) + 1)) := by
      apply mul_lt_mul_of_pos_left _ hmR
      exact mul_lt_mul_of_pos_left hloglog hc
    have stepB : (m : ℝ) * ((((n - k).primeFactors.card : ℕ) : ℝ) * Real.log ((Nat.log 2 k : ℝ) + 1))
        = (((m * (n - k).primeFactors.card : ℕ) : ℝ)) * Real.log ((Nat.log 2 k : ℝ) + 1) := by
      push_cast; ring
    have stepC : (((m + 1 : ℕ) : ℝ)) * Real.log (k : ℝ)
        = (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log (k : ℝ)) := by
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmR
      push_cast
      field_simp
    rw [stepB] at stepA
    rw [stepC] at hlog
    exact lt_of_mul_lt_mul_left (lt_trans stepA hlog) (le_of_lt hmR)
