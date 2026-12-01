import OMAStatements.S_mo_251368
import Mathlib

open OMA.S_mo_251368

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  intro z hz
  have hlow : ∀ n : ℕ, Real.log ((n : ℝ) + 2) ≤ (((harmonic (n + 1) : ℚ)) : ℝ) := by
    intro n
    have := log_add_one_le_harmonic (n + 1)
    push_cast at this
    convert this using 2
    ring
  have hup : ∀ n : ℕ, (((harmonic (n + 1) : ℚ)) : ℝ) ≤ 1 + Real.log ((n : ℝ) + 1) := by
    intro n
    have := harmonic_le_one_add_log (n + 1)
    push_cast at this
    exact this
  have hnn : ∀ n : ℕ, 0 ≤ (((harmonic (n + 1) : ℚ)) : ℝ) := fun n =>
    le_trans (Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) (hlow n)
  have hid : ∀ y : ℝ, 0 < y → z ^ (Real.log y) = y ^ Real.log z := by
    intro y hy
    rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos hy, mul_comm]
  constructor
  · intro hs
    by_contra hge
    push_neg at hge
    by_cases h1 : 1 ≤ z
    · have h0 := hs.tendsto_atTop_zero
      obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).exists
      exact absurd hn (not_lt.2 (Real.one_le_rpow h1 (hnn n)))
    · push_neg at h1
      have ha : -1 ≤ Real.log z := (Real.le_log_iff_exp_le hz).2 hge
      have hbound : ∀ n : ℕ, z * (((n + 1 : ℕ) : ℝ)) ^ (-1 : ℝ) ≤
          z ^ (((harmonic (n + 1) : ℚ)) : ℝ) := by
        intro n
        have e1 : z ^ (1 + Real.log ((n : ℝ) + 1)) ≤ z ^ (((harmonic (n + 1) : ℚ)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hz h1.le (hup n)
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have e2 : z ^ (1 + Real.log ((n : ℝ) + 1)) = z * ((n : ℝ) + 1) ^ Real.log z := by
          rw [Real.rpow_add hz, Real.rpow_one, hid _ hpos]
        have e3 : ((n : ℝ) + 1) ^ (-1 : ℝ) ≤ ((n : ℝ) + 1) ^ Real.log z :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ha
        have e4 : z * (((n + 1 : ℕ) : ℝ)) ^ (-1 : ℝ) ≤ z * ((n : ℝ) + 1) ^ Real.log z := by
          push_cast
          exact mul_le_mul_of_nonneg_left e3 hz.le
        linarith
      have hsum : Summable (fun n : ℕ => z * (((n + 1 : ℕ) : ℝ)) ^ (-1 : ℝ)) :=
        Summable.of_nonneg_of_le (fun n => by positivity) hbound hs
      have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ (-1 : ℝ)) := by
        have := hsum.mul_left (z⁻¹)
        simpa [← mul_assoc, inv_mul_cancel₀ hz.ne'] using this
      have h3 : Summable (fun n : ℕ => ((n : ℝ)) ^ (-1 : ℝ)) :=
        (summable_nat_add_iff 1).1 h2
      have := Real.summable_nat_rpow.1 h3
      linarith
  · intro hlt
    have ha : Real.log z < -1 := (Real.log_lt_iff_lt_exp hz).2 hlt
    have h1 : z ≤ 1 := by
      have : z < Real.exp (-1) := hlt
      have : Real.exp (-1) < 1 := by simpa using Real.exp_lt_one (by norm_num : (-1 : ℝ) < 0) |> fun h => h
      linarith
    have hsm : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ)) ^ Real.log z) :=
      (summable_nat_add_iff 2).2 (Real.summable_nat_rpow.2 ha)
    refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg hz.le _) (fun n => ?_) hsm
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have e1 : z ^ (((harmonic (n + 1) : ℚ)) : ℝ) ≤ z ^ (Real.log ((n : ℝ) + 2)) :=
      Real.rpow_le_rpow_of_exponent_ge hz h1 (hlow n)
    rw [hid _ hpos] at e1
    push_cast
    exact e1
