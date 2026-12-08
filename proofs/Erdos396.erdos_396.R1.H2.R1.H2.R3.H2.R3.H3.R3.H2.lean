import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3
import Mathlib.NumberTheory.Chebyshev

/-!
Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3.H3.R3.H2. The number of primes below `X` is
`π' X ≤ π X`, and Mathlib's explicit Chebyshev bound `Chebyshev.pi_le_log4_mul_div` gives
`π X ≤ log 4 * X / log √X + √X`. Take `X₀ = 4 ^ (4 m) + 4 m ^ 2`. For `X ≥ X₀` we have
`log √X = log X / 2 ≥ 2 m log 4`, so `m * (log 4 * X / log √X) ≤ X / 2`, and `√X ≥ 2 m`, so
`m * √X ≤ X / 2`. Hence `m * π X ≤ X`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3.H2 := by
  intro m hm
  refine ⟨4 ^ (4 * m) + 4 * m ^ 2, fun X hX => ?_⟩
  have hcard : ((Finset.range X).filter Nat.Prime).card ≤ Nat.primeCounting X := by
    have h1 : ((Finset.range X).filter Nat.Prime).card = Nat.primeCounting' X :=
      Nat.primesBelow_card_eq_primeCounting' X
    rw [h1]
    exact Nat.monotone_primeCounting' (Nat.le_succ X)
  refine le_trans (Nat.mul_le_mul_left m hcard) ?_
  have hX1 : 4 ^ (4 * m) ≤ X := le_trans (Nat.le_add_right _ _) hX
  have hX2 : 4 * m ^ 2 ≤ X := le_trans (Nat.le_add_left _ _) hX
  have hM : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hxA : (4 : ℝ) ^ (4 * m) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hxB : (4 : ℝ) * (m : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hX2
  have hA : (1 : ℝ) < (4 : ℝ) ^ (4 * m) := one_lt_pow₀ (by norm_num) (by omega)
  have hx1 : (1 : ℝ) < (X : ℝ) := lt_of_lt_of_le hA hxA
  have hx0 : (0 : ℝ) < (X : ℝ) := by linarith
  have hpi := Chebyshev.pi_le_log4_mul_div hx1
  rw [Nat.floor_natCast] at hpi
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogx : (4 * (m : ℝ)) * Real.log 4 ≤ Real.log (X : ℝ) := by
    have h := Real.log_le_log (by positivity) hxA
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hL : 2 * (m : ℝ) * Real.log 4 ≤ Real.log (Real.sqrt (X : ℝ)) := by
    rw [Real.log_sqrt hx0.le]
    linarith
  have hLpos : 0 < Real.log (Real.sqrt (X : ℝ)) := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    have : 0 < 2 * (m : ℝ) * Real.log 4 := mul_pos (mul_pos (by norm_num) hm0) hl4
    linarith
  have hsq : 2 * (m : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by positivity) hx0.le]
    nlinarith
  have hss := Real.mul_self_sqrt hx0.le
  have h1 : (m : ℝ) * (Real.log 4 * (X : ℝ) / Real.log (Real.sqrt (X : ℝ))) ≤ (X : ℝ) / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hLpos]
    nlinarith [mul_le_mul_of_nonneg_left hL hx0.le]
  have h2 : (m : ℝ) * Real.sqrt (X : ℝ) ≤ (X : ℝ) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (X : ℝ))]
  have h3 : (m : ℝ) * (Nat.primeCounting X : ℝ) ≤ (X : ℝ) := by
    have := mul_le_mul_of_nonneg_left hpi (by positivity : (0 : ℝ) ≤ (m : ℝ))
    rw [mul_add] at this
    linarith
  exact_mod_cast h3
