import OMAReductions.R_Erdos700_erdos_700_parts_iii_R2
import Mathlib

namespace E700Bridge

theorem log_le_two_mul (n : ℕ) (hn : 1 < n) : Real.log n ≤ 2 * (Nat.log 2 n : ℝ) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    have := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
    exact_mod_cast this
  have h1 : Real.log n ≤ ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
    have := Real.log_le_log hnpos hlt
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hpos : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
  have hp : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hpos
  nlinarith

theorem bridge (f : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, ¬ n.Prime → 1 < n → f n * Nat.log 2 n ^ k ≤ C * n) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n →
      (f n : ℝ) ≤ C * (n : ℝ) / (Real.log n) ^ A := by
  intro A hA
  obtain ⟨k, hk⟩ := exists_nat_ge A
  obtain ⟨C, hC⟩ := h k
  refine ⟨2 ^ k * ((C : ℝ) + 1), by positivity, ?_⟩
  intro n hnp hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hle := log_le_two_mul n hn
  have hpos : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
  have hp : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hpos
  have hpow : Real.log n ^ A ≤ (2 * (Nat.log 2 n : ℝ)) ^ k := by
    calc Real.log n ^ A ≤ (2 * (Nat.log 2 n : ℝ)) ^ A :=
          Real.rpow_le_rpow hlogpos.le hle hA.le
      _ ≤ (2 * (Nat.log 2 n : ℝ)) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hk
      _ = (2 * (Nat.log 2 n : ℝ)) ^ k := Real.rpow_natCast _ _
  have hC' : (f n : ℝ) * (Nat.log 2 n : ℝ) ^ k ≤ (C : ℝ) * n := by
    exact_mod_cast hC n hnp hn
  have hrpos : 0 < Real.log n ^ A := Real.rpow_pos_of_pos hlogpos A
  rw [le_div_iff₀ hrpos]
  have hf : (0 : ℝ) ≤ (f n : ℝ) := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  calc (f n : ℝ) * Real.log n ^ A ≤ (f n : ℝ) * (2 * (Nat.log 2 n : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hpow hf
    _ = 2 ^ k * ((f n : ℝ) * (Nat.log 2 n : ℝ) ^ k) := by rw [mul_pow]; ring
    _ ≤ 2 ^ k * ((C : ℝ) * n) := by gcongr
    _ ≤ 2 ^ k * ((C : ℝ) + 1) * n := by
        have : (0 : ℝ) < 2 ^ k := by positivity
        nlinarith

end E700Bridge

theorem OMA.solution : OMA.R_Erdos700_erdos_700_parts_iii_R2.H1 :=
  E700Bridge.bridge Erdos700.f
