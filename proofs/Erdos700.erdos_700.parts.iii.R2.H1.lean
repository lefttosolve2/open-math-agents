import OMAReductions.R_Erdos700_erdos_700_parts_iii_R2
import Mathlib

/-! Step H1 of Erdos700.erdos_700.parts.iii.R2: for n ≥ 2, log n ≤ 2 * Nat.log 2 n, so with
k = ⌈A⌉ we get (log n) ^ A ≤ (2 * Nat.log 2 n) ^ k, and the integer bound
f n * Nat.log 2 n ^ k ≤ C * n gives f n ≤ (2 ^ k * C + 1) * n / (log n) ^ A. -/

namespace E700iiiR2H1

lemma log_le (n : ℕ) (hn : 1 < n) : Real.log (n : ℝ) ≤ 2 * ((Nat.log 2 n : ℕ) : ℝ) := by
  have hL1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := by
    apply Real.log_le_log hn0
    exact_mod_cast hlt.le
  rw [Real.log_pow] at h1
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hL1' : (1 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast hL1
  push_cast at h1
  nlinarith

lemma bridge (f : ℕ → ℕ) (A : ℝ) (hA : 0 < A) (k C : ℕ) (hk : A ≤ (k : ℝ))
    (h : ∀ n : ℕ, ¬ n.Prime → 1 < n → f n * Nat.log 2 n ^ k ≤ C * n)
    (n : ℕ) (hp : ¬ n.Prime) (hn : 1 < n) :
    (f n : ℝ) ≤ ((2 : ℝ) ^ k * (C : ℝ) + 1) * (n : ℝ) / (Real.log n) ^ A := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hL1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hL1' : (1 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast hL1
  have hpowpos : 0 < (Real.log (n : ℝ)) ^ A := Real.rpow_pos_of_pos hlog A
  have h1 : (Real.log (n : ℝ)) ^ A ≤ (2 * ((Nat.log 2 n : ℕ) : ℝ)) ^ k := by
    calc (Real.log (n : ℝ)) ^ A ≤ (2 * ((Nat.log 2 n : ℕ) : ℝ)) ^ A :=
          Real.rpow_le_rpow hlog.le (log_le n hn) hA.le
      _ ≤ (2 * ((Nat.log 2 n : ℕ) : ℝ)) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hk
      _ = (2 * ((Nat.log 2 n : ℕ) : ℝ)) ^ k := Real.rpow_natCast _ _
  have h2 : (f n : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ^ k ≤ (C : ℝ) * (n : ℝ) := by
    exact_mod_cast h n hp hn
  have hf0 : (0 : ℝ) ≤ (f n : ℝ) := Nat.cast_nonneg _
  have h3 : (f n : ℝ) * (Real.log (n : ℝ)) ^ A ≤ (2 : ℝ) ^ k * (C : ℝ) * (n : ℝ) := by
    calc (f n : ℝ) * (Real.log (n : ℝ)) ^ A
        ≤ (f n : ℝ) * (2 * ((Nat.log 2 n : ℕ) : ℝ)) ^ k := mul_le_mul_of_nonneg_left h1 hf0
      _ = (2 : ℝ) ^ k * ((f n : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ^ k) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ k * ((C : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℝ) ^ k * (C : ℝ) * (n : ℝ) := by ring
  rw [le_div_iff₀ hpowpos]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  nlinarith

end E700iiiR2H1

theorem OMA.solution : OMA.R_Erdos700_erdos_700_parts_iii_R2.H1 := by
  intro h A hA
  obtain ⟨k, hk⟩ := exists_nat_ge A
  obtain ⟨C, hC⟩ := h k
  refine ⟨(2 : ℝ) ^ k * (C : ℝ) + 1, by positivity, ?_⟩
  intro n hp hn
  exact E700iiiR2H1.bridge Erdos700.f A hA k C hk hC n hp hn
