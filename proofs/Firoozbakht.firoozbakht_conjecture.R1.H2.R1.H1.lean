import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1
import Mathlib

/-! `a ^ N < b ^ (N + 1)` with `N = n + 1`, `a = p_(n+1)`, `b = p_n` gives
`a ^ (1 / (N + 1)) < b ^ (1 / N)` by raising both sides to the power `N (N + 1)`.
The lemma `key` is the one this lane used for oeis-a144105.R1.H1. -/

namespace OMA.Step_Firoozbakht_R1_H2_R1_H1

lemma key (a b n : ℕ) (hn : 1 ≤ n) (ha : 0 < a) (h : a ^ n < b ^ (n + 1)) :
    (a : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) < (b : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
  by_contra hc
  push Not at hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : ((a : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^ (n * (n + 1)) = (a : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (a : ℝ) n]
    congr 1
    push_cast
    field_simp
  have hy : ((b : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ (n * (n + 1)) = (b : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (b : ℝ) (n + 1)]
    congr 1
    push_cast
    field_simp
  have := pow_le_pow_left₀ (by positivity) hc (n * (n + 1))
  rw [hx, hy] at this
  have h' : ((a ^ n : ℕ) : ℝ) < ((b ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith


end OMA.Step_Firoozbakht_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have h1 := h n hn
  have := OMA.Step_Firoozbakht_R1_H2_R1_H1.key ((n + 1).nth Nat.Prime) (n.nth Nat.Prime) (n + 1)
    (by omega) (Nat.prime_nth_prime _).pos h1
  unfold Firoozbakht.firoozbakhtSeq
  rw [show (Prime : ℕ → Prop) = Nat.Prime from funext fun p => propext Nat.prime_iff.symm]
  push_cast at this ⊢
  convert this using 3 <;> ring
