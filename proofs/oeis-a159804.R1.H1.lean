import OMAReductions.R_oeis_a159804_R1
import Mathlib

private abbrev Q (m : ℕ) : Prop :=
  ∃ B ∈ [13, 180, 2100], 1 < m ∧ m < B * B ∧ m.Coprime (min (m - 1) B).factorial

private lemma pq {m : ℕ} (h : Q m) : m.Prime := by
  obtain ⟨B, -, d, e, f⟩ := h
  rw [Nat.coprime_factorial_iff (by omega)] at f
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have := (Nat.not_prime_iff_minFac_lt (by omega)).1 hp
  rcases min_lt_iff.1 f with g | g
  · omega
  nlinarith

private abbrev A (j : ℕ) : Prop :=
  ∃ k < 108, Q ((2 * (j + 1) - 1) ^ 2 + 1 + k) ∧
    (2 * (j + 1) - 1) ^ 2 + 1 + k + (2 * (j + 1) - 1) < (2 * (j + 1)) ^ 2

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a159804_R1.H1 := by
  have : ∀ a < 10, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n hn h
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨k, -, b, c⟩ := h
  exact ⟨_, pq b, Nat.le_add_right _ _, c⟩
