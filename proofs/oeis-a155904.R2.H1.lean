import OMAReductions.R_oeis_a155904_R2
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
  ∃ x < 6, ∃ y < 14, 2 * 2 ^ x + 10 * 2 ^ y < 2 * j + 15 ∧
    Q (2 * j + 15 - (2 * 2 ^ x + 10 * 2 ^ y))

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a155904_R2.H1 := by
  have : ∀ a < 100, ∀ i < 500, A (a * 500 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro m h o hm
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 15 := ⟨(m - 15) / 2, by obtain ⟨k, rfl⟩ := o; omega⟩
  have h := this (j / 500) (by omega) (j % 500) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨x, -, y, -, a, b⟩ := h
  refine ⟨_, x + 1, y + 1, pq b, by omega, by omega, by omega, ?_⟩
  rw [pow_succ, pow_succ]
  omega
