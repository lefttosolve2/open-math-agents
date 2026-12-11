import OMAReductions.R_oeis_a187757_R1_H2_R1
import Mathlib

private def Q (m : ℕ) : Prop :=
  ∃ B ∈ [13, 160], 1 < m ∧ m < B * B ∧ m.Coprime (min (m - 1) B).factorial

private instance (m : ℕ) : Decidable (Q m) := by
  unfold Q
  infer_instance

private lemma pq {m : ℕ} (h : Q m) : m.Prime := by
  obtain ⟨B, -, d, e, f⟩ := id h
  rw [Nat.coprime_factorial_iff (by omega)] at f
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have := (Nat.not_prime_iff_minFac_lt (by omega)).1 hp
  rcases min_lt_iff.1 f with g | g
  · omega
  nlinarith

private abbrev A (j : ℕ) : Prop :=
  ∃ u < 29, ∃ v < 29, 0 < 29 * u + v ∧ 29 * u + v < j + 1002 ∧ Q (6 * (29 * u + v) - 1) ∧
    Q (6 * (29 * u + v) + 1) ∧ Q (6 * (j + 1002 - (29 * u + v)) + 1) ∧
    Q (6 * (j + 1002 - (29 * u + v)) + 5)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a187757_R1_H2_R1.H1 := by
  have : ∀ a < 30, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n _ hn h
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1002 := ⟨n - 1002, by omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨u, -, v, -, a, b, c, d, e, f⟩ := h
  exact ⟨_, _, a, by omega, by omega, pq c, pq d, pq e, pq f⟩
