import OMAReductions.R_oeis_a350399_R1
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
  ∃ u < 45, ∃ v < 45, 45 * u + v ≤ j + 3 ∧ Q (45 * u + v) ∧
    Q (2 * (j + 3) - (45 * u + v)) ∧ Q ((45 * u + v) * (2 * (j + 3) - (45 * u + v)) % (2 * (j + 3)))

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a350399_R1.H1 := by
  have : ∀ a < 100, ∀ i < 220, A (a * 220 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n _ hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  have h := this (j / 220) (by omega) (j % 220) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨u, -, v, -, a, b, c, d⟩ := h
  exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2
    ⟨Finset.mem_Icc.2 ⟨(pq b).two_le, a⟩, pq b, pq c, pq d⟩⟩
