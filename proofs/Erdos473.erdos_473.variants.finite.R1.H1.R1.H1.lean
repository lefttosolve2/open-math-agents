import OMAReductions.R_Erdos473_erdos_473_variants_finite_R1_H1_R1
import Mathlib

private def Q (m : ℕ) : Prop :=
  ∃ B ∈ [13, 110], 1 < m ∧ m < B * B ∧ m.Coprime (min (m - 1) B).factorial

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
  ∃ u < 156, ∃ v < 156, u < v ∧ v < 2 * j + 10 ∧ (v - u).Coprime (2 * j + 10) ∧ Q (2 * u + 3) ∧
    (u + 1 < 2 * j + 10 → Q (2 * u + 3 + 2 * (2 * j + 10))) ∧ Q (2 * v + 3) ∧
    (v + 1 < 2 * j + 10 → Q (2 * v + 3 + 2 * (2 * j + 10)))

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos473_erdos_473_variants_finite_R1_H1_R1.H1 := by
  have : ∀ a < 25, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro m hm h e
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 10 := ⟨(m - 10) / 2, by omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨u, -, v, -, a, b, c, d, e, f, g⟩ := h
  exact ⟨u, v, a, b, c, pq d, fun h => pq (e h), pq f, fun h => pq (g h)⟩
