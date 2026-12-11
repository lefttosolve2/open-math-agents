import OMAReductions.R_oeis_a159700_R1
import Mathlib

private def Q (m : ℕ) : Prop :=
  ∃ B ∈ [13, 180, 2100], 1 < m ∧ m < B * B ∧ m.Coprime (min (m - 1) B).factorial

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

private abbrev T (m : ℕ) : Prop := Q m ∧ (2 ≤ m ∧ Q (m - 2) ∨ Q (m + 2))

private lemma tw {m : ℕ} (h : T m) : OMA.S_oeis_a159700.IsTwinPrime m :=
  ⟨pq h.1, h.2.imp (fun x => ⟨x.1, pq x.2⟩) pq⟩

private abbrev A (j : ℕ) : Prop :=
  ∃ u < 71, ∃ v < 71, T (71 * u + v) ∧ T (2 * (j + 2105) - (71 * u + v)) ∧
    71 * u + v + 2 < 2 * (j + 2105) - (71 * u + v)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a159700_R1.H1 := by
  have : ∀ a < 79, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n _ hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2105 := ⟨n - 2105, by omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨u, -, v, -, a, b, c⟩ := h
  exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), tw a, tw b, c⟩⟩
