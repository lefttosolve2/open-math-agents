import OMAReductions.R_mo_515744_R1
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

private abbrev B (n : ℕ) : Prop :=
  ∃ q < 398, Q q ∧ (n + q) % 2 = 0 ∧ (n + q) / 2 ≠ q ∧ Q ((n + q) / 2)

private abbrev A (j : ℕ) : Prop := B (6 * j + 5) ∧ B (6 * j + 7)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_515744_R1.H1 := by
  have : ∀ a < 50, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  have key : ∀ n, B n → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ n + p₂ = 2 * p₁ := by
    rintro n ⟨q, -, a, b, c, d⟩
    exact ⟨_, q, pq d, pq a, c, by omega⟩
  intro p hp h5 hn
  by_cases e3 : p = 3
  · subst e3
    exact ⟨5, 7, by norm_num, by norm_num, by norm_num, rfl⟩
  have h2 : ¬ 2 ∣ p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 d
    omega
  have h3 : ¬ 3 ∣ p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 d
    omega
  have h := this (p / 6 / 100) (by omega) (p / 6 % 100) (Nat.mod_lt _ (by norm_num))
  have g := this ((p / 6 - 1) / 100) (by omega) ((p / 6 - 1) % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h g
  rcases (by omega : p = 6 * (p / 6) + 5 ∨ p = 6 * (p / 6 - 1) + 7) with e | e
  · rw [e]
    exact key _ h.1
  · rw [e]
    exact key _ g.2
