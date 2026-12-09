import OMAReductions.R_oeis_a306997_R1
import Mathlib

private def PP : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => PP k a * PP k (a + 2 ^ k)

private lemma dP : ∀ k a d, a ≤ d → d < a + 2 ^ k → d ∣ PP k a
  | 0, a, d, h, l => by
    obtain rfl : d = a := by omega
    exact dvd_rfl
  | k + 1, a, d, h, l => by
    rw [pow_succ] at l
    unfold PP
    rcases Nat.lt_or_ge d (a + 2 ^ k) with c | c
    · exact Dvd.dvd.mul_right (dP k a d h c) _
    · exact Dvd.dvd.mul_left (dP k (a + 2 ^ k) d c (by omega)) _

private abbrev G (k m : ℕ) : Prop :=
  2 ^ k + 1 < m ∧ m < (2 + 2 ^ k) * (2 + 2 ^ k) ∧ Nat.gcd m (PP k 2) = 1

private lemma pg {k m : ℕ} (h : G k m) : m.Prime := by
  obtain ⟨h1, hm, h⟩ := h
  have t := Nat.two_pow_pos k
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun d hd hs hdvd => ?_⟩
  have s := Nat.le_sqrt.1 hs
  have l : d < 2 + 2 ^ k := by
    by_contra c
    have := Nat.mul_le_mul (not_lt.1 c) (not_lt.1 c)
    linarith
  have := Nat.dvd_gcd hdvd (dP k 2 d hd l)
  rw [h] at this
  have := Nat.le_of_dvd one_pos this
  omega

private def Q (m : ℕ) : Prop := m = 2 ∨ m = 3 ∨ G 1 m ∨ G 3 m ∨ G 6 m ∨ G 11 m

private instance (m : ℕ) : Decidable (Q m) := by
  unfold Q
  infer_instance

private lemma pq {m : ℕ} (h : Q m) : m.Prime := by
  unfold Q at h
  rcases h with rfl | rfl | h | h | h | h
  · exact Nat.prime_two
  · exact Nat.prime_three
  all_goals exact pg h

private abbrev B (n : ℕ) : Prop :=
  ∃ q < 110, Q q ∧ q < n ∧ Q (6 * n + q)

private abbrev A (j : ℕ) : Prop := B (6 * j + 11) ∧ B (6 * j + 7)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a306997_R1.H1 := by
  have : ∀ a < 50, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  have key : ∀ n, B n → 0 < OMA.S_oeis_a306997.countPrimes n := by
    rintro n ⟨q, -, a, b, c⟩
    exact Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 b, pq a, pq c⟩⟩
  intro p hp h5 hn
  have h2 : ¬ 2 ∣ p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 d
    omega
  have h3 : ¬ 3 ∣ p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 d
    omega
  have h := this ((p / 6 - 1) / 100) (by omega) ((p / 6 - 1) % 100) (Nat.mod_lt _ (by norm_num))
  have g := this ((p / 6 - 1) / 100) (by omega) ((p / 6 - 1) % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h g
  rcases (by omega : p = 6 * (p / 6 - 1) + 11 ∨ p = 6 * (p / 6 - 1) + 7) with e | e
  · rw [e]
    exact key _ h.1
  · rw [e]
    exact key _ g.2
