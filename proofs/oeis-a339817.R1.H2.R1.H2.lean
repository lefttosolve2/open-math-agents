import OMAReductions.R_oeis_a339817_R1_H2_R1
import Mathlib

-- READY step oeis-a339817.R1.H2.R1.H2 | PR 114261 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a339817H2R1H2

lemma even_case (n k : ℕ) (hn : 2 < n) (he : Even n) : k * Nat.totient n ≠ n - 1 := by
  obtain ⟨t, ht⟩ := Nat.totient_even hn
  obtain ⟨s, hs⟩ := he
  have : k * Nat.totient n = 2 * (k * t) := by rw [ht]; ring
  omega

lemma nsf_case (n k : ℕ) (hn : 1 < n) (hs : ¬ Squarefree n) : k * Nat.totient n ≠ n - 1 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push_neg at hs
  obtain ⟨p, hp, c, hc⟩ := hs
  have hpt : p ∣ Nat.totient n := by
    have h1 : n = p * (p * c) := by rw [hc]; ring
    rw [h1, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p c)]
    exact dvd_mul_right _ _
  have hpn : p ∣ n := ⟨p * c, by rw [hc]; ring⟩
  intro h
  have h2 : p ∣ n - 1 := h ▸ dvd_mul_of_dvd_right hpt k
  have h3 : p ∣ n - (n - 1) := Nat.dvd_sub hpn h2
  rw [show n - (n - 1) = 1 by omega] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.1 h3)

lemma sub_dvd (p q k : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : k * ((p - 1) * (q - 1)) = p * q - 1) : p - 1 ∣ q - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  have e : (a + 1) * (b + 1) - 1 = a * (b + 1) + b := by
    have : (a + 1) * (b + 1) = a * (b + 1) + b + 1 := by ring
    omega
  rw [e] at h
  have h1 : a ∣ a * (b + 1) + b := h ▸ ⟨k * b, by ring⟩
  exact (Nat.dvd_add_right (dvd_mul_right a (b + 1))).1 h1

lemma pq_case (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    k * Nat.totient (p * q) ≠ p * q - 1 := by
  intro h
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq] at h
  have h1 := sub_dvd p q k hp.one_lt.le hq.one_lt.le h
  have h' : k * ((q - 1) * (p - 1)) = q * p - 1 := by rw [mul_comm q p, mul_comm (q - 1)]; exact h
  have h2 := sub_dvd q p k hq.one_lt.le hp.one_lt.le h'
  have := Nat.dvd_antisymm h1 h2
  have := hp.one_lt; have := hq.one_lt
  omega

end LB5a339817H2R1H2

theorem OMA.solution : OMA.R_oeis_a339817_R1_H2_R1.H2 := by
  intro a b c d e f
  exact LB5a339817H2R1H2.pq_case a b c d e f
