import OMAStatements.S_oeis_a260409
import Mathlib

namespace OMA.A260409Aux
open OMA.S_oeis_a260409

theorem prime_ps (p : ℕ) (hp : p.Prime) : primeSum p = p := by
  unfold primeSum; rw [hp.primeFactors]; simp

theorem prime_qs (p : ℕ) (hp : p.Prime) : quotientSum p = 1 := by
  unfold quotientSum; rw [hp.primeFactors]; simp [Nat.div_self hp.pos]

theorem comp_le (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ n.Prime) : primeSum n ≤ quotientSum n := by
  unfold primeSum quotientSum
  by_cases hall : ∀ p ∈ n.primeFactors, p ≤ n / p
  · exact Finset.sum_le_sum hall
  push Not at hall
  obtain ⟨P, hPF, hPlt⟩ := hall
  have hn0 : n ≠ 0 := by omega
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hPF
  have hPd : P ∣ n := Nat.dvd_of_mem_primeFactors hPF
  have hpair : ∀ p ∈ n.primeFactors, p ≠ P → p * P ∣ n := by
    intro p hp hne
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hpp hPp).mpr hne) hpd hPd
  have hother : ∀ p ∈ n.primeFactors, p ≠ P → p ≤ n / p := by
    intro p hp hne
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have h1 := Nat.le_of_dvd (by omega) (hpair p hp hne)
    have h2 : P ≤ n / p := (Nat.le_div_iff_mul_le hpp.pos).mpr (by nlinarith)
    have h3 : p ≤ n / P := (Nat.le_div_iff_mul_le hPp.pos).mpr h1
    omega
  -- a second prime factor
  obtain ⟨m, hm⟩ := hPd
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · simp at hm; omega
      · exact absurd (by rw [hm, mul_one]; exact hPp) hnp
    · exact h
  have hmn : n / P = m := by rw [hm]; exact Nat.mul_div_cancel_left m hPp.pos
  set q := m.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hqn : q ∣ n := hm ▸ Dvd.dvd.mul_left hqm P
  have hqF : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩
  have hqP : q ≠ P := by
    intro h
    have : P ≤ m := h ▸ Nat.le_of_dvd (by omega) hqm
    omega
  have hqd := hpair q hqF hqP
  obtain ⟨t, ht⟩ := hqd
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at ht; omega
    · exact h
  have hnq : n / q = P * t := by
    rw [ht, mul_assoc]; exact Nat.mul_div_cancel_left _ hqp.pos
  have hnP : n / P = q * t := by
    rw [ht, mul_comm q P, mul_assoc]; exact Nat.mul_div_cancel_left _ hPp.pos
  have hkey : q + P ≤ n / q + n / P := by
    rw [hnq, hnP]; nlinarith
  have hqE : q ∈ n.primeFactors.erase P := Finset.mem_erase.mpr ⟨hqP, hqF⟩
  rw [← Finset.add_sum_erase _ _ hPF, ← Finset.add_sum_erase _ _ hPF,
    ← Finset.add_sum_erase _ _ hqE, ← Finset.add_sum_erase _ _ hqE]
  have hrest : ∑ x ∈ (n.primeFactors.erase P).erase q, x ≤
      ∑ x ∈ (n.primeFactors.erase P).erase q, n / x := by
    apply Finset.sum_le_sum
    intro p hp
    have hp' := Finset.mem_of_mem_erase hp
    exact hother p (Finset.mem_of_mem_erase hp') (Finset.ne_of_mem_erase hp')
  omega

end OMA.A260409Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a260409.main := by
  intro x y ⟨hx2, hxy, hsum, hne⟩
  by_cases hy : y.Prime
  · rw [OMA.A260409Aux.prime_ps y hy, OMA.A260409Aux.prime_qs y hy] at hsum hne
    simp only [hy, not_true_eq_false, false_iff]
    intro hx
    rw [OMA.A260409Aux.prime_ps x hx, OMA.A260409Aux.prime_qs x hx] at hsum
    omega
  · simp only [hy, not_false_eq_true, true_iff]
    by_contra hx
    have h1 := OMA.A260409Aux.comp_le x hx2 hx
    have h2 := OMA.A260409Aux.comp_le y (by omega) hy
    omega
