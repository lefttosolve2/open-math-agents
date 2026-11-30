import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R3

/-!
Unitary perfect numbers have at least two distinct prime factors, hence are composite.

If `n` has at most one prime factor then its only proper unitary divisor is `1`, so the
proper unitary divisor sum is `1`, which cannot equal `n > 1`.
-/

namespace OMA.UnitaryCard

open Finset

private theorem one_mem_proper {n : ℕ} (hn : 1 < n) :
    1 ∈ Erdos1052.properUnitaryDivisors n := by
  simp [Erdos1052.properUnitaryDivisors, Finset.mem_Ico, hn]

/-- On a prime power, the only proper unitary divisor is `1`. -/
private theorem proper_of_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Erdos1052.properUnitaryDivisors (p ^ k) = {1} := by
  ext d
  constructor
  · intro hd
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd
    obtain ⟨⟨hdpos, hdlt⟩, hddvd, hdcopr⟩ := hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hddvd
    have hjk : j ≤ k := hj
    have hjlt : j < k := by
      by_contra! hge
      have : p ^ j = p ^ k := by
        have : j = k := le_antisymm hjk hge
        simp [this]
      exact (ne_of_lt hdlt) this
    have hj0 : j = 0 := by
      by_contra hjne
      have hjpos : 0 < j := Nat.pos_of_ne_zero hjne
      have hcop : Nat.Coprime (p ^ j) (p ^ k / p ^ j) := hdcopr
      rw [Nat.pow_div (Nat.le_of_lt hjlt) hp.pos] at hcop
      have : Nat.Coprime p p := by
        rw [← Nat.coprime_pow_left_iff hjpos, ← Nat.coprime_pow_right_iff (by omega : 0 < k - j)]
        exact hcop
      rw [Nat.coprime_self] at this
      exact hp.one_lt.ne' this
    simp [hj0]
  · intro hd
    rw [Finset.mem_singleton] at hd
    subst hd
    have hlt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
    exact one_mem_proper hlt

private theorem not_unitary_of_card_le_one {n : ℕ}
    (hc : n.primeFactors.card ≤ 1) : ¬ Erdos1052.IsUnitaryPerfect n := by
  intro h
  have hpos : 0 < n := h.2
  have hsum : ∑ i ∈ Erdos1052.properUnitaryDivisors n, i = n := h.1
  have hne1 : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.properUnitaryDivisors] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  -- `card ≤ 1` and `n ≠ 0,1` forces a prime-power shape with positive exponent.
  have hcard : n.primeFactors.card = 1 := by
    have hposc : 0 < n.primeFactors.card := by
      rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Nat.prod_primeFactors_pow_factorization hn0
      rw [hemp, Finset.prod_empty] at this
      exact hne1 this
    omega
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
  have hp_mem : p ∈ n.primeFactors := by simp [hp_eq]
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hk : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
  have hn_eq : n = p ^ n.factorization p := by
    have := Nat.prod_primeFactors_pow_factorization hn0
    rw [hp_eq, Finset.prod_singleton] at this
    exact this
  -- Proper unitary divisors of a prime power are `{1}`, so the sum is `1 ≠ n`.
  have hset : Erdos1052.properUnitaryDivisors n = {1} := by
    rw [hn_eq]
    exact proper_of_prime_pow hpp hk
  rw [hset, Finset.sum_singleton] at hsum
  have hlt : 1 < n := by
    rw [hn_eq]
    exact one_lt_pow₀ hpp.one_lt hk.ne'
  exact (ne_of_lt hlt) hsum

theorem card_ge_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    2 ≤ n.primeFactors.card := by
  by_contra! hlt
  exact not_unitary_of_card_le_one (Nat.le_of_lt_succ hlt) h

theorem not_prime {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : ¬ n.Prime := by
  intro hp
  have : n.primeFactors.card = 1 := by
    rw [hp.primeFactors, Finset.card_singleton]
  exact (not_unitary_of_card_le_one (by omega) h)

end OMA.UnitaryCard

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R3.H2 := by
  intro n hn
  exact ⟨OMA.UnitaryCard.card_ge_two hn, OMA.UnitaryCard.not_prime hn⟩
