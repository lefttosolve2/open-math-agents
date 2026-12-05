import OMAReductions.R_Erdos470_erdos_470_parts_i_R5

-- Proof of Erdos470.erdos_470.parts.i.R5.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos470.erdos_470.parts.i.R5.H1`

Proves the classical elementary theorem that every odd abundant number has at least 3 distinct
prime factors (using exact integer arithmetic `(p - 1) * σ(p^a) < p * p^a` and
`p * q < 2 * (p - 1) * (q - 1)` for distinct odd primes `p, q`), and derives the exact iff
characterization of odd weird numbers.
-/

namespace OMA.P_Erdos470_erdos_470_parts_i_R5_H1

open Finset

lemma sigma_prime_pow_bound {p a : ℕ} (hp : p.Prime) :
    (p - 1) * (∑ d ∈ (p ^ a).divisors, d) < p * p ^ a := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (a + 1), p ^ i) + 1 = p ^ (a + 1) := by
    have hp1 : 1 ≤ p := hp.one_le
    induction a with
    | zero => simp; omega
    | succ a ih =>
      rw [Finset.sum_range_succ, Nat.mul_add]
      have hstep : (p - 1) * p ^ (a + 1) + p ^ (a + 1) = p * p ^ (a + 1) := by
        calc (p - 1) * p ^ (a + 1) + p ^ (a + 1)
            = ((p - 1) + 1) * p ^ (a + 1) := by ring
          _ = p * p ^ (a + 1) := by rw [Nat.sub_add_cancel hp1]
      rw [show p ^ (a + 1 + 1) = p * p ^ (a + 1) from pow_succ' p (a + 1)]
      omega
  rw [pow_succ'] at hgeom
  omega

lemma odd_abundant_three_primeFactors {n : ℕ} (hodd : Odd n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) : 3 ≤ n.primeFactors.card := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hab
  have hn0 : n ≠ 0 := hn_pos.ne'
  by_contra hlt3
  have hle2 : n.primeFactors.card ≤ 2 := by omega
  have hprod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    rw [hemp, Finset.prod_empty] at hprod
    rw [← hprod] at hab
    simp at hab
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_ge3 : 3 ≤ p := by
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
      have := hp.two_le
      omega
    rw [hp_eq, Finset.prod_singleton] at hprod
    rw [← hprod] at hab
    have hbd := sigma_prime_pow_bound (a := n.factorization p) hp
    have hp1 : p - 1 + 1 = p := by omega
    nlinarith
  · obtain ⟨p, q, hpq_ne, hpq_eq⟩ := Finset.card_eq_two.mp h2
    have hp_mem : p ∈ n.primeFactors := by rw [hpq_eq]; exact Finset.mem_insert_self p {q}
    have hq_mem : q ∈ n.primeFactors := by
      rw [hpq_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hp_ge3 : 3 ≤ p := by
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp_mem))
      have := hp.two_le; omega
    have hq_ge3 : 3 ≤ q := by
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq_mem))
      have := hq.two_le; omega
    have hp1 : p - 1 + 1 = p := by omega
    have hq1 : q - 1 + 1 = q := by omega
    have hpq_ineq : p * q < 2 * (p - 1) * (q - 1) := by
      rcases lt_or_gt_of_ne hpq_ne with hlt | hgt
      · have hq5 : 5 ≤ q := by
          have : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
          omega
        nlinarith
      · have hp5 : 5 ≤ p := by
          have : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
          omega
        nlinarith
    rw [hpq_eq, Finset.prod_pair hpq_ne] at hprod
    have hcop : (p ^ n.factorization p).Coprime (q ^ n.factorization q) :=
      ((Nat.coprime_primes hp hq).mpr hpq_ne).pow _ _
    have hsum_mul : ∑ d ∈ n.divisors, d =
        (∑ d ∈ (p ^ n.factorization p).divisors, d) *
        (∑ d ∈ (q ^ n.factorization q).divisors, d) := by
      conv_lhs => rw [← hprod]
      exact hcop.sum_divisors_mul
    have hbdp := sigma_prime_pow_bound (a := n.factorization p) hp
    have hbdq := sigma_prime_pow_bound (a := n.factorization q) hq
    have hmul_bd : (p - 1) * (q - 1) * (∑ d ∈ n.divisors, d) < p * q * n := by
      rw [hsum_mul]
      conv_rhs => rw [← hprod]
      calc (p - 1) * (q - 1) *
            ((∑ d ∈ (p ^ n.factorization p).divisors, d) *
             (∑ d ∈ (q ^ n.factorization q).divisors, d))
          = ((p - 1) * (∑ d ∈ (p ^ n.factorization p).divisors, d)) *
            ((q - 1) * (∑ d ∈ (q ^ n.factorization q).divisors, d)) := by ring
        _ < (p * p ^ n.factorization p) * (q * q ^ n.factorization q) :=
            Nat.mul_lt_mul'' hbdp hbdq
        _ = p * q * (p ^ n.factorization p * q ^ n.factorization q) := by ring
    have hmul_ab : 2 * (p - 1) * (q - 1) * n < (p - 1) * (q - 1) * (∑ d ∈ n.divisors, d) := by
      have hpos : 0 < (p - 1) * (q - 1) := by nlinarith
      nlinarith
    have hcontra : 2 * (p - 1) * (q - 1) * n < p * q * n := hmul_ab.trans hmul_bd
    have hcontra2 : 2 * (p - 1) * (q - 1) < p * q := Nat.lt_of_mul_lt_mul_right hcontra
    omega

end OMA.P_Erdos470_erdos_470_parts_i_R5_H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R5.H1 := by
  intro n hodd
  constructor
  · rintro ⟨hab, hnp⟩
    have hab' : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hab
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0; simp at hab'
    refine ⟨OMA.P_Erdos470_erdos_470_parts_i_R5_H1.odd_abundant_three_primeFactors hodd hab',
      hab', fun S hS hsum => hnp ⟨hn_pos, S, hS, hsum⟩⟩
  · rintro ⟨_, hab', hnp⟩
    refine ⟨Nat.abundant_iff_sum_divisors.mpr hab', ?_⟩
    rintro ⟨_, S, hS, hsum⟩
    exact hnp S hS hsum
