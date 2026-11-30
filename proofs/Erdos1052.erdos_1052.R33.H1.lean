import OMAReductions.R_Erdos1052_erdos_1052_R33
import Mathlib

-- READY step Erdos1052.erdos_1052.R33.H1 | PR 128019 | by LB3 (claude-code, claude-opus-5-5)

import Mathlib

theorem LB3q.res : ∀ a r : ℕ, 1 ≤ a → r.Prime → r ∣ 1 + 2 ^ a →
    (r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5) ∧ (r % 8 = 3 → a % 2 = 1) ∧ (r % 8 = 5 → a % 4 = 2) ∧ (4 ∣ a → r % 8 = 1) := by
  intro a r ha hr hdvd
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    obtain ⟨k, hk⟩ := h2
    obtain ⟨m, hm⟩ := hdvd
    generalize 2 ^ a = t at hk hm
    omega
  haveI : Fact r.Prime := ⟨hr⟩
  have hr3 : 2 < r := by
    have := hr.two_le
    omega
  haveI : Fact (2 < r) := ⟨hr3⟩
  have hcast : ((1 + 2 ^ a : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have h2a : (2 : ZMod r) ^ a = -1 := by linear_combination hcast
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h
    · exact absurd h hr2
    · exact h
  have hfour : 4 ∣ a → r % 8 = 1 := by
    rintro ⟨c, hc⟩
    have hx4 : ((2 : ZMod r) ^ c) ^ 4 = -1 := by
      rw [← pow_mul, ← h2a, hc]
      ring
    have hx8 : ((2 : ZMod r) ^ c) ^ 8 = 1 := by
      have e : ((2 : ZMod r) ^ c) ^ 8 = (((2 : ZMod r) ^ c) ^ 4) ^ 2 := by ring
      rw [e, hx4]
      norm_num
    have hx4ne : ((2 : ZMod r) ^ c) ^ (2 ^ 2) ≠ 1 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, hx4]
      exact ZMod.neg_one_ne_one
    have hx : orderOf ((2 : ZMod r) ^ c) = 2 ^ (2 + 1) :=
      orderOf_eq_prime_pow hx4ne (by rw [show (2 : ℕ) ^ (2 + 1) = 8 by norm_num]; exact hx8)
    have hne : (2 : ZMod r) ^ c ≠ 0 := by
      intro h0
      rw [h0] at hx8
      norm_num at hx8
    have hdvd8 : orderOf ((2 : ZMod r) ^ c) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hne
    rw [hx] at hdvd8
    norm_num at hdvd8
    omega
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' a
  · -- a = 2 * k
    have hsq : IsSquare (-1 : ZMod r) := ⟨(2 : ZMod r) ^ k, by
      have e : (2 : ZMod r) ^ k * (2 : ZMod r) ^ k = (2 : ZMod r) ^ a := by
        rw [hk]
        ring
      rw [e, h2a]⟩
    have h4 : r % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    have h8 : r % 8 = 1 ∨ r % 8 = 5 := by omega
    refine ⟨by omega, fun h => by omega, fun h => ?_, hfour⟩
    by_contra hne
    have h4a : 4 ∣ a := by omega
    have := hfour h4a
    omega
  · -- a = 2 * k + 1
    have hsq : IsSquare (-2 : ZMod r) := ⟨(2 : ZMod r) ^ (k + 1), by
      have e : (2 : ZMod r) ^ (k + 1) * (2 : ZMod r) ^ (k + 1) = 2 * (2 : ZMod r) ^ a := by
        rw [hk]
        ring
      rw [e, h2a]
      ring⟩
    have h8 : r % 8 = 1 ∨ r % 8 = 3 := (ZMod.exists_sq_eq_neg_two_iff hr2).mp hsq
    refine ⟨by omega, fun h => by omega, fun h => by omega, fun h => ?_⟩
    omega


namespace LB3q

theorem solH1 : (∀ a r : ℕ, 1 ≤ a → r.Prime → r ∣ 1 + 2 ^ a → (r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5) ∧ (r % 8 = 3 → a % 2 = 1) ∧ (r % 8 = 5 → a % 4 = 2) ∧ (4 ∣ a → r % 8 = 1)) ∧ (∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 → 4 ∣ n.factorization 2 → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → ∀ q : ℕ, q.Prime → q ≠ 2 → q % 8 ≠ 1 → ¬ q ∣ 1 + 2 ^ n.factorization 2 ∧ n.factorization q = ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization q) := by
  refine ⟨LB3q.res, ?_⟩
  intro n hn h1 h4 hprod q hq hq2 hq8
  have hnd : ¬ q ∣ 1 + 2 ^ n.factorization 2 := fun hd => hq8 ((LB3q.res _ q h1 hq hd).2.2.2 h4)
  refine ⟨hnd, ?_⟩
  have h2n : (2 * n).factorization q = n.factorization q := by
    rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)), zero_add]
  rw [← h2n, ← hprod, Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have h2P : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr h1, hn.ne'⟩
  rw [← Finset.sum_erase _ (f := fun p => (1 + p ^ n.factorization p).factorization q) (a := 2)
    (Nat.factorization_eq_zero_of_not_dvd hnd)]
  by_cases hqP : q ∈ n.primeFactors.erase 2
  · rw [← Finset.sum_erase _ (f := fun p => (1 + p ^ n.factorization p).factorization q) (a := q) ?_]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hqP)
    have he : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn.ne').mp hqn
    have : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    have h1' : q ∣ 1 := (Nat.dvd_add_right this).mp (by rwa [add_comm] at hd)
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1')
  · rw [Finset.erase_eq_of_notMem hqP]

end LB3q

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R33.H1 := LB3q.solH1
