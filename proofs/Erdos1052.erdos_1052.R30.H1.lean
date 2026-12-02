import OMAReductions.R_Erdos1052_erdos_1052_R30
import Mathlib

-- Step Erdos1052.erdos_1052.R30.H1: the product of the unitary divisors, of the proper ones, and the
-- exponential floors 3 * 4 ^ (ω - 1) ≤ 2 n and 5 * 4 ^ (ω - 1) ≤ 2 n.
-- Credit: @faddat

/-!
Unitary divisors are in bijection with subsets of the prime factors (the reduction's `ppart`
lemmas), so there are `2 ^ ω`, and `d ↦ n / d` permutes them: the square of their product is
`n ^ (2 ^ ω)`. Removing `d = n` divides by `n`. In `2 n = ∏ (1 + p ^ v_p(n))` the factor at 2 is at
least 3 (at least 5 when `4 ∣ n`) and every odd factor is at least 4.
-/

namespace OMA.E1052R30H1

open OMA.R_Erdos1052_erdos_1052_R30

theorem card_udiv {n : ℕ} (hn : n ≠ 0) :
    (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).card = 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  exact Finset.card_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))

theorem compl_mem {n d : ℕ} (hd : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    n / d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  obtain ⟨hdv, hn, hc⟩ := mem_udiv.mp hd
  refine mem_udiv.mpr ⟨Nat.div_dvd_of_dvd hdv, hn, ?_⟩
  rw [Nat.div_div_self hdv hn]
  exact hc.symm

theorem prod_compl {n : ℕ} :
    ∏ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, (n / d) =
      ∏ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d := by
  exact Finset.prod_nbij' (fun d => n / d) (fun d => n / d)
    (fun d hd => compl_mem hd) (fun d hd => compl_mem hd)
    (fun d hd => Nat.div_div_self (mem_udiv.mp hd).1 (mem_udiv.mp hd).2.1)
    (fun d hd => Nat.div_div_self (mem_udiv.mp hd).1 (mem_udiv.mp hd).2.1)
    (fun d hd => rfl)

theorem prod_sq {n : ℕ} (hn : n ≠ 0) :
    (∏ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d) ^ 2 =
      n ^ (2 ^ n.primeFactors.card) := by
  rw [sq]
  nth_rewrite 2 [← prod_compl]
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun d hd =>
    Nat.mul_div_cancel' (mem_udiv.mp hd).1), Finset.prod_const, card_udiv hn]

end OMA.E1052R30H1

open OMA.E1052R30H1 OMA.R_Erdos1052_erdos_1052_R30 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R30.H1 := by
  intro n hn ha hprod hsig
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hw : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨2, h2mem⟩
  have hP : ∏ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      n ^ (2 ^ (n.primeFactors.card - 1)) := by
    have h := prod_sq hn.ne'
    have e : n ^ (2 ^ n.primeFactors.card) = (n ^ (2 ^ (n.primeFactors.card - 1))) ^ 2 := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hw]
    rw [e] at h
    exact Nat.pow_left_injective two_ne_zero h
  have hO : ∀ p ∈ n.primeFactors.erase 2, 4 ≤ 1 + p ^ n.factorization p := by
    intro p hp
    have hp' := Finset.mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hp2 := Finset.ne_of_mem_erase hp
    have he : 1 ≤ n.factorization p := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp'; omega
    have : 3 ≤ p := by have := hpp.two_le; omega
    have := le_trans this (Nat.le_self_pow (n := n.factorization p) (by omega) p)
    omega
  have hcard : (n.primeFactors.erase 2).card = n.primeFactors.card - 1 := by
    have := Finset.card_erase_add_one h2mem; omega
  have hfloor : 4 ^ (n.primeFactors.card - 1) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← hcard]; exact Finset.pow_card_le_prod _ _ _ hO
  have hsplit : (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
      = 2 * n := by
    rw [← hsig]
    exact Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2mem
  refine ⟨hP, ?_, ?_, fun h2 => ?_⟩
  · have e : n * ∏ d ∈ Erdos1052.properUnitaryDivisors n, d =
        ∏ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d := by
      rw [proper_eq_erase]
      exact Finset.mul_prod_erase _ (fun d => d) (self_mem_udiv hn.ne')
    rw [hP] at e
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [e, ← pow_succ']
    congr 1
    have : 1 ≤ 2 ^ (n.primeFactors.card - 1) := Nat.one_le_two_pow
    omega
  · have : 3 ≤ 1 + 2 ^ n.factorization 2 := by
      have : 2 ≤ 2 ^ n.factorization 2 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha
      omega
    rw [← hsplit]
    exact Nat.mul_le_mul this hfloor
  · have : 5 ≤ 1 + 2 ^ n.factorization 2 := by
      have : 4 ≤ 2 ^ n.factorization 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) h2
      omega
    rw [← hsplit]
    exact Nat.mul_le_mul this hfloor
