import OMAReductions.R_Erdos1052_erdos_1052_R29
import Mathlib

-- Step Erdos1052.erdos_1052.R29.H1: unitary divisor count, complementary and reciprocal sums,
-- the biprime characterization n = 6, and three prime factors when 4 divides n.
-- Credit: @faddat

/-!
Unitary divisors correspond to subsets of the prime factors (the reduction's own `ppart` lemmas),
so there are `2 ^ ω(n)`. `d ↦ n / d` permutes them, giving the complementary sum and, divided by
`n`, the reciprocal sum. With `ω(n) = 2`, `n = 2 ^ a q` and `(1 + 2 ^ a)(1 + q) = 2 ^ (a + 1) q`
means `(2 ^ a - 1)(q - 1) = 2`, so `2 ^ a = 2`, `q = 3`, `n = 6`.
-/

namespace OMA.E1052R29H1

open OMA.R_Erdos1052_erdos_1052_R29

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

theorem sum_compl {n : ℕ} :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, (n / d) =
      ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d := by
  exact Finset.sum_nbij' (fun d => n / d) (fun d => n / d)
    (fun d hd => compl_mem hd) (fun d hd => compl_mem hd)
    (fun d hd => Nat.div_div_self (mem_udiv.mp hd).1 (mem_udiv.mp hd).2.1)
    (fun d hd => Nat.div_div_self (mem_udiv.mp hd).1 (mem_udiv.mp hd).2.1)
    (fun d hd => rfl)

theorem fact6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem pf6 : (6 : ℕ).primeFactors.card = 2 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  rfl

end OMA.E1052R29H1

open OMA.E1052R29H1 OMA.R_Erdos1052_erdos_1052_R29 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R29.H1 := by
  intro n hn ha hprod hsig hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hsumc : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, (n / d) = 2 * n := by
    rw [sum_compl, hsum]
  have h6 : n.primeFactors.card ≤ 2 ↔ n = 6 := by
    constructor
    · intro hc
      have hc1 := Finset.card_erase_add_one h2mem
      have hpos : 0 < (n.primeFactors.erase 2).card ∨ (n.primeFactors.erase 2).card = 0 := by omega
      rcases hpos with hpos | h0
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : (n.primeFactors.erase 2).card = 1)
        have hpm : p ∈ n.primeFactors.erase 2 := by rw [hp]; exact Finset.mem_singleton_self p
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpm)
        have hp2 := Finset.ne_of_mem_erase hpm
        have hp3 : 3 ≤ p := by have := hpp.two_le; omega
        have he : 1 ≤ n.factorization p := by
          have := Finset.mem_of_mem_erase hpm
          rw [← Nat.support_factorization, Finsupp.mem_support_iff] at this; omega
        have hq3 : 3 ≤ p ^ n.factorization p :=
          le_trans hp3 (Nat.le_self_pow (by omega) p)
        rw [← Finset.mul_prod_erase _ _ h2mem, hp, Finset.prod_singleton] at hprod hsig
        have ht2 : 2 ≤ 2 ^ n.factorization 2 := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha
        have key : (1 + 2 ^ n.factorization 2) * (1 + p ^ n.factorization p) =
            2 * (2 ^ n.factorization 2 * p ^ n.factorization p) := by rw [hsig, hprod]
        clear hsig
        generalize 2 ^ n.factorization 2 = t at key hprod ht2
        generalize p ^ n.factorization p = q at key hprod hq3
        have ht : t = 2 := by
          by_contra h
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
          obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
          ring_nf at key
          nlinarith
        subst ht
        have hq : q = 3 := by ring_nf at key; omega
        subst hq
        omega
      · exfalso
        rw [Finset.card_eq_zero] at h0
        rw [← Finset.mul_prod_erase _ _ h2mem, h0, Finset.prod_empty] at hprod hsig
        have ht2 : 2 ≤ 2 ^ n.factorization 2 := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha
        omega
    · rintro rfl
      rw [pf6]
  refine ⟨card_udiv hn.ne', hsumc, ?_, h6, fun h2 => ?_⟩
  · have e : ∀ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors,
        (1 : ℚ) / (d : ℚ) = ((n / d : ℕ) : ℚ) / (n : ℚ) := by
      intro d hd
      obtain ⟨hdv, hn0, _⟩ := mem_udiv.mp hd
      have hd0 : (d : ℚ) ≠ 0 := by
        have : d ≠ 0 := by rintro rfl; exact hn0 (zero_dvd_iff.mp hdv)
        exact_mod_cast this
      rw [Nat.cast_div hdv hd0]
      have : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
      field_simp
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, ← Nat.cast_sum, hsumc]
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  · by_contra hc
    have := h6.mp (by omega)
    subst this
    rw [fact6] at h2
    omega
