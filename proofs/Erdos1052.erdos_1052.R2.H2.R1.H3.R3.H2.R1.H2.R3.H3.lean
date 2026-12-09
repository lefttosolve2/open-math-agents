import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R1.H2.R3.H3
-- Credit: @quenzburn

open Finset

namespace T3

lemma odd_mem (n p : ℕ) (hp : p ∈ n.primeFactors.erase 2) : Odd p :=
  (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).eq_two_or_odd'.resolve_left (ne_of_mem_erase hp)

lemma one_le_v2 (n p : ℕ) (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  have ho : Odd (p ^ n.factorization p) := (odd_mem n p hp).pow
  have he : 2 ∣ 1 + p ^ n.factorization p := by
    rw [← even_iff_two_dvd]; exact (odd_one.add_odd ho)
  exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1 he

lemma v2_eq (n : ℕ) (hn : 0 < n) (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have h2 := congrArg (fun x => x.factorization 2) h
  rw [Nat.factorization_prod (fun p _ => by omega), Nat.factorization_mul (by norm_num) hn.ne',
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two, Finset.sum_apply'] at h2
  by_cases h2P : 2 ∈ n.primeFactors
  · rw [← sum_erase _ (a := 2)] at h2
    · omega
    · have ha : 1 ≤ n.factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.ne').1 (Nat.dvd_of_mem_primeFactors h2P)
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact Even.one_add (Nat.even_pow.2 ⟨even_two, by omega⟩)
  · rw [erase_eq_of_notMem h2P]; omega

lemma card_le (n : ℕ) (hn : 0 < n) (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  rw [v2_eq n hn h, card_eq_sum_ones]
  exact sum_le_sum fun p hp => one_le_v2 n p hp

lemma v2_dvd2 (d r : ℕ) (hd : d ≠ 0) (hr : r ≠ 0) (h1 : d ∣ 2 * r) (h2 : ¬ d ∣ r) :
    d.factorization 2 = r.factorization 2 + 1 := by
  have hle : d.factorization 2 ≤ r.factorization 2 + 1 := by
    have := (Nat.factorization_le_iff_dvd hd (by omega)).2 h1 2
    rw [Nat.factorization_mul (by norm_num) hr, Finsupp.add_apply,
      Nat.prime_two.factorization_self] at this
    omega
  by_contra hne
  have hle' : d.factorization 2 ≤ r.factorization 2 := by omega
  apply h2
  have hA : 2 ^ d.factorization 2 ∣ r :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hr).2 hle'
  have hcop : Nat.Coprime 2 (ordCompl[2] d) := Nat.coprime_ordCompl Nat.prime_two hd
  have hB : ordCompl[2] d ∣ r := by
    have : ordCompl[2] d ∣ 2 * r := dvd_trans (Nat.ordCompl_dvd d 2) h1
    exact hcop.symm.dvd_of_dvd_mul_left this
  have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left _ hcop) hA hB
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at this

lemma ord_q (a q : ℕ) (ha : 1 ≤ a) (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) :
    2 ^ (a.factorization 2 + 1) ∣ q - 1 ∧ 2 ^ (a.factorization 2 + 1) + 1 ≤ q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : Even (2 ^ a) := Nat.even_pow.2 ⟨even_two, by omega⟩
    rw [← even_iff_two_dvd] at hd
    exact (Nat.not_even_iff_odd.mpr this.add_one) hd
  have hz : ((2 : ZMod q) ^ a) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).2 hd
    push_cast at this; exact this
  have hneg : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this
    exact hq2 this
  set o := orderOf (2 : ZMod q)
  have ho1 : o ∣ 2 * a := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul', hneg]; norm_num
  have ho2 : ¬ o ∣ a := by
    rw [orderOf_dvd_iff_pow_eq_one, hneg]
    intro h
    apply h2ne
    have : (2 : ZMod q) = 1 + 1 := by norm_num
    rw [this]; nth_rewrite 1 [← h]; ring
  have ho3 : o ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  have hoz : o ≠ 0 := by
    intro h0; rw [h0] at ho1; omega
  have hv := v2_dvd2 o a hoz (by omega) ho1 ho2
  have hdo : 2 ^ (a.factorization 2 + 1) ∣ o := by
    rw [← hv]; exact Nat.ordProj_dvd o 2
  have hdd := dvd_trans hdo ho3
  refine ⟨hdd, ?_⟩
  have := Nat.le_of_dvd (by have := hq.two_le; omega) hdd
  omega
open Finset
lemma prodP_eq (n : ℕ) (g : ℕ → ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), g (p ^ n.factorization p) =
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), g p := by
  refine prod_congr rfl fun p hp => ?_
  rw [(mem_filter.1 hp).2.2, pow_one]
end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R3.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R3.H3
  exact T3.card_le
