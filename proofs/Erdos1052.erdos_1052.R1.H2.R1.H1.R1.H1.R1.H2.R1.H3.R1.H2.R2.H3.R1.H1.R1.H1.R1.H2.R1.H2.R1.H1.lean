import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @quenzburn
-- Structure adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H2 (credit there: @ReSparkOS, PR #59289); new forced-prime chains.
-- Each class is empty, so A = 0 works: a is an odd multiple of d, so 2^d + 1 divides 2^a + 1,
-- and the balance-equation facts force simple primes that give a contradiction.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

set_option maxRecDepth 100000 in
/-- `a` is not an odd multiple of `668` when a power of `3` is the only repeated odd prime power. -/
theorem k_d668 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 668 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 668 = (2 ^ 200) ^ 3 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g482851777 : 482851777 ∈ P :=
    S2 482851777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 482851777 (by norm_num))
  have g670297921 : 670297921 ∈ P :=
    S2 670297921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 670297921 (by norm_num))
  have g241425889 : 241425889 ∈ P :=
    S1 241425889 (by norm_num) (by norm_num) (hnz (by norm_num)) 482851777 g482851777 (by norm_num)
  have g19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 670297921 g670297921 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 241425889 g241425889 19 g19 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff => ?_⟩
  intro hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7 hh8 hh9 hh10 hh11 hh12 hh13 hh14 hh15 hh16
  have hcls := hh4
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 668) = 668 := by
    rw [ha]; norm_num at hcls ⊢; omega
  exact OMA.Helpers.k_d668 hP E (two_pow_add_one_dvd_of_odd_mul (d := 668) hD)
