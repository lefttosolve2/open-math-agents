import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 488, so 2^488 + 1 divides 2^a + 1.
-- Forced simple primes of n: 43 <- 257 (prime factor of 2^488 + 1); 172636312987669081431188969748662793231505794059 <- 1035817877926014488587133818491976759389034764353 (prime factor of 2^488 + 1).
-- Contradiction: 11 divides both 43 + 1 and 172636312987669081431188969748662793231505794059 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem c5 : Nat.Prime 1742677 := L _ 2 [2, 2, 3, 13, 11171]
@[simp] theorem c4 : Nat.Prime 29039512946627 := L _ 2 [2, 7, 13, 13, 7043, 1742677]
@[simp] theorem c7 : Nat.Prime 132025508897 := L _ 3 [2, 2, 2, 2, 2, 43, 1187, 80833]
@[simp] theorem c6 : Nat.Prime 34905874893880942231853 := L _ 2 [2, 2, 11, 13, 20327, 22739, 132025508897]
@[simp] theorem c3 : Nat.Prime 981624360245576690649742817048370330199387 := L _ 2 [2, 3, 103, 1567, 29039512946627, 34905874893880942231853]
@[simp] theorem c2 : Nat.Prime 151170151477818810360060393825449030850705599 := L _ 11 [2, 7, 11, 981624360245576690649742817048370330199387]
@[simp] theorem prime_172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := L _ 2 [2, 571, 151170151477818810360060393825449030850705599]
@[simp] theorem c10 : Nat.Prime 11795239 := L _ 6 [2, 3, 3, 7, 13, 19, 379]
@[simp] theorem c9 : Nat.Prime 39654649898881 := L _ 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 103, 11795239]
@[simp] theorem c11 : Nat.Prime 30003977429 := L _ 2 [2, 2, 107, 1051, 66701]
@[simp] theorem c8 : Nat.Prime 406910649418155548474076559 := L _ 3 [2, 3, 3, 19, 30003977429, 39654649898881]
@[simp] theorem c14 : Nat.Prime 10272247 := L _ 3 [2, 3, 83, 20627]
@[simp] theorem c13 : Nat.Prime 41088989 := L _ 2 [2, 2, 10272247]
@[simp] theorem c12 : Nat.Prime 23913791599 := L _ 3 [2, 3, 97, 41088989]
@[simp] theorem prime_1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := L _ 3 [2, 2, 2, 2, 2, 2, 23, 29, 61, 40879, 23913791599, 406910649418155548474076559]

/-- `a` is not an odd multiple of `488` when a power of `3` is the only repeated odd prime power. -/
theorem k_d488 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 488 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 488 = (2 ^ 200) ^ 2 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g43 : 43 ∈ P :=
    S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
  have g1035817877926014488587133818491976759389034764353 : 1035817877926014488587133818491976759389034764353 ∈ P :=
    S2 1035817877926014488587133818491976759389034764353 prime_1035817877926014488587133818491976759389034764353 (by norm_num) (hnz (by norm_num)) (R 1035817877926014488587133818491976759389034764353 (by norm_num))
  have g172636312987669081431188969748662793231505794059 : 172636312987669081431188969748662793231505794059 ∈ P :=
    S1 172636312987669081431188969748662793231505794059 prime_172636312987669081431188969748662793231505794059 (by norm_num) (hnz (by norm_num)) 1035817877926014488587133818491976759389034764353 g1035817877926014488587133818491976759389034764353 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 172636312987669081431188969748662793231505794059 g172636312987669081431188969748662793231505794059 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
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
  have hD : n.factorization 2 % (2 * 488) = 488 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d488 hP E (two_pow_add_one_dvd_of_odd_mul (d := 488) hD)
