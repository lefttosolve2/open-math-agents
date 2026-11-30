import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1
-- The class is empty, so A = 0 works: a is an odd multiple of 632, so 2^632 + 1 divides 2^a + 1.
-- Forced simple primes of n: 13 <- 286297736737 (prime factor of 2^632 + 1); 2687 <- 59113 <- 11011451413 <- 286297736737 (prime factor of 2^632 + 1).
-- Contradiction: 7 divides both 13 + 1 and 2687 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.
-- 286297736737 and 11011451413 are certified prime by Lucas certificates checked by the kernel (`luc`).

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- Lucas test: `p + 1` is prime if `p` is the product of the primes in `l`, `a ^ p = 1` and
`a ^ (p / x) ≠ 1` for `x ∈ l` (powers by binary recursion, so that the kernel can check them). -/
theorem luc {p : ℕ} (a : ZMod (p + 1)) (l : List ℕ) (hl : ∀ x ∈ l, x.Prime)
    (h : p = l.prod ∧ npowBinRecAuto p a = 1 ∧ ∀ x ∈ l, npowBinRecAuto (p / x) a ≠ 1) :
    (p + 1).Prime := by
  have e (k) : a ^ k = npowBinRecAuto k a := by
    change npowRecAuto k a = _; rw [npowRec_eq_npowBinRec]
  refine lucas_primality _ a (by simpa [e] using h.2.1) fun q hq hd => ?_
  rw [Nat.add_sub_cancel, h.1, Prime.dvd_prod_iff hq.prime] at hd
  obtain ⟨x, hx, hqx⟩ := hd
  rw [Nat.add_sub_cancel, e, (Nat.prime_dvd_prime_iff_eq hq (hl x hx)).1 hqx]
  exact h.2.2 x hx

/-- `a` is not an odd multiple of `632` when a power of `3` is the only repeated odd prime power. -/
theorem k_d632 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 632 + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  have g := S2 286297736737 (luc 7 [2, 2, 2, 2, 2, 3, 11, 79, 79, 43441] (by norm_num)
    (by decide +kernel)) (by norm_num) (by simp) ((Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans hd)
  have g13 := S1 13 (by norm_num) (by norm_num) (by simp) _ g (by norm_num)
  have g1 := S1 11011451413 (luc 11 [2, 2, 3, 13, 17, 17, 244243] (by norm_num) (by decide +kernel))
    (by norm_num) (by simp) _ g (by norm_num)
  have g59113 := S1 59113 (by norm_num) (by norm_num) (by simp) _ g1 (by norm_num)
  have g2687 := S1 2687 (by norm_num) (by norm_num) (by simp) _ g59113 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (by simp) 13 g13 2687 g2687 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1.H1 := by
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
  exact OMA.Helpers.k_d632 hP E (two_pow_add_one_dvd_of_odd_mul (d := 632) (by rwa [ha]))
