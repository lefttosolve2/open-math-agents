import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# No abundant number in the support-ten branch without further primes below 33

Compare the divisor sum to the number one prime at a time. The contribution
of 3 is exactly 4/3. Each other prime p contributes at most p/(p−1).
Give every prime a baseline factor 53/52 and allow the possible exceptions
3, 5, 37, 41, 43 and 47 once each. Even with all six the ratio is below 2.
-/
namespace OMA.E470SparseFive
open Finset

private def small : Finset ℕ := {3,5,37,41,43,47}
private def top (p : ℕ) := if p = 3 then 4*52 else p*52
private def bot (p : ℕ) := if p = 3 then 3*53 else (p-1)*53

private lemma geom (q p a : ℕ) (hp : q+1 ≤ p) :
    q * (∑ i ∈ range (a+1), p^i) ≤ (q+1)*p^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, mul_add, add_mul, one_mul, pow_succ]
    have hh := Nat.mul_le_mul_right (p^a) hp
    rw [mul_comm p] at hh
    omega

private lemma pad (T : Finset ℕ) (m n : ℕ)
    (h : (∏ p ∈ T, if p ∈ small then bot p else 1) * m ≤
         (∏ p ∈ T, if p ∈ small then top p else 1) * n) :
    (∏ p ∈ small, bot p) * m ≤ (∏ p ∈ small, top p) * n := by
  rw [prod_ite_mem,prod_ite_mem] at h
  have hs : T ∩ small ⊆ small := inter_subset_right
  have hd : (∏ p ∈ small \ (T ∩ small), bot p) ≤ (∏ p ∈ small \ (T ∩ small), top p) := by
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro p hm
    have ht : ∀ p ∈ small, bot p ≤ top p := by decide
    exact ht p (mem_sdiff.mp hm).1
  have hh := Nat.mul_le_mul hd h
  rwa [← mul_assoc, ← mul_assoc _ _ n, prod_sdiff hs, prod_sdiff hs] at hh

theorem solve : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ ho ha _ h3 hc h9 _ h7 _ _ hs
  have hn := ho.pos.ne'
  have hthree : n.factorization 3 = 1 := by
    have hlt : ¬2 ≤ n.factorization 3 := fun he => h9
      ((Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr he)
    have := Nat.prime_three.factorization_pos_of_dvd hn h3
    omega
  have bound (p : ℕ) (h : p ∈ n.primeFactors) :
      (if p ∈ small then bot p else 1) * (52 * (∑ i ∈ range (n.factorization p + 1), p^i)) ≤
      (if p ∈ small then top p else 1) * (53 * p^(n.factorization p)) := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    by_cases he : p = 3
    · subst p; rw [hthree]; decide
    by_cases hsmall : p ∈ small
    · rw [if_pos hsmall,if_pos hsmall,top,bot,if_neg he,if_neg he]
      have hlo := hp.two_le
      have hr := geom (p-1) p (n.factorization p) (by omega)
      rw [show p-1+1 = p by omega] at hr
      rw [show (p-1)*53*(52*(∑ i ∈ range (n.factorization p+1),p^i)) =
           2756*((p-1)*(∑ i ∈ range (n.factorization p+1),p^i)) by ring,
          show p*52*(53*p^(n.factorization p)) = 2756*(p*p^(n.factorization p)) by ring]
      exact Nat.mul_le_mul_left _ hr
    rw [if_neg hsmall,if_neg hsmall,one_mul,one_mul]
    apply geom
    by_contra! hlt
    have htest : ∀ p : Fin 53, Nat.Prime p.val → p.val ∉ small →
        p.val = 2 ∨ p.val = 7 ∨ p.val = 11 ∨ p.val = 13 ∨ p.val = 17 ∨
        p.val = 19 ∨ p.val = 23 ∨ p.val = 29 ∨ p.val = 31 := by decide +kernel
    have sub := htest ⟨p,hlt⟩ hp hsmall
    simp only at sub
    obtain ⟨h11,h13,h17,h19,h23,h29,h31⟩ := hs
    have h2 := ho.not_two_dvd_nat
    rcases sub with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  have hh := prod_le_prod (s:=n.primeFactors) (fun _ _ => Nat.zero_le _) bound
  simp only [prod_mul_distrib,prod_const,hc] at hh
  have hpow : (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn
  rw [hpow, ← Nat.sum_divisors hn] at hh
  have hfinal := pad _ _ _ hh
  have hsigma := Nat.abundant_iff_sum_divisors.mp ha
  have hnum : (∏ p ∈ small, top p) = 1212277240652840960 := by decide
  have hden : (∏ p ∈ small, bot p) = 739956309717219840 := by decide
  rw [hnum,hden] at hfinal
  omega
end OMA.E470SparseFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1.H1 := OMA.E470SparseFive.solve
