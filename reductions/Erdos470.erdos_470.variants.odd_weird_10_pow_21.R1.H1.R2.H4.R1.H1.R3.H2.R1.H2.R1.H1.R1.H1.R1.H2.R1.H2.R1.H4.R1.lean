import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-
When 3, 5^5 and 7 divide n, each of its seven remaining prime divisors
has exponent one, and the exponent of 5 is at most six.

Write X for their squarefree product. The proper divisor 3 · 5^4 · 7 · X
must be deficient. This gives the ratio bound in both subproblems and,
by Bernoulli's inequality, X > 142^7. Thus n / (3 · 5^5 · 7 · X) is below
14. Its only possible values are 1 and 5.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

open Finset

def H1 : Prop :=
  ∀ S : Finset ℕ, S.card = 7 → (∀ p ∈ S, p.Prime ∧ 20 ≤ p) →
    142^7 < (∏ p ∈ S, p) →
    24992 * (∏ p ∈ S, (p+1)) < 26250 * (∏ p ∈ S, p) →
    let n := 65625 * (∏ p ∈ S, p)
    n < 10^21 → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → n.Pseudoperfect

def H2 : Prop :=
  ∀ S : Finset ℕ, S.card = 7 → (∀ p ∈ S, p.Prime ∧ 20 ≤ p) →
    142^7 < (∏ p ∈ S, p) →
    24992 * (∏ p ∈ S, (p+1)) < 26250 * (∏ p ∈ S, p) →
    let n := 328125 * (∏ p ∈ S, p)
    n < 10^21 → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → n.Pseudoperfect

open ArithmeticFunction

private lemma pointwise_bound (R p : ℕ) (hR : 0 < R) (hp : 0 < p) :
    (R+1)^(R+1) * p^R ≤ R^R * (p+1)^(R+1) := by
  let x : ℚ := R * ((p:ℚ) + 1) / (((R:ℚ)+1) * p)
  have hx : 0 < x := by unfold x; positivity
  have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ x - 1 by linarith) (R+1)
  have he : 1 + ((R+1 : ℕ) : ℚ) * (x-1) = (R:ℚ) / p := by
    unfold x
    push_cast
    field_simp
    ring
  rw [he, add_sub_cancel] at h
  unfold x at h
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hc : R * ((R+1) * p)^(R+1) ≤ (R * (p+1))^(R+1) * p := by
    exact_mod_cast h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hR hp)
  rw [mul_pow, mul_pow, pow_succ p, pow_succ R] at hc
  nlinarith only [hc]

private lemma lower_bound (T : Finset ℕ) (hc : T.card = 7)
    (hp : ∀ p ∈ T, 0 < p) (R : ℕ) (hR : 0 < R) (hX : (∏ p ∈ T, p) ≤ R^7) :
    (R+1)^7 * (∏ p ∈ T, p) ≤ R^7 * (∏ p ∈ T, (p+1)) := by
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  have hb : ((R+1)^(R+1))^7 * X^R ≤ (R^R)^7 * Y^(R+1) := by
    have h := prod_le_prod (s:=T) (f:=fun p => (R+1)^(R+1) * p^R)
      (g:=fun p => R^R * (p+1)^(R+1)) (fun _ _ => Nat.zero_le _)
      (fun p h => pointwise_bound R p hR (hp p h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc] at h
    exact h
  have hn : ((R+1)^7 * X)^(R+1) ≤ (R^7 * Y)^(R+1) := by
    calc
      _ = (((R+1)^(R+1))^7 * X^R) * X := by
        rw [mul_pow, pow_succ X, ← pow_mul, ← pow_mul, Nat.mul_comm 7]
        ring
      _ ≤ ((R^R)^7 * Y^(R+1)) * R^7 := Nat.mul_le_mul hb hX
      _ = _ := by
        rw [mul_pow, pow_succ (R^7), ← pow_mul, ← pow_mul, Nat.mul_comm 7]
        ring
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by omega)))

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n hn ho ha hdef h3 hcard h9 h5 h7 h11 hv5 hv7
  have hn0 := ho.pos
  have hpow : 5^5 ∣ n := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0.ne').mpr hv5.1
  have hb : 65625 ∣ n :=
    (show Nat.Coprime (3 * 5^5) 7 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 3 (5^5) by decide).mul_dvd_of_dvd_of_dvd h3 hpow) h7
  let A : Finset ℕ := {3,5,7}
  have hA : A ⊆ n.primeFactors := by
    intro p hp
    simp [A] at hp
    rcases hp with rfl | rfl | rfl <;> exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn0.ne'⟩
  let S := n.primeFactors \ A
  have hS : S.card = 7 := by
    unfold S
    rw [card_sdiff_of_subset hA, hcard, show A.card = 3 by decide]
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have hcop (p : ℕ) (hp : p ∈ S) : Nat.Coprime 65625 p := by
    have hne := (mem_sdiff.mp hp).2
    simp [A] at hne
    have hp' := hprime p hp
    change Nat.Coprime (3 * 5^5 * 7) p
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp').mpr (Ne.symm hne.1))
        (((Nat.coprime_primes (by decide : Nat.Prime 5) hp').mpr (Ne.symm hne.2.1)).pow_left 5))
      ((Nat.coprime_primes (by decide : Nat.Prime 7) hp').mpr (Ne.symm hne.2.2))
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hdiv : X ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
  have hx : 0 < X := Nat.pos_of_dvd_of_pos hdiv hn0
  have hcopX : Nat.Coprime 65625 X := Nat.Coprime.prod_right hcop
  have hbig : 65625 * X ∣ n := hcopX.mul_dvd_of_dvd_of_dvd hb hdiv
  have hdvd : 13125 * X ∣ n :=
    dvd_trans (Nat.mul_dvd_mul (by decide : 13125 ∣ 65625) (dvd_refl X)) hbig
  have hlt : 13125 * X < n := by
    have := Nat.le_of_dvd hn0 hbig
    omega
  have hsmall := hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
  unfold Nat.Deficient at hsmall
  have hs : sigma 1 (13125 * X) < 2 * (13125 * X) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig : sigma 1 13125 = 24992 := by
    have h3s : sigma 1 3 = 4 := by
      simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
    have h7s : sigma 1 7 = 8 := by
      simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) (by decide : Nat.Prime 7)
    rw [show 13125 = 3 * 5^4 * 7 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 * 5^4) 7),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 (5^4)),
      h3s, h7s, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S hprime]
    apply prod_congr rfl
    intro p hp
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) (hprime p hp)
  have hratio : 24992 * Y < 26250 * X := by
    have hc : Nat.Coprime 13125 X := Nat.Coprime.of_dvd_left (by decide : 13125 ∣ 65625) hcopX
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, hsig, hsX] at hs
    omega
  have hbound : 142^7 < X := by
    by_contra! h
    have hprod : 143^7 * X ≤ 142^7 * Y :=
      lower_bound S hS (fun p hp => (hprime p hp).pos) 142 (by decide) h
    omega
  have hprime20 (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 20 ≤ p := by
    refine ⟨hprime p hp, ?_⟩
    let Z := ∏ r ∈ S.erase p, r
    have hx' : p * Z = X := mul_prod_erase S (fun r => r) hp
    have hy' : (p+1) * Z ≤ Y := by
      rw [show Y = (p+1) * ∏ r ∈ S.erase p, (r+1) from
        (mul_prod_erase S (fun r => r+1) hp).symm]
      exact Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
    have hh : 24992 * (p+1) < 26250 * p := by
      apply Nat.lt_of_mul_lt_mul_right (a:=Z)
      rw [mul_assoc, mul_assoc, hx']
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hy') hratio
    omega
  obtain ⟨k,hk⟩ := hbig
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (Dvd.intro_left _ hk.symm) hn0
  have hk14 : k < 14 := by
    by_contra! h
    have hle : 65625 * 142^7 * 14 ≤ n := by
      rw [hk]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hbound.le) h
    exact (not_lt_of_ge ((show 10^21 ≤ 65625 * 142^7 * 14 by decide).trans hle)) hn
  have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left k _
  have h2k : ¬ 2 ∣ k := fun h => ho.not_two_dvd_nat (dvd_trans h hkn)
  have h3k : ¬ 3 ∣ k := by
    intro h
    apply h9
    rw [hk]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 3 ∣ 65625) X) h
  have h7k : ¬ 7 ∣ k := by
    intro h
    have hd : 7^2 ∣ n := by
      rw [hk]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 7 ∣ 65625) X) h
    have := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hn0.ne').mp hd
    omega
  have h11k : ¬ 11 ∣ k := fun h => h11 (dvd_trans h hkn)
  have h13k : ¬ 13 ∣ k := by
    intro h
    have hp : 13 ∈ S := mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨by decide, dvd_trans h hkn, hn0.ne'⟩, by decide⟩
    exact (by decide : ¬ 20 ≤ (13:ℕ)) (hprime20 13 hp).2
  have hcases : k = 1 ∨ k = 5 := by
    have hcheck : ∀ i : Fin 14, 0 < i.val → ¬ 2 ∣ i.val → ¬ 3 ∣ i.val →
        ¬ 7 ∣ i.val → ¬ 11 ∣ i.val → ¬ 13 ∣ i.val → i.val = 1 ∨ i.val = 5 := by decide
    exact hcheck ⟨k,hk14⟩ hk0 h2k h3k h7k h11k h13k
  rcases hcases with rfl | rfl
  · rw [mul_one] at hk
    rw [hk] at hn ha hdef ⊢
    exact h1 S hS hprime20 hbound hratio hn ha hdef
  · have he : n = 328125 * X := hk.trans (by ring)
    rw [he] at hn ha hdef ⊢
    exact h2 S hS hprime20 hbound hratio hn ha hdef

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
