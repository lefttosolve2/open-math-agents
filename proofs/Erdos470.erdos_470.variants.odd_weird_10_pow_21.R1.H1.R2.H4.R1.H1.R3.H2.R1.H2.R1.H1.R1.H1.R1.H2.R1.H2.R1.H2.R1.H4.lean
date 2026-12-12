import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
Divide the base 3·5²·7⁴ by 7². This gives a deficient proper divisor containing
3675 and all seven other distinct primes. The Bernoulli lower bound on
its divisor sum forces their product above 178^7, exceeding the size cap.
-/
namespace OMA.E470TwoFour
open Finset ArithmeticFunction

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
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro n hn ho ha hdef h3 hcard h9 h5 h7 h11 hv5 hv7
  have hn0 := ho.pos
  have hpow : 5^2 ∣ n := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0.ne').mpr hv5.ge
  have hpow7 : 7^4 ∣ n := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hn0.ne').mpr hv7.ge
  have hb : 180075 ∣ n :=
    (show Nat.Coprime (3 * 5^2) (7^4) by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 3 (5^2) by decide).mul_dvd_of_dvd_of_dvd h3 hpow) hpow7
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
  have hcop (p : ℕ) (hp : p ∈ S) : Nat.Coprime 180075 p := by
    have hne := (mem_sdiff.mp hp).2
    simp [A] at hne
    have hp' := hprime p hp
    change Nat.Coprime (3 * 5^2 * 7^4) p
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp').mpr (Ne.symm hne.1))
        (((Nat.coprime_primes (by decide : Nat.Prime 5) hp').mpr (Ne.symm hne.2.1)).pow_left 2))
      (((Nat.coprime_primes (by decide : Nat.Prime 7) hp').mpr (Ne.symm hne.2.2)).pow_left 4)
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hdiv : X ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
  have hx : 0 < X := Nat.pos_of_dvd_of_pos hdiv hn0
  have hcopX : Nat.Coprime 180075 X := Nat.Coprime.prod_right hcop
  have hbig : 180075 * X ∣ n := hcopX.mul_dvd_of_dvd_of_dvd hb hdiv
  have hdvd : 3675 * X ∣ n :=
    dvd_trans (Nat.mul_dvd_mul (by decide : 3675 ∣ 180075) (dvd_refl X)) hbig
  have hlt : 3675 * X < n := by
    have := Nat.le_of_dvd hn0 hbig
    omega
  have hsmall := hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
  unfold Nat.Deficient at hsmall
  have hs : sigma 1 (3675 * X) < 2 * (3675 * X) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig : sigma 1 3675 = 7068 := by
    have h3s : sigma 1 3 = 4 := by
      simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
    have h7s : sigma 1 (7^2) = 57 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]; decide
    rw [show 3675 = 3 * 5^2 * 7^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 * 5^2) (7^2)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 (5^2)),
      h3s, h7s, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S hprime]
    apply prod_congr rfl
    intro p hp
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) (hprime p hp)
  have hratio : 7068 * Y < 7350 * X := by
    have hc : Nat.Coprime 3675 X := Nat.Coprime.of_dvd_left (by decide : 3675 ∣ 180075) hcopX
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, hsig, hsX] at hs
    omega
  have hbound : 178^7 < X := by
    by_contra! h
    have hprod : 179^7 * X ≤ 178^7 * Y :=
      lower_bound S hS (fun p hp => (hprime p hp).pos) 178 (by decide) h
    omega
  have hle := Nat.le_of_dvd hn0 hbig
  exfalso
  clear * - hn hle hbound
  omega

end OMA.E470TwoFour

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := OMA.E470TwoFour.solve_all
