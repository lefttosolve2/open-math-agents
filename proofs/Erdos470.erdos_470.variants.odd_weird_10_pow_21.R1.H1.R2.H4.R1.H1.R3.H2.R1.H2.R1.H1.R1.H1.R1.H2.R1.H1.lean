import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
Choose a divisor B = 3 · 5^a · 7^b from the given list. Of the seven primes
outside {3, 5, 7}, omit the largest and let X be the product of the other six.
If B · R^7 ≥ 10^21 then X ≤ R^6. Bernoulli's inequality now yields
σ(X) / X ≥ ((R+1)/R)^6, making the proper divisor B · X non-deficient.

The use of Bernoulli's inequality is inspired by the high-valuation step
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.
-/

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

private lemma lower_bound (T : Finset ℕ) (hc : T.card = 6)
    (hp : ∀ p ∈ T, 0 < p) (R : ℕ) (hR : 0 < R) (hX : (∏ p ∈ T, p) ≤ R^6) :
    (R+1)^6 * (∏ p ∈ T, p) ≤ R^6 * (∏ p ∈ T, (p+1)) := by
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  have hb : ((R+1)^(R+1))^6 * X^R ≤ (R^R)^6 * Y^(R+1) := by
    have h := prod_le_prod (s:=T) (f:=fun p => (R+1)^(R+1) * p^R)
      (g:=fun p => R^R * (p+1)^(R+1)) (fun _ _ => Nat.zero_le _)
      (fun p h => pointwise_bound R p hR (hp p h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc] at h
    exact h
  have hn : ((R+1)^6 * X)^(R+1) ≤ (R^6 * Y)^(R+1) := by
    calc
      _ = (((R+1)^(R+1))^6 * X^R) * X := by
        rw [mul_pow, pow_succ X, ← pow_mul, ← pow_mul, Nat.mul_comm 6]
        ring
      _ ≤ ((R^R)^6 * Y^(R+1)) * R^6 := Nat.mul_le_mul hb hX
      _ = _ := by
        rw [mul_pow, pow_succ (R^6), ← pow_mul, ← pow_mul, Nat.mul_comm 6]
        ring
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by omega)))

private def base (a b : ℕ) := 3 * 5^a * 7^b

private lemma coprime_seven (a b : ℕ) : Nat.Coprime (3 * 5^a) (7^b) :=
  Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 7).pow_right _)
    ((by decide : Nat.Coprime 5 7).pow _ _)

private lemma sigma_base (a b : ℕ) :
    sigma 1 (base a b) = 4 * (∑ i ∈ range (a+1), 5^i) * (∑ i ∈ range (b+1), 7^i) := by
  have h3 : sigma 1 3 = 4 := by
    simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
  rw [base, isMultiplicative_sigma.map_mul_of_coprime (coprime_seven a b),
      isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow_right a),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 5), sigma_one_apply_prime_pow (by decide : Nat.Prime 7), h3]

private lemma exclude (n : ℕ) (hn : 0 < n) (hsize : n < 10^21)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (hcard : n.primeFactors.card = 10)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (a b R : ℕ) (ha : 5^a ∣ n) (hb : 7^b ∣ n) (hR : 0 < R)
    (hcut : 10^21 ≤ base a b * R^7)
    (hsig : 2 * base a b * R^6 ≤ sigma 1 (base a b) * (R+1)^6) : False := by
  let B := base a b
  have hB : B ∣ n := (coprime_seven a b).mul_dvd_of_dvd_of_dvd
    (((by decide : Nat.Coprime 3 5).pow_right a).mul_dvd_of_dvd_of_dvd h3 ha) hb
  let A : Finset ℕ := {3,5,7}
  have hA : A ⊆ n.primeFactors := by
    intro p hp
    simp [A] at hp
    rcases hp with rfl | rfl | rfl <;> exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn.ne'⟩
  let S := n.primeFactors \ A
  have hS : S.card = 7 := by
    unfold S
    rw [card_sdiff_of_subset hA, hcard, show A.card = 3 by decide]
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have hcop (p : ℕ) (hp : p ∈ S) : B.Coprime p := by
    have hne := (mem_sdiff.mp hp).2
    simp [A] at hne
    have hp' := hprime p hp
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp').mpr (Ne.symm hne.1))
        (((Nat.coprime_primes (by decide : Nat.Prime 5) hp').mpr (Ne.symm hne.2.1)).pow_left a))
      (((Nat.coprime_primes (by decide : Nat.Prime 7) hp').mpr (Ne.symm hne.2.2)).pow_left b)
  have hne : S.Nonempty := card_pos.mp (by omega)
  let q := S.max' hne
  have hq : q ∈ S := S.max'_mem hne
  let T := S.erase q
  have hT : T.card = 6 := by unfold T; rw [card_erase_of_mem hq, hS]
  have hsub : T ⊆ S := erase_subset q S
  let X := ∏ p ∈ T, p
  have hd : B * X * q ∣ n := by
    have hdiv : (∏ p ∈ S, p) ∣ n :=
      dvd_trans (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
    rw [mul_assoc, show X * q = ∏ p ∈ S, p from prod_erase_mul _ (fun p => p) hq]
    exact (Nat.Coprime.prod_right hcop).mul_dvd_of_dvd_of_dvd hB hdiv
  have hle := Nat.le_of_dvd hn hd
  have hX : X ≤ R^6 := by
    by_cases h : q ≤ R
    · rw [← hT]
      exact prod_le_pow_card T (fun p => p) R (fun p hp => (S.le_max' p (hsub hp)).trans h)
    · by_contra! h'
      have hbad : B * R^7 ≤ B * X * q := by
        rw [pow_succ, ← mul_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left B h'.le) (by omega)
      exact (not_lt_of_ge (hcut.trans (hbad.trans hle))) hsize
  have hdvd : B * X ∣ n := dvd_trans (dvd_mul_right _ _) hd
  have hlt : B * X < n := by
    have hpos := Nat.pos_of_dvd_of_pos hdvd hn
    have hh := Nat.mul_lt_mul_of_pos_left (hprime q hq).one_lt hpos
    rw [mul_one] at hh
    exact hh.trans_le hle
  have hsmall := hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
  unfold Nat.Deficient at hsmall
  have hlow : sigma 1 (B * X) < 2 * (B * X) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hBX : B.Coprime X := Nat.Coprime.prod_right (fun p hp => hcop p (hsub hp))
  have hsX : sigma 1 X = ∏ p ∈ T, (p+1) := by
    unfold X
    rw [isMultiplicative_sigma.map_prod_of_prime T (fun p hp => hprime p (hsub hp))]
    apply prod_congr rfl
    intro p hp
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) (hprime p (hsub hp))
  have hprod : (R+1)^6 * X ≤ R^6 * sigma 1 X := by
    rw [hsX]
    exact lower_bound T hT (fun p hp => (hprime p (hsub hp)).pos) R hR hX
  have hhigh : 2 * (B * X) * R^6 ≤ sigma 1 (B * X) * R^6 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hBX]
    calc
      _ = (2 * B * R^6) * X := by ring
      _ ≤ sigma 1 B * (R+1)^6 * X := Nat.mul_le_mul_right _ hsig
      _ = sigma 1 B * ((R+1)^6 * X) := by ring
      _ ≤ sigma 1 B * (R^6 * sigma 1 X) := Nat.mul_le_mul_left _ hprod
      _ = _ := by ring
  exact (not_lt_of_ge hhigh) (Nat.mul_lt_mul_of_pos_right hlow (by positivity))

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hn ho _ hdef h3 hcard _ h5 h7 _ h
  exfalso
  have he := exclude n ho.pos hn hdef hcard h3 h5 h7
  rcases h with h8 | ⟨h2,h5'⟩ | ⟨h3',h3''⟩ | ⟨h5',h2⟩ | h8
  · exact he 1 8 80 h5 h8 (by decide) (by decide) (by rw [sigma_base]; decide)
  · exact he 2 5 150 h2 h5' (by decide) (by decide) (by rw [sigma_base]; decide)
  · exact he 3 3 190 h3' h3'' (by decide) (by decide) (by rw [sigma_base]; decide)
  · exact he 5 2 180 h5' h2 (by decide) (by decide) (by rw [sigma_base]; decide)
  · exact he 8 1 110 h8 h7 (by decide) (by decide) (by rw [sigma_base]; decide)
