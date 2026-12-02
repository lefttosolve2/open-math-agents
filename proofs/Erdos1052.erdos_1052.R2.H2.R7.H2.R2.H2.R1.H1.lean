import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1

/- References:
None beyond Mathlib.
-/

/-! A congruence sieve for the exponent in the unitary perfect number reduction. -/

open scoped BigOperators

private lemma minus_factor_residues (t : ℕ)
    (h : 5 ∣ 1 + 2 * 2^t * (2^t - 1)) : t % 4 = 1 ∨ t % 4 = 2 := by
  let x : ℕ := 2^t
  have hx : 1 ≤ x := Nat.one_le_pow t 2 (by decide)
  have hshift : 1 + 2 * x * x + 3 * x = (1 + 2 * x * (x - 1)) + 5 * x := by
    calc
      _ = 1 + 2 * x * ((x - 1) + 1) + 3 * x := by rw [Nat.sub_add_cancel hx]
      _ = _ := by ring
  have hdvd : 5 ∣ 1 + 2 * x * x + 3 * x := by
    rw [hshift]
    exact dvd_add h (dvd_mul_right 5 x)
  have hperiod : x ≡ 2^(t % 4) [MOD 5] := by
    dsimp [x]
    conv_lhs => rw [show t = 4 * (t / 4) + t % 4 by omega, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using
      (((by decide : (2 : ℕ)^4 ≡ 1 [MOD 5]).pow (t / 4)).mul (Nat.ModEq.refl (2^(t % 4))))
  have hpoly := ((Nat.ModEq.refl 1).add (((Nat.ModEq.refl 2).mul hperiod).mul hperiod)).add
    ((Nat.ModEq.refl 3).mul hperiod)
  have hdivzero : 1 + 2 * x * x + 3 * x ≡ 0 [MOD 5] :=
    Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hzero : (1 + 2 * 2^(t % 4) * 2^(t % 4) + 3 * 2^(t % 4)) % 5 = 0 :=
    hpoly.symm.trans hdivzero
  have ht : t % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize t % 4 = r at ht hzero ⊢
  interval_cases r <;> norm_num at hzero
  all_goals omega

private lemma divisor_mod_three {n k h : ℕ} {T : Finset ℕ} (hn : n ≠ 0)
    (hT : ∀ p ∈ T, p.Prime ∧ p % 3 = 1)
    (hd : n ∣ (19^k * 181^h) * ∏ p ∈ T, p) : n ≡ 1 [MOD 3] := by
  have hfactor : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  rw [← hfactor]
  refine Finset.prod_induction _ (fun a : ℕ => a ≡ 1 [MOD 3]) ?_ (Nat.ModEq.refl 1) ?_
  · intro a b ha hb
    simpa only [mul_one] using ha.mul hb
  · intro p hp
    obtain ⟨hpPrime, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    have hpmod : p ≡ 1 [MOD 3] := by
      rcases hpPrime.dvd_mul.mp (hpn.trans hd) with hfixed | hprod
      · rcases hpPrime.dvd_mul.mp hfixed with h19 | h181
        · rw [(Nat.prime_dvd_prime_iff_eq hpPrime (by norm_num : Nat.Prime 19)).mp
            (hpPrime.dvd_of_dvd_pow h19)]
          decide
        · rw [(Nat.prime_dvd_prime_iff_eq hpPrime (by norm_num : Nat.Prime 181)).mp
            (hpPrime.dvd_of_dvd_pow h181)]
          decide
      · obtain ⟨q, hq, hpq⟩ := (hpPrime.prime.dvd_finsetProd_iff _).mp hprod
        rw [(Nat.prime_dvd_prime_iff_eq hpPrime (hT q hq).1).mp hpq]
        exact (hT q hq).2
    simpa only [one_pow] using hpmod.pow (n.factorization p)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1.H1 := by
  intro t k h T hT hminus hplus
  rcases minus_factor_residues t hminus with ht | ht
  · exact ht
  exfalso
  have hEven : t = 2 * (t / 2) := by omega
  have hpow : (2 : ℕ)^t ≡ 1 [MOD 3] := by
    conv_lhs => rw [hEven, pow_mul]
    simpa only [one_pow] using (by decide : (2 : ℕ)^2 ≡ 1 [MOD 3]).pow (t / 2)
  have htwo : 1 + 2 * 2^t * (2^t + 1) ≡ 2 [MOD 3] := by
    exact ((Nat.ModEq.refl 1).add
      (((Nat.ModEq.refl 2).mul hpow).mul (hpow.add (Nat.ModEq.refl 1)))).trans
      (by decide)
  have hone := divisor_mod_three (by positivity) hT hplus
  exact (by decide : ¬ (1 ≡ 2 [MOD 3])) (hone.symm.trans htwo)
