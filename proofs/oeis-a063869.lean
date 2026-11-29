import OMAStatements.S_oeis_a063869

/-!
# A063869: sigma(x) is never 3 ^ n for n > 1 (unconditional proof)

AI-assisted (Claude). Credit: @timlantin. Statement credit: @gaudinfrederic.

Proof: sigma is multiplicative, so for each prime power p ^ e exactly dividing x,
sigma(p ^ e) = 1 + p + ... + p ^ e divides 3 ^ n and is a power of 3.
Lifting the exponent at 3 on p ^ (e + 1) - 1 = sigma(p ^ e) * (p - 1) bounds
sigma(p ^ e) by e + 1 (p = 1 mod 3) or by (p + 1) * (e + 1) / 2 (p = 2 mod 3),
forcing p = 2 and e = 1. Hence x is 1 or 2 and sigma(x) is 1 or 3.
-/

namespace OMA.P063869

open Finset

lemma sum_gt (p : ℕ) (hp : 2 ≤ p) (e : ℕ) :
    e + 2 < ∑ i ∈ range (e + 2), p ^ i := by
  induction e with
  | zero => simp [Finset.sum_range_succ]; omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
    omega

lemma sum_gt2 (p : ℕ) (hp : 2 ≤ p) (m : ℕ) :
    (p + 1) * (m + 2) < ∑ i ∈ range (2 * (m + 2)), p ^ i := by
  induction m with
  | zero =>
    simp [Finset.sum_range_succ]
    nlinarith [Nat.pow_le_pow_left hp 2, Nat.pow_le_pow_left hp 3, pow_succ p 2]
  | succ k ih =>
    rw [show 2 * (k + 1 + 2) = 2 * (k + 2) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have h1 : 1 ≤ p ^ (2 * (k + 2)) := Nat.one_le_pow _ _ (by omega)
    have h2 : p ^ (2 * (k + 2) + 1) = p ^ (2 * (k + 2)) * p := pow_succ _ _
    have h3 : p ≤ p ^ (2 * (k + 2)) * p := Nat.le_mul_of_pos_left _ h1
    have h4 : (p + 1) * (k + 1 + 2) = (p + 1) * (k + 2) + p + 1 := by ring
    omega

lemma key (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (j : ℕ)
    (h : ∑ i ∈ range (e + 1), p ^ i = 3 ^ j) : p = 2 ∧ e = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hgeo : (∑ i ∈ range (e + 1), p ^ i) * (p - 1) + 1 = p ^ (e + 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simpa using geom_sum_mul_add q (e + 1)
  have hS : e + 1 < ∑ i ∈ range (e + 1), p ^ i := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    exact sum_gt p hp2 k
  rw [h] at hgeo hS
  have hj : j ≠ 0 := by
    rintro rfl
    simp at hS
  have h3S : 3 ∣ 3 ^ j := dvd_pow_self 3 hj
  have hdvd : 3 ∣ p ^ (e + 1) - 1 := by
    have : p ^ (e + 1) - 1 = 3 ^ j * (p - 1) := by omega
    rw [this]
    exact Dvd.dvd.mul_right h3S _
  have hpos : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  have hmod : p ^ (e + 1) % 3 = 1 := by omega
  have hvS : padicValNat 3 (3 ^ j * (p - 1)) = j + padicValNat 3 (p - 1) := by
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow]
  have hEq : p ^ (e + 1) - 1 = 3 ^ j * (p - 1) := by omega
  have hp3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hp3 with hp3 | hp3 | hp3
  · exfalso
    rw [Nat.pow_mod, hp3] at hmod
    simp at hmod
  · exfalso
    have hl := padicValNat.pow_sub_pow (p := 3) (by decide) (x := p) (y := 1)
      (by omega) (by omega) (by omega) (n := e + 1) (by omega)
    rw [one_pow, hEq, hvS] at hl
    have hjv : j = padicValNat 3 (e + 1) := by omega
    have hd : 3 ^ j ∣ e + 1 := by
      rw [hjv]
      exact pow_padicValNat_dvd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hsq : p ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, hp3]
    rcases Nat.even_or_odd' (e + 1) with ⟨m, hm | hm⟩
    · have hm0 : m ≠ 0 := by omega
      have hsq1 : 1 < p ^ 2 := by nlinarith
      have hl := padicValNat.pow_sub_pow (p := 3) (by decide) (x := p ^ 2) (y := 1)
        hsq1 (by omega) (by omega) (n := m) hm0
      rw [one_pow, ← pow_mul, ← hm, hEq, hvS] at hl
      have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        have : (q + 1) ^ 2 = q * (q + 1 + 1) + 1 := by ring
        omega
      have h0 : padicValNat 3 (p - 1) = 0 :=
        padicValNat.eq_zero_of_not_dvd (by omega)
      rw [hfac, padicValNat.mul (by omega) (by omega), h0] at hl
      have hjv : j = padicValNat 3 (p + 1) + padicValNat 3 m := by omega
      have hd : 3 ^ j ∣ (p + 1) * m := by
        rw [hjv, pow_add]
        exact Nat.mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd
      have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hd
      have hm1 : m = 1 := by
        by_contra hne
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        have := sum_gt2 p hp2 k
        rw [← hm, h] at this
        omega
      have he1 : e = 1 := by omega
      refine ⟨?_, he1⟩
      subst he1
      rcases hp.eq_two_or_odd with h2 | h2
      · exact h2
      · exfalso
        simp [Finset.sum_range_succ] at h
        have h3odd : 3 ^ j % 2 = 1 := by
          rw [Nat.pow_mod]
          simp
        omega
    · exfalso
      rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, hp3] at hmod
      simp at hmod

lemma prime_dvd (x n : ℕ) (hx : x ≠ 0) (h : ArithmeticFunction.sigma 1 x = 3 ^ n)
    (p : ℕ) (hp : p.Prime) (hpx : p ∣ x) : p = 2 ∧ ∃ m, ¬ 2 ∣ m ∧ x = 2 * m := by
  obtain ⟨e, m, hm, hxe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx p hp.ne_one
  have he : e ≠ 0 := by
    rintro rfl
    apply hm
    simpa [hxe] using hpx
  have hcop : Nat.Coprime (p ^ e) m :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hcop
  rw [← hxe, h] at hmul
  have hd : ArithmeticFunction.sigma 1 (p ^ e) ∣ 3 ^ n := ⟨_, hmul⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hj
  obtain ⟨rfl, rfl⟩ := key p e hp he j hj
  exact ⟨rfl, m, hm, by simpa using hxe⟩

lemma no_prime (m : ℕ) (hm : m ≠ 0) (h : ∀ q, q.Prime → ¬ q ∣ m) : m = 1 := by
  by_contra hne
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hne
  exact h q hq hqm

lemma main_aux (x n : ℕ) (hn : 1 < n) (h : ArithmeticFunction.sigma 1 x = 3 ^ n) :
    False := by
  have h9 : 3 ^ 2 ≤ 3 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have hP := prime_dvd x n hx h
  by_cases h2 : 2 ∣ x
  · obtain ⟨-, m, hm, rfl⟩ := hP 2 Nat.prime_two h2
    have hm1 : m = 1 := by
      apply no_prime m (by rintro rfl; simp at hx)
      intro q hq hqm
      obtain ⟨rfl, -⟩ := hP q hq (Dvd.dvd.mul_left hqm 2)
      exact hm hqm
    subst hm1
    have h3 : ArithmeticFunction.sigma 1 (2 * 1) = 3 := by
      have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
      simpa [Finset.sum_range_succ] using this
    omega
  · have hx1 : x = 1 := by
      apply no_prime x hx
      intro q hq hqx
      obtain ⟨rfl, -⟩ := hP q hq hqx
      exact h2 hqx
    subst hx1
    simp at h
    omega

end OMA.P063869

theorem OMA.solution : type_of% @OMA.S_oeis_a063869.main := by
  rintro ⟨x, n, hn, h⟩
  exact OMA.P063869.main_aux x n hn h
