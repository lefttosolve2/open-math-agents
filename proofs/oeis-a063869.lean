import OMAStatements.S_oeis_a063869
import Mathlib

namespace OMA.P

/-- Geometric sums: the sum of the first `a` powers divides the sum of the first `a * b` powers. -/
lemma G (x a : ℕ) : ∀ b : ℕ, (∑ i ∈ Finset.range a, x ^ i) ∣ ∑ i ∈ Finset.range (a * b), x ^ i := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a * (b + 1) = a * b + a by ring, Finset.sum_range_add]
    apply dvd_add ih
    have e : ∑ i ∈ Finset.range a, x ^ (a * b + i) = x ^ (a * b) * ∑ i ∈ Finset.range a, x ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
    rw [e]
    exact dvd_mul_left _ _

lemma mod8 (m : ℕ) : 3 ^ m % 8 = 1 ∨ 3 ^ m % 8 = 3 := by
  induction m with
  | zero => left; rfl
  | succ m ih =>
    rw [pow_succ]
    rcases ih with h | h <;> omega

lemma pow1 (p : ℕ) (hp : p % 3 = 1) (i : ℕ) : p ^ i % 3 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hp]

lemma sum1 (p : ℕ) (hp : p % 3 = 1) (N : ℕ) : (∑ i ∈ Finset.range N, p ^ i) % 3 = N % 3 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow1 p hp]
    omega

lemma pow2 (p : ℕ) (hp : p % 3 = 2) (N : ℕ) : p ^ N % 3 = 1 + N % 2 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]
    have h := Nat.mod_two_eq_zero_or_one N
    rcases h with h | h <;> rw [h] <;> omega

lemma sum2 (p : ℕ) (hp : p % 3 = 2) (N : ℕ) : (∑ i ∈ Finset.range N, p ^ i) % 3 = N % 2 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow2 p hp]
    have h := Nat.mod_two_eq_zero_or_one N
    rcases h with h | h <;> rw [h] <;> omega

lemma sum0 (k : ℕ) : (∑ i ∈ Finset.range (k + 1), 3 ^ i) % 3 = 1 := by
  rw [Finset.sum_range_succ']
  have e : ∑ i ∈ Finset.range k, 3 ^ (i + 1) = 3 * ∑ i ∈ Finset.range k, 3 ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, mul_comm]
  rw [e]
  omega

/-- A prime power whose divisor sum is a positive power of three is `2 ^ 1`. -/
lemma L (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hS : ∑ i ∈ Finset.range (k + 1), p ^ i = 3 ^ m) : p = 2 ∧ k = 1 := by
  have h3 : (∑ i ∈ Finset.range (k + 1), p ^ i) % 3 = 0 := by
    rw [hS]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
  have hp2 := hp.two_le
  have hcase : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hcase with h0 | h1 | h2
  · exfalso
    have hp3 : p = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
    subst hp3
    rw [sum0] at h3
    omega
  · exfalso
    rw [sum1 p h1] at h3
    obtain ⟨b, hb⟩ : ∃ b, k + 1 = 3 * b := ⟨(k + 1) / 3, by omega⟩
    have hd := G p 3 b
    rw [← hb, hS] at hd
    have e3 : ∑ i ∈ Finset.range 3, p ^ i = 1 + p + p ^ 2 := by
      simp [Finset.sum_range_succ]
    rw [e3] at hd
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    obtain ⟨t, ht⟩ : ∃ t, p = 3 * t + 1 := ⟨p / 3, by omega⟩
    have e9 : 1 + p + p ^ 2 = 9 * (t * t + t) + 3 := by rw [ht]; ring
    rcases j with _ | _ | j
    · rw [pow_zero] at hj
      have : 0 < p ^ 2 := by positivity
      omega
    · rw [zero_add, pow_one] at hj
      have : 0 < p ^ 2 := by positivity
      omega
    · have h9 : 3 ^ (j + 1 + 1) = 9 * 3 ^ j := by ring
      rw [h9, e9] at hj
      omega
  · rw [sum2 p h2] at h3
    obtain ⟨b, hb⟩ : ∃ b, k + 1 = 2 * b := ⟨(k + 1) / 2, by omega⟩
    have hd := G p 2 b
    rw [← hb, hS] at hd
    have e2 : ∑ i ∈ Finset.range 2, p ^ i = 1 + p := by
      simp [Finset.sum_range_succ]
    rw [e2] at hd
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    have hodd : Odd (3 ^ j) := Odd.pow (by decide)
    have hpe : Even p := by
      obtain ⟨c, hc⟩ := hodd
      exact ⟨c, by omega⟩
    have hp2' : p = 2 := (Nat.Prime.even_iff hp).1 hpe
    refine ⟨hp2', ?_⟩
    subst hp2'
    by_contra hk1
    have hk2 : 3 ≤ k + 1 := by omega
    have hgeo : ∑ i ∈ Finset.range (k + 1), 2 ^ i = 2 ^ (k + 1) - 1 := by
      have := Nat.geomSum_eq (le_refl 2) (k + 1)
      simpa using this
    rw [hgeo] at hS
    have h8 : 8 ∣ 2 ^ (k + 1) := by
      have : (2 : ℕ) ^ 3 ∣ 2 ^ (k + 1) := pow_dvd_pow 2 hk2
      simpa using this
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    have hm8 := mod8 m
    omega

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a063869.main := by
  rintro ⟨x, n, hn, hσ⟩
  have h9 : 9 ≤ 3 ^ n := by
    have : 3 ^ 2 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa using this
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hσ
    omega
  have claim : ∀ p : ℕ, p.Prime → p ∣ x → p = 2 ∧ ∃ y, x = 2 * y ∧ ¬ 2 ∣ y := by
    intro p hp hpx
    obtain ⟨k, y, hy, hxe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx0 p hp.ne_one
    have hk : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero, one_mul] at hxe
      rw [hxe] at hpx
      exact hy hpx
    have hcop : Nat.Coprime (p ^ k) y :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hy)
    have hmul : ArithmeticFunction.sigma 1 (p ^ k * y) =
        ArithmeticFunction.sigma 1 (p ^ k) * ArithmeticFunction.sigma 1 y :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [hxe, hmul] at hσ
    have hd : ArithmeticFunction.sigma 1 (p ^ k) ∣ 3 ^ n := Dvd.intro _ hσ
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hm
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      rw [hm0', pow_zero] at hm
      have hge : 1 + p ≤ ∑ i ∈ Finset.range (k + 1), p ^ i := by
        obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp
        omega
      have := hp.two_le
      omega
    obtain ⟨rfl, rfl⟩ := L p k m hp hk hm1 hm
    exact ⟨rfl, y, by rw [hxe, pow_one], hy⟩
  have hx1 : x ≠ 1 := by
    rintro rfl
    simp at hσ
    omega
  obtain ⟨_, y, hxy, hy2⟩ := claim (Nat.minFac x) (Nat.minFac_prime hx1) (Nat.minFac_dvd x)
  by_cases hy1 : y = 1
  · subst hy1
    rw [hxy] at hσ
    have h2 : ArithmeticFunction.sigma 1 (2 * 1) = 3 := by decide
    rw [h2] at hσ
    omega
  · have hq := Nat.minFac_prime hy1
    have hqy := Nat.minFac_dvd y
    have hqx : Nat.minFac y ∣ x := by rw [hxy]; exact Dvd.dvd.mul_left hqy 2
    obtain ⟨hq2, _⟩ := claim (Nat.minFac y) hq hqx
    rw [hq2] at hqy
    exact hy2 hqy
