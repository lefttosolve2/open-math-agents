import OMAStatements.S_oeis_a085774
import Mathlib

-- Credit: @para1lel

namespace OMA.R_oeis_a085774_R1

open OMA.S_oeis_a085774
open ArithmeticFunction

private abbrev digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

private def pairAt (k : ℕ) : Prop := hasSemiprimeQuotient k ∧ hasSemiprimeQuotient (k + 1)

private theorem digit_sum_append (a d : ℕ) (hd : d < 10) :
    digitSum (10 * a + d) = digitSum a + d := by
  by_cases hz : 10 * a + d = 0
  · have ha : a = 0 := by omega
    have hd' : d = 0 := by omega
    simp [ha, hd']
  · have hm : (10 * a + d) % 10 = d := by omega
    have hq : (10 * a + d) / 10 = a := by omega
    unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz, List.sum_cons, hm, hq, Nat.add_comm]

private theorem no_carry_sum {k : ℕ} (hk : k % 10 ≠ 9) :
    digitSum (k + 1) = digitSum k + 1 := by
  let a := k / 10
  let d := k % 10
  have hd : d + 1 < 10 := by dsimp [d]; omega
  have he : 10 * a + d = k := by dsimp [a, d]; omega
  have hf : 10 * a + (d + 1) = k + 1 := by omega
  calc
    digitSum (k + 1) = digitSum (10 * a + (d + 1)) := congrArg digitSum hf.symm
    _ = digitSum a + (d + 1) := digit_sum_append a (d + 1) hd
    _ = digitSum k + 1 := by rw [← he, digit_sum_append a d (by omega)]; omega

private theorem powered_sum (t a : ℕ) : digitSum (10 ^ t * a) = digitSum a := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he : 10 ^ (t + 1) * a = 10 * (10 ^ t * a) + 0 := by rw [pow_succ]; ring
    rw [he, digit_sum_append _ _ (by decide), Nat.add_zero, ih]

private theorem powered_predecessor_sum (t : ℕ) {a : ℕ} (ha : 0 < a) :
    digitSum (10 ^ t * a - 1) = digitSum (a - 1) + 9 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp : 0 < 10 ^ t * a := by positivity
    have hmul : 10 ^ (t + 1) * a = 10 * (10 ^ t * a) := by rw [pow_succ]; ring
    have he : 10 ^ (t + 1) * a - 1 = 10 * (10 ^ t * a - 1) + 9 := by rw [hmul]; omega
    rw [he, digit_sum_append _ _ (by decide), ih]
    omega

private theorem trailing_nines {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    (10 ^ t * a - 1) % 10 = 9 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hp : 0 < 10 ^ j * a := by positivity
  rw [pow_succ]
  have he : 10 ^ j * 10 * a = 10 * (10 ^ j * a) := by ring
  rw [he]
  omega

private theorem ten_decomposition (m : ℕ) (hm : 0 < m) :
    ∃ t a : ℕ, 0 < a ∧ a % 10 ≠ 0 ∧ m = 10 ^ t * a := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m % 10 = 0
    · have hd : 0 < m / 10 := by omega
      have hlt : m / 10 < m := by omega
      obtain ⟨t, a, ha, hn, he⟩ := ih (m / 10) hlt hd
      refine ⟨t + 1, a, ha, hn, ?_⟩
      calc
        m = 10 * (m / 10) := by omega
        _ = 10 ^ (t + 1) * a := by rw [he, pow_succ]; ring
    · exact ⟨0, m, hm, hz, by simp⟩

/-- Removing the trailing nines accounts for the full change of digit sum. -/
theorem carry_sums {a t : ℕ} (ha : 0 < a) (hn : a % 10 ≠ 0) (ht : 0 < t) :
    digitSum (10 ^ t * a - 1) = digitSum a + (9 * t - 1) ∧
      digitSum (10 ^ t * a) = digitSum a := by
  have hl : (a - 1) % 10 ≠ 9 := by omega
  have hs := no_carry_sum hl
  have he : a - 1 + 1 = a := by omega
  rw [he] at hs
  refine ⟨?_, powered_sum t a⟩
  rw [powered_predecessor_sum t ha]
  omega

private theorem semiprime_factors {m : ℕ} (h : m.IsSemiprime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  have hm : 1 < m := cardFactors_pos_iff_one_lt.1 (by rw [h.2]; decide)
  obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hq : q ≠ 0 := by intro he; simp [he] at hm
  have hc := cardFactors_mul hp.ne_zero hq
  rw [h.2, cardFactors_apply_prime hp] at hc
  exact ⟨p, q, hp, cardFactors_eq_one_iff_prime.1 (by omega), rfl⟩

private theorem semiprime_gt_one {m : ℕ} (h : m.IsSemiprime) : 1 < m :=
  cardFactors_pos_iff_one_lt.1 (by rw [h.2]; decide)

private theorem quotient_iff {k : ℕ} : hasSemiprimeQuotient k ↔
    0 < k ∧ ∃ q : ℕ, q.IsSemiprime ∧ k = digitSum k * q := by
  constructor
  · rintro ⟨hk, p, q, hp, hq, he⟩
    exact ⟨hk, p * q, hp.mul_isAlmostPrime_two hq, he⟩
  · rintro ⟨hk, m, hm, he⟩
    obtain ⟨p, q, hp, hq, rfl⟩ := semiprime_factors hm
    exact ⟨hk, p, q, hp, hq, he⟩

/-- Consecutive digit-sum quotients share no prime factor. -/
theorem quotients_coprime {k u v : ℕ} (hu : k = digitSum k * u)
    (hv : k + 1 = digitSum (k + 1) * v) : u.Coprime v := by
  have h₁ : Nat.gcd u v ∣ k := (Nat.gcd_dvd_left u v).trans ⟨digitSum k, by simpa [mul_comm] using hu⟩
  have h₂ : Nat.gcd u v ∣ k + 1 :=
    (Nat.gcd_dvd_right u v).trans ⟨digitSum (k + 1), by simpa [mul_comm] using hv⟩
  exact Nat.dvd_one.1 (by simpa using Nat.dvd_sub h₂ h₁)

/-- The digit sum times the quotient minus one is divisible by nine. -/
theorem quotient_mod_nine {k u : ℕ} (hu : 0 < u) (he : k = digitSum k * u) :
    9 ∣ digitSum k * (u - 1) := by
  have hm : digitSum k * u ≡ digitSum k [MOD 9] := he ▸ Nat.modEq_nine_digits_sum k
  have hle : digitSum k ≤ digitSum k * u := by
    simpa using Nat.mul_le_mul_left (digitSum k) hu
  simpa [Nat.mul_sub_left_distrib] using (Nat.modEq_iff_dvd' hle).1 hm.symm

private theorem no_carry_witness {k : ℕ} (hk : k % 10 ≠ 9) : pairAt k ↔
    ∃ s d : ℕ, 0 < d ∧ digitSum k = s ∧ k = s * (1 + (s + 1) * d) ∧
      (1 + (s + 1) * d).IsSemiprime ∧ (1 + s * d).IsSemiprime ∧ 0 < k := by
  let s := digitSum k
  have hs : digitSum (k + 1) = s + 1 := no_carry_sum hk
  have hstep (d : ℕ) : (s + 1) * (1 + s * d) = s * (1 + (s + 1) * d) + 1 := by ring
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨hk₀, u, hu, he⟩ := quotient_iff.1 h₁
    obtain ⟨_, v, hv, hf⟩ := quotient_iff.1 h₂
    change k = s * u at he
    rw [hs] at hf
    have hv₁ := semiprime_gt_one hv
    have hd : v < u := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left s h
      rw [Nat.add_mul, one_mul] at hf
      omega
    let d := u - v
    have hu' : u = v + d := by dsimp [d]; omega
    have hv' : v = 1 + s * d := by
      rw [hu', Nat.mul_add] at he
      rw [Nat.add_mul, one_mul] at hf
      omega
    have hq : u = 1 + (s + 1) * d := by
      rw [hu', hv', Nat.add_mul, one_mul]; omega
    exact ⟨s, d, by dsimp [d]; omega, rfl, he.trans (congrArg (s * ·) hq), hq ▸ hu, hv' ▸ hv, hk₀⟩
  · rintro ⟨s', d, hd, hdigit, he, hu, hv, hk₀⟩
    subst s'
    refine ⟨quotient_iff.2 ⟨hk₀, _, hu, he⟩, quotient_iff.2 ⟨by omega, _, hv, ?_⟩⟩
    rw [hs, hstep, ← he]

private theorem carry_witness {k a t : ℕ} (ha : 0 < a) (ht : 0 < t) (han : a % 10 ≠ 0)
    (hk : k + 1 = 10 ^ t * a) : pairAt k ↔
    ∃ d u : ℕ, 0 < d ∧ 0 < k ∧ u.IsSemiprime ∧ (u + d).IsSemiprime ∧
      10 ^ t * a = (digitSum a + (9 * t - 1)) * u + 1 ∧ digitSum a * d = (9 * t - 1) * u + 1 := by
  let s := digitSum a
  let w := 9 * t - 1
  have hk' : k = 10 ^ t * a - 1 := by omega
  obtain ⟨h₁, h₂⟩ := carry_sums ha han ht
  have hsum₁ : digitSum k = s + w := by rw [hk', h₁]
  have hsum₂ : digitSum (k + 1) = s := by rw [hk, h₂]
  constructor
  · rintro ⟨hu, hv⟩
    obtain ⟨hk₀, u, hu, he⟩ := quotient_iff.1 hu
    obtain ⟨_, v, hv, hf⟩ := quotient_iff.1 hv
    rw [hsum₁, Nat.add_mul] at he
    rw [hsum₂] at hf
    have hlt : u < v := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left s h
      omega
    let d := v - u
    have hd : 0 < d := by dsimp [d]; omega
    have hv' : v = u + d := by dsimp [d]; omega
    have hlin : s * d = w * u + 1 := by rw [hv', Nat.mul_add] at hf; omega
    refine ⟨d, u, hd, hk₀, hu, hv' ▸ hv, ?_, hlin⟩
    rw [← hk, Nat.add_mul, ← he]
  · rintro ⟨d, u, hd, hk₀, hu, hv, he, hlin⟩
    change 10 ^ t * a = (s + w) * u + 1 at he
    refine ⟨quotient_iff.2 ⟨hk₀, u, hu, ?_⟩, quotient_iff.2 ⟨by omega, u + d, hv, ?_⟩⟩
    · rw [hsum₁]
      omega
    · rw [hsum₂, Nat.mul_add]
      change s * d = w * u + 1 at hlin
      rw [hlin, ← Nat.add_assoc, ← Nat.add_mul, ← he, hk]

/-- In a carry family the quotient difference inverts the new digit sum modulo the lost sum. -/
theorem carry_difference_inverse {s t d u : ℕ} (h : s * d = (9 * t - 1) * u + 1) :
    s * d ≡ 1 [MOD 9 * t - 1] ∧ s.Coprime (9 * t - 1) := by
  have hm : s * d ≡ 1 [MOD 9 * t - 1] := by
    rw [h]
    simp [Nat.ModEq, Nat.add_mod]
  exact ⟨hm, Nat.coprime_of_mul_modEq_one d hm⟩

/-- The OEIS examples and a carry example have explicit prime factorizations. -/
theorem sample_pairs : pairAt 10309 ∧ pairAt 12255 ∧ pairAt 12256 ∧ pairAt 12257 ∧
    pairAt 20174 ∧ pairAt 20175 := by
  have admissible (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
      (he : n = digitSum n * (p * q)) : hasSemiprimeQuotient n := ⟨hn, p, q, hp, hq, he⟩
  have h₁ := admissible 10309 13 61 (by decide) (by decide) (by decide) (by decide +kernel)
  have h₂ := admissible 10310 2 1031 (by decide) (by decide) (by norm_num) (by decide +kernel)
  have h₃ := admissible 12255 19 43 (by decide) (by decide) (by decide) (by decide +kernel)
  have h₄ := admissible 12256 2 383 (by decide) (by decide) (by norm_num) (by decide +kernel)
  have h₅ := admissible 12257 7 103 (by decide) (by decide) (by norm_num) (by decide +kernel)
  have h₆ := admissible 12258 3 227 (by decide) (by decide) (by norm_num) (by decide +kernel)
  have h₇ := admissible 20174 11 131 (by decide) (by decide) (by norm_num) (by decide +kernel)
  have h₈ := admissible 20175 5 269 (by decide) (by decide) (by norm_num) (by decide +kernel)
  have h₉ := admissible 20176 13 97 (by decide) (by decide) (by norm_num) (by decide +kernel)
  exact ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, ⟨h₄, h₅⟩, ⟨h₅, h₆⟩, ⟨h₇, h₈⟩, ⟨h₈, h₉⟩⟩

private def noCarry : Set ℕ := {k | pairAt k ∧ k % 10 ≠ 9}
private def withCarry : Set ℕ := {k | pairAt k ∧ k % 10 = 9}

private theorem split_pairs : {k | pairAt k} = noCarry ∪ withCarry := by
  ext k
  change pairAt k ↔ (pairAt k ∧ k % 10 ≠ 9) ∨ (pairAt k ∧ k % 10 = 9)
  by_cases h : k % 10 = 9 <;> simp [h]

/-- Arbitrarily large witnesses in the two-parameter family without a carry. -/
def H1 : Prop := ∀ bound : ℕ, ∃ s d : ℕ, 0 < d ∧
  let k := s * (1 + (s + 1) * d)
  bound < k ∧ k % 10 ≠ 9 ∧ (Nat.digits 10 k).sum = s ∧
      (1 + (s + 1) * d).IsSemiprime ∧ (1 + s * d).IsSemiprime

/-- Arbitrarily large witnesses whose successor ends in a positive number of zeros. -/
def H2 : Prop := ∀ bound : ℕ, ∃ a t d u : ℕ, 0 < a ∧ 0 < t ∧ a % 10 ≠ 0 ∧ 0 < d ∧
  bound < 10 ^ t * a - 1 ∧ u.IsSemiprime ∧ (u + d).IsSemiprime ∧
    10 ^ t * a = ((Nat.digits 10 a).sum + (9 * t - 1)) * u + 1 ∧
    (Nat.digits 10 a).sum * d = (9 * t - 1) * u + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085774.main := by
  intro h1 _
  change {k | pairAt k}.Infinite
  apply Set.infinite_iff_exists_gt.2
  intro b
  obtain ⟨s, d, hd, hb, hn, hsum, hu, hv⟩ := h1 b
  let k := s * (1 + (s + 1) * d)
  exact ⟨k, (no_carry_witness hn).2 ⟨s, d, hd, hsum, rfl, hu, hv, by omega⟩, hb⟩

/-- The original conjecture is equivalent to infinitude of at least one normalized family. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a085774.main) ↔ H1 ∨ H2 := by
  have hn : noCarry.Infinite ↔ H1 := by
    rw [Set.infinite_iff_exists_gt]
    constructor
    · intro h b
      obtain ⟨k, ⟨hk, hr⟩, hb⟩ := h b
      obtain ⟨s, d, hd, hs, he, hu, hv, _⟩ := (no_carry_witness hr).1 hk
      exact ⟨s, d, hd, he ▸ hb, he ▸ hr, he ▸ hs, hu, hv⟩
    · intro h b
      obtain ⟨s, d, hd, hb, hr, hs, hu, hv⟩ := h b
      exact ⟨_, ⟨(no_carry_witness hr).2 ⟨s, d, hd, hs, rfl, hu, hv, by omega⟩, hr⟩, hb⟩
  have hc : withCarry.Infinite ↔ H2 := by
    rw [Set.infinite_iff_exists_gt]
    constructor
    · intro h b
      obtain ⟨k, ⟨hk, hr⟩, hb⟩ := h b
      obtain ⟨t, a, ha, hmod, he⟩ := ten_decomposition (k + 1) (by omega)
      have ht : 0 < t := by
        by_contra! h
        have hz : t = 0 := by omega
        subst t
        simp at he
        omega
      obtain ⟨d, u, hd, _, hu, hv, hprod, hlin⟩ := (carry_witness ha ht hmod he).1 hk
      exact ⟨a, t, d, u, ha, ht, hmod, hd, by omega, hu, hv, hprod, hlin⟩
    · intro h b
      obtain ⟨a, t, d, u, ha, ht, hmod, hd, hb, hu, hv, hprod, hlin⟩ := h b
      let k := 10 ^ t * a - 1
      have he : k + 1 = 10 ^ t * a := by dsimp [k]; omega
      exact ⟨k, ⟨(carry_witness ha ht hmod he).2 ⟨d, u, hd, by omega, hu, hv, hprod, hlin⟩,
        trailing_nines ha ht⟩, hb⟩
  change {k | pairAt k}.Infinite ↔ H1 ∨ H2
  rw [split_pairs, Set.infinite_union, hn, hc]

end OMA.R_oeis_a085774_R1
