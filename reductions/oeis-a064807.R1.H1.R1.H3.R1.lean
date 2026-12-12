import OMAReductions.R_oeis_a064807_R1_H1_R1

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)
import Mathlib

/-!
# Step oeis-a064807.R1.H1.R1.H3: odd multiperfect numbers with n % 9 = 6

Write n = 3 m (here 3 exactly divides n and m % 3 = 2). Then sigma n = 4 * sigma m.
Two elementary facts about odd m with m % 3 = 2:
* 3 divides sigma m (the divisors d and m / d satisfy d + m / d = 0 in ZMod 3);
* 2 divides sigma m (the involution d to m / d of the divisors has no fixed point,
  since d * d = m is impossible modulo 3, and pairs odd divisors).
Hence sigma m = 6 s and n * k = 24 s gives m * k = 8 s, so m divides s and
sigma m = 6 * t * m: m is an odd multiperfect number, m % 3 = 2, with abundancy divisible by 6.
Conversely every such m gives the odd multiperfect number 3 m with residue 6 modulo 9,
so the three hypotheses below (split by m % 9) are each implied by the parent leaf, and
together they are equivalent to it (see converse).

Size of such m: every prime factor of m is at least 5 (m is odd and 3 does not divide m), and
for p at least 5 one has 4 sigma(p^e) < 5 p^e. By multiplicativity
4^w sigma m is at most 5^w m, where w is the number of distinct prime factors of m.
With sigma m = 6 j m and j at least 1 this forces 6 * 4^w at most 5^w, i.e. w at least 9.
So the hypotheses only concern m with at least 9 distinct prime factors.

The same hypotheses H1 and H3 also settle the sibling leaves R1.H1.R1.H1 (n % 9 = 2) and
R1.H1.R1.H4 (n % 9 = 8): an odd multiperfect n with n % 3 = 2 has abundancy divisible by 6.
Note that no odd perfect (k = 2) or odd triperfect (k = 3) number can occur here.
-/

namespace OMA.R_oeis_a064807_R1_H1_R1_H3_R1

open ArithmeticFunction

/-- No odd m with m % 9 = 2 and at least 9 distinct prime factors has sigma m = 6 j m. -/
def H1 : Prop := ∀ m j : ℕ, Odd m → m % 9 = 2 → 9 ≤ m.primeFactors.card →
    sigma 1 m ≠ 6 * j * m

/-- No odd m with m % 9 = 5 and at least 9 distinct prime factors has sigma m = 6 j m. -/
def H2 : Prop := ∀ m j : ℕ, Odd m → m % 9 = 5 → 9 ≤ m.primeFactors.card →
    sigma 1 m ≠ 6 * j * m

/-- No odd m with m % 9 = 8 and at least 9 distinct prime factors has sigma m = 6 j m. -/
def H3 : Prop := ∀ m j : ℕ, Odd m → m % 9 = 8 → 9 ≤ m.primeFactors.card →
    sigma 1 m ≠ 6 * j * m

theorem three_dvd_sigma_of_mod_three {m : ℕ} (hm : m % 3 = 2) : 3 ∣ sigma 1 m := by
  have hlocal : ∀ x y : ZMod 3, x * y = 2 → x + y = 0 := by decide
  have hterm (d : ℕ) (hd : d ∈ m.divisors) :
      (d : ZMod 3) + ((m / d : ℕ) : ZMod 3) = 0 := by
    apply hlocal
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,
      ← ZMod.natCast_mod m 3, hm]
    rfl
  have hsum := Finset.sum_eq_zero hterm
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors] at hsum
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [sigma_one_apply, Nat.cast_sum]
  exact (show ∀ x : ZMod 3, x + x = 0 → x = 0 by decide) _ hsum

/-- For odd `m ≡ 2 (mod 3)`, the involution `d ↦ m / d` on divisors has no fixed point,
and pairs odd divisors, so `σ(m)` is even. -/
theorem two_dvd_sigma_of_odd_mod_three {m : ℕ} (hodd : Odd m) (hm : m % 3 = 2) :
    2 ∣ sigma 1 m := by
  have hm0 : m ≠ 0 := by omega
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [sigma_one_apply, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => m / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hdm := (Nat.mem_divisors.mp hd).1
    have h1 : Odd d := hodd.of_dvd_nat hdm
    have h2 : Odd (m / d) := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hdm)
    rw [(ZMod.natCast_eq_one_iff_odd).mpr h1, (ZMod.natCast_eq_one_iff_odd).mpr h2]
    decide
  · intro d hd _ heq
    have hdm := (Nat.mem_divisors.mp hd).1
    have hsq : d * d = m := by
      conv_rhs => rw [← Nat.mul_div_cancel' hdm]
      rw [heq]
    have : (d * d) % 3 = 2 := by rw [hsq]; exact hm
    rw [Nat.mul_mod] at this
    have := Nat.mod_lt d (by decide : 0 < 3)
    interval_cases h : d % 3 <;> simp_all
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hm0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 hm0

theorem six_dvd_sigma {m : ℕ} (hodd : Odd m) (hm : m % 3 = 2) : 6 ∣ sigma 1 m :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (two_dvd_sigma_of_odd_mod_three hodd hm)
    (three_dvd_sigma_of_mod_three hm)

/-- An odd multiperfect number `m ≡ 2 (mod 3)` has abundancy divisible by 6. -/
theorem abundancy_six {m : ℕ} (hodd : Odd m) (hm : m % 3 = 2) (hd : m ∣ sigma 1 m) :
    ∃ j, sigma 1 m = 6 * j * m := by
  obtain ⟨k, hk⟩ := hd
  have h6 : 6 ∣ m * k := hk ▸ six_dvd_sigma hodd hm
  have hcop : Nat.Coprime 6 m := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_left]
    exact ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd.not_two_dvd_nat,
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)⟩
  obtain ⟨j, rfl⟩ := hcop.dvd_of_dvd_mul_left h6
  exact ⟨j, by rw [hk]; ring⟩

theorem four_sigma_prime_pow {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (e : ℕ) :
    4 * sigma 1 (p ^ e) + 1 ≤ 5 * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ', pow_succ]
    simp only [pow_succ, pow_zero]
    rw [← Finset.sum_mul]
    nlinarith

theorem four_pow_sigma_le {m : ℕ} (hm : m ≠ 0) (h5 : ∀ p ∈ m.primeFactors, 5 ≤ p) :
    4 ^ m.primeFactors.card * sigma 1 m ≤ 5 ^ m.primeFactors.card * m := by
  have hs : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm]; rfl
  have hm' : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rfl
  rw [hs]
  generalize hS : m.primeFactors = S at *
  conv_rhs => rw [hm']
  rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod' (N := ℕ)
  intro p hp
  have := four_sigma_prime_pow (Nat.prime_of_mem_primeFactors (hS ▸ hp)) (h5 p hp) (m.factorization p)
  omega

theorem card_ge_nine {m j : ℕ} (hodd : Odd m) (h3 : ¬ 3 ∣ m) (heq : sigma 1 m = 6 * j * m) :
    9 ≤ m.primeFactors.card := by
  have hm : m ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) (by decide : Even 0)
  have h5 : ∀ p ∈ m.primeFactors, 5 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by
      rintro rfl; exact hodd.not_two_dvd_nat hpd
    have h3' : p ≠ 3 := by rintro rfl; exact h3 hpd
    have := hpp.two_le
    by_contra hlt
    interval_cases p <;> simp_all <;> exact absurd hpp (by decide)
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · have : 0 < sigma 1 m := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
          ⟨1, Nat.one_mem_divisors.mpr hm⟩
      omega
    · exact h
  have hle := four_pow_sigma_le hm h5
  rw [heq] at hle
  by_contra hc
  push Not at hc
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have key : 6 * 4 ^ m.primeFactors.card ≤ 5 ^ m.primeFactors.card := by
    have : 4 ^ m.primeFactors.card * (6 * m) ≤ 5 ^ m.primeFactors.card * m := by
      calc 4 ^ m.primeFactors.card * (6 * m) ≤ 4 ^ m.primeFactors.card * (6 * j * m) := by
            apply Nat.mul_le_mul_left; nlinarith
        _ ≤ _ := hle
    nlinarith
  interval_cases h : m.primeFactors.card <;> simp_all
theorem sigma_three_mul {m : ℕ} (hm : ¬ 3 ∣ m) : sigma 1 (3 * m) = 4 * sigma 1 m := by
  have hcop : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, show sigma 1 3 = 4 by decide]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064807_R1_H1_R1.H3 := by
  intro h1 h2 h3 n _ hd hodd hres
  obtain ⟨m, rfl⟩ : 3 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  have hmodd : Odd m := (Nat.odd_mul.mp hodd).2
  have hm3 : m % 3 = 2 := by omega
  obtain ⟨k, hk⟩ := hd
  rw [sigma_three_mul (by omega)] at hk
  obtain ⟨s, hs⟩ := six_dvd_sigma hmodd hm3
  have hms : m ∣ 8 * s := ⟨k, by linarith⟩
  have hcop : Nat.Coprime m 8 :=
    (Nat.Coprime.pow_right 3 ((Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hmodd.not_two_dvd_nat))))
  obtain ⟨t, rfl⟩ := hcop.dvd_of_dvd_mul_left hms
  have heq : sigma 1 m = 6 * t * m := by rw [hs]; ring
  have hc := card_ge_nine hmodd (by omega) heq
  have hr : m % 9 = 2 ∨ m % 9 = 5 ∨ m % 9 = 8 := by omega
  rcases hr with hr | hr | hr
  · exact h1 m t hmodd hr hc heq
  · exact h2 m t hmodd hr hc heq
  · exact h3 m t hmodd hr hc heq

/-- Each hypothesis is implied by the parent leaf (in fact all three together are equivalent to it). -/
theorem converse (leaf : OMA.R_oeis_a064807_R1_H1_R1.H3) : H1 ∧ H2 ∧ H3 := by
  have key : ∀ m j : ℕ, Odd m → m % 3 = 2 → sigma 1 m ≠ 6 * j * m := by
    intro m j hodd hm heq
    have h3m : ¬ 3 ∣ m := by omega
    apply leaf (3 * m) (by have := hodd.pos; omega) ⟨8 * j, by rw [sigma_three_mul h3m, heq]; ring⟩
      (Nat.odd_mul.mpr ⟨by decide, hodd⟩) (by omega)
  exact ⟨fun m j ho hr _ => key m j ho (by omega), fun m j ho hr _ => key m j ho (by omega),
    fun m j ho hr _ => key m j ho (by omega)⟩

end OMA.R_oeis_a064807_R1_H1_R1_H3_R1
