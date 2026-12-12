import OMAReductions.R_oeis_a064807_R1_H1_R1

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)
import Mathlib

/-!
# Step oeis-a064807.R1.H1.R1.H2: odd multiperfect numbers with n % 9 = 4

Let n be odd, n % 9 = 4 and sigma n = k n.
* Size: every prime factor of n is at least 5 (n is odd, 3 does not divide n), and
  for such p one has 4 sigma(p^e) < 5 p^e, so by multiplicativity 4^w sigma n is at most 5^w n,
  w the number of distinct prime factors. Hence k 4^w is at most 5^w.
* k is at least 2 since n > 1 (the divisors 1 and n already give sigma n at least n + 1).
* Parity: if n is not a square the involution d to n / d of the divisors has no fixed point
  and pairs odd divisors, so sigma n is even and (n odd) k is even; then w is at least 4.
  If n = s * s is a square, sigma n is odd (all divisors other than s pair up), so k is odd,
  hence k is at least 3 and w is at least 5. Also s % 9 is 2 or 7.
Both hypotheses are implied by the parent leaf (converse) and together imply it (main).
-/

namespace OMA.R_oeis_a064807_R1_H1_R1_H2_R1

open ArithmeticFunction

/-- Non-square case: even abundancy, at least 4 distinct prime factors. -/
def H1 : Prop := ∀ n j : ℕ, Odd n → n % 9 = 4 → (∀ d : ℕ, d * d ≠ n) →
    4 ≤ n.primeFactors.card → sigma 1 n ≠ 2 * j * n

/-- Square case: odd abundancy, at least 5 distinct prime factors. -/
def H2 : Prop := ∀ s j : ℕ, Odd s → (s % 9 = 2 ∨ s % 9 = 7) →
    5 ≤ s.primeFactors.card → sigma 1 (s * s) ≠ (2 * j + 1) * (s * s)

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

theorem two_dvd_sigma_of_odd_of_not_square {m : ℕ} (hodd : Odd m) (hsq : ∀ d, d * d ≠ m) :
    2 ∣ sigma 1 m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hsq 0 rfl
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [sigma_one_apply, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => m / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hdm := (Nat.mem_divisors.mp hd).1
    rw [(ZMod.natCast_eq_one_iff_odd).mpr (hodd.of_dvd_nat hdm),
      (ZMod.natCast_eq_one_iff_odd).mpr (hodd.of_dvd_nat (Nat.div_dvd_of_dvd hdm))]
    decide
  · intro d hd _ heq
    apply hsq d
    conv_rhs => rw [← Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    rw [heq]
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hm0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 hm0

theorem sigma_square_odd {s : ℕ} (hodd : Odd s) : Odd (sigma 1 (s * s)) := by
  have hm0 : s * s ≠ 0 := by have := hodd.pos; positivity
  have hmem : s ∈ (s * s).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right s s, hm0⟩
  have hoddm : Odd (s * s) := hodd.mul hodd
  have hrest : ((∑ d ∈ (s * s).divisors.erase s, d : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => s * s / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hdm := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
      rw [(ZMod.natCast_eq_one_iff_odd).mpr (hoddm.of_dvd_nat hdm),
        (ZMod.natCast_eq_one_iff_odd).mpr (hoddm.of_dvd_nat (Nat.div_dvd_of_dvd hdm))]
      decide
    · intro d hd _ heq
      have hds := Finset.ne_of_mem_erase hd
      have hdm := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
      have hdd : d * d = s * s := by
        conv_rhs => rw [← Nat.mul_div_cancel' hdm]
        rw [heq]
      exact hds (Nat.mul_self_inj.mp hdd)
    · intro d hd
      have hdm := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by rw [h, zero_dvd_iff] at hdm; exact hm0 hdm)
      refine Finset.mem_erase.mpr ⟨?_, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdm, hm0⟩⟩
      intro hq
      apply Finset.ne_of_mem_erase hd
      have h1 : s * s = (s * s / d) * d := (Nat.div_mul_cancel hdm).symm
      rw [hq] at h1
      exact (Nat.eq_of_mul_eq_mul_left hodd.pos h1).symm
    · intro d hd
      exact Nat.div_div_self (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1 hm0
  rw [sigma_one_apply, ← Finset.sum_erase_add _ _ hmem]
  exact (ZMod.natCast_eq_zero_iff_even.mp hrest).add_odd hodd
theorem primes_ge_five {m : ℕ} (hodd : Odd m) (h3 : ¬ 3 ∣ m) : ∀ p ∈ m.primeFactors, 5 ≤ p := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ≠ 2 := by
    rintro rfl; exact hodd.not_two_dvd_nat hpd
  have h3' : p ≠ 3 := by rintro rfl; exact h3 hpd
  have := hpp.two_le
  by_contra hlt
  interval_cases p <;> simp_all <;> exact absurd hpp (by decide)

theorem abundancy_bound {m k : ℕ} (hodd : Odd m) (h3 : ¬ 3 ∣ m) (heq : sigma 1 m = k * m) :
    k * 4 ^ m.primeFactors.card ≤ 5 ^ m.primeFactors.card := by
  have hm : 0 < m := hodd.pos
  have hle := four_pow_sigma_le hm.ne' (primes_ge_five hodd h3)
  rw [heq] at hle
  have : (k * 4 ^ m.primeFactors.card) * m ≤ 5 ^ m.primeFactors.card * m := by
    calc (k * 4 ^ m.primeFactors.card) * m = 4 ^ m.primeFactors.card * (k * m) := by ring
      _ ≤ _ := hle
  exact Nat.le_of_mul_le_mul_right this hm

theorem sigma_gt {n : ℕ} (h1 : 1 < n) : n + 1 ≤ sigma 1 n := by
  rw [sigma_one_apply]
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [Finset.sum_pair (by omega)] at this
  omega

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H1_R1.H2 := by
  intro h1 h2 n hn hd hodd hres
  have h3 : ¬ 3 ∣ n := by omega
  obtain ⟨k, hk⟩ := hd
  have hk' : sigma 1 n = k * n := by rw [hk]; ring
  have hbound := abundancy_bound hodd h3 hk'
  have hk2 : 2 ≤ k := by
    have := sigma_gt (show 1 < n by omega)
    by_contra hc
    have : k * n ≤ 1 * n := Nat.mul_le_mul_right n (by omega)
    omega
  by_cases hsq : ∃ s, s * s = n
  · obtain ⟨s, rfl⟩ := hsq
    have hs : Odd s := (Nat.odd_mul.mp hodd).1
    have hkodd : Odd k := by
      have ho := sigma_square_odd hs
      rw [hk'] at ho
      exact (Nat.odd_mul.mp ho).1
    obtain ⟨j, rfl⟩ := hkodd
    have hpf : (s * s).primeFactors = s.primeFactors := by
      rw [Nat.primeFactors_mul hs.pos.ne' hs.pos.ne', Finset.union_self]
    rw [hpf] at hbound
    have hw : 5 ≤ s.primeFactors.card := by
      by_contra hc
      push Not at hc
      have hj : 1 ≤ j := by omega
      have : 3 * 4 ^ s.primeFactors.card ≤ (2 * j + 1) * 4 ^ s.primeFactors.card :=
        Nat.mul_le_mul_right _ (by omega)
      interval_cases h : s.primeFactors.card <;> omega
    have hs9 : s % 9 = 2 ∨ s % 9 = 7 := by
      have : (s * s) % 9 = 4 := hres
      rw [Nat.mul_mod] at this
      have := Nat.mod_lt s (by decide : 0 < 9)
      interval_cases h : s % 9 <;> simp_all
    exact h2 s j hs hs9 hw hk'
  · push Not at hsq
    have he : 2 ∣ k * n := hk' ▸ two_dvd_sigma_of_odd_of_not_square hodd hsq
    have hk2' : 2 ∣ k := (Nat.prime_two.dvd_mul.mp he).resolve_right hodd.not_two_dvd_nat
    obtain ⟨j, rfl⟩ := hk2'
    have hw : 4 ≤ n.primeFactors.card := by
      by_contra hc
      push Not at hc
      have : 2 * 4 ^ n.primeFactors.card ≤ 2 * j * 4 ^ n.primeFactors.card :=
        Nat.mul_le_mul_right _ (by omega)
      interval_cases h : n.primeFactors.card <;> omega
    exact h1 n j hodd hres hsq hw hk'

/-- Both hypotheses are implied by the parent leaf. -/
theorem converse (leaf : OMA.R_oeis_a064807_R1_H1_R1.H2) : H1 ∧ H2 := by
  refine ⟨fun n j hodd hres _ _ heq => leaf n hodd.pos ⟨2 * j, by rw [heq]; ring⟩ hodd hres,
    fun s j hs hs9 _ heq => ?_⟩
  have hss : Odd (s * s) := hs.mul hs
  refine leaf (s * s) hss.pos ⟨2 * j + 1, by rw [heq]; ring⟩ hss ?_
  rw [Nat.mul_mod]
  rcases hs9 with h | h <;> rw [h]

end OMA.R_oeis_a064807_R1_H1_R1_H2_R1
