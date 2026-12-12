import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1
import Mathlib.NumberTheory.Fermat

/-!
Write the exponent of two as a = 2^j d with d odd. The unitary divisor sum forces
2^a + 1 to divide n. Its factor 2^(2^j) + 1 therefore divides n as well, so a bound
on Fermat indices bounds j. For a ≥ 4, Bang's theorem supplies a prime factor p of
2^a + 1 with 2a dividing p - 1. In particular d is an odd divisor of p - 1. The bound
on these odd divisors may depend on j since only finitely many indices remain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R4

/-- The base-two case of Bang's theorem, as in Erdos1052.R5.H1. -/
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ p % (2 * a) = 1

/-- The indices of the Fermat numbers dividing these unitary perfect numbers are bounded. -/
def H2 : Prop :=
  ∃ J : ℕ, ∀ n j : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    Nat.fermatNumber j ∣ n → j ≤ J

/-- In the family divisible by a fixed Fermat number, bound the odd divisors of
    p - 1 for prime factors p congruent to one modulo 2^(j + 1). -/
def H3 : Prop :=
  ∀ j : ℕ, ∃ B : ℕ, ∀ n p d : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    Nat.fermatNumber j ∣ n → p.Prime → p ∣ n → 2 ^ (j + 1) ∣ p - 1 →
    Odd d → d ∣ p - 1 → d ≤ B

lemma forced_divisor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn.2.ne'⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  rw [← Finset.mul_prod_erase _ _ hmem, Nat.factorization_def n Nat.prime_two] at hbal
  have hd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hbal, add_comm]
    exact dvd_mul_right _ _
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    Even.add_one ((Nat.even_pow' ha.ne').mpr even_two)
  exact (Nat.coprime_two_left.mpr ho).symm.dvd_of_dvd_mul_left hd

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1.H2 := by
  rintro hbang ⟨J, hJ⟩ hlocal
  choose B hB using hlocal
  let M := (Finset.range (J + 1)).sup B
  refine ⟨max 3 (2 ^ J * M), ?_⟩
  intro n hn hc
  let a := padicValNat 2 n
  change a ≤ _
  by_cases ha : a < 4
  · exact (show a ≤ 3 by omega).trans (le_max_left _ _)
  have hforced : 2 ^ a + 1 ∣ n := forced_divisor hn (by change 0 < a; omega)
  obtain ⟨j, d, hd, hfac⟩ := Nat.exists_eq_two_pow_mul_odd (show a ≠ 0 by omega)
  have hF : Nat.fermatNumber j ∣ n := by
    apply dvd_trans _ hforced
    rw [hfac, pow_mul]
    simpa only [Nat.fermatNumber, one_pow] using hd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ j) 1
  have hj := hJ n j hn hc hF
  obtain ⟨p, hp, hpa, hmod⟩ := hbang a (by omega)
  have hcong : 1 ≡ p [MOD 2 * a] := by
    change 1 % (2 * a) = p % (2 * a)
    rw [hmod, Nat.mod_eq_of_lt (by omega : 1 < 2 * a)]
  have hdiv : 2 * a ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).mp hcong
  have hsplit : 2 * a = 2 ^ (j + 1) * d := by rw [hfac, pow_succ]; ring
  rw [hsplit] at hdiv
  have hdB := hB j n p d hn hc hF hp (hpa.trans hforced)
    ((dvd_mul_right _ _).trans hdiv) hd ((dvd_mul_left _ _).trans hdiv)
  have hBM : B j ≤ M := Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega))
  rw [hfac]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj) (hdB.trans hBM)).trans
    (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R4
