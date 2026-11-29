import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R2

/-! Reduction to a bound on the number of prime factors and a denominator bound. -/
namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R6_H3_R2

/-- Bound the number of distinct primes in the branch with a full fourth power at 17. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n % 8 = 4 →
    50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ¬ 5 ∣ n → 17 ∈ n.primeFactors → 4 ∣ n.factorization 17 →
    n.primeFactors.card ≤ K

/-- Fixed-length multiplicative partitions of two into factors (x+1)/x
have bounded denominators. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ (S : Finset ℕ) (x : ℕ → ℕ), S.card ≤ K →
    (∀ p ∈ S, 0 < x p) →
    (∏ p ∈ S, (1 + x p)) = 2 * ∏ p ∈ S, x p →
    ∀ p ∈ S, x p ≤ B

lemma four_dvd_exp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hm : 17 ∈ n.primeFactors)
    (h5 : ¬ 5 ∣ n) (he : Even (n.factorization 17)) : 4 ∣ n.factorization 17 := by
  by_contra h
  obtain ⟨k, hk⟩ := he
  have heq : n.factorization 17 = 2 * (2 * (k / 2) + 1) := by omega
  have ho : Odd (2 * (k / 2) + 1) := ⟨_, rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow (17 ^ 2) 1
  rw [one_pow, ← pow_mul, ← heq] at hd
  have hsmall : 5 ∣ (17 ^ 2 + 1 : ℕ) := by decide
  have hprod := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ hm] at hprod
  have hd5 : 5 ∣ 2 * n := by
    rw [← hprod]
    exact dvd_mul_of_dvd_left (by simpa [add_comm] using hsmall.trans hd) _
  exact h5 ((Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hd5 |>.resolve_left (by decide))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R2.H1 := by
  rintro ⟨K, hK⟩ h
  obtain ⟨B, hB⟩ := h K
  refine ⟨B, ?_⟩
  intro n hn ha h50 hmod h5 hsq he
  have hm : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, dvd_trans (by decide : 17 ∣ 17 ^ 2) hsq, hn.2.ne'⟩
  have hc := hK n hn ha h50 hmod h5 hm (four_dvd_exp hn hm h5 he)
  have hbal := prod_eq_two_mul hn
  have hbound := hB n.primeFactors (fun p => p ^ n.factorization p) hc
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    (hbal.trans (congrArg (2 * ·) (Nat.prod_primeFactors_pow_factorization hn.2.ne')))
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n), hn.2.ne'⟩
  have hh := hbound 2 hmem
  rw [Nat.factorization_def n Nat.prime_two] at hh
  exact (Nat.le_of_lt Nat.lt_two_pow_self).trans hh

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R2_H1_R1
