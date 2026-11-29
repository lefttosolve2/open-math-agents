import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1

/-! Step Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H2: the 2-adic count of the unitary balance.
Take the 2-adic valuation of `∏ (1 + p ^ e_p) = 2 * n`: the factor at `p = 2` is odd, and an odd
factor `1 + p ^ e` with `e` even or `p ≡ 1 [MOD 4]` is `2 mod 4`, so contributes exactly one. -/

namespace OMA.P_Erdos1052_R3_H2_R3_H3_R1_H2

/-- A number that is `2 mod 4` has 2-adic valuation one. -/
theorem factorization_two_of_mod_four {x : ℕ} (h : x % 4 = 2) : x.factorization 2 = 1 := by
  have hx : x = 2 * (x / 2) := by omega
  have hodd : ¬ 2 ∣ x / 2 := by omega
  rw [hx, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hodd]

/-- For odd `p`, if `e` is even or `p ≡ 1 mod 4`, then `p ^ e ≡ 1 mod 4`. -/
theorem pow_mod_four {p e : ℕ} (hp : Odd p) (h : Even e ∨ p % 4 = 1) : p ^ e % 4 = 1 := by
  rcases h with ⟨k, rfl⟩ | h
  · have h2 : p ^ 2 % 4 = 1 := by
      have : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp with ⟨t, rfl⟩; omega
      rw [Nat.pow_mod]; rcases this with h | h <;> rw [h]
    rw [← two_mul, pow_mul, Nat.pow_mod, h2, one_pow]; norm_num
  · rw [Nat.pow_mod, h, one_pow]; norm_num

end OMA.P_Erdos1052_R3_H2_R3_H3_R1_H2

open OMA.P_Erdos1052_R3_H2_R3_H3_R1_H2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H2 := by
  intro n hn hprod h2
  have hn0 : n ≠ 0 := hn.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mpr h2
  have hv : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hprod]
  rw [Nat.factorization_prod (fun p _ => by positivity), Finset.sum_apply',
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, ← Finset.add_sum_erase _ _ h2mem] at hv
  have h0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.dvd_add_left (dvd_pow_self 2 (by omega))]
    norm_num
  rw [h0, zero_add] at hv
  have herase : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p; simp [and_comm]
  rw [herase, ← Finset.sum_filter_add_sum_filter_not _
    (fun p => Even (n.factorization p) ∨ p % 4 = 1), Finset.filter_filter,
    Finset.filter_filter] at hv
  have hone : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)),
      (1 + p ^ n.factorization p).factorization 2 = 1 := by
    intro p hp
    obtain ⟨hpf, hp2, hq⟩ := Finset.mem_filter.mp hp
    have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    apply factorization_two_of_mod_four
    have := pow_mod_four hodd hq
    omega
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one] at hv
  omega
