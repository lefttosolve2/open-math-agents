import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2.H2

Mod-4 and mod-8 2-adic valuation bounds for `p + 1` and `1 + q ^ e`.
Credit: @ChristFollower873461, @596050
-/
-- uses note #316681

namespace ProofR1H2R1H1R1H1R3H1R2H2

private lemma fact_two_eq_one_of_mod_four {m : ℕ} (hm : m % 4 = 2) :
    m.factorization 2 = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hd2 : 2 ^ 1 ∣ m := ⟨m / 2, by omega⟩
  have hnd4 : ¬ 2 ^ 2 ∣ m := by rintro ⟨k, hk⟩; omega
  have hge1 : 1 ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp hd2
  have hlt2 : ¬ 2 ≤ m.factorization 2 := fun hle =>
    hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr hle)
  omega

private lemma pow_mod_four_eq_one_of_mod_four {q : ℕ} (hq : q % 4 = 1) :
    ∀ e : ℕ, q ^ e % 4 = 1
  | 0 => by simp
  | e + 1 => by
    rw [pow_succ, Nat.mul_mod, pow_mod_four_eq_one_of_mod_four hq e, hq]

private lemma odd_even_pow_mod_four {q : ℕ} (hodd : Odd q) {e : ℕ} (he : Even e) :
    q ^ e % 4 = 1 := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨m, rfl⟩ := hodd
  have hsq : (2 * m + 1) ^ 2 % 4 = 1 := by
    have : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring
    omega
  have hpow : (2 * m + 1) ^ (k + k) = ((2 * m + 1) ^ 2) ^ k := by
    rw [← two_mul, pow_mul]
  rw [hpow]
  exact pow_mod_four_eq_one_of_mod_four hsq k

end ProofR1H2R1H1R1H1R3H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2.H2 := by
  intro n _hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _hp _hf hp4
    have hd4 : 2 ^ 2 ∣ p + 1 := ⟨(p + 1) / 4, by omega⟩
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd4
  · intro p _hp _hf hp8
    have hd8 : 2 ^ 3 ∣ p + 1 := ⟨(p + 1) / 8, by omega⟩
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd8
  · intro q _hq hq4
    have hqm := ProofR1H2R1H1R1H1R3H1R2H2.pow_mod_four_eq_one_of_mod_four hq4 (n.factorization q)
    exact ProofR1H2R1H1R1H1R3H1R2H2.fact_two_eq_one_of_mod_four (by omega)
  · intro q hq hev
    obtain ⟨hq2, hqf⟩ := Finset.mem_erase.mp hq
    have hqodd : Odd q := (Nat.prime_of_mem_primeFactors hqf).odd_of_ne_two hq2
    have hqm := ProofR1H2R1H1R1H1R3H1R2H2.odd_even_pow_mod_four hqodd hev
    exact ProofR1H2R1H1R1H1R3H1R2H2.fact_two_eq_one_of_mod_four (by omega)
