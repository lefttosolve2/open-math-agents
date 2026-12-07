import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R2

/-! Divisibility by nine for an A056777 term whose upper endpoint is three times a prime power. -/

namespace TotientSigma

open scoped ArithmeticFunction.sigma
open OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1.A056777Parity

theorem simple_three_nine_dvd {n q b : ℕ} (ha : OeisA56777.A n) (hq : q.Prime)
    (hqmod : q % 4 = 3) (hqne : q ≠ 3) (hend : n + 12 = 3 * q ^ b) : 9 ∣ n := by
  by_contra h9
  obtain ⟨u, hu⟩ : 3 ∣ n := by omega
  have hqu : q ^ b = u + 4 := by omega
  have hundiv : ¬ 3 ∣ u := by
    rintro ⟨k, hk⟩
    exact h9 ⟨k, by omega⟩
  have hucop := Nat.prime_three.coprime_iff_not_dvd.mpr hundiv
  have hqcop := (Nat.coprime_primes Nat.prime_three hq).mpr hqne.symm
  have hqpowcop := hqcop.pow_right b
  have hqpowndiv := Nat.prime_three.coprime_iff_not_dvd.mp hqpowcop
  have hqpow3 : q ^ b % 3 = 2 := by omega
  have hb : b % 2 = 1 := by
    by_contra h
    have hsq : (q ^ (b / 2)) ^ 2 % 3 = 2 := by
      rwa [← pow_mul, show b / 2 * 2 = b by omega]
    rw [Nat.pow_mod] at hsq
    have hrem := Nat.mod_lt (q ^ (b / 2)) (by decide : 0 < 3)
    interval_cases (q ^ (b / 2) % 3) <;> norm_num at hsq
  have hqpow4 : q ^ b % 4 = 3 := by
    have hsq : q ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hqmod]
    rw [show b = 2 * (b / 2) + 1 by omega, pow_succ, pow_mul, Nat.mul_mod,
      Nat.pow_mod (q ^ 2), hsq, hqmod]
    simp
  have hu4 : u % 4 = 3 := by omega
  have hsigma3 (v : ℕ) (hv : Nat.Coprime 3 v) : σ 1 (3 * v) = 4 * σ 1 v := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hv,
      show σ 1 3 = 4 by decide]
  have hstep := ha.2.2.2
  rw [hend, hsigma3 _ hqpowcop, hu, hsigma3 _ hucop] at hstep
  have hσeven : σ 1 (q ^ b) % 2 = 0 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq,
      geom_odd_mod_two (show q % 2 = 1 by omega)]
    omega
  have hσodd : Odd (σ 1 u) := Nat.odd_iff.mpr (by omega)
  rcases square_or_twice_square hσodd with ⟨a, ha⟩ | ⟨a, ha⟩
  · rw [ha, Nat.pow_mod] at hu4
    have hrem := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases (a % 4) <;> norm_num at hu4
  · omega

end TotientSigma

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R2.H2 := by
  intro n q b ha hq hq4 hne he
  exact TotientSigma.simple_three_nine_dvd ha hq hq4 hne he
