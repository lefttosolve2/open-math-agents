import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! If the exponent of two in a unitary perfect number is two modulo four, then five divides
the number. The unitary-divisor product argument uses the identity from `Erdos1052.erdos_1052.R2`
by @adammcarter and @ubuwaits, also used in the sibling proof of H2. -/

open scoped BigOperators

private theorem five_dvd_one_add_two_pow {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1 + 2 ^ a := by
  have ha' : a = 4 * (a / 4) + 2 := by omega
  have hfour : (2 ^ 4 : ℕ) ≡ 1 [MOD 5] := by decide
  have hpow : 2 ^ a ≡ 4 [MOD 5] := by
    conv_lhs => rw [ha', pow_add, pow_mul]
    simpa using (hfour.pow (a / 4)).mul_right 4
  exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_left 1).trans (by decide))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  rintro n hn ⟨ha, h5n⟩
  exfalso
  have ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have h5prod : 5 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
    (five_dvd_one_add_two_pow ha).trans
      (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) htwo)
  rw [hsum] at h5prod
  have hprime : Nat.Prime 5 := by decide
  exact h5n ((hprime.dvd_mul.mp h5prod).resolve_left (by decide))
