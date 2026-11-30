import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H1.R1.H3.R41.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H1.R1.H3.R41
-- Credit: @brunopjacob

/-! Since `p` divides `n` exactly once, `1 + p` is one of the factors of the balance equation
`∏ (1 + q) = 2 * n` (from the unitary divisor sum formula of the second root reduction), so `p + 1` divides `2 * n`.
If `p + 1` were not a power of 2 it would have an odd prime factor `r`. Then `r` divides `n`, so
`p ≤ r` by minimality of `p`; but `p + 1` is even and `r` is odd, so `2 * r` divides `p + 1` and
`2 * p ≤ 2 * r ≤ p + 1`, which is impossible. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R41.H2 := by
  intro n p hn hp hp2 hmin he
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
    (by
      obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
      rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
      exact hs)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : 1 + p ∣ 2 * n := by
    rw [← hprod]
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rwa [he, pow_one] at h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hr, hrd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact absurd hrodd (by decide)
    have hrd' : r ∣ 1 + p := by rwa [add_comm] at hrd
    have hrn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr).mp (hrd'.trans hdvd) with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
      · exact h
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
    have hle : p ≤ r := hmin r hrmem hr2
    have hpodd : p % 2 = 1 := (hpp.eq_two_or_odd).resolve_left hp2
    have h2 : 2 ∣ p + 1 := by omega
    have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
    have h2r : 2 * r ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2 hrd
    have hle2 := Nat.le_of_dvd (by omega) h2r
    have h2le := hpp.two_le
    omega
