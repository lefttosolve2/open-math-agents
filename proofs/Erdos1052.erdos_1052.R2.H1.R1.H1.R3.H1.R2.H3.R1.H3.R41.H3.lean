import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2_H3_R1_H3_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R2.H3.R1.H3.R41.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R2.H3.R1.H3.R41
-- Credit: @brunopjacob

/-! The largest prime factor `P` of `n` divides `2 * n = ∏ (1 + q ^ e)` (the balance equation,
from the unitary divisor sum formula of the second root reduction), so it divides one factor `1 + q ^ e`. For
`q = 2` this is `2 ^ a + 1`. For an odd `q` with `e ≥ 2` it is the second alternative. An odd `q`
with `e = 1` is impossible: `P` would divide `1 + q` with `q ≤ P`, so `P = q + 1` (a larger
multiple of `P` exceeds `q + 1`), and then `P` is even, hence `P = 2` and `q = 1`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2_H3_R1_H3_R41.H3 := by
  intro n P hn hP hmax
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
    (by
      obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
      rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
      exact hs)
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPn : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hPprod : P ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [hprod]
    exact Dvd.dvd.mul_left hPn 2
  obtain ⟨q, hq, hPq⟩ := (Prime.dvd_finsetProd_iff hPp.prime _).mp hPprod
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  by_cases hq2 : q = 2
  · left
    subst hq2
    rw [Nat.factorization_def n Nat.prime_two, add_comm] at hPq
    exact hPq
  · have he1 : 1 ≤ n.factorization q :=
      hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
    by_cases he : 2 ≤ n.factorization q
    · exact Or.inr ⟨q, hq, hq2, he, hPq⟩
    · exfalso
      have he' : n.factorization q = 1 := by omega
      rw [he', pow_one] at hPq
      have hqle : q ≤ P := hmax q hq
      have hqodd : q % 2 = 1 := (hqp.eq_two_or_odd).resolve_left hq2
      obtain ⟨m, hm⟩ := hPq
      have hP2 := hPp.two_le
      have hq2le := hqp.two_le
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hm
        omega
      rcases Nat.lt_or_ge m 2 with hlt | hge
      · have hm1 : m = 1 := by omega
        subst hm1
        rw [mul_one] at hm
        rcases hPp.eq_two_or_odd with h | h <;> omega
      · have h2P : 2 * P ≤ P * m := by nlinarith
        omega
