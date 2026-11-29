import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R3.H1. Its hypothesis is defined in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R3.lean (already imported).
-- A step can only be proved: there is no disproof form.

/-!
Prime propagation for a unitary perfect number `n`.

The balance equation `∏ (1 + p ^ e_p) = 2 * n` over the prime powers of `n` (lemma
`prod_eq_two_mul` of the reduction `Erdos1052.erdos_1052.R1`, by @adammcarter) shows that every
factor `1 + q ^ e_q` divides `2 * n`. Hence an odd prime dividing such a factor divides `n`.
For a prime `p` with exponent one the factor is `p + 1`.
-/

namespace S48Closure

/-- Every factor `1 + q ^ e_q` of the balance product divides `2 * n`. -/
theorem factor_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

/-- An odd prime dividing `2 * n` is an odd prime factor of `n`. -/
theorem odd_prime_mem {n r : ℕ} (hn : n ≠ 0) (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 2 * n) :
    r ∈ n.primeFactors.erase 2 := by
  refine Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, ?_, hn⟩⟩
  rcases hr.dvd_mul.mp hd with h2 | hrn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2) hr2
  · exact hrn

/-- For a prime of exponent one the factor is `p + 1`. -/
theorem simple_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (he : n.factorization p = 1) : p + 1 ∣ 2 * n := by
  have key := factor_dvd h hp
  rw [he, pow_one, add_comm] at key
  exact key

end S48Closure

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R3.H1 := by
  intro n h
  have hn : n ≠ 0 := h.2.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro p hp he
    exact S48Closure.simple_dvd h (Finset.mem_of_mem_erase hp) he
  · intro p hp he r hr hr2 hd
    exact S48Closure.odd_prime_mem hn hr hr2
      (hd.trans (S48Closure.simple_dvd h (Finset.mem_of_mem_erase hp) he))
  · intro q hq r hr hr2 hd
    exact S48Closure.odd_prime_mem hn hr hr2
      (hd.trans (S48Closure.factor_dvd h (Finset.mem_of_mem_erase hq)))
