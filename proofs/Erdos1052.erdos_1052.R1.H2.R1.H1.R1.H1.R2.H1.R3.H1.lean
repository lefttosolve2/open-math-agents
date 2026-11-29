import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R3.H1. Its hypothesis is defined in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R3.lean (already imported).
-- A step can only be proved: there is no disproof form.
--
-- Prime-propagation closure for a unitary perfect n.  Everything follows from the balance
-- equation  prod over the primes p of n of (1 + p^(v_p n)) = 2 n  (lemma prod_eq_two_mul of the
-- reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1, which is in the import chain):
--   each factor 1 + q^(v_q n) divides 2 n, so an odd prime r dividing it divides n.
-- For a simple prime p (v_p n = 1) the factor is p + 1.

namespace S47R2H1R3H1

/-- Each factor of the balance product divides `2 * n`. -/
theorem term_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {q : ℕ} (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  have h1 : (fun p => 1 + p ^ n.factorization p) q ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul h] at h1
  exact h1

/-- An odd prime dividing `2 * n` is an odd prime factor of `n`. -/
theorem odd_prime_mem {n r : ℕ} (hn : 0 < n) (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 2 * n) :
    r ∈ n.primeFactors.erase 2 := by
  rw [Finset.mem_erase, Nat.mem_primeFactors]
  refine ⟨hr2, hr, ?_, hn.ne'⟩
  rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
  · exact h

end S47R2H1R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  refine ⟨?_, ?_, ?_⟩
  · intro p hp he
    have h1 := S47R2H1R3H1.term_dvd hn (Finset.mem_of_mem_erase hp)
    rw [he, pow_one, add_comm] at h1
    exact h1
  · intro p hp he r hr hr2 hd
    have h1 := S47R2H1R3H1.term_dvd hn (Finset.mem_of_mem_erase hp)
    rw [he, pow_one, add_comm] at h1
    exact S47R2H1R3H1.odd_prime_mem hpos hr hr2 (hd.trans h1)
  · intro q hq r hr hr2 hd
    exact S47R2H1R3H1.odd_prime_mem hpos hr hr2
      (hd.trans (S47R2H1R3H1.term_dvd hn (Finset.mem_of_mem_erase hq)))
