import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R3.H1

Odd prime propagation under `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
Credit: @ChristFollower873461, @adammcarter (prod_eq_two_mul)
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R3.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hdvd_term : ∀ q ∈ n.primeFactors.erase 2, 1 + q ^ n.factorization q ∣ 2 * n := by
    intro q hq
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) (Finset.mem_of_mem_erase hq)
  have hmem_odd : ∀ {r : ℕ}, r.Prime → r ≠ 2 → r ∣ 2 * n → r ∈ n.primeFactors.erase 2 := by
    intro r hr hr2 hrd
    rcases (Nat.Prime.dvd_mul hr).mp hrd with hr2d | hrn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2d) hr2
    · exact Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hf
    have hd := hdvd_term p hp
    rw [hf, pow_one, add_comm] at hd
    exact hd
  · intro p hp hf r hr hr2 hrd
    have hd := hdvd_term p hp
    rw [hf, pow_one, add_comm] at hd
    exact hmem_odd hr hr2 (hrd.trans hd)
  · intro q hq r hr hr2 hrd
    exact hmem_odd hr hr2 (hrd.trans (hdvd_term q hq))
