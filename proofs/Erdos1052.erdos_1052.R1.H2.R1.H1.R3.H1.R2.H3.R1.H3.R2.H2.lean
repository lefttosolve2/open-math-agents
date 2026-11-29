import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1.H3.R2
-- Credit: @muhuuh
-- The product of the nonzero factors 1 + p^e has q-adic valuation equal to the sum of their valuations
-- (Nat.factorization_prod), and q^e dividing it bounds e by that valuation.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H3_R2.H2 := by
  intro n hn q hq hdvd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hne : ∀ p ∈ n.primeFactors.erase q, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
  have hX : ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne
  have h1 := (hqp.pow_dvd_iff_le_factorization hX).mp hdvd
  rw [Nat.factorization_prod hne, Finset.sum_apply'] at h1
  exact h1
