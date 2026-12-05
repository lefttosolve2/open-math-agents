import OMAReductions.R_Erdos672_erdos_672_R1_H2_R1
import Mathlib

/-! A nonzero natural number whose valuations are all divisible by `p` is a `p`-th power. -/

theorem OMA.solution : OMA.R_Erdos672_erdos_672_R1_H2_R1.H2 := by
  intro m p hm h
  refine ⟨∏ r ∈ m.primeFactors, r ^ (m.factorization r / p), ?_⟩
  rw [← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [← pow_mul, Nat.div_mul_cancel (h r hr)]
