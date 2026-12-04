import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1
import Mathlib.NumberTheory.Primorial

-- Credit: @wqty123

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1.H2 := by
  intro x y hx hy
  rw [Nat.primeFactors_mul hx hy]
  let z := ∏ p ∈ x.primeFactors ∩ y.primeFactors, p
  have hz : 1 ≤ z := by
    dsimp [z]
    refine Finset.one_le_prod' ?_
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
  calc
    (∏ p ∈ x.primeFactors ∪ y.primeFactors, p) ≤
        (∏ p ∈ x.primeFactors ∪ y.primeFactors, p) * z := le_mul_of_one_le_right' hz
    _ = (∏ p ∈ x.primeFactors, p) * ∏ p ∈ y.primeFactors, p := Finset.prod_union_inter
