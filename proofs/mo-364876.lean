import OMAStatements.S_mo_364876
import Mathlib

/-!
# Proof for MO 364876

Establishes the finite weighted Markov inequality
`t * ∑_{X i ≥ t} p i ≤ ∑ p i * X i` by multiplying each filtered weight
by `t ≤ X i` and extending to the full sum using nonnegativity of `p i * X i`.
-/

/-- Proof of `OMA.S_mo_364876.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by
  intro Ω _ _ p X t hp hX _
  calc
    t * (∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i)
        = ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => mul_comm t (p i)
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * X i := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_filter] at hi
          exact mul_le_mul_of_nonneg_left hi.2 (hp i)
    _ ≤ ∑ i, p i * X i := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro i _ _
          exact mul_nonneg (hp i) (hX i)
