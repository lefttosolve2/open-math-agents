import Mathlib

-- Step wp-minimum-overlap-problem: Erdős minimum overlap problem (Wikipedia, "Minimum overlap problem")
-- Credit: @mwhuss
-- Source statement: A, B complementary subsets of {1, ..., 2n}, both of cardinality n;
-- M_k = # of solutions of a - b = k, k an integer between -2n and 2n; M(n) := min_{A,B} max_k M_k.
-- Asymptotic claim stated on the page (Haugland): the limit of M(n)/n exists and is < 0.385694.

open Finset

/-- `M_k` for a split `(A, B)`: the number of solutions of `a - b = k` with `a ∈ A`, `b ∈ B`. -/
def overlapCount (A B : Finset ℕ) (k : ℤ) : ℕ :=
  ((A ×ˢ B).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = k).card

/-- `M n` = min over splittings `{1,…,2n} = A ⊎ B` with `card A = card B = n` of `max_k M_k`. -/
noncomputable def M (n : ℕ) : ℕ :=
  sInf { m | ∃ A : Finset ℕ,
    A ⊆ Icc 1 (2 * n) ∧ A.card = n ∧
    m = (Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).sup
          (fun k => overlapCount A (Icc 1 (2 * n) \ A) k) }

namespace OMA.S_wp_minimum_overlap_problem

theorem main :
    ∃ L : ℝ,
      Filter.Tendsto (fun n : ℕ => (M n : ℝ) / (n : ℝ)) Filter.atTop (nhds L) ∧
        L < (0.385694 : ℝ) := by
  sorry

end OMA.S_wp_minimum_overlap_problem
