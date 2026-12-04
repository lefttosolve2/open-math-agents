import OMAStatements.S_oeis_a163774
import Mathlib

-- Problem: A163774, row sums of the central coefficients triangle A163771.
-- Upstream: formal-conjectures statements/oeis-a163774.lean (declaration OMA.S_oeis_a163774.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Proof: (2i)$ = C(2i, i); exchanging the two sums, the inner sum over k is
-- sum_{k <= i} C(n-k, n-i) = C(n+1, i) by the hockey-stick identity.

namespace OMA.P_oeis_a163774

open OMA.S_oeis_a163774

theorem swing_two_mul (i : ℕ) : swing (2 * i) = (2 * i).choose i := by
  unfold swing
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show 2 * i / 2 = i by omega,
    show 2 * i - i = i by omega, sq]

theorem inner (n i : ℕ) (hi : i ≤ n) :
    ∑ k ∈ Finset.range (i + 1), ((n - k).choose (n - i) : ℤ) = ((n + 1).choose i : ℤ) := by
  rw [← Nat.cast_sum, ← Finset.sum_range_reflect (fun k => (n - k).choose (n - i))]
  congr 1
  calc
    _ = ∑ k ∈ Finset.range (i + 1), (k + (n - i)).choose (n - i) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      congr 1
      have := Finset.mem_range.mp hk
      omega
    _ = _ := by
      rw [Nat.sum_range_add_choose, show i + (n - i) + 1 = n + 1 by omega,
        show n - i + 1 = n + 1 - i by omega, Nat.choose_symm (by omega)]

end OMA.P_oeis_a163774

open OMA.S_oeis_a163774 OMA.P_oeis_a163774 in
theorem OMA.solution : type_of% @OMA.S_oeis_a163774.main := by
  intro n
  unfold a T
  rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun i => Finset.range (i + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range_succ_iff.mp hi
    rw [← inner n i hi', Finset.mul_sum, Finset.sum_mul]
    simp only [swing_two_mul]
  · intro k i
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
