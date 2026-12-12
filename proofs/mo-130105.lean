import OMAStatements.S_mo_130105
import Mathlib.Tactic

/-!
# Proof for MO 130105 (Two colors for the cubic lattice face-neighbor graph)

If `x` and `y` agree off coordinate `j` and satisfy `x j = y j + 1` or `y j = x j + 1`, then
`∑ i, x i = (∑ i, y i) ± 1`, so their remainders modulo `2` are distinct.
-/

/-- Proves `OMA.S_mo_130105.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y ⟨j, hj, heq⟩
  have hsum : ∑ i : Fin n, (x i - y i) = x j - y j := by
    refine Finset.sum_eq_single j ?_ ?_
    · intro i _ hij
      rw [heq i hij, sub_self]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [Finset.sum_sub_distrib] at hsum
  rcases hj with h | h <;> omega
