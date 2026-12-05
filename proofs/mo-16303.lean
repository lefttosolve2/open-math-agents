import OMAStatements.S_mo_16303

/-!
# Proof for MO 16303

Completes the square pointwise inside the finite sum and applies `Real.exp_add`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_16303.main := by
  intro n k a T hT
  rw [← Real.exp_add]
  congr 1
  have hsum : ∑ i : Fin n, ((k i) ^ 2 + (k i + a i) ^ 2) =
      ∑ i : Fin n, ((a i) ^ 2 / 2 + 2 * (k i + a i / 2) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp
  ring
