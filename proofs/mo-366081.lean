import OMAStatements.S_mo_366081
import Mathlib

/-!
The Legendre polynomial of index `n` has degree at most `n`, so its `m`-th derivative vanishes
for `n < m`. Hence the Ferrers function is identically zero and so is the integral.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n hnm
  have h1 : ((1 - X) * C (1 / 2) : ℝ[X]).natDegree ≤ 1 := by compute_degree
  have h2 : (OMA.S_mo_366081.legendre n).natDegree < m := by
    refine lt_of_le_of_lt ?_ hnm
    unfold OMA.S_mo_366081.legendre
    calc _ ≤ ((shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree *
          ((1 - X) * C (1 / 2) : ℝ[X]).natDegree := natDegree_comp_le
      _ ≤ (shiftedLegendre n).natDegree * 1 := Nat.mul_le_mul natDegree_map_le h1
      _ = n := by rw [mul_one, natDegree_shiftedLegendre]
  have h3 : ∀ x, OMA.S_mo_366081.ferrers m n x = 0 := by
    intro x
    unfold OMA.S_mo_366081.ferrers
    rw [iterate_derivative_eq_zero h2, eval_zero, mul_zero]
  simp [h3]
