import OMAStatements.S_mo_290953
import Mathlib

/-!
Each entry is a sum of two products of nonnegative numbers, and the row sum splits as
`α * ∑ r + (1 - α) * ∑ q i = α + (1 - α) = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α h0 h1 hr hq hrs hqs i
  refine ⟨fun j => add_nonneg (mul_nonneg h0 (hr j)) (mul_nonneg (by linarith) (hq i j)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrs, hqs i]
  ring
