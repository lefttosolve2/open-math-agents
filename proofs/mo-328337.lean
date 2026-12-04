import OMAStatements.S_mo_328337
import Mathlib

-- The inner sigma-derivation x -> a x - sigma(x) a is additive, satisfies the twisted Leibniz
-- rule, and kills 1.

open OMA.S_mo_328337 in
theorem OMA.solution : type_of% @OMA.S_mo_328337.main := by
  intro R _ σ a x y
  refine ⟨?_, ?_, ?_⟩
  · unfold D; rw [map_add]; noncomm_ring
  · unfold D; rw [map_mul]; noncomm_ring
  · unfold D; rw [map_one]; noncomm_ring
