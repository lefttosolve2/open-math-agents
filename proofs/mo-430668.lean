import OMAStatements.S_mo_430668
import Mathlib

/-!
On the chart a ≠ 0 we have b^2 = a c and b^3 = a^2 d, so both identities follow from
a * a⁻¹ = 1 by linear combinations. The parameterization identities are ring identities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  refine ⟨fun a b c d ha hac had => ?_, fun a t => ⟨by ring, by ring, by ring⟩⟩
  have h : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  refine ⟨?_, ?_⟩
  · linear_combination (a * a⁻¹ ^ 2) * hac + (-c * (a * a⁻¹ + 1)) * h
  · linear_combination (a ^ 2 * a⁻¹ ^ 3) * had + (a * a⁻¹ ^ 3 * b) * hac +
      (-d * ((a * a⁻¹) ^ 2 + a * a⁻¹ + 1)) * h
