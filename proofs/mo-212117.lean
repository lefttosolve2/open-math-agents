import OMAStatements.S_mo_212117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hYunit
  obtain ⟨u, hu⟩ := hYunit
  have hinv : HasDerivAt (fun s => Ring.inverse (Y s))
      (-((↑u⁻¹ : R) * (B t * Y t) * (↑u⁻¹ : R))) t := by
    have h := HasFDerivAt.comp_hasDerivAt_of_eq t (hasFDerivAt_ringInverse (𝕜 := ℝ) u) hY hu
    simpa [Function.comp_def] using h
  have hmul := hX.mul hinv
  refine hmul.congr_deriv ?_
  beta_reduce
  rw [← hu, Ring.inverse_unit]
  have h1 : (↑u⁻¹ : R) * (B t * (↑u : R)) * (↑u⁻¹ : R) = (↑u⁻¹ : R) * B t := by
    rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  rw [h1]
  noncomm_ring
