import OMAStatements.S_mo_26250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  constructor
  · rw [h]
    simp only [inv_inv]
    exact pow_two a
  · have hp : φ t * φ a * (φ t)⁻¹ = (φ a)⁻¹ := by
      simpa using congrArg φ h
    have ha : φ a = (φ a)⁻¹ := by
      calc
        φ a = φ t * φ a * (φ t)⁻¹ := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hp.symm
        _ = (φ a)⁻¹ := hp
    rw [map_pow, pow_two]
    exact (congrArg (fun x => φ a * x) ha).trans (mul_inv_cancel (φ a))
