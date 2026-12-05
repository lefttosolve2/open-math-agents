import OMAStatements.S_mo_212117
import Mathlib
open OMA.S_mo_212117
namespace OMAAux_S_mo_212117

theorem main_aux :
    ∀ (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (X Y A B : ℝ → R) (t : ℝ),
      HasDerivAt X (A t * X t) t → HasDerivAt Y (B t * Y t) t → IsUnit (Y t) →
        HasDerivAt (fun s => X s * Ring.inverse (Y s))
          (A t * (X t * Ring.inverse (Y t)) - X t * Ring.inverse (Y t) * B t) t  := by
  intro R _ _ _ X Y A B t hX hY hU
  obtain ⟨u, hu⟩ := hU
  have hi : HasDerivAt (fun s => Ring.inverse (Y s))
      (-(↑u⁻¹ * (B t * Y t) * ↑u⁻¹)) t := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu] at h
    have := h.comp_hasDerivAt t hY
    simpa [Function.comp_def] using this
  have h := hX.mul hi
  have e : Ring.inverse (Y t) = ↑u⁻¹ := by rw [← hu, Ring.inverse_unit]
  refine h.congr_deriv ?_
  rw [e]
  have e2 : (↑u⁻¹ : R) * (B t * Y t) * ↑u⁻¹ = ↑u⁻¹ * B t := by
    rw [← hu, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  rw [e2, mul_neg, ← sub_eq_add_neg, mul_assoc, mul_assoc]
end OMAAux_S_mo_212117

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by exact @OMAAux_S_mo_212117.main_aux
