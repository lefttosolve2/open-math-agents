import OMAStatements.S_mo_212117
import Mathlib

-- Chain rule with the Frechet derivative of Ring.inverse at a unit, then the product rule.
theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, hu⟩ := hu
  have hinv : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (Y t) := by
    rw [← hu]; exact hasFDerivAt_ringInverse u
  have hcomp : HasDerivAt (fun s => Ring.inverse (Y s))
      ((-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (B t * Y t)) t :=
    hinv.comp_hasDerivAt t hY
  have hval : (-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (B t * Y t)
      = -(Ring.inverse (Y t) * B t) := by
    rw [← hu, Ring.inverse_unit]
    simp [ContinuousLinearMap.mulLeftRight_apply, mul_assoc]
  rw [hval] at hcomp
  have h := hX.mul hcomp
  have e : A t * (X t * Ring.inverse (Y t)) - X t * Ring.inverse (Y t) * B t
      = A t * X t * Ring.inverse (Y t) + X t * -(Ring.inverse (Y t) * B t) := by
    noncomm_ring
  have h' : HasDerivAt (fun s => X s * Ring.inverse (Y s))
      (A t * X t * Ring.inverse (Y t) + X t * -(Ring.inverse (Y t) * B t)) t := h
  rw [e]
  exact h'
