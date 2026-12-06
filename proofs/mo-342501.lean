import OMAStatements.S_mo_342501
import Mathlib

/-!
# Proof for `mo-342501`

Proves `OMA.S_mo_342501.main`: given a surjective continuous linear map `f : E →L[ℝ] ℝ`, pick `v : E`
with `f v = 1` and define `g := (ContinuousLinearMap.id ℝ ℝ).smulRight v`. Then `f (g r) = r`
and `g` is uniformly continuous as a continuous linear map.
-/

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hsurj
  obtain ⟨v, hv⟩ := hsurj 1
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  refine ⟨g, fun r => ?_, g.uniformContinuous⟩
  simp [g, hv]
