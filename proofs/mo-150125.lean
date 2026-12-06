import OMAStatements.S_mo_150125
import Mathlib

/-!
# Equivariant Dilation Between Concentric Annuli

Dilation by `2` on any real normed vector space `E` is smooth with smooth inverse dilation
by `1 / 2`, maps the open shell `1 < ‖x‖ < 2` bijectively onto `2 < ‖y‖ < 4`, and commutes
with every linear isometry `O : E ≃ₗᵢ[ℝ] E`.
-/

/-- Dilation by `2` gives a smooth equivariant diffeomorphism between the open shells
`1 < ‖x‖ < 2` and `2 < ‖x‖ < 4` in any real normed vector space `E`. -/
theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.smul contDiff_id
  · exact contDiff_const.smul contDiff_id
  · intro x
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · intro x
    rw [smul_smul]
    norm_num
  · intro x
    rw [smul_smul]
    norm_num
  · intro x
    exact O.map_smul (2 : ℝ) x
