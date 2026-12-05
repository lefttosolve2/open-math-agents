import OMAStatements.S_mo_280878
import Mathlib

/-! Take `j = (conjugation by h⁻¹) ∘ i`. Since `i h = h⁻¹`, applying `j` twice gives
`h⁻¹ * (h * g * h⁻¹) * h = g`. -/

theorem OMA.solution : type_of% @OMA.S_mo_280878.main := by
  intro G _ _ i hi h hh
  have hih : i h = h⁻¹ := (inv_eq_iff_eq_inv.mpr hh).symm
  refine ⟨i.trans (MulAut.conj h⁻¹), fun g => ?_, fun g => ?_⟩
  · rw [MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
  · rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulAut.conj_apply, MulAut.conj_apply, inv_inv,
      map_mul, map_mul, hi, map_inv, hih, inv_inv]
    group
