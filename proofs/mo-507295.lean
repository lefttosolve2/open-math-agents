import OMAStatements.S_mo_507295
import Mathlib

/-!
At a point of `U` every partial derivative of `A` and of `C` vanishes, so both curls vanish there
and their sum cannot be `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_507295.main := by
  rintro U _ ⟨x, hx⟩ ⟨A, C, _, hA, hC, h⟩
  have h1 := h x hx
  have a1 := hA x hx 0 1
  have a2 := hA x hx 1 0
  have c1 := hC x hx 2 3
  have c2 := hC x hx 3 2
  unfold OMA.S_mo_507295.curl at h1
  linarith
