import OMAStatements.S_mo_433431
import Mathlib

/-!
# Proof of MO 433431

Multiplication by `2` is injective on `ℤ` (`2 * x = 2 * y → x = y`), an integer maps to `0` in `ZMod 2`
if and only if it is even (`x = 2 * y`), and multiplication by `2` on `ZMod 2` is not injective
since `2 * 0 = 2 * 1 = 0` while `0 ≠ 1` in `ZMod 2`.
-/

namespace OMA.P_mo_433431

private lemma solution_aux : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    dsimp at h
    omega
  · intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, by simpa using hy⟩, fun ⟨y, hy⟩ => ⟨y, by simpa using hy⟩⟩
  · intro h
    have h01 : (0 : ZMod 2) = (1 : ZMod 2) := h (by decide)
    exact absurd h01 (by decide)

end OMA.P_mo_433431

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := OMA.P_mo_433431.solution_aux
