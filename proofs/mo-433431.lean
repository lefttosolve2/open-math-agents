import OMAStatements.S_mo_433431
open OMA.S_mo_433431
namespace OMAAux_S_mo_433431

theorem main_aux :
    Function.Injective (fun x : ℤ => 2*x) ∧
    (∀ x : ℤ, (x : ZMod 2) = 0 ↔ ∃ y : ℤ, x = 2*y) ∧
    ¬ Function.Injective (fun x : ZMod 2 => 2*x)  := by
  refine ⟨fun a b h => ?_, fun x => ?_, fun h => ?_⟩
  · simp only at h; omega
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, by simpa using hy⟩
    · rintro ⟨y, hy⟩; exact ⟨y, by simpa using hy⟩
  · have : (0 : ZMod 2) = 1 := h (by decide)
    exact absurd this (by decide)
end OMAAux_S_mo_433431

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by exact @OMAAux_S_mo_433431.main_aux
