import OMAStatements.S_mo_433431

namespace OMA.P_mo_433431

open OMA.S_mo_433431

theorem solution :
    Function.Injective (fun x : ℤ => 2*x) ∧
    (∀ x : ℤ, (x : ZMod 2) = 0 ↔ ∃ y : ℤ, x = 2*y) ∧
    ¬ Function.Injective (fun x : ZMod 2 => 2*x) := by
  refine ⟨fun a b h => by dsimp only at h; omega, fun x => ?_, ?_⟩
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_iff_exists_eq_mul_right
  · intro hinj
    have h01 : (0 : ZMod 2) = 1 := hinj (by decide)
    exact zero_ne_one h01

end OMA.P_mo_433431

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := OMA.P_mo_433431.solution
