import OMAStatements.S_mo_291016
import Mathlib

open OMA.S_mo_291016

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291016.main) := by
  intro h
  have h8 : (8 % 8 = 0 ∨ 8 % 8 = 1 ∨ 8 % 8 = 2 ∨ 8 % 8 = 4) := by
    norm_num
  have hinj : Function.Injective (alpha 8) := h 8 h8
  have hpos : 0 < spinFreeRank 8 - koFreeRank 8 := by decide
  let f : Fin (spinFreeRank 8 - koFreeRank 8) → ℤ := fun _ => 0
  let g : Fin (spinFreeRank 8 - koFreeRank 8) → ℤ := fun _ => 1
  have hfg : f ≠ g := by
    intro hEq
    have hval := congrFun hEq ⟨0, hpos⟩
    have h01 : (0 : ℤ) = 1 := by
      simpa [f, g] using hval
    omega
  let x : SpinBordism 8 := (0, (f, 0))
  let y : SpinBordism 8 := (0, (g, 0))
  have hxy : x ≠ y := by
    intro hEq
    have hsecond :
        (f, (0 : Fin (spinTorsionRank 8 - koTorsionRank 8) → ZMod 2)) =
        (g, (0 : Fin (spinTorsionRank 8 - koTorsionRank 8) → ZMod 2)) := by
      simpa [x, y] using congrArg Prod.snd hEq
    exact hfg (Prod.ext_iff.mp hsecond).1
  have halpha : alpha 8 x = alpha 8 y := by
    simp [alpha, x, y]
  exact hxy (hinj halpha)
