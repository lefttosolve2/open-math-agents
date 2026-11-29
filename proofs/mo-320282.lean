import OMAStatements.S_mo_320282
import Mathlib

/-!
# MO 320282: a total coloring of `K_{2n+1}` with `2n + 1` colors

Color the vertex `x` by `2x` and the edge `{x, y}` by `x + y` in `ZMod (2n+1)`. Since `2` is a unit
there, vertex colors are injective; edges at `x` get the distinct colors `x + y`; and
`x + y = 2x` or `x + y = 2y` forces `x = y`.
-/

namespace OMA.P320282

theorem main' : ∀ n : ℕ,
    ∃ vertex : ZMod (2*n+1) → ZMod (2*n+1),
    ∃ edge : ZMod (2*n+1) → ZMod (2*n+1) → ZMod (2*n+1),
      Function.Injective vertex ∧
      (∀ x y, edge x y = edge y x) ∧
      (∀ x y z, y ≠ z → edge x y ≠ edge x z) ∧
      (∀ x y, x ≠ y → edge x y ≠ vertex x ∧ edge x y ≠ vertex y) := by
  intro n
  have hc : Nat.Coprime 2 (2 * n + 1) := Nat.coprime_two_left.mpr (odd_two_mul_add_one n)
  have hu : IsUnit ((2 : ℕ) : ZMod (2 * n + 1)) := (ZMod.isUnit_iff_coprime 2 (2 * n + 1)).mpr hc
  rw [Nat.cast_ofNat] at hu
  refine ⟨fun x => 2 * x, fun x y => x + y, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact hu.mul_left_cancel h
  · intro x y
    ring
  · intro x y z hyz h
    exact hyz (add_left_cancel h)
  · intro x y hxy
    refine ⟨fun h => hxy ?_, fun h => hxy ?_⟩
    · linear_combination -h
    · linear_combination h

end OMA.P320282

theorem OMA.solution : type_of% @OMA.S_mo_320282.main := OMA.P320282.main'
