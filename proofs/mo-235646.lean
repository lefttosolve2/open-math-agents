import OMAStatements.S_mo_235646
import Mathlib

/-!
First claim: `id × ψ` lifts `ψ`. Second claim: `reduceSecond` is onto (finite check); its kernel is the set
of doubles `y + y`, which every automorphism preserves; and no automorphism lifts the swap, because the image of
`(1, 0)` would be an element of order at most `2` reducing to `(0, 1)`, while every such element has order `4`.
-/

open OMA.S_mo_235646 in
theorem OMA.solution : type_of% @OMA.S_mo_235646.main := by
  refine ⟨fun A B _ _ ψ => ⟨MulEquiv.prodCongr (MulEquiv.refl A) ψ, fun x => rfl⟩, ?_, ?_, ?_⟩
  · intro y
    revert y
    decide
  · have hker : ∀ x : ZMod 2 × ZMod 4, x ∈ reduceSecond.ker ↔ ∃ y : ZMod 2 × ZMod 4, y + y = x := by
      intro x
      rw [AddMonoidHom.mem_ker]
      revert x
      decide
    refine ⟨fun φ => ?_⟩
    ext x
    rw [AddSubgroup.mem_comap, hker, hker]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨φ.symm y, φ.injective (by rw [map_add]; simpa using hy)⟩
    · rintro ⟨y, hy⟩
      exact ⟨φ y, by rw [← map_add, hy]; rfl⟩
  · rintro ⟨φ, hφ⟩
    have h1 := hφ (1, 0)
    have h2 : φ (1, 0) + φ (1, 0) = 0 := by
      rw [← map_add]
      have : ((1, 0) : ZMod 2 × ZMod 4) + (1, 0) = 0 := by decide
      rw [this, map_zero]
    have key : ∀ z : ZMod 2 × ZMod 4,
        reduceSecond z = (reduceSecond ((1, 0) : ZMod 2 × ZMod 4)).swap → z + z ≠ 0 := by decide
    exact key _ h1 h2
