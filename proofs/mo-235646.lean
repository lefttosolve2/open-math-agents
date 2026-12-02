import OMAStatements.S_mo_235646
import Mathlib

open OMA.S_mo_235646

theorem OMA.ker235646 (x : ZMod 2 × ZMod 4) :
    x ∈ reduceSecond.ker ↔ ∃ y : ZMod 2 × ZMod 4, y + y = x := by
  rw [AddMonoidHom.mem_ker]
  revert x
  decide

theorem OMA.solution : type_of% @OMA.S_mo_235646.main := by
  refine ⟨fun A B _ _ ψ => ⟨MulEquiv.prodCongr (MulEquiv.refl A) ψ, fun x => rfl⟩, ?_, ?_, ?_⟩
  · intro y
    revert y
    decide
  · rw [AddSubgroup.characteristic_iff_comap_le]
    intro φ x hx
    rw [AddSubgroup.mem_comap] at hx
    rw [OMA.ker235646] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    refine ⟨φ.symm y, ?_⟩
    rw [← map_add, hy]
    exact φ.symm_apply_apply x
  · rintro ⟨φ, hφ⟩
    have h1 := hφ (1, 0)
    have h2 : φ (1, 0) + φ (1, 0) = 0 := by
      rw [← map_add]
      have e : ((1, 0) : ZMod 2 × ZMod 4) + (1, 0) = 0 := by decide
      rw [e, map_zero]
    have key : ∀ y : ZMod 2 × ZMod 4, y + y = 0 →
        reduceSecond y ≠ (reduceSecond ((1, 0) : ZMod 2 × ZMod 4)).swap := by decide
    exact key _ h2 h1
