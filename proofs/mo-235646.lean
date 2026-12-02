import OMAStatements.S_mo_235646
import Mathlib

lemma OMA.mo235646_aux1 : ∀ x : ZMod 2 × ZMod 4,
    OMA.S_mo_235646.reduceSecond x = 0 ↔ ∃ y, y + y = x := by decide

lemma OMA.mo235646_aux2 : ∀ y : ZMod 2 × ZMod 4,
    y + y = 0 → OMA.S_mo_235646.reduceSecond y ≠ (0, 1) := by decide

lemma OMA.mo235646_aux3 : Function.Surjective OMA.S_mo_235646.reduceSecond := by decide

theorem OMA.solution : type_of% @OMA.S_mo_235646.main := by
  refine ⟨fun A B _ _ ψ => ⟨MulEquiv.prodCongr (MulEquiv.refl A) ψ, fun x => rfl⟩,
    OMA.mo235646_aux3, ?_, ?_⟩
  · refine ⟨fun ϕ => ?_⟩
    ext x
    simp only [AddSubgroup.mem_comap, AddMonoidHom.mem_ker]
    rw [OMA.mo235646_aux1, OMA.mo235646_aux1]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨ϕ.symm y, ?_⟩
      apply ϕ.injective
      rw [map_add, AddEquiv.apply_symm_apply, hy]
      rfl
    · rintro ⟨y, rfl⟩
      exact ⟨ϕ y, (map_add ϕ y y).symm⟩
  · rintro ⟨φ, hφ⟩
    have h1 := hφ (1, 0)
    have h2 : φ (1, 0) + φ (1, 0) = 0 := by
      rw [← map_add]
      have : ((1, 0) : ZMod 2 × ZMod 4) + (1, 0) = 0 := by decide
      rw [this, map_zero]
    exact OMA.mo235646_aux2 _ h2 (by rw [h1]; decide)

