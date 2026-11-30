import OMAStatements.S_mo_235646

open OMA.S_mo_235646

theorem OMA.solution : type_of% @OMA.S_mo_235646.main := by
  constructor
  · intro A B _ _ ψ
    exact ⟨(MulEquiv.refl A).prodCongr ψ, fun _ => rfl⟩
  · have hsurj : Function.Surjective reduceSecond := by decide
    have hker : ∀ x : ZMod 2 × ZMod 4,
        x ∈ reduceSecond.ker ↔ ∃ y : ZMod 2 × ZMod 4, y + y = x := by decide
    refine ⟨hsurj, AddSubgroup.characteristic_iff_comap_le.mpr ?_, ?_⟩
    · intro φ x hx
      obtain ⟨y, hy⟩ := (hker (φ x)).mp hx
      exact (hker x).mpr ⟨φ.symm y, by rw [← map_add, hy, φ.symm_apply_apply]⟩
    · rintro ⟨φ, hφ⟩
      have hv : φ (1, 0) + φ (1, 0) = 0 := by rw [← map_add, show
        ((1, 0) : ZMod 2 × ZMod 4) + (1, 0) = 0 by decide, map_zero]
      have hc : ∀ x : ZMod 2 × ZMod 4, x + x = 0 → (reduceSecond x).2 = 0 := by decide
      have hk := congrArg Prod.snd (hφ (1, 0))
      exact (by decide : (0 : ZMod 2) ≠ (reduceSecond (1, 0)).1)
        ((hc _ hv).symm.trans hk)
