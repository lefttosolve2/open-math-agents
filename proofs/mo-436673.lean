import OMAStatements.S_mo_436673

open OMA.S_mo_436673

lemma sl_mem_det_registry {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod m)) :
    g ∈ SL2inGL m ↔ (g : Matrix (Fin 2) (Fin 2) (ZMod m)).det = 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact s.property
  · intro h
    refine ⟨⟨g.val, h⟩, ?_⟩
    apply Units.ext
    rfl

lemma root_val_registry {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {ζ : F} (hz : IsPrimitiveRoot ζ m) (a : ZMod m) :
    ζ ^ a.val = ζ ↔ a = 1 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  calc
    ζ ^ a.val = ζ ↔ ζ ^ a.val = ζ ^ 1 := by rw [pow_one]
    _ ↔ a.val ≡ 1 [MOD orderOf ζ] := (hz.isOfFinOrder hm.ne').pow_eq_pow_iff_modEq
    _ ↔ a.val ≡ 1 [MOD m] := by rw [← hz.eq_orderOf]
    _ ↔ a = 1 := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one]

theorem OMA.solution : type_of% @OMA.S_mo_436673.main := by
  intro K _ _ Kbar _ _ _ _ E _ m hm b ρ hρ ζ hζ hw hsurj
  let H := Subgroup.comap ρ (SL2inGL m)
  have hfix (σ : Kbar ≃ₐ[K] Kbar) : σ ∈ H ↔ σ ζ = ζ := by
    change ρ σ ∈ SL2inGL m ↔ σ ζ = ζ
    rw [sl_mem_det_registry, hw, root_val_registry hm hζ]
  change IntermediateField.fixedField H = IntermediateField.adjoin K {ζ}
  apply le_antisymm
  · calc
      IntermediateField.fixedField H ≤
          IntermediateField.fixedField (IntermediateField.adjoin K {ζ}).fixingSubgroup := by
        apply IntermediateField.fixedField_antitone
        intro σ hσ
        exact (hfix σ).2 ((IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ ζ
          (IntermediateField.mem_adjoin_simple_self K ζ))
      _ = _ := InfiniteGalois.fixedField_fixingSubgroup _
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    intro σ
    exact (hfix σ.val).1 σ.property
