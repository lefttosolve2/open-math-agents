import OMAStatements.S_mo_338887

open Module IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_338887.main := by
  intro F E _ _ _ hd
  let : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have ht : finrank F (⊤ : IntermediateField F E) = 3 := by
    simpa only [IntermediateField.finrank_top, mul_one, hd] using
      Module.finrank_mul_finrank F (⊤ : IntermediateField F E) E
  have criterion (x : E) : F⟮x⟯ = ⊤ ↔ x ∉ Set.range (algebraMap F E) := by
    rw [← IntermediateField.mem_bot]
    constructor
    · intro h hx
      have hb : F⟮x⟯ ≤ ⊥ := IntermediateField.adjoin_simple_le_iff.mpr hx
      rw [h] at hb
      have he := le_antisymm hb bot_le
      rw [he, IntermediateField.finrank_bot] at ht
      contradiction
    · intro hx
      have dvd : finrank F F⟮x⟯ ∣ 3 :=
        ⟨finrank F⟮x⟯ E, hd.symm.trans
          (Module.finrank_mul_finrank F F⟮x⟯ E).symm⟩
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd with h | h
      · have he : (⊥ : IntermediateField F E) = F⟮x⟯ :=
          IntermediateField.eq_of_le_of_finrank_eq bot_le
            (IntermediateField.finrank_bot.trans h.symm)
        exact (hx (he.symm ▸ IntermediateField.mem_adjoin_simple_self F x)).elim
      · exact IntermediateField.eq_of_le_of_finrank_eq le_top (h.trans ht.symm)
  refine ⟨criterion, ⟨Module.finBasisOfFinrankEq F E hd⟩, ?_⟩
  intro b i j hij
  apply (criterion _).mpr
  rintro ⟨c, hc⟩
  have he : c • b j = b i := by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ (b.ne_zero j)]
  have h := congrArg (fun y : E => b.repr y i) he
  simp [hij] at h
