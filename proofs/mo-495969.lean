import OMAStatements.S_mo_495969
theorem OMA.solution : type_of% @OMA.S_mo_495969.main := by
  intro X _ _ _ _ N T φ g hg tg positive improve strict inv v
  have vanish (x : X) (hx : 0 ≤ x) (hφ : φ x = 0) : x = 0 := by
    by_contra h
    exact (strict x (lt_of_le_of_ne hx (Ne.symm h))).ne' hφ
  have simple (x : X) (fix : T x = x) (ortho : φ x = 0) : x = 0 := by
    have le : x⁺ ≤ T x⁺ := by
      apply sup_le _ (positive _ (posPart_nonneg x))
      have h := positive _ (sub_nonneg.mpr (le_posPart x))
      rwa [map_sub, fix, sub_nonneg] at h
    have fixed : T x⁺ = x⁺ := by
      apply sub_eq_zero.mp
      apply vanish _ (sub_nonneg.mpr le)
      rw [map_sub, inv, sub_self]
    by_cases hp : x⁺ = 0
    · have h : 0 ≤ -x := neg_nonneg.mpr (posPart_eq_zero.mp hp)
      exact neg_eq_zero.mp (vanish _ h (by rw [map_neg,ortho,neg_zero]))
    by_cases hn : x⁻ = 0
    · exact vanish _ (negPart_eq_zero.mp hn) ortho
    have h := improve x⁺ x⁻ (lt_of_le_of_ne (posPart_nonneg _) (Ne.symm hp))
      (lt_of_le_of_ne (negPart_nonneg _) (Ne.symm hn))
    rw [fixed, posPart_inf_negPart_eq_zero] at h
    exact (lt_irrefl _ h).elim
  constructor
  · intro h
    refine ⟨fun i => φ (v i) / φ g, fun i => sub_eq_zero.mp (simple _ ?_ ?_)⟩
    · rw [map_sub, h, map_smul, tg]
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (strict _ hg).ne', sub_self]
  · rintro ⟨c,h⟩ i
    rw [h, map_smul, tg]
