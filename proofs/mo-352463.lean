import OMAStatements.S_mo_352463

theorem OMA.solution : type_of% @OMA.S_mo_352463.main := by
  intro Z _ X Y _ _ _
  have hx : (X ⊔ Y).map (QuotientGroup.mk' X) = Y.map (QuotientGroup.mk' X) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
  have hy : (X ⊔ Y).map (QuotientGroup.mk' Y) = X.map (QuotientGroup.mk' Y) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq]
  have ex : ((Z ⧸ X) ⧸ Y.map (QuotientGroup.mk' X)) ≃* (Z ⧸ (X ⊔ Y)) := (QuotientGroup.quotientMulEquivOfEq hx.symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient X (X ⊔ Y) le_sup_left)
  have ey : ((Z ⧸ Y) ⧸ X.map (QuotientGroup.mk' Y)) ≃* (Z ⧸ (X ⊔ Y)) := (QuotientGroup.quotientMulEquivOfEq hy.symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient Y (X ⊔ Y) le_sup_right)
  exact ⟨ex.trans ey.symm⟩
