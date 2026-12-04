import OMAStatements.S_mo_437070

-- Credit: @Oceanswave

/-!
# Proof of MathOverflow 437070

The fundamental structure theorem for finitely generated abelian groups decomposes any finitely
generated abelian group `G` as a product of a free abelian group `Fin n →₀ ℤ` and a finite direct
sum of cyclic prime-power groups `ZMod (pᵢ ^ eᵢ)`. This is `AddCommGroup.equiv_free_prod_directSum_zmod`.
-/

/-- Every finitely generated abelian group decomposes into a free part and primary cyclic factors. -/
theorem OMA.solution : type_of% @OMA.S_mo_437070.main := by
  intro G _ _
  exact AddCommGroup.equiv_free_prod_directSum_zmod G
