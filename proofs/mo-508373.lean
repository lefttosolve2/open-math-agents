import OMAStatements.S_mo_508373

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_508373.main := by
  intro R K _ _ _ _ _ _ p _
  constructor
  · intro h
    have : NumberField p.ResidueField := h
    have : Algebra.IsAlgebraic ℚ K := NumberField.isAlgebraic K
    have : Algebra.IsAlgebraic ℤ K :=
      ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
        (Algebra.IsAlgebraic.isAlgebraic x)⟩
    have : Algebra.IsAlgebraic ℤ R :=
      Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom ℤ R K)
        (IsFractionRing.injective R K)
    apply le_antisymm _ bot_le
    intro x hx
    by_contra hx0
    have hxne : x ≠ 0 := fun e => hx0 (Ideal.mem_bot.mpr e)
    obtain ⟨m, hm, y, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
      (mem_nonZeroDivisors_iff_ne_zero.mpr hxne)
    have hmp : (m : R) ∈ p := by
      change algebraMap ℤ R m ∈ p
      rw [hy]
      simpa only [mul_comm] using p.mul_mem_left y hx
    have hz : algebraMap R p.ResidueField (m : R) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr hmp
    exact hm (Int.cast_eq_zero.mp (by simpa only [map_intCast] using hz))
  · rintro rfl
    exact NumberField.of_ringEquiv K (⊥ : Ideal R).ResidueField
      ((FractionRing.algEquiv R K).symm.trans
        (FractionRing.algEquiv R (⊥ : Ideal R).ResidueField)).toRingEquiv