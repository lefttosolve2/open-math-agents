import OMAStatements.S_mo_498565

theorem OMA.solution : type_of% @OMA.S_mo_498565.main := by
  intro n σ
  have h := card_derangements_eq_numDerangements (Fin n)
  rw [Fintype.card_fin] at h
  rw [← h]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft σ⁻¹) ?_)
  intro τ
  simp only [Equiv.coe_mulLeft, mem_derangements_iff_fixedPoints_eq_empty, Set.eq_empty_iff_forall_notMem, Function.mem_fixedPoints, Function.IsFixedPt, Equiv.Perm.coe_mul, Function.comp_apply]
  refine forall_congr' fun i => not_congr ?_
  rw [Equiv.Perm.inv_eq_iff_eq]
