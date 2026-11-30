import OMAStatements.S_mo_119910

open OMA.S_mo_119910
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_119910.main := by
  let T := AddCircle (1 : ℝ)
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let g : ℝ →+ T := QuotientAddGroup.mk' _
  let a : T := g (Real.sqrt 2)
  let Γ := AddSubgroup.zmultiples a
  let q : ℚ →+ T := g.comp (Rat.castHom ℝ).toAddMonoidHom
  let Λ := q.range
  have hg : Function.Surjective g := QuotientAddGroup.mk_surjective
  have hΓ : Dense (Γ : Set T) := by
    rw [AddSubgroup.coe_zmultiples]
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa [Nat.cast_ofNat] using irrational_sqrt_two
  have ha : addOrderOf a = 0 := AddCircle.denseRange_zsmul_iff.mp (by
    simpa only [Γ, AddSubgroup.coe_zmultiples, DenseRange] using hΓ)
  have hΛ : Dense (Λ : Set T) :=
    hg.denseRange.comp Rat.denseRange_cast (AddCircle.continuous_mk' _)
  have hΓCount : Countable Γ := by
    apply Set.countable_coe_iff.mpr
    change Set.Countable ((AddSubgroup.zmultiples a : AddSubgroup T) : Set T)
    rw [AddSubgroup.coe_zmultiples]
    exact Set.countable_range _
  have hΛCount : Countable Λ := Set.countable_coe_iff.mpr (Set.countable_range q)
  have hInf : Infinite T :=
    Infinite.of_injective (fun n : ℤ => n • a)
      (injective_zsmul_iff_not_isOfFinAddOrder.mpr (addOrderOf_eq_zero_iff.mp ha))
  have infDense (S : Set T) (hS : Dense S) : Infinite S := by
    apply Set.infinite_coe_iff.mpr
    intro hfinite
    have heq : S = Set.univ := hfinite.isClosed.closure_eq.symm.trans hS.closure_eq
    exact Set.infinite_univ (heq ▸ hfinite)
  refine ⟨Γ, Λ, hΓ, hΛ, hΓCount, infDense Γ hΓ, hΛCount, infDense Λ hΛ, ?_, ?_⟩
  · exact ⟨a, ⟨1, by simp⟩, ha, rfl⟩
  · intro x hx
    obtain ⟨r, rfl⟩ := hx
    exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨r, by simp⟩
