import OMAStatements.S_mo_119910

open Set

theorem OMA.solution : type_of% @OMA.S_mo_119910.main := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let Q := AddCircle (1:ℝ)
  let a : Q := (Real.sqrt 2 : ℝ)
  let Γ := AddSubgroup.zmultiples a
  let mk : ℝ →+ Q := QuotientAddGroup.mk' _
  let rat : ℚ →+ Q := mk.comp (Rat.castHom ℝ).toAddMonoidHom
  let Λ := rat.range
  have hΓ : DenseRange (fun n : ℤ => n • a) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
  have hΛ : DenseRange rat := by
    exact (QuotientAddGroup.mk_surjective.denseRange).comp Rat.denseRange_cast (AddCircle.continuous_mk' 1)
  have ha : addOrderOf a = 0 := AddCircle.denseRange_zsmul_iff.mp hΓ
  letI : Infinite Q := Infinite.of_injective (fun n : ℤ => n • a)
    (injective_zsmul_iff_not_isOfFinAddOrder.mpr (by simpa [← addOrderOf_pos_iff,ha]))
  have hΓD : Dense (Γ : Set Q) := hΓ
  have hΛD : Dense (Λ : Set Q) := hΛ
  have hs (S : AddSubgroup Q) (h : Dense (S : Set Q)) : Infinite S := by
    apply Set.infinite_coe_iff.mpr
    intro hf
    have hcl := hf.isClosed
    have hu : (S : Set Q) = univ := hcl.closure_eq.symm.trans h.closure_eq
    exact Set.infinite_univ (hu ▸ hf)
  refine ⟨Γ,Λ,hΓD,hΛD,?_,hs Γ hΓD,?_,hs Λ hΛD,?_,?_⟩
  · exact Set.countable_coe_iff.mpr (countable_range (fun n : ℤ => n • a))
  · exact Set.countable_coe_iff.mpr (countable_range rat)
  · exact ⟨a,AddSubgroup.mem_zmultiples a,ha,rfl⟩
  · rintro b ⟨c,rfl⟩
    rw [← addOrderOf_pos_iff]
    change 0 < addOrderOf ((c : ℝ) : AddCircle (1 : ℝ))
    simpa only [mul_one] using (show 0 < addOrderOf (((c : ℝ)*1 : ℝ) : AddCircle (1 : ℝ)) from
      (AddCircle.addOrderOf_coe_rat (p := (1:ℝ)) (q := c)).symm ▸ Rat.den_pos c)
