import OMAStatements.S_mo_359368

open OMA.S_mo_359368

theorem OMA.solution : type_of% @OMA.S_mo_359368.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _
    refine ⟨?_, Submonoid.gc_saturation R⟩
    intro S I
    rw [differences, Ideal.span_le]
    exact Set.image_subset_iff
  · intro adj
    let B := (onePlus (⊥ : Ideal ℤ)).saturation
    have hm : (-1 : ℤ) ∈ B := by
      apply Submonoid.mem_saturation_iff.mpr
      refine ⟨-1, ?_⟩
      change (-1 : ℤ) * (-1) - 1 ∈ (⊥ : Ideal ℤ)
      norm_num
    have hd : differences B.toSubmonoid ≤ (⊥ : Ideal ℤ) :=
      (adj B ⊥).mpr le_rfl
    have hn : (-1 : ℤ) - 1 ∈ differences B.toSubmonoid :=
      Ideal.subset_span ⟨-1, hm, rfl⟩
    have := hd hn
    norm_num at this
  · intro adj
    let S : SaturatedSubmonoid ℤ :=
      { carrier := {x | x ≠ 0}
        one_mem' := one_ne_zero
        mul_mem' := mul_ne_zero
        mulSaturated := fun _ _ h => mul_ne_zero_iff.mp h }
    have ht : (⊤ : Ideal ℤ) ≤ differences S.toSubmonoid := by
      apply top_le_iff.mpr
      apply (Ideal.eq_top_iff_one _).mpr
      exact Ideal.subset_span ⟨2, by change (2 : ℤ) ≠ 0; norm_num, by norm_num⟩
    have hle := (adj ⊤ S).mpr ht
    have hm : (0 : ℤ) ∈ (onePlus (⊤ : Ideal ℤ)).saturation := by
      apply Submonoid.le_toSubmonoid_saturation
      change (0 : ℤ) - 1 ∈ (⊤ : Ideal ℤ)
      simp
    exact (hle hm : (0 : ℤ) ≠ 0) rfl
