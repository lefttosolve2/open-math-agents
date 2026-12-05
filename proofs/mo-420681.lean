import OMAStatements.S_mo_420681

namespace OMA.P_mo_420681

open OMA.S_mo_420681 Set MeasureTheory

theorem solution : type_of% @OMA.S_mo_420681.main := by
  intro s hs hdisj hunion
  let f : (Σ i, s i) → ℝ := fun p => p.2.1
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨i, ⟨x, hx⟩⟩ ⟨j, ⟨y, hy⟩⟩ hxy
      dsimp only [f] at hxy
      subst hxy
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hx hy
      subst hij
      rfl
    · intro x
      have hx : x ∈ ⋃ i, s i := by rw [hunion]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩
  let eqv : (Σ i, s i) ≃ ℝ := Equiv.ofBijective f hf_bij
  have hf_cont : Continuous eqv := by
    rw [continuous_sigma_iff]
    intro i
    exact continuous_subtype_val
  have hf_meas : Measurable eqv := by
    intro U hU
    rw [MeasurableSpace.measurableSet_iInf]
    intro i
    exact measurable_subtype_coe hU
  have hsymm_meas : Measurable eqv.symm := by
    intro U hU
    rw [MeasurableSpace.measurableSet_iInf] at hU
    have hpre : eqv.symm ⁻¹' U = ⋃ i : ℕ, (s i ∩ (Subtype.val '' (Sigma.mk (β := fun j => s j) i ⁻¹' U))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image,
        Subtype.exists]
      constructor
      · intro hx
        rcases h : eqv.symm x with ⟨i, ⟨y, hy⟩⟩
        have heq : eqv ⟨i, ⟨y, hy⟩⟩ = x := h ▸ eqv.apply_symm_apply x
        have hxy : y = x := heq
        subst hxy
        refine ⟨i, hy, y, hy, ?_, rfl⟩
        rwa [h] at hx
      · rintro ⟨i, hi, y, hy, hmem, rfl⟩
        have hsymm_eq : eqv.symm y = ⟨i, ⟨y, hy⟩⟩ :=
          eqv.injective (by simp [eqv, f])
        rw [hsymm_eq]
        exact hmem
    rw [hpre]
    refine MeasurableSet.iUnion fun i => ?_
    refine (hs i).inter ?_
    have hUi : MeasurableSet (Sigma.mk (β := fun j => s j) i ⁻¹' U) := hU i
    rw [MeasurableSpace.measurableSet_comap] at hUi
    obtain ⟨B, hB, hBeq⟩ := hUi
    have himg : Subtype.val '' (Sigma.mk (β := fun j => s j) i ⁻¹' U) = B ∩ s i := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Subtype.exists]
      constructor
      · rintro ⟨z, hz, hmem, rfl⟩
        have : z ∈ B := by
          have : (⟨z, hz⟩ : s i) ∈ Subtype.val ⁻¹' B := hBeq ▸ hmem
          exact this
        exact ⟨this, hz⟩
      · rintro ⟨hyB, hys⟩
        refine ⟨y, hys, ?_, rfl⟩
        exact hBeq ▸ hyB
    rw [himg]
    exact hB.inter (hs i)
  refine ⟨⟨eqv, hf_meas, hsymm_meas⟩, hf_cont⟩

end OMA.P_mo_420681

theorem OMA.solution : type_of% @OMA.S_mo_420681.main :=
  OMA.P_mo_420681.solution
