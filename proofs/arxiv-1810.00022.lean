import OMAStatements.S_arxiv_1810_00022

open ModularGroup in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00022.main := by
  intro ℓ hℓ H hH
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hle : H ≤ CongruenceSubgroup.Gamma0 ℓ
  · left; exact le_antisymm hle hH
  right
  obtain ⟨g, hgH, hg0⟩ := Set.not_subset.1 hle
  rw [SetLike.mem_coe, CongruenceSubgroup.Gamma0_mem] at hg0
  set c : ZMod ℓ := ((g 1 0 : ℤ) : ZMod ℓ) with hc
  set d : ZMod ℓ := ((g 1 1 : ℤ) : ZMod ℓ) with hd
  set m : ℤ := ((-d * c⁻¹ : ZMod ℓ).val : ℤ) with hm
  have hTm : T ^ m ∈ H := hH (by
    rw [CongruenceSubgroup.Gamma0_mem, coe_T_zpow]; simp)
  have hentry : ((g * T ^ m * S : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0
      = g 1 0 * m + g 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, coe_T_zpow, coe_S]
  have hmz : ((m : ℤ) : ZMod ℓ) = -d * c⁻¹ := by
    rw [hm]; push_cast; exact ZMod.natCast_zmod_val _
  have hgS : g * T ^ m * S ∈ H := hH (by
    rw [CongruenceSubgroup.Gamma0_mem, hentry]
    push_cast
    rw [hmz, ← hc, ← hd]
    field_simp
    ring)
  have hS : S ∈ H := by
    have := H.mul_mem (H.inv_mem (H.mul_mem hgH hTm)) hgS
    simpa [mul_assoc] using this
  have hT : T ∈ H := hH (by rw [CongruenceSubgroup.Gamma0_mem]; simp [coe_T])
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact hS
  · exact hT
