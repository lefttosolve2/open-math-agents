import OMAStatements.S_mo_199911

open OMA.S_mo_199911

theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by
  constructor
  · let U : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
    have hu : (1, 0) ∈ U := by simp [U]
    refine ⟨U, ?_, ?_, ?_⟩
    · intro h
      rw [h, Submodule.mem_bot] at hu
      have h1 := congrArg Prod.fst hu
      norm_num at h1
    · intro h
      have hx : (0, 1) ∈ U := h ▸ ?_
      · simpa [U] using hx
      · simp
    · rintro ⟨g, hg⟩ x hx
      have hfix : shear ∈ MulAction.stabilizer ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) x := by
        apply MulAction.mem_stabilizer_iff.mpr
        have hx' : x.2 = 0 := hx
        change shear x = x
        exact Prod.ext (by simp [shear, hx']) rfl
      have he := MulAction.mem_stabilizer_iff.mp (Subgroup.zpowers_le.mpr hfix hg)
      change g x = x at he
      rw [he]
      exact hx
  · intro U V hU hV u Ustable hdis
    have line (W : Submodule ℂ (ℂ × ℂ)) (hW : W ≠ ⊥) (hstable : stableUnderShear W) :
        (1, 0) ∈ W := by
      obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      by_cases hz : x.2 = 0
      · have hx₁ : x.1 ≠ 0 := fun h => hne (Prod.ext h hz)
        have ht := W.smul_mem x.1⁻¹ hx
        convert ht using 1
        exact Prod.ext (by simp [hx₁]) (by simp [hz])
      · have hdiff : (x.2, 0) ∈ W := by
          convert W.sub_mem (hstable x hx) hx using 1
          exact Prod.ext (by simp [shear, add_comm]) (by simp [shear])
        have ht := W.smul_mem x.2⁻¹ hdiff
        convert ht using 1
        exact Prod.ext (by simp [hz]) (by simp)
    have h := Submodule.disjoint_def.mp hdis _ (line U hU u) (line V hV Ustable)
    exact one_ne_zero (congrArg Prod.fst h)
