import OMAStatements.S_mo_244741

open OMA.S_mo_244741

theorem neg_one_central_aux : (-1 : SL2Z) ∈ Subgroup.center SL2Z := by
  rw [Subgroup.mem_center_iff]
  intro g
  ext i j
  simp

theorem mk_neg_aux (γ : SL2Z) :
    QuotientGroup.mk' (Subgroup.center SL2Z) (-γ) = QuotientGroup.mk' (Subgroup.center SL2Z) γ := by
  have h : -γ = (-1 : SL2Z) * γ := by
    ext i j
    simp
  rw [h, map_mul]
  have : QuotientGroup.mk' (Subgroup.center SL2Z) (-1 : SL2Z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr neg_one_central_aux
  rw [this, one_mul]

theorem zmod4_aux : ∀ a d : ZMod 4, a * d = 1 → a = 1 ∨ a = 3 := by decide

theorem gamma0_unit_aux (γ : SL2Z) (h : γ ∈ CongruenceSubgroup.Gamma0 4) :
    ((γ 0 0 : ℤ) : ZMod 4) * ((γ 1 1 : ℤ) : ZMod 4) = 1 := by
  have hc : ((γ 1 0 : ℤ) : ZMod 4) = 0 := h
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  have := congrArg (fun z : ℤ => (z : ZMod 4)) hdet
  simpa [hc] using this

theorem image_eq_aux :
    (CongruenceSubgroup.Gamma0 4).map (QuotientGroup.mk' (Subgroup.center SL2Z)) =
      (CongruenceSubgroup.Gamma1 4).map (QuotientGroup.mk' (Subgroup.center SL2Z)) := by
  apply le_antisymm
  · rintro y ⟨γ, hγ, rfl⟩
    have hu := gamma0_unit_aux γ hγ
    have hc : ((γ 1 0 : ℤ) : ZMod 4) = 0 := hγ
    rcases zmod4_aux _ _ hu with ha | ha
    · have hd : ((γ 1 1 : ℤ) : ZMod 4) = 1 := by
        rw [ha, one_mul] at hu
        exact hu
      exact ⟨γ, (CongruenceSubgroup.Gamma1_mem 4 γ).mpr ⟨ha, hd, hc⟩, rfl⟩
    · have hd : ((γ 1 1 : ℤ) : ZMod 4) = 3 := by
        rw [ha] at hu
        revert hu
        generalize ((γ 1 1 : ℤ) : ZMod 4) = d
        revert d
        decide
      refine ⟨-γ, (CongruenceSubgroup.Gamma1_mem 4 (-γ)).mpr ⟨?_, ?_, ?_⟩, mk_neg_aux γ⟩
      · simp [ha]
        decide
      · simp [hd]
        decide
      · simp [hc]
  · exact Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 4)

theorem OMA.solution : type_of% @OMA.S_mo_244741.main := by
  refine ⟨CongruenceSubgroup.Gamma0 4, CongruenceSubgroup.Gamma1 4, inferInstance, inferInstance,
    image_eq_aux, ?_, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem]
    simp
  · rw [CongruenceSubgroup.Gamma1_mem]
    simp
    decide
  · intro g hg
    have hmem : (-1 : SL2Z) ∈ (CongruenceSubgroup.Gamma0 4).map (MulAut.conj g).toMonoidHom := by
      refine ⟨-1, ?_, ?_⟩
      · exact CongruenceSubgroup.Gamma0_mem.mpr (by simp)
      · have := Subgroup.mem_center_iff.mp neg_one_central_aux g
        simp [MulAut.conj_apply, this]
    rw [hg, CongruenceSubgroup.Gamma1_mem] at hmem
    simp at hmem
    revert hmem
    decide
