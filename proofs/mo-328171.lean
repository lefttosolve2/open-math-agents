import OMAStatements.S_mo_328171

theorem OMA.solution : type_of% @OMA.S_mo_328171.main := by
  intro G _
  have habs_conj : ∀ (φ : MulAut G) (β : MulAut G),
      β ∈ OMA.S_mo_328171.absCentralAut G →
        φ * β * φ⁻¹ ∈ OMA.S_mo_328171.absCentralAut G := by
    intro φ β hβ g α
    have h1 : (φ⁻¹ g)⁻¹ * β (φ⁻¹ g) ∈ OMA.S_mo_328171.absCenter G := hβ (φ⁻¹ g)
    have h2 : (φ⁻¹ * α * φ) ((φ⁻¹ g)⁻¹ * β (φ⁻¹ g)) = (φ⁻¹ g)⁻¹ * β (φ⁻¹ g) := h1 _
    have h3 : α (g⁻¹ * (φ * β * φ⁻¹) g) = g⁻¹ * (φ * β * φ⁻¹) g := by
      have hφ := congrArg φ h2
      simpa [MulAut.mul_apply, map_mul, map_inv] using hφ
    exact h3
  have hcent_conj : ∀ (φ : MulAut G) (α : MulAut G),
      α ∈ OMA.S_mo_328171.centVar G →
        φ * α * φ⁻¹ ∈ OMA.S_mo_328171.centVar G := by
    intro φ α hα β hβ
    have hβ' : φ⁻¹ * β * φ ∈ OMA.S_mo_328171.absCentralAut G := by
      simpa [inv_inv] using habs_conj φ⁻¹ β hβ
    have hcomm := hα (φ⁻¹ * β * φ) hβ'
    calc (φ * α * φ⁻¹) * β = φ * (α * (φ⁻¹ * β * φ)) * φ⁻¹ := by simp [mul_assoc]
      _ = φ * ((φ⁻¹ * β * φ) * α) * φ⁻¹ := by rw [hcomm]
      _ = β * (φ * α * φ⁻¹) := by simp [mul_assoc]
  have hle : ∀ φ : MulAut G,
      OMA.S_mo_328171.E G ≤ (OMA.S_mo_328171.E G).comap φ.toMonoidHom := by
    intro φ
    rw [OMA.S_mo_328171.E, Subgroup.closure_le]
    rintro _ ⟨g, α, hα, rfl⟩
    refine Subgroup.subset_closure ⟨φ g, φ * α * φ⁻¹, hcent_conj φ α hα, ?_⟩
    simp [MulAut.mul_apply, map_mul, map_inv]
  constructor
  · refine ⟨fun φ => le_antisymm ?_ (hle φ)⟩
    intro x hx
    have hinv := hle φ⁻¹ hx
    simpa [Subgroup.mem_comap] using hinv
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    have hconj_mem : MulAut.conj y ∈ OMA.S_mo_328171.centVar G := by
      intro β hβ
      ext g
      have hz : y⁻¹ * β y ∈ OMA.S_mo_328171.absCenter G := hβ y
      have hcomm_z : ∀ w : G, w * (y⁻¹ * β y) * w⁻¹ = y⁻¹ * β y := fun w => hz (MulAut.conj w)
      have hzw : ∀ w : G, w * (y⁻¹ * β y) = (y⁻¹ * β y) * w := fun w => by
        calc w * (y⁻¹ * β y) = (w * (y⁻¹ * β y) * w⁻¹) * w := by simp [mul_assoc]
          _ = (y⁻¹ * β y) * w := by rw [hcomm_z w]
      have hβy : β y = y * (y⁻¹ * β y) := by simp
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
      rw [hβy]
      calc y * β g * y⁻¹ = y * β g * ((y⁻¹ * β y) * (y⁻¹ * β y)⁻¹) * y⁻¹ := by simp
        _ = y * (β g * (y⁻¹ * β y)) * (y⁻¹ * β y)⁻¹ * y⁻¹ := by simp [mul_assoc]
        _ = y * ((y⁻¹ * β y) * β g) * (y⁻¹ * β y)⁻¹ * y⁻¹ := by rw [hzw (β g)]
        _ = y * (y⁻¹ * β y) * β g * (y * (y⁻¹ * β y))⁻¹ := by simp [mul_assoc]
    have hmem : (x⁻¹)⁻¹ * (MulAut.conj y) x⁻¹ ∈ OMA.S_mo_328171.E G :=
      Subgroup.subset_closure ⟨x⁻¹, MulAut.conj y, hconj_mem, rfl⟩
    simpa [commutatorElement_def, MulAut.conj_apply, mul_assoc] using hmem
