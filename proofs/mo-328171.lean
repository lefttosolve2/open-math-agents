import OMAStatements.S_mo_328171

open OMA.S_mo_328171

theorem OMA.absCenter_comm {G : Type*} [Group G] {l : G} (hl : l ∈ absCenter G) (z : G) :
    z * l = l * z := by
  have h : z * l * z⁻¹ = l := hl (MulAut.conj z)
  calc z * l = z * l * z⁻¹ * z := by group
    _ = l * z := by rw [h]

theorem OMA.conj_mem_centVar {G : Type*} [Group G] (h : G) : MulAut.conj h ∈ centVar G := by
  intro β hβ
  have hl : h⁻¹ * β h ∈ absCenter G := hβ h
  apply MulEquiv.ext
  intro g
  have hc := OMA.absCenter_comm hl (β g)
  show h * β g * h⁻¹ = β (h * g * h⁻¹)
  rw [map_mul, map_mul, map_inv]
  calc h * β g * h⁻¹ = h * (β g * (h⁻¹ * β h)) * (β h)⁻¹ := by group
    _ = h * ((h⁻¹ * β h) * β g) * (β h)⁻¹ := by rw [hc]
    _ = β h * β g * (β h)⁻¹ := by group

theorem OMA.conj_mem_absCentralAut {G : Type*} [Group G] (φ β : MulAut G)
    (hβ : β ∈ absCentralAut G) : φ⁻¹ * β * φ ∈ absCentralAut G := by
  intro x γ
  have hl : (φ x)⁻¹ * β (φ x) ∈ absCenter G := hβ (φ x)
  have h1 : φ⁻¹ ((φ x)⁻¹ * β (φ x)) = (φ x)⁻¹ * β (φ x) := hl φ⁻¹
  have e : x⁻¹ * (φ⁻¹ * β * φ) x = (φ x)⁻¹ * β (φ x) := by
    rw [← h1]
    simp [MulAut.mul_apply]
  rw [e]
  exact hl γ

theorem OMA.solution : type_of% @OMA.S_mo_328171.main := by
  intro G _
  constructor
  · rw [Subgroup.characteristic_iff_map_le]
    intro φ
    unfold E
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro z ⟨g, α, hα, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    apply Subgroup.subset_closure
    refine ⟨φ g, (φ : MulAut G) * α * (φ : MulAut G)⁻¹, ?_, ?_⟩
    · intro β hβ
      have hβ' := OMA.conj_mem_absCentralAut (φ : MulAut G) β hβ
      have hcomm := hα _ hβ'
      calc (φ : MulAut G) * α * (φ : MulAut G)⁻¹ * β
          = (φ : MulAut G) * (α * ((φ : MulAut G)⁻¹ * β * (φ : MulAut G))) * (φ : MulAut G)⁻¹ := by
            group
        _ = (φ : MulAut G) * (((φ : MulAut G)⁻¹ * β * (φ : MulAut G)) * α) * (φ : MulAut G)⁻¹ := by
            rw [hcomm]
        _ = β * ((φ : MulAut G) * α * (φ : MulAut G)⁻¹) := by group
    · simp [MulAut.mul_apply]
  · rw [commutator_eq_closure]
    unfold E
    apply Subgroup.closure_mono
    rintro z ⟨g₁, g₂, rfl⟩
    refine ⟨g₁⁻¹, MulAut.conj g₂, OMA.conj_mem_centVar g₂, ?_⟩
    rw [MulAut.conj_apply, commutatorElement_def]
    group
