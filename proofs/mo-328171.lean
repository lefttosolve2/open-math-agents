import OMAStatements.S_mo_328171
import Mathlib

open OMA.S_mo_328171

theorem OMA.central_of_abs {G : Type*} [Group G] {z : G} (hz : z ∈ absCenter G) (x : G) :
    x * z = z * x := by
  have h := hz (MulAut.conj x)
  rw [MulAut.conj_apply] at h
  calc x * z = x * z * x⁻¹ * x := by group
    _ = z * x := by rw [h]

theorem OMA.var_conj {G : Type*} [Group G] (φ β : MulAut G) (hβ : β ∈ absCentralAut G) :
    φ⁻¹ * β * φ ∈ absCentralAut G := by
  intro g
  have h1 := hβ (φ g)
  have h2 : g⁻¹ * (φ⁻¹ * β * φ) g = φ⁻¹ ((φ g)⁻¹ * β (φ g)) := by
    simp [MulAut.mul_apply, map_mul, map_inv]
  rw [h2, h1 φ⁻¹]
  exact h1

theorem OMA.centVar_conj {G : Type*} [Group G] (φ α : MulAut G) (hα : α ∈ centVar G) :
    φ * α * φ⁻¹ ∈ centVar G := by
  intro β hβ
  have h := hα _ (OMA.var_conj φ β hβ)
  calc φ * α * φ⁻¹ * β = φ * (α * (φ⁻¹ * β * φ)) * φ⁻¹ := by group
    _ = φ * ((φ⁻¹ * β * φ) * α) * φ⁻¹ := by rw [h]
    _ = β * (φ * α * φ⁻¹) := by group

theorem OMA.conj_mem {G : Type*} [Group G] (h : G) : MulAut.conj h ∈ centVar G := by
  intro β hβ
  ext g
  have hz := hβ h
  set z := h⁻¹ * β h with hzdef
  have hbh : β h = h * z := by rw [hzdef]; group
  have hc := OMA.central_of_abs hz (β g)
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, hbh]
  calc h * β g * h⁻¹ = h * (β g * z) * z⁻¹ * h⁻¹ := by group
    _ = h * z * β g * (h * z)⁻¹ := by rw [hc]; group

theorem OMA.solution : type_of% @OMA.S_mo_328171.main := by
  intro G _
  refine ⟨?_, ?_⟩
  · rw [Subgroup.characteristic_iff_map_le]
    intro φ
    rw [Subgroup.map_le_iff_le_comap]
    unfold E
    rw [Subgroup.closure_le]
    rintro s ⟨g, α, hα, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨φ g, φ * α * φ⁻¹, OMA.centVar_conj φ α hα, ?_⟩
    simp [MulAut.mul_apply, map_mul, map_inv]
  · rw [commutator, Subgroup.commutator_le]
    intro a _ b _
    apply Subgroup.subset_closure
    refine ⟨a⁻¹, MulAut.conj b, OMA.conj_mem b, ?_⟩
    rw [MulAut.conj_apply, commutatorElement_def]
    group
