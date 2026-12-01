import OMAStatements.S_mo_328171
import Mathlib

namespace OMA.S_mo_328171.Aux

open OMA.S_mo_328171

lemma absCenter_map {G : Type*} [Group G] (φ : MulAut G) {x : G} (hx : x ∈ absCenter G) :
    φ x ∈ absCenter G := by
  intro γ
  have h := hx (φ⁻¹ * γ * φ)
  have h2 := congrArg φ h
  simpa using h2

lemma conj_mem_var {G : Type*} [Group G] (φ : MulAut G) {β : MulAut G}
    (hβ : β ∈ absCentralAut G) : φ⁻¹ * β * φ ∈ absCentralAut G := by
  intro g
  have h := absCenter_map φ⁻¹ (hβ (φ g))
  simpa using h

lemma conj_mem_cent {G : Type*} [Group G] (φ : MulAut G) {α : MulAut G}
    (hα : α ∈ centVar G) : φ * α * φ⁻¹ ∈ centVar G := by
  intro β hβ
  have h := hα _ (conj_mem_var φ hβ)
  calc φ * α * φ⁻¹ * β = φ * (α * (φ⁻¹ * β * φ)) * φ⁻¹ := by group
    _ = φ * ((φ⁻¹ * β * φ) * α) * φ⁻¹ := by rw [h]
    _ = β * (φ * α * φ⁻¹) := by group

lemma center_of_abs {G : Type*} [Group G] {z : G} (hz : z ∈ absCenter G) (g : G) :
    g * z = z * g := by
  have h := hz (MulAut.conj g)
  simp only [MulAut.conj_apply] at h
  calc g * z = g * z * g⁻¹ * g := by group
    _ = z * g := by rw [h]

lemma conj_mem_centVar {G : Type*} [Group G] (g : G) : MulAut.conj g ∈ centVar G := by
  intro β hβ
  ext x
  have hx := hβ x
  have hg := hβ g
  have cx := center_of_abs hx
  have cg := center_of_abs hg
  set zx := x⁻¹ * β x with hzx
  set zg := g⁻¹ * β g with hzg
  have ex : β x = x * zx := by rw [hzx]; group
  have eg : β g = g * zg := by rw [hzg]; group
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
  rw [ex, eg]
  have c1 : zg * (x * zx) = (x * zx) * zg := by
    exact (cg (x * zx)).symm
  calc g * (x * zx) * g⁻¹ = g * (x * zx) * (zg⁻¹ * zg) * g⁻¹ := by group
    _ = g * ((x * zx) * zg) * zg⁻¹ * g⁻¹ := by group
    _ = g * (zg * (x * zx)) * zg⁻¹ * g⁻¹ := by rw [c1]
    _ = g * zg * (x * zx) * (g * zg)⁻¹ := by group

end OMA.S_mo_328171.Aux

theorem OMA.solution : type_of% @OMA.S_mo_328171.main := by
  intro G _
  open OMA.S_mo_328171 OMA.S_mo_328171.Aux in
  refine ⟨?_, ?_⟩
  · refine Subgroup.characteristic_iff_le_comap.mpr fun φ => ?_
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨g, α, hα, rfl⟩
    show φ (g⁻¹ * α g) ∈ E G
    apply Subgroup.subset_closure
    refine ⟨φ g, φ * α * φ⁻¹, conj_mem_cent φ hα, ?_⟩
    simp
  · refine Subgroup.commutator_le.mpr ?_
    intro h _ g _
    apply Subgroup.subset_closure
    refine ⟨h⁻¹, MulAut.conj g, conj_mem_centVar g, ?_⟩
    simp [commutatorElement_def, MulAut.conj_apply, mul_assoc]
