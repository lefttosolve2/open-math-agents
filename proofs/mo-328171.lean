import OMAStatements.S_mo_328171

-- Problem: E(G) is characteristic and contains [G,G] (MathOverflow 328171)
-- Upstream: formal-conjectures statements/mo-328171.lean (declaration OMA.S_mo_328171.main)
-- L(G) is fixed by every automorphism, hence central; so Var(G) is normalized by Aut(G), which makes
-- C(Var) and the generating set of E(G) Aut-invariant. Inner automorphisms commute with Var(G)
-- because g⁻¹β(g) is central, so every commutator g h g⁻¹ h⁻¹ = y⁻¹ (h y h⁻¹) (y = g⁻¹) is a generator.

namespace OMA.P328171

open OMA.S_mo_328171

variable {G : Type*} [Group G]

theorem central {z : G} (hz : z ∈ absCenter G) (x : G) : x * z = z * x := by
  have := hz (MulAut.conj x)
  rw [MulAut.conj_apply] at this
  calc x * z = x * z * x⁻¹ * x := by group
    _ = z * x := by rw [this]

theorem var_conj (ϕ : MulAut G) {β : MulAut G} (hβ : β ∈ absCentralAut G) :
    ϕ⁻¹ * β * ϕ ∈ absCentralAut G := by
  intro g
  have h := hβ (ϕ g)
  have : g⁻¹ * (ϕ⁻¹ * β * ϕ) g = ϕ⁻¹ ((ϕ g)⁻¹ * β (ϕ g)) := by
    simp [MulAut.mul_apply, map_mul, map_inv]
  rw [this, h (ϕ⁻¹)]
  exact h

theorem inner_mem (h : G) : MulAut.conj h ∈ centVar G := by
  intro β hβ
  ext x
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
  have hz := hβ h
  have hc := central hz (β x)
  set z := h⁻¹ * β h with hzdef
  have hβh : β h = h * z := by rw [hzdef]; group
  rw [hβh, mul_inv_rev]
  calc h * β x * h⁻¹ = h * (β x * z) * z⁻¹ * h⁻¹ := by group
    _ = h * (z * β x) * z⁻¹ * h⁻¹ := by rw [hc]
    _ = h * z * β x * (z⁻¹ * h⁻¹) := by group

theorem gen_map (ϕ : MulAut G) {z : G}
    (hz : z ∈ {z | ∃ g : G, ∃ α ∈ centVar G, z = g⁻¹ * α g}) :
    ϕ z ∈ {z | ∃ g : G, ∃ α ∈ centVar G, z = g⁻¹ * α g} := by
  obtain ⟨g, α, hα, rfl⟩ := hz
  refine ⟨ϕ g, ϕ * α * ϕ⁻¹, ?_, ?_⟩
  · intro β hβ
    have := hα (ϕ⁻¹ * β * ϕ) (var_conj ϕ hβ)
    calc ϕ * α * ϕ⁻¹ * β = ϕ * (α * (ϕ⁻¹ * β * ϕ)) * ϕ⁻¹ := by group
      _ = ϕ * ((ϕ⁻¹ * β * ϕ) * α) * ϕ⁻¹ := by rw [this]
      _ = β * (ϕ * α * ϕ⁻¹) := by group
  · simp [MulAut.mul_apply, map_mul, map_inv]

end OMA.P328171

open OMA.P328171 OMA.S_mo_328171 in
theorem OMA.solution : type_of% @OMA.S_mo_328171.main := by
  intro G _
  constructor
  · rw [Subgroup.characteristic_iff_map_le]
    intro ϕ
    rw [E, MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨z, hz, rfl⟩
    exact gen_map ϕ hz
  · rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    apply Subgroup.subset_closure
    refine ⟨g⁻¹, MulAut.conj h, inner_mem h, ?_⟩
    simp [commutatorElement_def, MulAut.conj_apply]
    group
