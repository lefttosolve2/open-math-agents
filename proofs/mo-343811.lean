import OMAStatements.S_mo_343811
import Mathlib

open scoped commutatorElement in
theorem OMA.mo343811_aux_comm {G : Type} [Group G] (x y : G) :
    ⁅⁅x, y⁆, y⁆ = (x * y * x⁻¹) * y * (x * y * x⁻¹)⁻¹ * y⁻¹ := by
  simp only [commutatorElement_def]
  group

open scoped commutatorElement in
theorem OMA.mo343811_aux_engel_iff {G : Type} [Group G] (x y : G) :
    ⁅⁅x, y⁆, y⁆ = 1 ↔ y * (x * y * x⁻¹) = (x * y * x⁻¹) * y := by
  rw [OMA.mo343811_aux_comm]
  constructor
  · intro h
    have h3 := mul_inv_eq_one.mp h
    rw [mul_inv_eq_iff_eq_mul] at h3
    exact h3.symm
  · intro h
    rw [← h]; group

open scoped commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_343811.main := by
  refine ⟨fun G _ => ⟨fun h x y => ?_, fun h g a ha b hb => ?_⟩, ?_⟩
  · rw [OMA.mo343811_aux_engel_iff]
    have hy : y ∈ Subgroup.normalClosure ({y} : Set G) := Subgroup.subset_normalClosure rfl
    have hz : x * y * x⁻¹ ∈ Subgroup.normalClosure ({y} : Set G) :=
      Subgroup.normalClosure_normal.conj_mem y hy x
    exact h y _ hy _ hz
  · have hc : ∀ u ∈ Group.conjugatesOfSet ({g} : Set G),
        ∀ v ∈ Group.conjugatesOfSet ({g} : Set G), u * v = v * u := by
      intro u hu v hv
      rw [Group.mem_conjugatesOfSet_iff] at hu hv
      obtain ⟨g1, hg1, hu⟩ := hu
      obtain ⟨g2, hg2, hv⟩ := hv
      rw [Set.mem_singleton_iff] at hg1 hg2
      rw [hg1] at hu; rw [hg2] at hv
      obtain ⟨c, rfl⟩ := isConj_iff.mp hu
      obtain ⟨d, rfl⟩ := isConj_iff.mp hv
      have := (OMA.mo343811_aux_engel_iff (c⁻¹ * d) g).mp (h _ _)
      calc c * g * c⁻¹ * (d * g * d⁻¹)
          = c * (g * (c⁻¹ * d * g * (c⁻¹ * d)⁻¹)) * c⁻¹ := by group
        _ = c * ((c⁻¹ * d * g * (c⁻¹ * d)⁻¹) * g) * c⁻¹ := by rw [this]
        _ = d * g * d⁻¹ * (c * g * c⁻¹) := by group
    have hle := Subgroup.closure_le_centralizer_centralizer (Group.conjugatesOfSet ({g} : Set G))
    exact Set.centralizer_centralizer_comm_of_comm hc _ (hle ha) _ (hle hb)
  · refine ⟨DihedralGroup 4, inferInstance, by decide, DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩
