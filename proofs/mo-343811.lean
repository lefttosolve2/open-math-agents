import OMAStatements.S_mo_343811

-- Levi: all normal closures of single elements are abelian iff the group is 2-Engel;
-- the dihedral group of order 8 is 2-Engel and not abelian.

open scoped commutatorElement

namespace OMA.P343811

theorem engel_of_comm {G : Type} [Group G]
    (h : ∀ g : G, ∀ a ∈ Subgroup.normalClosure ({g} : Set G),
      ∀ b ∈ Subgroup.normalClosure ({g} : Set G), a * b = b * a) (x y : G) :
    ⁅⁅x, y⁆, y⁆ = 1 := by
  have hy : y ∈ Subgroup.normalClosure ({y} : Set G) :=
    Subgroup.subset_normalClosure (Set.mem_singleton y)
  have hc : x * y * x⁻¹ ∈ Subgroup.normalClosure ({y} : Set G) :=
    (Subgroup.normalClosure_normal).conj_mem y hy x
  have e := h y _ hc _ hy
  rw [commutatorElement_eq_one_iff_mul_comm]
  calc ⁅x, y⁆ * y = x * y * x⁻¹ := by rw [commutatorElement_def]; group
    _ = (x * y * x⁻¹ * y) * y⁻¹ := by group
    _ = (y * (x * y * x⁻¹)) * y⁻¹ := by rw [e]
    _ = y * ⁅x, y⁆ := by rw [commutatorElement_def]; group

theorem conj_comm {G : Type} [Group G] (hE : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (x g : G) :
    x * (g * x * g⁻¹) = (g * x * g⁻¹) * x := by
  have e := (commutatorElement_eq_one_iff_mul_comm).1 (hE g x)
  rw [commutatorElement_def] at e
  calc x * (g * x * g⁻¹) = x * (g * x * g⁻¹ * x⁻¹ * x) := by group
    _ = (x * (g * x * g⁻¹ * x⁻¹)) * x := by group
    _ = (g * x * g⁻¹ * x⁻¹ * x) * x := by rw [e]
    _ = (g * x * g⁻¹) * x := by group

theorem conjs_comm {G : Type} [Group G] (hE : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (x a b : G) :
    (a * x * a⁻¹) * (b * x * b⁻¹) = (b * x * b⁻¹) * (a * x * a⁻¹) := by
  have h := conj_comm hE x (a⁻¹ * b)
  calc (a * x * a⁻¹) * (b * x * b⁻¹)
        = a * (x * ((a⁻¹ * b) * x * (a⁻¹ * b)⁻¹)) * a⁻¹ := by group
    _ = a * (((a⁻¹ * b) * x * (a⁻¹ * b)⁻¹) * x) * a⁻¹ := by rw [h]
    _ = (b * x * b⁻¹) * (a * x * a⁻¹) := by group

theorem comm_of_engel {G : Type} [Group G] (hE : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (g : G) :
    ∀ a ∈ Subgroup.normalClosure ({g} : Set G),
      ∀ b ∈ Subgroup.normalClosure ({g} : Set G), a * b = b * a := by
  have hk : ∀ u ∈ Group.conjugatesOfSet ({g} : Set G),
      ∀ v ∈ Group.conjugatesOfSet ({g} : Set G), u * v = v * u := by
    intro u hu v hv
    obtain ⟨g1, hg1, hcu⟩ := Group.mem_conjugatesOfSet_iff.1 hu
    obtain ⟨g2, hg2, hcv⟩ := Group.mem_conjugatesOfSet_iff.1 hv
    rw [Set.mem_singleton_iff] at hg1 hg2
    subst g1 g2
    obtain ⟨c, rfl⟩ := isConj_iff.1 hcu
    obtain ⟨d, rfl⟩ := isConj_iff.1 hcv
    exact conjs_comm hE g c d
  intro a ha b hb
  have hle := Subgroup.closure_le_centralizer_centralizer (Group.conjugatesOfSet ({g} : Set G))
  exact Set.centralizer_centralizer_comm_of_comm hk a (hle ha) b (hle hb)

end OMA.P343811

open OMA.P343811 in
theorem OMA.solution : type_of% @OMA.S_mo_343811.main := by
  refine ⟨fun G _ => ⟨engel_of_comm, comm_of_engel⟩, DihedralGroup 4, inferInstance, ?_, ?_⟩
  · simp only [commutatorElement_def]
    decide
  · exact ⟨DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩
