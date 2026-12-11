import OMAStatements.S_mo_385724

namespace OMA.R_mo_385724_R1

open OMA.S_mo_385724

/-- The seven relators in Bleak–Quick, Theorem 1.3 (arXiv:1511.02123). -/
private def bleakQuickRelators : Set (FreeGroup (Fin 2)) :=
  let u := FreeGroup.of (0 : Fin 2)
  let v := FreeGroup.of (1 : Fin 2)
  { u ^ 6,
    v ^ 3,
    (u ^ 3 * v) ^ 4,
    v⁻¹ * u * (u ^ 2 * v⁻¹) ^ 2 * u ^ 3 * v * u⁻¹ * v⁻¹ * u ^ 3 * v * u *
      (u * v * u ^ 2 * (u * v⁻¹ * u ^ 3 * v) ^ 3) ^ 2 * u * v⁻¹ * u ^ 3 * v⁻¹,
    u * v⁻¹ * u ^ 3 * v⁻¹ * (u⁻¹) ^ 2 * v⁻¹ * u * v * u ^ 2 * v⁻¹ * u⁻¹ *
      v * u ^ 2 * v⁻¹ * u * v * u⁻¹ * (u⁻¹ * v⁻¹) ^ 2 * u ^ 3 * v * u⁻¹,
    v * (u * v⁻¹ * u ^ 3 * v⁻¹) ^ 2 * u⁻¹ * v⁻¹ * u ^ 3 * v⁻¹ * u⁻¹ * v⁻¹ * u ^ 3 * v,
    u * v * u ^ 3 * v * u * v⁻¹ * (u⁻¹) ^ 2 * v⁻¹ * u * (u ^ 2 * v) ^ 2 *
      (u ^ 2 * v⁻¹) ^ 2 * u ^ 3 * v * (u⁻¹) ^ 2 * v⁻¹ * u ^ 3 * v }

/-- The Bleak–Quick presentation identifies its quotient with the cylinder-swap group. -/
def H1 : Prop :=
  Nonempty (PresentedGroup bleakQuickRelators ≃* ThompsonV)

/-- Two distinct consequences of the seven relators suffice to derive all seven. -/
def H2 : Prop :=
  ∃ r s : FreeGroup (Fin 2), r ≠ s ∧
    r ∈ Subgroup.normalClosure bleakQuickRelators ∧
    s ∈ Subgroup.normalClosure bleakQuickRelators ∧
    bleakQuickRelators ⊆ Subgroup.normalClosure {r, s}

theorem main : H1 → H2 → type_of% @OMA.S_mo_385724.main := by
  classical
  rintro ⟨iso⟩ ⟨r, s, hrs, hr, hs, hseven⟩
  let rels : Finset (FreeGroup (Fin 2)) := {r, s}
  have hrels : (rels : Set (FreeGroup (Fin 2))) = {r, s} := by simp [rels]
  refine ⟨2, rels, by simp [rels, hrs], ?_⟩
  have hclosure : Subgroup.normalClosure (rels : Set (FreeGroup (Fin 2))) =
      Subgroup.normalClosure bleakQuickRelators := by
    rw [hrels]
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hr, hs⟩
    · exact Subgroup.normalClosure_le_normal hseven
  have hquot : PresentedGroup (rels : Set (FreeGroup (Fin 2))) ≃*
      PresentedGroup bleakQuickRelators := by
    apply QuotientGroup.congr _ _ (MulEquiv.refl _)
    simpa only [MulEquiv.coe_monoidHom_refl, Subgroup.map_id] using hclosure
  exact ⟨hquot.trans iso⟩

end OMA.R_mo_385724_R1
