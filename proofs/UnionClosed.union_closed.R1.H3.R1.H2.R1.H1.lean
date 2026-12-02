import OMAReductions.R_UnionClosed_union_closed_R1_H3_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `UnionClosed.union_closed.R1.H3.R1.H2.R1.H1`

Proves ground-set compression for any finite union-closed family `A` on `Fin m` containing a
nonempty set and no 1- or 2-element sets: the total union `U = A.biUnion id` lies in `A` and has
cardinality `m' ≥ 3`, and pulling `A` back along the order embedding `ι : Fin m' ↪ Fin m` onto `U`
yields a full-support union-closed family `A'` with `Finset.univ ∈ A'`, no 1- or 2-element sets,
and `A = A'.image (·.map ι)`.
-/

private lemma biUnion_id_mem_of_unionClosed {m : ℕ} {A : Finset (Finset (Fin m))}
    (huc : UnionClosed.IsUnionClosed A) :
    ∀ S : Finset (Finset (Fin m)), S.Nonempty → S ⊆ A → S.biUnion id ∈ A := by
  classical
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro hne _
    exact (Finset.not_nonempty_empty hne).elim
  · intro X T hXT ih _ hsub
    have hXA : X ∈ A := hsub (Finset.mem_insert_self X T)
    have hTA : T ⊆ A := fun Y hY => hsub (Finset.mem_insert_of_mem hY)
    rw [Finset.biUnion_insert, id_eq]
    by_cases hT : T.Nonempty
    · exact huc X hXA (T.biUnion id) (ih hT hTA)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.biUnion_empty, Finset.union_empty]
      exact hXA

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R1_H3_R1_H2_R1.H1 := by
  intro m A huc hsz ⟨X₀, hX₀A, hX₀ne⟩
  let U : Finset (Fin m) := A.biUnion id
  have hUA : U ∈ A := biUnion_id_mem_of_unionClosed huc A ⟨X₀, hX₀A⟩ (Finset.Subset.refl A)
  have hsubU : ∀ X ∈ A, X ⊆ U := by
    intro X hX x hx
    exact Finset.mem_biUnion.mpr ⟨X, hX, hx⟩
  have hX₀_card : 3 ≤ X₀.card := by
    have h0 : X₀.card ≠ 0 := fun h => hX₀ne (Finset.card_eq_zero.mp h)
    have h12 := hsz X₀ hX₀A
    omega
  have hU_card : 3 ≤ U.card := le_trans hX₀_card (Finset.card_le_card (hsubU X₀ hX₀A))
  set m' : ℕ := U.card
  let eU : Fin m' ≃o U := U.orderIsoOfFin rfl
  let ι : Fin m' ↪ Fin m :=
    ⟨fun j => (eU j).1, fun j₁ j₂ h => eU.injective (Subtype.ext h)⟩
  let pull : Finset (Fin m) → Finset (Fin m') :=
    fun X => Finset.univ.filter (fun j => ι j ∈ X)
  have hmap_pull : ∀ X : Finset (Fin m), X ⊆ U → (pull X).map ι = X := by
    intro X hXU
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    · intro hx
      have hxU : x ∈ U := hXU hx
      refine ⟨eU.symm ⟨x, hxU⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq : ι (eU.symm ⟨x, hxU⟩) = x :=
          congrArg Subtype.val (eU.apply_symm_apply ⟨x, hxU⟩)
        rw [heq]
        exact hx
      · exact congrArg Subtype.val (eU.apply_symm_apply ⟨x, hxU⟩)
  let A' : Finset (Finset (Fin m')) := A.image pull
  refine ⟨m', ι, A', hU_card, ?_, ?_, ?_, ?_⟩
  · have hpullU : pull U = Finset.univ := by
      ext j
      simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (eU j).2
    rw [← hpullU]
    exact Finset.mem_image.mpr ⟨U, hUA, rfl⟩
  · intro X' hX' Y' hY'
    rcases Finset.mem_image.mp hX' with ⟨X, hXA, rfl⟩
    rcases Finset.mem_image.mp hY' with ⟨Y, hYA, rfl⟩
    have hunion : pull X ∪ pull Y = pull (X ∪ Y) := by
      ext j
      simp only [pull, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hunion]
    exact Finset.mem_image.mpr ⟨X ∪ Y, huc X hXA Y hYA, rfl⟩
  · intro X' hX'
    rcases Finset.mem_image.mp hX' with ⟨X, hXA, rfl⟩
    have hcard : (pull X).card = X.card := by
      rw [← Finset.card_map ι, hmap_pull X (hsubU X hXA)]
    rw [hcard]
    exact hsz X hXA
  · ext X
    rw [Finset.mem_image]
    constructor
    · intro hXA
      exact ⟨pull X, Finset.mem_image.mpr ⟨X, hXA, rfl⟩, hmap_pull X (hsubU X hXA)⟩
    · rintro ⟨X', hX', rfl⟩
      rcases Finset.mem_image.mp hX' with ⟨Y, hYA, rfl⟩
      rw [hmap_pull Y (hsubU Y hYA)]
      exact hYA
