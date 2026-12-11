import OMAStatements.S_mo_397664

/-!
# Adding a countable dense set to a large countably tight subspace

Put the countably tight subspace at height zero in the product of the real
cube with the real line. Add a countable dense set at nonzero heights. The
original subspace is closed in the extension, so a closure witness comes
either from that subspace or from the countable set.

Source: https://mathoverflow.net/questions/397664
-/

namespace OMA.R_mo_397664_R1

open Set Topology TopologicalSpace
open OMA.S_mo_397664 (CountablyTight)

/-- Find a large countably tight subspace of the continuum-indexed real cube.
The subspace is allowed to be nonseparable. -/
def H1 : Prop := ∃ Y : Set (Set ℕ → ℝ), CountablyTight Y ∧
    (2 : Cardinal) ^ Cardinal.aleph0 < Cardinal.mk Y

/-- The continuum-indexed real cube is separable (the real-line case of
the Hewitt–Marczewski–Pondiczery theorem). -/
def H2 : Prop := SeparableSpace (Set ℕ → ℝ)

private theorem tight_of_closed_range {Y X : Type} [TopologicalSpace Y]
    [TopologicalSpace X] {e : Y → X} (he : IsEmbedding e)
    (hclosed : IsClosed (range e)) (hcount : (range e)ᶜ.Countable)
    (ht : CountablyTight Y) : CountablyTight X := by
  intro A x hx
  have hsplit : A = (A ∩ range e) ∪ (A \ range e) := by
    ext z
    simp
  have hx' : x ∈ closure (A ∩ range e) ∪ closure (A \ range e) := by
    rw [← closure_union, ← hsplit]
    exact hx
  rcases hx' with hx' | hx'
  · obtain ⟨y, rfl⟩ := hclosed.closure_subset (closure_mono inter_subset_right hx')
    have hy : y ∈ closure (e ⁻¹' A) := by
      rwa [he.closure_eq_preimage_closure_image, image_preimage_eq_inter_range]
    obtain ⟨B, hB, hBA, hyB⟩ := ht _ _ hy
    refine ⟨e '' B, hB.image _, image_subset_iff.mpr hBA, ?_⟩
    rwa [he.closure_eq_preimage_closure_image] at hyB
  · exact ⟨A \ range e, hcount.mono (sdiff_subset_compl _ _), sdiff_subset, hx'⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_397664.main := by
  intro hlarge hsep
  obtain ⟨Y, hYtight, hYcard⟩ := hlarge
  letI : SeparableSpace (Set ℕ → ℝ) := hsep
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense (Set ℕ → ℝ)
  obtain ⟨E, hEc, hEd⟩ := exists_countable_dense ℝ
  let E' : Set ℝ := E ∩ {0}ᶜ
  have hE' : Dense E' := hEd.inter_of_isOpen_right (dense_compl_singleton 0)
    isOpen_compl_singleton
  let S := D ×ˢ E'
  have hSc : S.Countable := hDc.prod (hEc.mono inter_subset_left)
  have hSd : Dense S := hDd.prod hE'
  let i : Y → (Set ℕ → ℝ) × ℝ := fun y => (y.val, 0)
  let U := range i ∪ S
  let X := ↥U
  let j : X → (Set ℕ → ℝ) × ℝ := Subtype.val
  have hsU : S ⊆ U := subset_union_right
  have hiU : ∀ y, i y ∈ U := fun y => Or.inl (mem_range_self y)
  let e : Y → X := codRestrict i U hiU
  have he : IsEmbedding e :=
    ((isEmbedding_prodMkLeft (0 : ℝ)).comp IsEmbedding.subtypeVal).codRestrict U hiU
  have hXsep : SeparableSpace X := by
    refine ⟨⟨j ⁻¹' S, hSc.preimage Subtype.val_injective, fun x => ?_⟩⟩
    have hx : (x : (Set ℕ → ℝ) × ℝ) ∈ closure S := hSd x.val
    rwa [closure_subtype, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_self_of_subset_left hsU]
  have hrange : range e = (Prod.snd ∘ j) ⁻¹' ({0} : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      rcases x.property with hY | hS
      · obtain ⟨y, hy⟩ := hY
        exact ⟨y, Subtype.ext hy⟩
      · exact False.elim (hS.2.2 hx)
  have hclosed : IsClosed (range e) := by
    rw [hrange]
    exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  have hcount : (range e)ᶜ.Countable := by
    apply (hSc.preimage (f := j) Subtype.val_injective).mono
    intro x hx
    rcases x.property with ⟨y, hy⟩ | hS
    · exact False.elim (hx ⟨y, Subtype.ext hy⟩)
    · exact hS
  exact ⟨X, inferInstance, inferInstance, inferInstance, hXsep,
    tight_of_closed_range he hclosed hcount hYtight,
    hYcard.trans_le (Cardinal.mk_le_of_injective he.injective)⟩

end OMA.R_mo_397664_R1
