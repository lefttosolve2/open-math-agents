import OMAStatements.S_mo_460020
import Mathlib

/-!
The open sets of the partial target are the whole space and the images `some '' V` of open sets
of `Y`. The preimage of `some '' V` under the totalization is `Subtype.val '' (f ⁻¹' V)`, which
gives the continuity criterion (an open domain makes `Subtype.val` an open map). The second part
is a direct check: an open set other than the whole space does not contain `none`.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_460020.main := by
  intro X Y _ _ D f inst
  have hopen : ∀ U : Set (Option Y),
      IsOpen U ↔ (IsOpen (Option.some ⁻¹' U) ∧ (none ∈ U → U = univ)) := fun _ => Iff.rfl
  have ht : ∀ x (hx : x ∈ D), OMA.S_mo_460020.totalize D f x = some (f ⟨x, hx⟩) :=
    fun x hx => by simp [OMA.S_mo_460020.totalize, hx]
  have hn : ∀ x, x ∉ D → OMA.S_mo_460020.totalize D f x = none :=
    fun x hx => by simp [OMA.S_mo_460020.totalize, hx]
  refine ⟨⟨fun hc => ?_, fun hDf => ?_⟩, ?_⟩
  · rw [continuous_def] at hc
    have hD : IsOpen D := by
      have h1 : IsOpen (range (Option.some : Y → Option Y)) := by
        rw [hopen]
        refine ⟨?_, fun h => ?_⟩
        · rw [preimage_range]; exact isOpen_univ
        · obtain ⟨y, hy⟩ := h; exact absurd hy (Option.some_ne_none y)
      have h2 : OMA.S_mo_460020.totalize D f ⁻¹' range Option.some = D := by
        ext x
        by_cases hx : x ∈ D
        · simp [ht x hx, hx]
        · simp [hn x hx, hx]
      rw [← h2]; exact hc _ h1
    refine ⟨hD, ?_⟩
    rw [continuous_def]
    intro V hV
    have h1 : IsOpen (Option.some '' V) := by
      rw [hopen]
      refine ⟨?_, fun h => ?_⟩
      · rw [preimage_image_eq _ (Option.some_injective Y)]; exact hV
      · obtain ⟨y, _, hy⟩ := h; exact absurd hy (Option.some_ne_none y)
    have h2 : f ⁻¹' V =
        Subtype.val ⁻¹' (OMA.S_mo_460020.totalize D f ⁻¹' (Option.some '' V)) := by
      ext ⟨x, hx⟩
      simp [ht x hx]
    rw [h2]
    exact (hc _ h1).preimage continuous_subtype_val
  · obtain ⟨hD, hf⟩ := hDf
    rw [continuous_def]
    intro U hU
    rw [hopen] at hU
    by_cases hnU : none ∈ U
    · rw [hU.2 hnU, preimage_univ]; exact isOpen_univ
    · have h2 : OMA.S_mo_460020.totalize D f ⁻¹' U =
          Subtype.val '' (f ⁻¹' (Option.some ⁻¹' U)) := by
        ext x
        constructor
        · intro hx
          by_cases hxD : x ∈ D
          · refine ⟨⟨x, hxD⟩, ?_, rfl⟩
            show some (f ⟨x, hxD⟩) ∈ U
            rw [← ht x hxD]; exact hx
          · rw [mem_preimage, hn x hxD] at hx; exact absurd hx hnU
        · rintro ⟨⟨x, hxD⟩, hx, rfl⟩
          show OMA.S_mo_460020.totalize D f x ∈ U
          rw [ht x hxD]; exact hx
      rw [h2]
      exact hD.isOpenMap_subtype_val _ (hf.isOpen_preimage _ hU.1)
  · intro K _ U hU
    rw [hopen] at hU
    constructor
    · intro h
      by_cases hu : U = univ
      · exact Or.inl hu
      · right
        intro x hx
        have hmem : OMA.S_mo_460020.totalize D f x ∈ U := h ⟨x, hx, rfl⟩
        by_cases hxD : x ∈ D
        · refine ⟨hxD, ?_⟩
          rw [ht x hxD] at hmem
          exact hmem
        · rw [hn x hxD] at hmem
          exact absurd (hU.2 hmem) hu
    · rintro (h | h)
      · rw [h]; exact subset_univ _
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hxD, hfx⟩ := h x hx
        rw [ht x hxD]
        exact hfx
