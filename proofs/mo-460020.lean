import OMAStatements.S_mo_460020
import Mathlib

open Set

theorem OMA.aux_none_460020 {X Y : Type*} (D : Set X) (f : D → Y) (x : X) (hx : x ∉ D) :
    OMA.S_mo_460020.totalize D f x = none := by
  unfold OMA.S_mo_460020.totalize
  simp [hx]

theorem OMA.aux_some_460020 {X Y : Type*} (D : Set X) (f : D → Y) (x : X) (hx : x ∈ D) :
    OMA.S_mo_460020.totalize D f x = some (f ⟨x, hx⟩) := by
  unfold OMA.S_mo_460020.totalize
  simp [hx]

theorem OMA.solution : type_of% @OMA.S_mo_460020.main := by
  intro X Y _ _ D f
  intro inst
  have hopen : ∀ U : Set (Option Y),
      IsOpen U ↔ (IsOpen (Option.some ⁻¹' U) ∧ (none ∈ U → U = univ)) := fun U => Iff.rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hc
    have hR : IsOpen (Set.range (some : Y → Option Y)) := by
      rw [hopen]
      refine ⟨?_, ?_⟩
      · have h0 : (some : Y → Option Y) ⁻¹' (Set.range (some : Y → Option Y)) = univ := by
          ext y; simp
        rw [h0]; exact isOpen_univ
      · intro h; simp at h
    have hD : IsOpen D := by
      have h1 := hR.preimage hc
      have h2 : OMA.S_mo_460020.totalize D f ⁻¹' (Set.range (some : Y → Option Y)) = D := by
        ext x
        by_cases hx : x ∈ D
        · simp [OMA.aux_some_460020 D f x hx, hx]
        · simp [OMA.aux_none_460020 D f x hx, hx]
      rwa [h2] at h1
    refine ⟨hD, ?_⟩
    rw [continuous_def]
    intro V hV
    have hW : IsOpen ((some : Y → Option Y) '' V) := by
      rw [hopen]
      refine ⟨?_, ?_⟩
      · rw [Set.preimage_image_eq _ (Option.some_injective Y)]; exact hV
      · intro h; simp at h
    have hT := hW.preimage hc
    have h3 : f ⁻¹' V = Subtype.val ⁻¹'
        (OMA.S_mo_460020.totalize D f ⁻¹' ((some : Y → Option Y) '' V)) := by
      ext ⟨x, hx⟩
      simp [OMA.aux_some_460020 D f x hx]
    rw [h3]
    exact hT.preimage continuous_subtype_val
  · rintro ⟨hD, hf⟩
    rw [continuous_def]
    intro U hU
    obtain ⟨hU1, hU2⟩ := (hopen U).1 hU
    by_cases hn : none ∈ U
    · rw [hU2 hn]; simp
    · have h4 : OMA.S_mo_460020.totalize D f ⁻¹' U
          = Subtype.val '' (f ⁻¹' (Option.some ⁻¹' U)) := by
        ext x
        constructor
        · intro hx
          have hx' : OMA.S_mo_460020.totalize D f x ∈ U := hx
          by_cases hxD : x ∈ D
          · refine ⟨⟨x, hxD⟩, ?_, rfl⟩
            rw [OMA.aux_some_460020 D f x hxD] at hx'
            exact hx'
          · exfalso
            rw [OMA.aux_none_460020 D f x hxD] at hx'
            exact hn hx'
        · rintro ⟨⟨y, hy⟩, hy2, rfl⟩
          show OMA.S_mo_460020.totalize D f y ∈ U
          rw [OMA.aux_some_460020 D f y hy]
          exact hy2
      rw [h4]
      exact hD.isOpenMap_subtype_val _ (hU1.preimage hf)
  · intro K _ U hU
    obtain ⟨hU1, hU2⟩ := (hopen U).1 hU
    constructor
    · intro h
      by_cases hn : none ∈ U
      · left; exact hU2 hn
      · right
        intro x hxK
        have hx : OMA.S_mo_460020.totalize D f x ∈ U := h (Set.mem_image_of_mem _ hxK)
        by_cases hxD : x ∈ D
        · refine ⟨hxD, ?_⟩
          rw [OMA.aux_some_460020 D f x hxD] at hx
          exact hx
        · exfalso
          rw [OMA.aux_none_460020 D f x hxD] at hx
          exact hn hx
    · rintro (h | h)
      · rw [h]; exact Set.subset_univ _
      · rintro y ⟨x, hxK, rfl⟩
        obtain ⟨hx, hfx⟩ := h x hxK
        rw [OMA.aux_some_460020 D f x hx]
        exact hfx
