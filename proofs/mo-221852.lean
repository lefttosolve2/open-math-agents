import OMAStatements.S_mo_221852

open OMA.S_mo_221852

theorem OMA.solution : type_of% @OMA.S_mo_221852.main := by
  intro m n S
  have encode : ∀ C, Cover S C → ∃ p, Visits (groups S) p ∧ p.length - 1 = C.card := by
    intro C hC
    let vertices : Finset (Option (Fin n)) := insert none (C.image some)
    refine ⟨vertices.toList, ⟨vertices.nodup_toList, ?_⟩, ?_⟩
    · intro g
      cases g with
      | none => exact ⟨none, Finset.mem_toList.mpr (Finset.mem_insert_self _ _), by simp [groups]⟩
      | some i =>
        obtain ⟨j, hj, hi⟩ := hC i
        refine ⟨some j, Finset.mem_toList.mpr ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hj)
        · exact Finset.mem_image_of_mem some (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · rw [Finset.length_toList]
      change (insert none (C.image some)).card - 1 = C.card
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective C (Option.some_injective (Fin n)), Nat.add_sub_cancel]
  have decodeVisits : ∀ p, Visits (groups S) p → Cover S (decode p) ∧
      (decode p).card ≤ p.length - 1 := by
    intro p hp
    obtain ⟨v, hv, hnone⟩ := hp.2 none
    have hvNone : v = none := by simpa [groups] using hnone
    subst v
    constructor
    · intro i
      obtain ⟨v, hvp, hvg⟩ := hp.2 (some i)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hvg
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩, (Finset.mem_filter.mp hj).2⟩
    · have subset : (decode p).image some ⊆ p.toFinset.erase none := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_erase.mpr ⟨by simp, List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2⟩
      have bound := Finset.card_le_card subset
      rw [Finset.card_image_of_injective (decode p) (Option.some_injective (Fin n)),
        Finset.card_erase_of_mem (List.mem_toFinset.mpr hv),
        List.toFinset_card_of_nodup hp.1] at bound
      exact bound
  refine ⟨encode, decodeVisits, ?_⟩
  intro r p hp hApprox
  obtain ⟨hCover, hCard⟩ := decodeVisits p hp
  refine ⟨hCover, ?_⟩
  intro C hC
  obtain ⟨q, hq, hLength⟩ := encode C hC
  exact hCard.trans (hLength ▸ hApprox q hq)
