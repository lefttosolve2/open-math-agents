import OMAStatements.S_mo_29067
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hs hi
  obtain ⟨x0, hx0⟩ := hs 0
  obtain ⟨x1, hx1⟩ := hs 1
  have hne : x0 ≠ x1 := by
    intro e
    rw [e, hx1] at hx0
    exact one_ne_zero hx0
  have hopen : IsOpen ({x0} : Set X) := by
    have : ({x0} : Set X) = f ⁻¹' {0} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl; exact hx0
      · intro h; exact hi (h.trans hx0.symm)
    rw [this]
    exact (isOpen_discrete _).preimage hf
  have hmem : ({x0} : Set X) ∈ 𝓝 x0 := hopen.mem_nhds rfl
  rcases lt_or_gt_of_ne hne with h | h
  · haveI := nhdsGT_neBot_of_exists_gt ⟨x1, h⟩
    have h1 : ({x0} : Set X) ∈ 𝓝[>] x0 := mem_nhdsWithin_of_mem_nhds hmem
    have h2 : Set.Ioi x0 ∈ 𝓝[>] x0 := self_mem_nhdsWithin
    have h3 := inter_mem h1 h2
    have : ({x0} : Set X) ∩ Set.Ioi x0 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl
      exact lt_irrefl _
    rw [this] at h3
    exact (Filter.empty_mem_iff_bot.mp h3 ▸ (inferInstance : NeBot (𝓝[>] x0))).ne rfl
  · haveI := nhdsLT_neBot_of_exists_lt ⟨x1, h⟩
    have h1 : ({x0} : Set X) ∈ 𝓝[<] x0 := mem_nhdsWithin_of_mem_nhds hmem
    have h2 : Set.Iio x0 ∈ 𝓝[<] x0 := self_mem_nhdsWithin
    have h3 := inter_mem h1 h2
    have : ({x0} : Set X) ∩ Set.Iio x0 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Iio, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl
      exact lt_irrefl _
    rw [this] at h3
    exact (Filter.empty_mem_iff_bot.mp h3 ▸ (inferInstance : NeBot (𝓝[<] x0))).ne rfl
