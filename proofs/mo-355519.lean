import OMAStatements.S_mo_355519
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_355519.main := by
  intro I J X _ _ U V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    simp only [OMA.S_mo_355519.Face, Finset.mem_image]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_, ?_⟩
      · rintro i ⟨p, hp, rfl⟩; exact (hx p hp).1
      · rintro j ⟨p, hp, rfl⟩; exact (hx p hp).2
    · rintro ⟨x, h1, h2⟩
      exact ⟨x, fun p hp => ⟨h1 p.1 ⟨p, hp, rfl⟩, h2 p.2 ⟨p, hp, rfl⟩⟩⟩
  · intro s t
    simp only [OMA.S_mo_355519.Face]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, fun i hi => ?_, fun j hj => ?_⟩
      · exact hx (Sum.inl i) (Finset.inl_mem_disjSum.mpr hi)
      · exact hx (Sum.inr j) (Finset.inr_mem_disjSum.mpr hj)
    · rintro ⟨x, h1, h2⟩
      refine ⟨x, fun a ha => ?_⟩
      rcases a with i | j
      · exact h1 i (Finset.inl_mem_disjSum.mp ha)
      · exact h2 j (Finset.inr_mem_disjSum.mp ha)
  · intro s p hp
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  · intro s t hs ht
    constructor
    · ext i
      simp only [Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨p, ⟨h1, _⟩, rfl⟩; exact h1
      · intro hi
        obtain ⟨j, hj⟩ := ht
        exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
    · ext j
      simp only [Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨p, ⟨_, h2⟩, rfl⟩; exact h2
      · intro hj
        obtain ⟨i, hi⟩ := hs
        exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
