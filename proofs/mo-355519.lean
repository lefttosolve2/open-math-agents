import OMAStatements.S_mo_355519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355519.main := by
  intro I J X _ _ U V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    unfold OMA.S_mo_355519.Face
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_, ?_⟩
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
        exact (hx p hp).1
      · intro j hj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hj
        exact (hx p hp).2
    · rintro ⟨x, h1, h2⟩
      refine ⟨x, fun p hp => ⟨h1 _ (Finset.mem_image_of_mem _ hp), h2 _ (Finset.mem_image_of_mem _ hp)⟩⟩
  · intro s t
    unfold OMA.S_mo_355519.Face
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => hx (Sum.inl i) (by simp [hi]), fun j hj => hx (Sum.inr j) (by simp [hj])⟩
    · rintro ⟨x, h1, h2⟩
      refine ⟨x, ?_⟩
      intro p hp
      rcases p with i | j
      · exact h1 i (by simpa using hp)
      · exact h2 j (by simpa using hp)
  · intro s p hp
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  · intro s t hs ht
    constructor
    · ext i
      simp [Finset.mem_image, ht.ne_empty]
      intro hi
      exact ht
    · ext j
      simp [Finset.mem_image]
      intro hj
      exact hs
