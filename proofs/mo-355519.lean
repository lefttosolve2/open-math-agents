import OMAStatements.S_mo_355519

open OMA.S_mo_355519

theorem OMA.solution : type_of% @OMA.S_mo_355519.main := by
  intro I J X _ _ U V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_, ?_⟩
      · rintro i hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        exact (hx p hp).1
      · rintro j hj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        exact (hx p hp).2
    · rintro ⟨x, hx, hy⟩
      exact ⟨x, fun p hp => ⟨hx _ (Finset.mem_image_of_mem _ hp),
        hy _ (Finset.mem_image_of_mem _ hp)⟩⟩
  · intro s t
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => hx (.inl i) (by simpa using hi),
        fun j hj => hx (.inr j) (by simpa using hj)⟩
    · rintro ⟨x, hx, hy⟩
      refine ⟨x, ?_⟩
      rintro (i | j) h <;> simpa using (by
        first | exact hx _ (by simpa using h) | exact hy _ (by simpa using h))
  · intro s p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  · intro s t hs ht
    obtain ⟨i₀, hi₀⟩ := hs
    obtain ⟨j₀, hj₀⟩ := ht
    constructor
    · ext i
      constructor
      · intro h
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_product.mp hp).1
      · intro hi
        exact Finset.mem_image.mpr ⟨(i, j₀), Finset.mem_product.mpr ⟨hi, hj₀⟩, rfl⟩
    · ext j
      constructor
      · intro h
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_product.mp hp).2
      · intro hj
        exact Finset.mem_image.mpr ⟨(i₀, j), Finset.mem_product.mpr ⟨hi₀, hj⟩, rfl⟩
