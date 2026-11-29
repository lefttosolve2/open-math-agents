import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R1

-- Step Erdos357.erdos_357.variants.monotone.parts.i.R1.H2
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1.H2 := by
  intro n
  unfold Erdos357.h Erdos357.f
  congr 1
  ext k
  constructor
  · rintro ⟨a, h1, h2, h3⟩
    refine ⟨a, h1, h2.strictMono_of_injective fun i j hij => ?_, h3⟩
    have := h3 (x₁ := {i}) (x₂ := {j}) (by simpa using Set.ordConnected_singleton) (by simpa using Set.ordConnected_singleton) (by simpa using hij)
    simpa using this
  · rintro ⟨a, h1, h2, h3⟩
    exact ⟨a, h1, h2.monotone, h3⟩
