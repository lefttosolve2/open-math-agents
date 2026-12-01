import OMAStatements.S_mo_474344

/-!
The first identity is `L (∫ g) = ∫ L ∘ g` for the bounded operator `L = T t`. For the second,
`T t (u s) = T (t+s) (u 0) + ∫₀ˢ T (t+s-σ) f σ` by the semigroup law, and
`∫₀^{t+s} = ∫₀ˢ + ∫ₛ^{t+s}`, where the last integral becomes `∫₀ᵗ T (t-σ) f (s+σ)` after the
shift `σ ↦ s + σ`.
-/

open OMA.S_mo_474344 MeasureTheory intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_474344.main := by
  intro 𝕜 X _ _ _ _ _ _ A T hT f s t hs ht hint
  have part1 : (∫ σ in 0..s, T t (T (s - σ) (f σ))) = T t (∫ σ in 0..s, T (s - σ) (f σ)) :=
    (T t).intervalIntegral_comp_comm hint
  refine ⟨part1, fun u hu => ?_⟩
  obtain ⟨-, hus⟩ := hu s ⟨hs, by linarith⟩
  obtain ⟨hint2, huts⟩ := hu (t + s) ⟨by linarith, le_rfl⟩
  have hsemi : (∫ σ in 0..s, T t (T (s - σ) (f σ))) = ∫ σ in 0..s, T (t + s - σ) (f σ) := by
    apply integral_congr
    intro σ hσ
    rw [Set.uIcc_of_le hs] at hσ
    simp only
    rw [show t + s - σ = t + (s - σ) by ring, hT.add_apply t (s - σ) ht (by linarith [hσ.2])]
  have hts : (0 : ℝ) ≤ t + s := by linarith
  have hsts : s ≤ t + s := by linarith
  have sub1 : Set.uIcc 0 s ⊆ Set.uIcc 0 (t + s) := by
    rw [Set.uIcc_of_le hs, Set.uIcc_of_le hts]
    exact Set.Icc_subset_Icc le_rfl hsts
  have sub2 : Set.uIcc s (t + s) ⊆ Set.uIcc 0 (t + s) := by
    rw [Set.uIcc_of_le hsts, Set.uIcc_of_le hts]
    exact Set.Icc_subset_Icc hs le_rfl
  have hsplit := integral_add_adjacent_intervals (hint2.mono_set sub1) (hint2.mono_set sub2)
  have hshift : (∫ σ in 0..t, T (t - σ) (f (s + σ))) = ∫ σ in s..t + s, T (t + s - σ) (f σ) := by
    have := integral_comp_add_left (a := 0) (b := t) (fun σ => T (t + s - σ) (f σ)) s
    simp only [add_zero] at this
    rw [show s + t = t + s by ring] at this
    rw [← this]
    apply integral_congr
    intro σ _
    simp only
    rw [show t + s - (s + σ) = t - σ by ring]
  rw [huts, hus, map_add, ← hT.add_apply t s ht hs, ← part1, hsemi, hshift, ← hsplit]
  abel
