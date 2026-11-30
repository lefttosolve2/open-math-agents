import OMAStatements.S_mo_447880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447880.main := by
  intro A hA hpos
  set N := (A ×ˢ A ×ˢ A).filter (fun t : ℝ × ℝ × ℝ => t.1 + t.2.1 - t.2.2 < 0) with hN
  set Q := (A ×ˢ A ×ˢ A).filter (fun t : ℝ × ℝ × ℝ => 0 < t.1 + t.2.1 - t.2.2) with hQ
  let sw : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t => (t.2.2, t.2.1, t.1)
  have hinj : Set.InjOn sw N := by
    intro x _ y _ h
    simp only [sw, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    ext <;> simp_all
  have hcard : (N.image sw).card = N.card := Finset.card_image_of_injOn hinj
  obtain ⟨a, ha⟩ := hA
  have ha0 := hpos a ha
  have hsub : N.image sw ⊂ Q := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(a, a, a), ?_, ?_⟩
      · simp only [hQ, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha, ha, ha⟩, by linarith⟩
      · simp only [Finset.mem_image, hN, Finset.mem_filter, not_exists, not_and]
        intro x hx hsw
        simp only [sw, Prod.mk.injEq] at hsw
        obtain ⟨h1, h2, h3⟩ := hsw
        have := hx.2
        linarith
    · intro y hy
      simp only [Finset.mem_image, hN, Finset.mem_filter, Finset.mem_product] at hy
      obtain ⟨x, ⟨⟨h1, h2, h3⟩, hneg⟩, rfl⟩ := hy
      simp only [hQ, Finset.mem_filter, Finset.mem_product, sw]
      refine ⟨⟨h3, h2, h1⟩, ?_⟩
      have := hpos _ h1
      have := hpos _ h2
      linarith
  rw [← hcard]
  exact Finset.card_lt_card hsub
