import OMAStatements.S_mo_227120
import Mathlib

open OMA.S_mo_227120 in
theorem OMA.solution : type_of% @OMA.S_mo_227120.main := by
  intro A B _ _ points partition
  have hsub : ∀ family : Finset (Finset (A × B)),
      (∀ r ∈ family, r.Nonempty ∧ ∃ a : Finset A, ∃ b : Finset B, r = a ×ˢ b) →
      feasible points partition family → family ⊆ rectangles points := by
    intro family hf hfe r hr
    obtain ⟨hne, a, b, rfl⟩ := hf r hr
    have hrsub : a ×ˢ b ⊆ points := by
      intro p hp
      rw [← hfe.1]
      exact Finset.mem_biUnion.2 ⟨_, hr, hp⟩
    unfold rectangles
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨(a, b), ?_, rfl⟩, hne, hrsub⟩
    obtain ⟨⟨x0, y0⟩, hp0⟩ := hne
    rw [Finset.mem_product] at hp0
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · intro x hx
      exact Finset.mem_image.2 ⟨(x, y0), hrsub (Finset.mem_product.2 ⟨hx, hp0.2⟩), rfl⟩
    · intro y hy
      exact Finset.mem_image.2 ⟨(x0, y), hrsub (Finset.mem_product.2 ⟨hp0.1, hy⟩), rfl⟩
  have hmem : ∀ family, family ⊆ rectangles points → feasible points partition family →
      family.card ∈ sizes points partition := fun f h1 h2 =>
    Finset.mem_image.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h1, h2⟩, rfl⟩
  have hS1 : ∀ r ∈ points.image (fun p => ({p} : Finset (A × B))),
      r.Nonempty ∧ ∃ a : Finset A, ∃ b : Finset B, r = a ×ˢ b := by
    intro r hr
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨Finset.singleton_nonempty p, {p.1}, {p.2}, by simp⟩
  have hS2 : feasible points partition (points.image (fun p => ({p} : Finset (A × B)))) := by
    refine ⟨?_, ?_⟩
    · ext q
      simp only [Finset.mem_biUnion, Finset.mem_image, id, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
        rw [Finset.mem_singleton] at hq
        rw [hq]; exact hp
      · intro hq
        exact ⟨_, ⟨q, hq, rfl⟩, Finset.mem_singleton_self q⟩
    · intro _ r hr s hs hrs
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨p', _, rfl⟩ := Finset.mem_image.1 hs
      rw [Finset.disjoint_singleton]
      intro h
      exact hrs (by rw [h])
  have hne : (sizes points partition).Nonempty :=
    ⟨_, hmem _ (hsub _ hS1 hS2) hS2⟩
  have hmin : minimum points partition = (sizes points partition).min' hne := by
    unfold minimum
    rw [dif_pos hne]
  refine ⟨?_, ?_⟩
  · have := Finset.min'_mem _ hne
    obtain ⟨f, hf, hcard⟩ := Finset.mem_image.1 this
    rw [Finset.mem_filter, Finset.mem_powerset] at hf
    exact ⟨f, hf.1, hf.2, by rw [hcard, hmin]⟩
  · intro family hf hfe
    rw [hmin]
    exact Finset.min'_le _ _ (hmem _ (hsub _ hf hfe) hfe)
