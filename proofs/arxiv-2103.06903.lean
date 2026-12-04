import OMAStatements.S_arxiv_2103_06903
import Mathlib

/-!
The dot action commutes with removing a subset sum: dot (μ - ∑ I) = dot μ - ∑ (s I), since s is
additive. With the sign rule for Htilde each term of the subset sum for (A, μ) is minus the term for
(s A, dot μ) indexed by s I, and I ↦ s I is a bijection between the powersets. When A is s-stable and
the coordinate of μ is -1, the dot action fixes μ, so the sum equals its own negative, hence vanishes
in the torsion-free group H.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06903.main := by
  intro X R H _ _ _ _ _ s coordinate root ρ hs hρ q Htilde hsign A μ
  have key : ∀ I : Finset X, OMA.S_arxiv_2103_06903.dot s ρ (μ - ∑ α ∈ I, α) =
      OMA.S_arxiv_2103_06903.dot s ρ μ - ∑ α ∈ I.map s.toEquiv.toEmbedding, α := by
    intro I
    rw [Finset.sum_map]
    show s (μ - ∑ α ∈ I, α + ρ) - ρ = s (μ + ρ) - ρ - ∑ α ∈ I, s α
    simp only [map_add, map_sub, map_sum]
    abel
  have term : ∀ I : Finset X, (-q) ^ I.card • Htilde (μ - ∑ α ∈ I, α) =
      -((-q) ^ (I.map s.toEquiv.toEmbedding).card •
        Htilde (OMA.S_arxiv_2103_06903.dot s ρ μ - ∑ α ∈ I.map s.toEquiv.toEmbedding, α)) := by
    intro I
    rw [hsign (μ - ∑ α ∈ I, α), key I, Finset.card_map, smul_neg]
  have c1 : OMA.S_arxiv_2103_06903.subsetSum q Htilde A μ =
      -OMA.S_arxiv_2103_06903.subsetSum q Htilde (A.map s.toEquiv.toEmbedding)
        (OMA.S_arxiv_2103_06903.dot s ρ μ) := by
    unfold OMA.S_arxiv_2103_06903.subsetSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun I _ => I.map s.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_powerset] at hI ⊢
      exact Finset.map_subset_map.mpr hI
    · intro I₁ _ I₂ _ h
      exact Finset.map_injective _ h
    · intro J hJ
      rw [Finset.mem_powerset, Finset.subset_map_iff] at hJ
      obtain ⟨u, hu, rfl⟩ := hJ
      exact ⟨u, Finset.mem_powerset.mpr hu, rfl⟩
    · intro I _
      exact term I
  refine ⟨c1, ?_⟩
  intro hA hμ
  have hd : OMA.S_arxiv_2103_06903.dot s ρ μ = μ := by
    show s (μ + ρ) - ρ = μ
    rw [hs, map_add, hμ, hρ]
    simp
  have h1 := c1
  rw [hd, ← hA] at h1
  have h2 := congrArg (OMA.S_arxiv_2103_06903.subsetSum q Htilde A μ + ·) h1
  rw [add_neg_cancel] at h2
  exact two_nsmul_eq_zero.mp (by rw [two_nsmul]; exact h2)
