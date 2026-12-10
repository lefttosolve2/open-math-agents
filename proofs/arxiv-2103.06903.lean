import OMAStatements.S_arxiv_2103_06903
import Mathlib

open OMA.S_arxiv_2103_06903

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06903.main := by
  intro X R H _ _ _ _ _ s coordinate root ρ hs hρ q Htilde hsign A μ
  have key : ∀ x, Htilde (dot s ρ x) = - Htilde x := by
    intro x; rw [hsign x, neg_neg]
  have part1 : ∀ (B : Finset X) (ν : X), subsetSum q Htilde B ν =
      -subsetSum q Htilde (B.map s.toEquiv.toEmbedding)
        (dot s ρ ν) := by
    intro B ν
    unfold subsetSum
    have h2 : ∑ J ∈ (B.map s.toEquiv.toEmbedding).powerset,
        (-q) ^ J.card • Htilde (dot s ρ ν - ∑ α ∈ J, α)
        = ∑ I ∈ B.powerset, -((-q) ^ I.card • Htilde (ν - ∑ α ∈ I, α)) := by
      symm
      apply Finset.sum_nbij' (fun I => I.map s.toEquiv.toEmbedding)
        (fun J => J.map s.symm.toEquiv.toEmbedding)
      · intro I hI
        simp only [Finset.mem_coe, Finset.mem_powerset] at hI ⊢
        exact Finset.map_subset_map.mpr hI
      · intro J hJ
        simp only [Finset.mem_coe, Finset.mem_powerset] at hJ ⊢
        have := Finset.map_subset_map (f := s.symm.toEquiv.toEmbedding) |>.mpr hJ
        simpa [Finset.map_map] using this
      · intro I _
        ext x; simp
      · intro J _
        ext x; simp
      · intro I _
        simp only [Finset.card_map, Finset.sum_map]
        have e1 : (∑ x ∈ I, s.toEquiv.toEmbedding x) = s (∑ x ∈ I, x) := by
          rw [map_sum]; rfl
        rw [e1]
        have e2 : dot s ρ ν - s (∑ x ∈ I, x)
            = dot s ρ (ν - ∑ x ∈ I, x) := by
          unfold dot
          rw [map_add, map_add, map_sub]; abel
        rw [e2, key, smul_neg]
    rw [h2, Finset.sum_neg_distrib, neg_neg]
  refine ⟨part1 A μ, ?_⟩
  intro hA hc
  have hd : dot s ρ μ = μ := by
    unfold dot
    rw [hs, map_add, hc, hρ]; simp
  have h := part1 A μ
  rw [hd, ← hA] at h
  have h3 : (2:ℕ) • subsetSum q Htilde A μ = 0 := by
    rw [two_nsmul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
