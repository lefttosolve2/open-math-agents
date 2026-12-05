import OMAStatements.S_arxiv_2607_06808
import Mathlib

namespace OMA.X260706808
open Filter Set TopologicalSpace
open scoped Topology

theorem step {X : Type*} [TopologicalSpace X] (K : ℕ → Set X)
    (hne : ∀ n, (K n).Nonempty)
    (hc : ∀ n, ∃ A B : Set X, A ⊆ K n ∧ B ⊆ K n ∧ Disjoint A B ∧
      Nonempty (K (n + 1) ≃ₜ A) ∧ Nonempty (K (n + 1) ≃ₜ B))
    (n : ℕ) (hf : (K n).Finite) : (K (n + 1)).Finite ∧ (K (n + 1)).ncard < (K n).ncard := by
  obtain ⟨A, B, hA, hB, hAB, ⟨eA⟩, ⟨eB⟩⟩ := hc n
  have hAf : A.Finite := hf.subset hA
  have hBf : B.Finite := hf.subset hB
  have hKf : (K (n + 1)).Finite := by
    haveI : Finite A := hAf.to_subtype
    haveI : Finite (K (n + 1)) := Finite.of_equiv A eA.toEquiv.symm
    exact Set.toFinite _
  refine ⟨hKf, ?_⟩
  have e1 : (K (n + 1)).ncard = A.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr eA.toEquiv
  have hBne : B.Nonempty := by
    obtain ⟨x, hx⟩ := hne (n + 1)
    exact ⟨(eB ⟨x, hx⟩).1, (eB ⟨x, hx⟩).2⟩
  have hBpos : 0 < B.ncard := (Set.ncard_pos hBf).2 hBne
  have hu : (A ∪ B).ncard = A.ncard + B.ncard := Set.ncard_union_eq hAB hAf hBf
  have hle : (A ∪ B).ncard ≤ (K n).ncard := Set.ncard_le_ncard (Set.union_subset hA hB) hf
  omega

theorem infK {X : Type*} [TopologicalSpace X] (K : ℕ → Set X)
    (hne : ∀ n, (K n).Nonempty)
    (hc : ∀ n, ∃ A B : Set X, A ⊆ K n ∧ B ⊆ K n ∧ Disjoint A B ∧
      Nonempty (K (n + 1) ≃ₜ A) ∧ Nonempty (K (n + 1) ≃ₜ B)) (n : ℕ) : (K n).Infinite := by
  intro hf
  have key : ∀ j : ℕ, (K (n + j)).Finite ∧ (K (n + j)).ncard + j ≤ (K n).ncard := by
    intro j
    induction j with
    | zero => exact ⟨hf, by simp⟩
    | succ j ih =>
      show (K (n + j + 1)).Finite ∧ (K (n + j + 1)).ncard + (j + 1) ≤ (K n).ncard
      obtain ⟨h1, h2⟩ := step K hne hc (n + j) ih.1
      exact ⟨h1, by have := ih.2; omega⟩
  have := (key ((K n).ncard + 1)).2
  omega

theorem noMetr {X : Type*} [TopologicalSpace X]
    (h1 : ∀ (u : ℕ → X) (x : X), Function.Injective u → ¬ Tendsto u atTop (𝓝 x))
    (A : Set X) [CompactSpace A] [Infinite A] : ¬ MetrizableSpace A := by
  intro hm
  obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq (fun k => Infinite.natEmbedding A k)
  apply h1 (fun k => ((Infinite.natEmbedding A (φ k)) : X)) a.1
  · intro i j hij
    exact hφ.injective ((Infinite.natEmbedding A).injective (Subtype.ext hij))
  · exact (continuous_subtype_val.tendsto a).comp hlim

end OMA.X260706808

open Filter Set TopologicalSpace OMA.X260706808 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06808.main := by
  intro X _ _ _ h1 h2 hT
  obtain ⟨K, hK, hc⟩ := hT
  have hne : ∀ n, (K n).Nonempty := fun n => (hK n).1
  obtain ⟨A, B, hA, hB, hAB, ⟨eA⟩, ⟨eB⟩⟩ := hc 0
  haveI : CompactSpace (K 1) := isCompact_iff_compactSpace.1 (hK 1).2
  haveI : Infinite (K 1) := (infK K hne hc 1).to_subtype
  haveI : CompactSpace A := eA.compactSpace
  haveI : CompactSpace B := eB.compactSpace
  haveI : Infinite A := Infinite.of_injective eA eA.injective
  haveI : Infinite B := Infinite.of_injective eB eB.injective
  have hAc : IsClosed A := (isCompact_iff_compactSpace.2 inferInstance).isClosed
  have hBc : IsClosed B := (isCompact_iff_compactSpace.2 inferInstance).isClosed
  have := h2 A B hAc hBc hAB (noMetr h1 A) (noMetr h1 B)
  exact this.false (eA.symm.trans eB)
