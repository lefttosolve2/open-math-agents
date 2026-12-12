import OMAReductions.R_Erdos1029_erdos_1029_R2

/-
# Deleting a family of common subsets of monochromatic cliques
Credit: @detochenko

A graph on 4n vertices may have many monochromatic k-cliques sharing
the same small subsets. Allow n exceptions, and ask that every other
monochromatic k-clique contain a member of a family of at most n·2^t
sets of size 4t. The family can be hit by at most 2n vertices, so we
can retain 2n vertices with at most n monochromatic k-cliques.

The first step is a general set-system bound with no Ramsey parameter.
It follows by grouping greedy deletions by degree in dyadic ranges.
The second is a graph construction problem. It places no direct bound
on how many cliques contain any one member of the family.
-/
namespace OMA.R_Erdos1029_erdos_1029_R2_H1_R3

open Finset SimpleGraph
open scoped Classical

/-- A family of B sets of size k on M vertices admits a hitting set of
size at most B / 2^t + t M / k, with the denominators cleared. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (F : Finset (Finset V)) (k : ℕ),
  0 < k → (∀ s ∈ F, s.card = k) → ∀ t : ℕ,
    ∃ T : Finset V, T.card * k * 2^t ≤ F.card * k + t * Fintype.card V * 2^t ∧
      ∀ s ∈ F, ∃ v ∈ T, v ∈ s

/-- Cover all but at most n monochromatic cliques by containment of
one of at most n·2^t smaller sets, each of cardinality 4t. -/
def H2 : Prop := ∀ a K : ℕ, ∃ k : ℕ, K ≤ k ∧
  let n : ℕ := ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊
  ∃ (G : SimpleGraph (Fin (4*n))) (t : ℕ) (F : Finset (Finset (Fin (4*n)))),
    0 < t ∧ 4*t ≤ k ∧ F.card ≤ n*2^t ∧ (∀ s ∈ F, s.card = 4*t) ∧
    (((Finset.univ : Finset (Fin (4*n))).powersetCard k).filter
      (fun S : Finset (Fin (4*n)) => (G.IsClique (S : Set _) ∨ Gᶜ.IsClique (S : Set _)) ∧
        ∀ s ∈ F, ¬ s ⊆ S)).card ≤ n

lemma hit_half (h : H1) {n t : ℕ} (ht : 0 < t)
    (F : Finset (Finset (Fin (4*n)))) (hf : F.card ≤ n*2^t)
    (hu : ∀ s ∈ F, s.card = 4*t) :
    ∃ T : Finset (Fin (4*n)), T.card ≤ 2*n ∧ ∀ s ∈ F, ∃ v ∈ T, v ∈ s := by
  obtain ⟨T, hT, hit⟩ := h _ F (4*t) (by omega) hu t
  rw [Fintype.card_fin] at hT
  refine ⟨T, ?_, hit⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*t * 2^t by positivity)
  have := Nat.mul_le_mul_right (4*t) hf
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/Erdos1029.erdos_1029.R2.lean#L72-L129 (via LTS Wiki)
-- Adapt the induced-subgraph argument to inject the surviving cliques into
-- the exceptional family. Only the common subsets have to be hit.
lemma restrict_avoiding {n k : ℕ} (G : SimpleGraph (Fin (4*n)))
    (F : Finset (Finset (Fin (4*n)))) (hit : Finset (Fin (4*n)))
    (hsize : hit.card ≤ 2*n) (hhit : ∀ s ∈ F, ∃ v ∈ hit, v ∈ s)
    (few : (((Finset.univ : Finset (Fin (4*n))).powersetCard k).filter
      (fun S : Finset (Fin (4*n)) => (G.IsClique (S : Set _) ∨ Gᶜ.IsClique (S : Set _)) ∧
        ∀ s ∈ F, ¬ s ⊆ S)).card ≤ n) :
    ∃ H : SimpleGraph (Fin (2*n)),
      (((Finset.univ : Finset (Fin (2*n))).powersetCard k).filter
        (fun S : Finset (Fin (2*n)) => H.IsClique (S : Set _) ∨ Hᶜ.IsClique (S : Set _))).card ≤ n := by
  let keep : Finset (Fin (4*n)) := Finset.univ \ hit
  have hkeep : 2*n ≤ keep.card := by
    dsimp [keep]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let e : Fin (2*n) ↪ Fin (4*n) :=
    (Fin.castLEEmb hkeep).trans ((keep.equivFin.symm.toEmbedding).trans
      (Function.Embedding.subtype _))
  have he (x : Fin (2*n)) : e x ∈ keep :=
    (keep.equivFin.symm (Fin.castLEEmb hkeep x)).property
  let H := G.comap e
  refine ⟨H, le_trans ?_ few⟩
  refine Finset.card_le_card_of_injOn (fun S : Finset (Fin (2*n)) => S.image e) ?_ ?_
  · intro S hS
    obtain ⟨hc, hm⟩ := Finset.mem_filter.mp hS
    have hc' : S.card = k := (Finset.mem_powersetCard.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_image_of_injective S e.injective).trans hc'⟩, ?_, ?_⟩
    · rcases hm with hm | hm
      · left
        intro u hu v hv huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        exact hm hx hy (fun h => huv (congrArg e h))
      · right
        intro u hu v hv huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        have ha : Hᶜ.Adj x y := hm hx hy (fun h => huv (congrArg e h))
        rw [SimpleGraph.compl_adj] at ha ⊢
        exact ⟨huv, ha.2⟩
    · intro s hs sub
      obtain ⟨v, hhitv, hv⟩ := hhit s hs
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (sub hv)
      exact (Finset.mem_sdiff.mp (he x)).2 hhitv
  · intro S _ T _ hST
    exact Finset.image_injective e.injective hST

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2.H1 := by
  intro h₁ h₂ a K
  obtain ⟨k, hk, G, t, F, ht, _, hf, hu, few⟩ := h₂ a K
  obtain ⟨T, hsize, hhit⟩ := hit_half h₁ ht F hf hu
  exact ⟨k, hk, restrict_avoiding G F T hsize hhit few⟩

end OMA.R_Erdos1029_erdos_1029_R2_H1_R3
