import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2_H2_R2
import Mathlib

-- Proof of Erdos101.erdos_101.R12.H2.R2.H2.R2.H1
-- Credit: @joffewilliam

/-!
# Proof of Bipartite Minimum-Degree Quadruple Core Peeling (`R12.H2.R2.H2.R2.H1`)

Original proof of `OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R2.H1`:

Let `U = A ∪ B` (`|U| = |A| + |B|` by `Disjoint A B`) and `τ = (1 / 32) * η * |U|`.
By strong induction on `|S|` over subsets `S ⊆ U` and `M ⊆ Q` preserving all four vertices
`q.1, q.2.1, q.2.2.1, q.2.2.2 ∈ S` for every `q ∈ M` and the linear deletion invariant
`|Q| - |M| ≤ τ * (|U| - |S|)`, iteratively remove any vertex `p₀ ∈ S` of `M`-degree `< τ`
along with all quadruples `q ∈ M` containing `p₀`. Setting `A' = A ∩ S'` and `B' = B ∩ S'`
gives `A' ∪ B' = S'`, preserves endpoint/interior membership for every `q ∈ Q'`, retains
`|Q'| ≥ (1 / 32) * η * |U|^2`, and satisfies minimum degree `≥ τ` on all of `A' ∪ B'`.
-/

namespace OMA.Proof_Erdos101_R12_H2_R2_H2_R2_H1

open EuclideanGeometry Finset
open scoped Classical

lemma peel_bipartite_quad_ind (U : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (τ : ℝ) :
    ∀ m : ℕ, ∀ (S : Finset ℝ²) (M : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      S.card = m → S ⊆ U → M ⊆ Q →
      (∀ q ∈ M, q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S) →
      (Q.card : ℝ) - (M.card : ℝ) ≤ τ * ((U.card : ℝ) - (S.card : ℝ)) →
      ∃ (S' : Finset ℝ²) (M' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        S' ⊆ S ∧ M' ⊆ M ∧
        (∀ q ∈ M', q.1 ∈ S' ∧ q.2.1 ∈ S' ∧ q.2.2.1 ∈ S' ∧ q.2.2.2 ∈ S') ∧
        (Q.card : ℝ) - (M'.card : ℝ) ≤ τ * ((U.card : ℝ) - (S'.card : ℝ)) ∧
        ∀ p ∈ S', τ ≤ ((M'.filter (fun q => (p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2))).card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S M hm hSU hMQ hmem hinv
    by_cases hlow : ∃ p ∈ S, ((M.filter (fun q => (p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2))).card : ℝ) < τ
    · obtain ⟨p₀, hp₀, hlt⟩ := hlow
      set S' := S.erase p₀
      set M' := M.filter (fun q => ¬ ((p₀ = q.1 ∨ p₀ = q.2.1 ∨ p₀ = q.2.2.1 ∨ p₀ = q.2.2.2)))
      have hdrop : S'.card + 1 = S.card := Finset.card_erase_add_one hp₀
      have hm' : S'.card < m := by omega
      have hsplit : (M.filter (fun q => (p₀ = q.1 ∨ p₀ = q.2.1 ∨ p₀ = q.2.2.1 ∨ p₀ = q.2.2.2))).card + M'.card = M.card :=
        Finset.card_filter_add_card_filter_not (s := M) (p := fun q => (p₀ = q.1 ∨ p₀ = q.2.1 ∨ p₀ = q.2.2.1 ∨ p₀ = q.2.2.2))
      have hsplitR : ((M.filter (fun q => (p₀ = q.1 ∨ p₀ = q.2.1 ∨ p₀ = q.2.2.1 ∨ p₀ = q.2.2.2))).card : ℝ) + (M'.card : ℝ) = (M.card : ℝ) := by
        exact_mod_cast hsplit
      have hdropR : (S'.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hdrop
      have hinv' : (Q.card : ℝ) - (M'.card : ℝ) ≤ τ * ((U.card : ℝ) - (S'.card : ℝ)) := by
        rw [← hdropR] at hinv; linarith
      have hmem' : ∀ q ∈ M', q.1 ∈ S' ∧ q.2.1 ∈ S' ∧ q.2.2.1 ∈ S' ∧ q.2.2.2 ∈ S' := by
        intro q hq
        obtain ⟨hqM, hnot⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2, h3, h4⟩ := hmem q hqM
        refine ⟨Finset.mem_erase.mpr ⟨fun h => hnot (Or.inl h.symm), h1⟩,
          Finset.mem_erase.mpr ⟨fun h => hnot (Or.inr (Or.inl h.symm)), h2⟩,
          Finset.mem_erase.mpr ⟨fun h => hnot (Or.inr (Or.inr (Or.inl h.symm))), h3⟩,
          Finset.mem_erase.mpr ⟨fun h => hnot (Or.inr (Or.inr (Or.inr h.symm))), h4⟩⟩
      obtain ⟨Sf, Mf, hSf, hMf, hmemf, hinvf, hdegf⟩ :=
        ih _ hm' S' M' rfl ((Finset.erase_subset p₀ S).trans hSU)
          ((Finset.filter_subset _ M).trans hMQ) hmem' hinv'
      exact ⟨Sf, Mf, hSf.trans (Finset.erase_subset p₀ S),
        hMf.trans (Finset.filter_subset _ M), hmemf, hinvf, hdegf⟩
    · push Not at hlow
      exact ⟨S, M, Finset.Subset.rfl, Finset.Subset.rfl, hmem, hinv, hlow⟩

end OMA.Proof_Erdos101_R12_H2_R2_H2_R2_H1

open EuclideanGeometry Finset OMA.Proof_Erdos101_R12_H2_R2_H2_R2_H1
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R2.H1 := by
  intro η hη _ A B Q hAB hQmem hQge
  set U := A ∪ B
  have hUcard : U.card = A.card + B.card := Finset.card_union_of_disjoint hAB
  set τ : ℝ := (1 / 32 : ℝ) * η * (U.card : ℝ)
  have hmem0 : ∀ q ∈ Q, q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2.1 ∈ U ∧ q.2.2.2 ∈ U := by
    intro q hq
    obtain ⟨h1, h4, h2, h3⟩ := hQmem q hq
    exact ⟨Finset.mem_union_left B h1, Finset.mem_union_right A h2,
      Finset.mem_union_right A h3, Finset.mem_union_left B h4⟩
  have hinv0 : (Q.card : ℝ) - (Q.card : ℝ) ≤ τ * ((U.card : ℝ) - (U.card : ℝ)) := by simp
  obtain ⟨S', Q', hS'U, hQ'Q, hQ'S', hinv', hdeg'⟩ :=
    peel_bipartite_quad_ind U Q τ U.card U Q rfl Finset.Subset.rfl Finset.Subset.rfl hmem0 hinv0
  set A' := A ∩ S'
  set B' := B ∩ S'
  have hunion' : A' ∪ B' = S' := by
    ext p
    simp only [A', B', Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hpS
      rcases Finset.mem_union.mp (hS'U hpS) with hpA | hpB
      · exact Or.inl ⟨hpA, hpS⟩
      · exact Or.inr ⟨hpB, hpS⟩
  have hQ'ge : (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
    rw [← hUcard] at hQge ⊢
    have hτnn : (0 : ℝ) ≤ τ := by dsimp only [τ]; positivity
    have hprod_nn : (0 : ℝ) ≤ τ * (S'.card : ℝ) := mul_nonneg hτnn (Nat.cast_nonneg _)
    dsimp only [τ] at hinv' hprod_nn
    nlinarith
  refine ⟨A', B', Q', Finset.inter_subset_left, Finset.inter_subset_left, hQ'Q, ?_, hQ'ge, ?_⟩
  · intro q hq
    obtain ⟨h1, h4, h2, h3⟩ := hQmem q (hQ'Q hq)
    obtain ⟨s1, s2, s3, s4⟩ := hQ'S' q hq
    exact ⟨Finset.mem_inter.mpr ⟨h1, s1⟩, Finset.mem_inter.mpr ⟨h4, s4⟩,
      Finset.mem_inter.mpr ⟨h2, s2⟩, Finset.mem_inter.mpr ⟨h3, s3⟩⟩
  · intro p hp
    rw [hunion'] at hp
    simpa [τ, hUcard] using hdeg' p hp
