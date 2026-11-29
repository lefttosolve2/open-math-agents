import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

-- Iterated fiber pigeonholing for four maps on a common finite domain.
def H1 : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, ∀ P : Finset ℝ², P.card = m →
    ∀ W : ℝ² → Fin 4 → ℝ², ∃ S ⊆ P, S.card = k ∧
      (∀ j, (∀ x ∈ S, ∀ y ∈ S, W x j = W y j) ∨ Set.InjOn (fun x => W x j) (S : Set ℝ²))

-- Exclude grids whose two witness families have fixed coordinate collision patterns.
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ m N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    ∀ W : ℝ² → Fin 4 → ℝ²,
    (∀ p ∈ T \ B, (∀ i, W p i ∈ B) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3]) →
    ∀ c : ℝ² → Fin 16,
    (∀ r : Fin 16, T.card ≤ 48 * s ^ 2 * (B.filter (fun a => c a = r)).card ^ 2) →
    ∀ U : Fin 4 → Finset ℝ²,
      (∀ i, U i ⊆ T \ B) →
      (∀ i, ∀ p ∈ U i, ∀ j : Fin 4, c (W p j) = ⟨4 * i.1 + j.1, by omega⟩) →
      ∀ F : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
          (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L →
            ∀ i j k, W p i ≠ W p j → W q k ∉ line[ℝ, W p i, W p j]) ∧
          ∀ i : Fin 4, ∃ p ∈ U i, p ∈ L) →
        (∀ i : Fin 4, ∀ p ∈ U i, T.card ≤ (2 * s) * (F.filter (fun L => p ∈ L)).card) →
        ∀ A ⊆ U 0, ∀ D ⊆ U 1, A.card = m → D.card = m →
          (∀ j, (∀ x ∈ A, ∀ y ∈ A, W x j = W y j) ∨ Set.InjOn (fun x => W x j) (A : Set ℝ²)) →
          (∀ j, (∀ x ∈ D, ∀ y ∈ D, W x j = W y j) ∨ Set.InjOn (fun x => W x j) (D : Set ℝ²)) →
          ∃ x ∈ A, ∃ y ∈ D, ∀ L ∈ F, x ∉ L ∨ y ∉ L

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R1_H2_R1.H2 := by
  intro extract exclude s hs
  obtain ⟨k, N, avoid⟩ := exclude s hs
  obtain ⟨m, thin⟩ := extract k
  refine ⟨m, N, ?_⟩
  intro T B hn hnc hb hsize W hw c hc U hu hr F hf hd A hA D hD ac dc
  obtain ⟨S, hS, sc, rs⟩ := thin A ac W
  obtain ⟨Q, hQ, qc, rq⟩ := thin D dc W
  obtain ⟨x, hx, y, hy, miss⟩ := avoid T B hn hnc hb hsize W hw c hc U hu hr F hf hd
    S (hS.trans hA) Q (hQ.trans hD) sc qc rs rq
  exact ⟨x, hS hx, y, hQ hy, miss⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R1_H2_R1_H2_R1
