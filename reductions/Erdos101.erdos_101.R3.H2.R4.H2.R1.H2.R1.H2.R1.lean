import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite)

/-- Color anchors independently. Each cross edge has a positive chance of
having both ends red and both ends of its second witness blue. A dense
bipartite graph of retained edges contains a fixed complete rectangle. -/
def H1 : Prop :=
  ∀ s : ℕ, ∃ t : ℕ, ∀ V B : Finset ℝ², Disjoint V B →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
    Disjoint (V.image f) (V.image g) →
    (∀ p ∈ V, p ∈ f p ∧ p ∈ g p) →
    (∀ M ∈ V.image g, ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ M = line[ℝ, u, v]) →
    ∀ A ⊆ B, ∀ C ⊆ B, Disjoint A C → t ≤ A.card → t ≤ C.card →
    (∀ a ∈ A, ∀ b ∈ C, line[ℝ, a, b] ∈ V.image f) →
    ∃ X ⊆ A, ∃ Y ⊆ C, ∃ D ⊆ B, Disjoint (X ∪ Y) D ∧
      s ≤ X.card ∧ s ≤ Y.card ∧
      ∀ a ∈ X, ∀ b ∈ Y, ∃ p ∈ V, f p = line[ℝ, a, b] ∧
        ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ g p = line[ℝ, u, v]

/-- A grid between two anchor classes whose points also lie on secants
of a third class has bounded order in a uniformly rich configuration.
This formulation uses only incidence, with no prescribed witness maps. -/
def H2 : Prop :=
  ∀ K d : ℕ, ∃ s : ℕ, ∀ V B : Finset ℝ²,
    Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ p ∈ V, V.card ≤ d * ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) →
    ∀ X ⊆ B, ∀ Y ⊆ B, ∀ D ⊆ B, Disjoint X Y → Disjoint (X ∪ Y) D →
    s ≤ X.card → s ≤ Y.card →
    ¬ (∀ a ∈ X, ∀ b ∈ Y, ∃ p ∈ V, p ∈ line[ℝ, a, b] ∧
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧ p ∈ line[ℝ, u, v])

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1.H2 := by
  classical
  intro extract bound K d
  obtain ⟨s, hs⟩ := bound K d
  obtain ⟨t, ht⟩ := extract s
  refine ⟨t, ?_⟩
  intro V B hVB hnc hsize f g _ _ hsep hmem hlines hrich hgrid
  obtain ⟨A, hA, C, hC, hAC, ha, hc, edges⟩ := hgrid
  obtain ⟨X, hX, Y, hY, D, hD, hsepD, hx, hy, witnesses⟩ :=
    ht V B hVB f g hsep hmem (fun M hM => hlines M (Finset.mem_union_right _ hM))
      A hA C hC hAC ha hc edges
  apply hs V B hVB hnc hsize hrich X (hX.trans hA) Y (hY.trans hC) D hD
    (hAC.mono hX hY) hsepD hx hy
  intro a ham b hbm
  obtain ⟨p, hp, he, u, hu, v, hv, huv, hg⟩ := witnesses a ham b hbm
  rw [← he]
  refine ⟨p, hp, (hmem p hp).1, u, hu, v, hv, huv, ?_, ?_⟩
  · rw [← hg]
    intro eq
    exact Finset.disjoint_left.mp hsep (Finset.mem_image_of_mem f hp)
      (eq.symm ▸ Finset.mem_image_of_mem g hp)
  · rw [← hg]
    exact (hmem p hp).2

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1
