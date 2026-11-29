import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite)

/-- Distinct four-point lines through a point provide distinct companion points. -/
def H1 : Prop :=
  ∀ (V : Finset ℝ²) (p : ℝ²), p ∈ V →
    ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card ≤
      (V.filter (fun q => ∃ L ∈ (four_lines_finite V).toFinset,
        p ∈ L ∧ q ∈ L ∧ p ≠ q)).card

/-- A positive density of available pins per cell gives a monochromatic
rectangle for one pin by averaging and the bipartite rectangle bound. -/
def H2 : Prop :=
  ∀ s d : ℕ, ∃ t : ℕ, ∀ X Y P : Finset ℝ², P.Nonempty →
    t ≤ X.card → t ≤ Y.card → ∀ F : ℝ² → ℝ² → Finset ℝ²,
    (∀ a ∈ X, ∀ b ∈ Y, F a b ⊆ P ∧ P.card ≤ d * (F a b).card) →
    ∃ q ∈ P, ∃ A ⊆ X, ∃ C ⊆ Y, s ≤ A.card ∧ s ≤ C.card ∧
      ∀ a ∈ A, ∀ b ∈ C, q ∈ F a b

/-- The geometric obstruction restricted to grids with a common rich-line pin. -/
def H3 : Prop :=
  ∀ K d : ℕ, ∃ s : ℕ, ∀ V B : Finset ℝ²,
    Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ p ∈ V, V.card ≤ d * ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) →
    ∀ X ⊆ B, ∀ Y ⊆ B, ∀ D ⊆ B, Disjoint X Y → Disjoint (X ∪ Y) D →
    s ≤ X.card → s ≤ Y.card →
    ∀ q ∈ V, ¬ (∀ a ∈ X, ∀ b ∈ Y, ∃ p ∈ V, p ∈ line[ℝ, a, b] ∧
      (∃ L ∈ (four_lines_finite V).toFinset, p ∈ L ∧ q ∈ L ∧ p ≠ q) ∧
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧ p ∈ line[ℝ, u, v])

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro count rect pinned K d
  obtain ⟨s, hs⟩ := pinned K d
  obtain ⟨t, ht⟩ := rect s d
  refine ⟨t + 1, ?_⟩
  intro V B hVB hnc hsize rich X hX Y hY D hD hXY hsep hx hy grid
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨p₀, hp₀, _⟩ := grid a₀ ha₀ b₀ hb₀
  let F := fun a b : ℝ² => V.filter (fun q =>
    ∃ p ∈ V, p ∈ line[ℝ, a, b] ∧
      (∃ L ∈ (four_lines_finite V).toFinset, p ∈ L ∧ q ∈ L ∧ p ≠ q) ∧
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧ p ∈ line[ℝ, u, v])
  obtain ⟨q, hq, A, hA, C, hC, ha, hc, cells⟩ :=
    ht X Y V ⟨p₀, hp₀⟩ (by omega) (by omega) F (by
      intro a ham b hbm
      obtain ⟨p, hp, hab, sec⟩ := grid a ham b hbm
      refine ⟨Finset.filter_subset _ _, (rich p hp).trans (Nat.mul_le_mul_left d
        ((count V p hp).trans (Finset.card_le_card ?_)))⟩
      intro q hq
      obtain ⟨hqV, lineWitness⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqV, p, hp, hab, lineWitness, sec⟩)
  apply hs V B hVB hnc hsize rich A (hA.trans hX) C (hC.trans hY) D hD
    (hXY.mono hA hC) (hsep.mono_left (Finset.union_subset_union hA hC)) ha hc q hq
  intro a ham b hbm
  exact (Finset.mem_filter.mp (cells a ham b hbm)).2

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1
