import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- The triangle removal lemma applied to the graph of rich joins.
Each line supplies an edge-disjoint triangle, and only quadratically many
triangles can lie on a single line when counted over all lines. -/
def H1 : Prop :=
  let edge (V B : Finset ℝ²) (x y : ℝ²) := x ≠ y ∧
    line[ℝ,x,y] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ b ∈ B, b ∉ line[ℝ,x,y]
  let triangles (V B : Finset ℝ²) := (V ×ˢ (V ×ˢ V)).filter fun q =>
    q.2.2 ∉ line[ℝ,q.1,q.2.1] ∧ edge V B q.1 q.2.1 ∧
      edge V B q.2.1 q.2.2 ∧ edge V B q.2.2 q.1
  ∀ s : ℕ, 0 < s → ∃ k N : ℕ, ∀ (n : ℕ) (V B : Finset ℝ²)
    (E : Finset (AffineSubspace ℝ ℝ²)), N ≤ n → V.card ≤ n → V.Nonempty →
    NonCollinearFor 5 (V : Set ℝ²) →
    (∀ L ∈ E, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ a ∈ B, a ∉ L) →
    (∀ p ∈ V, n ≤ 4*s*(E.filter (fun L => p ∈ L)).card) →
    n^3 ≤ k * (triangles V B).card

/-- Sparsity of noncollinear triangles whose three sides are supported
four-point lines avoiding the anchors after a small deletion. -/
def H2 : Prop :=
  let supported (G : Finset ℝ²) (p : ℝ²) : Prop :=
    p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  let edge (V B : Finset ℝ²) (x y : ℝ²) := x ≠ y ∧
    line[ℝ,x,y] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ b ∈ B, b ∉ line[ℝ,x,y]
  let triangles (V B : Finset ℝ²) := (V ×ˢ (V ×ˢ V)).filter fun q =>
    q.2.2 ∉ line[ℝ,q.1,q.2.1] ∧ edge V B q.1 q.2.1 ∧
      edge V B q.2.1 q.2.2 ∧ edge V B q.2.2 q.1
  ∀ s C k : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∃ F : Finset ℝ², F ⊆ B ∧ F.card ≤ 12 ∧
      ¬ AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ F} × Fin 2 => z.1.val.ofLp z.2)) →
    (∀ p ∈ T, supported B p) →
    (∃ M : Finset (Finset ℝ² × AffineSubspace ℝ ℝ²), B.card < 256*s*(C+1)*M.card ∧
      (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)).PairwiseDisjoint Prod.fst ∧ Set.InjOn Prod.snd (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)) ∧
      ∀ e ∈ M, e.1 ⊆ B ∧ e.1.Nonempty ∧ e.1.card ≤ 16 ∧
        ∃ P ⊆ T, P.card = 4 ∧ (∀ p ∈ P, supported e.1 p) ∧
          e.2 ∈ linesWithPointsFor 4 (P : Set ℝ²) ∧
            ∀ a ∈ B, ∀ b ∈ B, a ≠ b → e.2 ≠ line[ℝ,a,b]) →
    ∃ D ⊆ B, 16 * s * (C + 1) * D.card ≤ B.card ∧
      ∀ V : Finset ℝ², V.Nonempty → V ⊆ T → (∀ p ∈ V, supported (B \ D) p) →
        k * (triangles V B).card < T.card ^ 3


theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro many few s C hs
  obtain ⟨k, N, lower⟩ := many s hs
  obtain ⟨M, cut⟩ := few s C k hs
  refine ⟨max N M, ?_⟩
  intro T B size cap sub budget dep gen cert
  obtain ⟨D, hD, cost, upper⟩ := cut T B ((le_max_right N M).trans size)
    cap sub budget dep gen cert
  refine ⟨D, hD, cost, ?_⟩
  intro V ne vt supp E rich
  by_contra! dense
  have small := upper V ne vt supp
  apply small.not_ge
  apply lower T.card V B E ((le_max_left N M).trans size) (card_le_card vt) ne _ rich dense
  exact cap.subset (Finset.coe_subset.mpr vt)

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1_H2_R1
