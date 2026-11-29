import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Three-Direction Slope-Edge Pruning (`R2`, slopes `2, 3, 5`) for `Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H3`
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2

open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ T : Finset ℝ²,
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - (2 : ℝ) * x 1 = y 0 - (2 : ℝ) * y 1 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2

def H2 : Prop :=
  ∀ T : Finset ℝ²,
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - (3 : ℝ) * x 1 = y 0 - (3 : ℝ) * y 1 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2

def H3 : Prop :=
  ∀ T : Finset ℝ²,
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - (5 : ℝ) * x 1 = y 0 - (5 : ℝ) * y 1 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2

def H4 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        c * ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 0 - x 1 ≠ y 0 - y 1 ∧ x 0 - (2 : ℝ) * x 1 ≠ y 0 - (2 : ℝ) * y 1 ∧ x 0 - (3 : ℝ) * x 1 ≠ y 0 - (3 : ℝ) * y 1 ∧ x 0 - (5 : ℝ) * x 1 ≠ y 0 - (5 : ℝ) * y 1) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).card <
          T.card ^ 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 c C hc
  obtain ⟨K, N₄, hN₄⟩ := h4 (4 * c) C (by omega)
  refine ⟨K, max N₄ (16 * c + 1), ?_⟩
  intro T B hN hcap hBT hBC hlines W hW
  have hclean := hN₄ T B ((le_max_left N₄ (16 * c + 1)).trans hN) hcap hBT hBC hlines W hW
  have hb1 := h1 T
  have hb2 := h2 T
  have hb3 := h3 T
  let S := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 0 - x 1 ≠ y 0 - y 1) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  let S1 := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - (2 : ℝ) * x 1 = y 0 - (2 : ℝ) * y 1 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let S2 := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - (3 : ℝ) * x 1 = y 0 - (3 : ℝ) * y 1 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let S3 := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - (5 : ℝ) * x 1 = y 0 - (5 : ℝ) * y 1 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let Sc := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 0 - x 1 ≠ y 0 - y 1 ∧ x 0 - (2 : ℝ) * x 1 ≠ y 0 - (2 : ℝ) * y 1 ∧ x 0 - (3 : ℝ) * x 1 ≠ y 0 - (3 : ℝ) * y 1 ∧ x 0 - (5 : ℝ) * x 1 ≠ y 0 - (5 : ℝ) * y 1) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  have hsub : S ⊆ S1 ∪ S2 ∪ S3 ∪ Sc := by
    intro s hs
    obtain ⟨hs3, hnc, hnv, hall⟩ := Finset.mem_filter.mp hs
    by_cases hp1 : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - (2 : ℝ) * x 1 = y 0 - (2 : ℝ) * y 1
    · obtain ⟨x, hx, y, hy, hxy, heq⟩ := hp1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hs3, x, hx, y, hy, hxy, heq, (hall x hx y hy hxy).1⟩)))
    by_cases hp2 : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - (3 : ℝ) * x 1 = y 0 - (3 : ℝ) * y 1
    · obtain ⟨x, hx, y, hy, hxy, heq⟩ := hp2
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hs3, x, hx, y, hy, hxy, heq, (hall x hx y hy hxy).1⟩)))
    by_cases hp3 : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - (5 : ℝ) * x 1 = y 0 - (5 : ℝ) * y 1
    · obtain ⟨x, hx, y, hy, hxy, heq⟩ := hp3
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hs3, x, hx, y, hy, hxy, heq, (hall x hx y hy hxy).1⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs3, hnc, fun x hx y hy hxy => ?_, hall⟩)
    obtain ⟨h0, h1', hdiag⟩ := hnv x hx y hy hxy
    exact ⟨h0, h1', hdiag, fun h => hp1 ⟨x, hx, y, hy, hxy, h⟩, fun h => hp2 ⟨x, hx, y, hy, hxy, h⟩, fun h => hp3 ⟨x, hx, y, hy, hxy, h⟩⟩
  have hcard : S.card ≤ S1.card + S2.card + S3.card + Sc.card := by
    have hA := Finset.card_le_card hsub
    have hB := Finset.card_union_le (S1 ∪ S2 ∪ S3) Sc
    have hC := Finset.card_union_le (S1 ∪ S2) S3
    have hD := Finset.card_union_le S1 S2
    omega
  have hT_ge : 16 * c + 1 ≤ T.card := (le_max_right N₄ (16 * c + 1)).trans hN
  have hTpos : 0 < T.card := by omega
  have hlt1 : 4 * c * S1.card < T.card ^ 3 := by
    calc 4 * c * S1.card ≤ 4 * c * (4 * T.card ^ 2) := Nat.mul_le_mul_left _ hb1
      _ = (16 * c) * T.card ^ 2 := by ring
      _ < T.card * T.card ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = T.card ^ 3 := by ring
  have hlt2 : 4 * c * S2.card < T.card ^ 3 := by
    calc 4 * c * S2.card ≤ 4 * c * (4 * T.card ^ 2) := Nat.mul_le_mul_left _ hb2
      _ = (16 * c) * T.card ^ 2 := by ring
      _ < T.card * T.card ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = T.card ^ 3 := by ring
  have hlt3 : 4 * c * S3.card < T.card ^ 3 := by
    calc 4 * c * S3.card ≤ 4 * c * (4 * T.card ^ 2) := Nat.mul_le_mul_left _ hb3
      _ = (16 * c) * T.card ^ 2 := by ring
      _ < T.card * T.card ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = T.card ^ 3 := by ring
  change 4 * c * Sc.card < T.card ^ 3 at hclean
  have h4s : 4 * c * S.card ≤ 4 * c * S1.card + 4 * c * S2.card + 4 * c * S3.card + 4 * c * Sc.card := by
    have := Nat.mul_le_mul_left (4 * c) hcard
    linarith
  change c * S.card < T.card ^ 3
  have h4s' : 4 * (c * S.card) < 4 * T.card ^ 3 := by
    rw [← Nat.mul_assoc]; omega
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2
