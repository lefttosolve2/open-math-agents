import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3
import Mathlib

/-!
# Apex-Vertex Clean-Triangle Concentration Reduction for `Erdos101.R3.H2.R3.H2.R2`

Every clean 16-anchor triangle avoids `B` along its three side lines and therefore lies in
`(T \ B).powersetCard 3`. By double-counting vertex-triangle incidences, any cubic-size family
of clean 16-anchor triangles concentrates quadratically (`3 * |T|^2 ≤ c * deg_Δ(v)`) at a single
apex vertex `v ∈ T \ B`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2

open EuclideanGeometry Finset
open scoped Classical

/-- Pigeonhole apex-vertex extraction for any 3-uniform hypergraph `Δ ⊆ U.powersetCard 3`. -/
def H1 : Prop :=
  ∀ (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)),
    0 < U.card → Δ ⊆ U.powersetCard 3 →
    ∃ v ∈ U, 3 * Δ.card ≤ U.card * (Δ.filter (fun s => v ∈ s)).card

/-- Apex-rooted quadratic clean 16-anchor triangle obstruction at a single vertex `v ∈ T \ B`. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        ∀ v ∈ T \ B,
          c * (((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
            v ∈ s ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧
            ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
              line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
              (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
              (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
                p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).card <
            3 * T.card ^ 2

lemma clean_triangles_subset_sdiff (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) :
    (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q))) ⊆
      (T \ B).powersetCard 3 := by
  intro s hs
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
  rw [Finset.mem_powersetCard]
  refine ⟨fun x hx => ?_, hs.1.2⟩
  rw [Finset.mem_sdiff]
  refine ⟨hs.1.1 hx, fun hxB => ?_⟩
  have herase : 0 < (s.erase x).card := by
    rw [Finset.card_erase_of_mem hx, hs.1.2]
    norm_num
  obtain ⟨y, hy⟩ := Finset.card_pos.mp herase
  rw [Finset.mem_erase] at hy
  exact (hs.2.2 x hx y hy.2 hy.1.symm).2.1 x hxB (left_mem_affineSpan_pair ℝ x y)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3.H2 := by
  intro h1 h2 c C hc
  obtain ⟨K, N0, hN0⟩ := h2 c C hc
  refine ⟨K, max N0 1, fun T B hNT hcol hBT hB2 hord W hW => ?_⟩
  by_contra! hge
  have hN0_le : N0 ≤ T.card := (le_max_left _ _).trans hNT
  have hT_pos : 0 < T.card := (le_max_right _ _).trans hNT
  set Δ := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  have hΔ_sub : Δ ⊆ (T \ B).powersetCard 3 := clean_triangles_subset_sdiff T B W
  have hΔ_pos : 0 < Δ.card := by
    rcases Nat.eq_zero_or_pos Δ.card with hz | hp
    · rw [hz, mul_zero] at hge
      have : 0 < T.card ^ 3 := pow_pos hT_pos 3
      omega
    · exact hp
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hΔ_pos
  have hs₀U := Finset.mem_powersetCard.mp (hΔ_sub hs₀)
  have hU_pos : 0 < (T \ B).card := by
    have := Finset.card_le_card hs₀U.1
    omega
  obtain ⟨v, hvU, hv_deg⟩ := h1 (T \ B) Δ hU_pos hΔ_sub
  have hU_le : (T \ B).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
  have hdeg_T : 3 * Δ.card ≤ T.card * (Δ.filter (fun s => v ∈ s)).card :=
    hv_deg.trans (Nat.mul_le_mul_right _ hU_le)
  have hfilt_sub : Δ.filter (fun s => v ∈ s) ⊆
      ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
        v ∈ s ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
          line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
          (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
            p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q))) := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    have hsΔ := Finset.mem_filter.mp hs.1
    exact ⟨hΔ_sub hs.1, hs.2, hsΔ.2.1, hsΔ.2.2⟩
  have hcard_le := Finset.card_le_card hfilt_sub
  have hlt := hN0 T B hN0_le hcol hBT hB2 hord W hW v hvU
  have hmul1 : 3 * T.card ^ 3 ≤ c * (3 * Δ.card) := by nlinarith
  have hmul2 : c * (3 * Δ.card) ≤ T.card * (c * (Δ.filter (fun s => v ∈ s)).card) := by
    calc
      c * (3 * Δ.card) ≤ c * (T.card * (Δ.filter (fun s => v ∈ s)).card) :=
        Nat.mul_le_mul_left c hdeg_T
      _ = T.card * (c * (Δ.filter (fun s => v ∈ s)).card) := by ring
  have hmul3 : T.card * (3 * T.card ^ 2) ≤ T.card * (c * (Δ.filter (fun s => v ∈ s)).card) := by
    calc
      T.card * (3 * T.card ^ 2) = 3 * T.card ^ 3 := by ring
      _ ≤ T.card * (c * (Δ.filter (fun s => v ∈ s)).card) := hmul1.trans hmul2
  have hge2 : 3 * T.card ^ 2 ≤ c * (Δ.filter (fun s => v ∈ s)).card :=
    Nat.le_of_mul_le_mul_left hmul3 hT_pos
  have hge3 : 3 * T.card ^ 2 ≤ c * (((T \ B).powersetCard 3).filter _).card :=
    hge2.trans (Nat.mul_le_mul_left c hcard_le)
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2
