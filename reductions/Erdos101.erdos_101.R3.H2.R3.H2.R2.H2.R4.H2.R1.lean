import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4
import Mathlib

/-!
# Quadratic good-line density and cubic minimum-degree triangle core (`Erdos101.R3.H2.R3.H2.R2.H2.R4.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H2` into three steps:
1. `H1`: Double-counting bound `|Tri(A)| ≤ 2 * |A| * |T|` for non-collinear triangles in `T`
   whose three sides lie in a family `A` of four-point lines of `T`.
2. `H2`: Minimum-triangle-degree core extraction: any cubic family `G` of `3`-subsets of `T`
   (`|T|^3 ≤ m * |G|`) contains a core `(U, G')` with `|T|^3 ≤ 2 * m * |G'|` and every vertex
   `v ∈ U` lying in at least `|T|^2 / (2 * m)` triangles of `G'`.
3. `H3`: Impossibility of such a quadratically dense good four-point-line family `A`
   (`|T|^2 ≤ 2 * c * |A|`) together with a cubic minimum-degree non-clashing triangle core
   `(U, G')` with `U ⊆ T \ B`.

Credit: @k-sandhu
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Double-counting bound for triangles whose three sides lie in a family of four-point lines. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ A)).card ≤ 2 * A.card * T.card

/-- Minimum-triangle-degree core extraction from a cubic family of triangles in `T`. -/
def H2 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (T : Finset ℝ²) (G : Finset (Finset ℝ²)),
    (∀ s ∈ G, s ⊆ T ∧ s.card = 3) →
    T.card ^ 3 ≤ m * G.card →
    ∃ (U : Finset ℝ²) (G' : Finset (Finset ℝ²)),
      U ⊆ T ∧ G' ⊆ G ∧ T.card ^ 3 ≤ 2 * m * G'.card ∧
      (∀ s ∈ G', s ⊆ U) ∧
      (∀ v ∈ U, T.card ^ 2 ≤ 2 * m * (G'.filter (fun s => v ∈ s)).card)

/-- Residual impossibility with quadratically dense good four-point lines `A` and a cubic
minimum-degree non-clashing triangle core `(U, G')` supported on `T \ B`. -/
def H3 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ (T B : Finset ℝ²), N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        ∀ (A : Finset (AffineSubspace ℝ ℝ²)),
          T.card ^ 2 ≤ 2 * c * A.card →
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ L) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L → Disjoint (W p) (W q))) →
          ∀ (U : Finset ℝ²) (G' : Finset (Finset ℝ²)),
            U ⊆ T \ B → T.card ^ 3 ≤ 2 * c * G'.card →
            (∀ v ∈ U, T.card ^ 2 ≤ 2 * c * (G'.filter (fun s => v ∈ s)).card) →
            (∀ s ∈ G', s ⊆ U ∧ s.card = 3 ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧
              (∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ A) ∧
              ¬ (∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
                ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
                  p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q))) →
            False

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H2 := by
  intro hH1 hH2 hH3 c C hc
  obtain ⟨K, N, hN⟩ := hH3 c C hc
  refine ⟨K, max N 1, ?_⟩
  intro T B hTN hnc hgp hBT hBC hK2 W hW
  dsimp only
  have hT_ge_N : N ≤ T.card := le_trans (le_max_left N 1) hTN
  have hT_pos : 0 < T.card := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hTN)
  let clash (s : Finset ℝ²) : Prop :=
    ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
      ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
        p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
  let GoodTri : Finset (Finset ℝ²) :=
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter
      (fun s => ¬ clash s)
  change c * GoodTri.card < T.card ^ 3
  by_contra hnot
  have hcub : T.card ^ 3 ≤ c * GoodTri.card := Nat.le_of_not_lt hnot
  let A : Finset (AffineSubspace ℝ ℝ²) :=
    ((T ×ˢ T).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter (fun L =>
      L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ L) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L → Disjoint (W p) (W q)))
  have hA_prop : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ L) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L → Disjoint (W p) (W q)) :=
    fun L hL => (Finset.mem_filter.mp hL).2
  have hGood_mem_A : ∀ s ∈ GoodTri,
      s ⊆ T ∧ s.card = 3 ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ A) ∧ ¬ clash s := by
    intro s hs
    obtain ⟨hs1, hnc_s⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsP, hncol, hsides⟩ := Finset.mem_filter.mp hs1
    obtain ⟨hsT, hscard⟩ := Finset.mem_powersetCard.mp hsP
    refine ⟨hsT, hscard, hncol, ?_, hnc_s⟩
    intro x hx y hy hxy
    refine Finset.mem_filter.mpr ⟨?_, hsides x hx y hy hxy⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hsT hx, hsT hy⟩, rfl⟩
  have hGood_sub : GoodTri ⊆ (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ A) := by
    intro s hs
    obtain ⟨hsT, hscard, hncol, hA_sides, _⟩ := hGood_mem_A s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsT, hscard⟩, hncol, hA_sides⟩
  have hTri_le : GoodTri.card ≤ 2 * A.card * T.card :=
    (Finset.card_le_card hGood_sub).trans (hH1 T A (fun L hL => (hA_prop L hL).1))
  have hAdense : T.card ^ 2 ≤ 2 * c * A.card := by
    have h1 : T.card ^ 2 * T.card ≤ (2 * c * A.card) * T.card := by
      calc T.card ^ 2 * T.card = T.card ^ 3 := by ring
        _ ≤ c * GoodTri.card := hcub
        _ ≤ c * (2 * A.card * T.card) := Nat.mul_le_mul_left c hTri_le
        _ = (2 * c * A.card) * T.card := by ring
    exact Nat.le_of_mul_le_mul_right h1 hT_pos
  obtain ⟨U, G', hUT, hG'sub, hG'cub, hG'inU, hUdeg⟩ :=
    hH2 c hc T GoodTri (fun s hs => ⟨(hGood_mem_A s hs).1, (hGood_mem_A s hs).2.1⟩) hcub
  have hU_sub : U ⊆ T \ B := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨hUT hv, ?_⟩
    intro hvB
    have hdeg_pos : 0 < (G'.filter (fun s => v ∈ s)).card := by
      have hdeg := hUdeg v hv
      have hsq_pos : 0 < T.card ^ 2 := pow_pos hT_pos 2
      exact Nat.pos_of_ne_zero fun hcard0 => by
        rw [hcard0, mul_zero] at hdeg
        exact Nat.not_lt.mpr hdeg hsq_pos
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hdeg_pos
    obtain ⟨hsG', hvs⟩ := Finset.mem_filter.mp hs
    obtain ⟨_, hscard, _, hA_sides, _⟩ := hGood_mem_A s (hG'sub hsG')
    have herase_pos : 0 < (s.erase v).card := by
      rw [Finset.card_erase_of_mem hvs, hscard]
      exact Nat.succ_pos 1
    obtain ⟨y, hy⟩ := Finset.card_pos.mp herase_pos
    obtain ⟨hyv, hys⟩ := Finset.mem_erase.mp hy
    have hline_mem : line[ℝ, v, y] ∈ A := hA_sides v hvs y hys hyv.symm
    have hv_on : v ∈ line[ℝ, v, y] := left_mem_affineSpan_pair ℝ v y
    exact (hA_prop (line[ℝ, v, y]) hline_mem).2.1 v hvB hv_on
  exact hN T B hT_ge_N hnc hgp hBT hBC hK2 W hW A hAdense hA_prop U G' hU_sub hG'cub hUdeg
    (fun s hs => by
      obtain ⟨_, hscard, hncol, hA_sides, hnc_s⟩ := hGood_mem_A s (hG'sub hs)
      exact ⟨hG'inU s hs, hscard, hncol, hA_sides, hnc_s⟩)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R1
