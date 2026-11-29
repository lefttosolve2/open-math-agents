import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4
import Mathlib

/-!
# Linear four-point-line degree pruning for clash-free triangles

We reduce `OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H2` by pruning triangles that
contain a vertex with sublinear four-point-line neighbor count:

1. `H1`: Any triangle whose three sides are four-point lines in `T` and which contains a
   vertex `v` having `m * deg(v)^2 <= |T|^2` (where `deg(v)` counts points `x != v` in `T`
   spanning a four-point line with `v`) belongs to a family of at most `|T|^3 / m` triples.
   Summing `(deg(v))^2` over low-degree vertices `v` yields at most `|T|^3 / m` triples
   unconditionally.
2. `H2`: The same axis-general, anchor-witness, non-clashing triangle bound restricted to
   triangles every vertex of which has `|T|^2 < c * deg(v)^2` (linear four-point-line
   degree at all three vertices).

Setting `m = 2 * c` splits the good non-clashing triangles into low-degree triangles
(bounded by `|T|^3 / (2 * c)` via `H1`) and high-degree triangles (bounded strictly below
`|T|^3 / (2 * c)` via `H2`).
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2

open EuclideanGeometry
open scoped Classical BigOperators

/-- Triangles with three four-point sides and a low-degree vertex number at most `|T|^3 / m`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (T : Finset ℝ²),
    m * ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
      ∃ v ∈ s, m * (T.filter (fun x => x ≠ v ∧
        line[ℝ, v, x] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ^ 2 ≤ T.card ^ 2)).card ≤
      T.card ^ 3

/-- Non-clashing four-point triangle bound restricted to triangles with linear four-point degree at every vertex. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let clash (s : Finset ℝ²) : Prop :=
            ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
            ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
              p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
        c * (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          (∀ v ∈ s, T.card ^ 2 < c * (T.filter (fun x => x ≠ v ∧
            line[ℝ, v, x] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ^ 2) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter
          (fun s => ¬ clash s)).card < T.card ^ 3

theorem low_degree_triangles_bound : H1 := by
  intro m T
  let degSet : ℝ² → Finset ℝ² := fun v =>
    T.filter (fun x => x ≠ v ∧ line[ℝ, v, x] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let Tlow : Finset ℝ² := T.filter (fun v => m * (degSet v).card ^ 2 ≤ T.card ^ 2)
  let A : Finset (Finset ℝ²) := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
    ∃ v ∈ s, m * (degSet v).card ^ 2 ≤ T.card ^ 2)
  let cover : Finset (Finset ℝ²) :=
    Tlow.biUnion (fun v => (degSet v ×ˢ degSet v).image (fun p => ({v, p.1, p.2} : Finset ℝ²)))
  have hsub : A ⊆ cover := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsP, h4, v, hv, hvlow⟩
    rcases Finset.mem_powersetCard.mp hsP with ⟨hsT, hscard⟩
    have herase_card : (s.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, hscard]
    obtain ⟨x, y, _, hserase⟩ := Finset.card_eq_two.mp herase_card
    have hx_mem : x ∈ s.erase v := by rw [hserase]; simp
    have hy_mem : y ∈ s.erase v := by rw [hserase]; simp
    have hx_s : x ∈ s := Finset.mem_of_mem_erase hx_mem
    have hy_s : y ∈ s := Finset.mem_of_mem_erase hy_mem
    have hxv : x ≠ v := (Finset.mem_erase.mp hx_mem).1
    have hyv : y ≠ v := (Finset.mem_erase.mp hy_mem).1
    have hx_deg : x ∈ degSet v :=
      Finset.mem_filter.mpr ⟨hsT hx_s, hxv, h4 v hv x hx_s hxv.symm⟩
    have hy_deg : y ∈ degSet v :=
      Finset.mem_filter.mpr ⟨hsT hy_s, hyv, h4 v hv y hy_s hyv.symm⟩
    have hs_eq : ({v, x, y} : Finset ℝ²) = s := by
      rw [← hserase, Finset.insert_erase hv]
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hsT hv, hvlow⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx_deg, hy_deg⟩, hs_eq⟩
  have hcard : A.card ≤ ∑ v ∈ Tlow, (degSet v).card ^ 2 := by
    calc A.card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Tlow, ((degSet v ×ˢ degSet v).image (fun p => ({v, p.1, p.2} : Finset ℝ²))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Tlow, (degSet v ×ˢ degSet v).card :=
          Finset.sum_le_sum (fun v _ => Finset.card_image_le)
      _ = ∑ v ∈ Tlow, (degSet v).card ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_product, sq]
  calc m * A.card
      ≤ m * ∑ v ∈ Tlow, (degSet v).card ^ 2 := Nat.mul_le_mul_left m hcard
    _ = ∑ v ∈ Tlow, m * (degSet v).card ^ 2 := Finset.mul_sum ..
    _ ≤ ∑ _ ∈ Tlow, T.card ^ 2 := by
        refine Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    _ = Tlow.card * T.card ^ 2 := by simp
    _ ≤ T.card * T.card ^ 2 := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = T.card ^ 3 := by ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H2 := by
  intro h1 h2 c C hc
  obtain ⟨K, N, hCore⟩ := h2 (2 * c) C (by omega)
  refine ⟨K, N, ?_⟩
  intro T B hT hnc hgp hBT hBcard hL2 W hW
  let degSet : ℝ² → Finset ℝ² := fun v =>
    T.filter (fun x => x ≠ v ∧ line[ℝ, v, x] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let clash : Finset ℝ² → Prop := fun s =>
    ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
    ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
      p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
  let G : Finset (Finset ℝ²) :=
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter
      (fun s => ¬ clash s)
  let Glow : Finset (Finset ℝ²) :=
    G.filter (fun s => ∃ v ∈ s, (2 * c) * (degSet v).card ^ 2 ≤ T.card ^ 2)
  let Ghigh : Finset (Finset ℝ²) :=
    G.filter (fun s => ∀ v ∈ s, T.card ^ 2 < (2 * c) * (degSet v).card ^ 2)
  have hGsub : G ⊆ Glow ∪ Ghigh := by
    intro s hs
    by_cases hlow : ∃ v ∈ s, (2 * c) * (degSet v).card ^ 2 ≤ T.card ^ 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hlow⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hs, fun v hv => Nat.lt_of_not_ge (fun hle => hlow ⟨v, hv, hle⟩)⟩)
  have hGcard : G.card ≤ Glow.card + Ghigh.card :=
    (Finset.card_le_card hGsub).trans (Finset.card_union_le _ _)
  have hlow_sub : Glow ⊆ (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
      ∃ v ∈ s, (2 * c) * (degSet v).card ^ 2 ≤ T.card ^ 2) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsG, hvlow⟩
    rcases Finset.mem_filter.mp hsG with ⟨hs1, _⟩
    rcases Finset.mem_filter.mp hs1 with ⟨hsP, _, hgood⟩
    exact Finset.mem_filter.mpr ⟨hsP, ⟨fun x hx y hy hxy => (hgood x hx y hy hxy).1, hvlow⟩⟩
  have hlow_bound : (2 * c) * Glow.card ≤ T.card ^ 3 :=
    (Nat.mul_le_mul_left (2 * c) (Finset.card_le_card hlow_sub)).trans (h1 (2 * c) T)
  have hhigh_raw := hCore T B hT hnc hgp hBT hBcard hL2 W hW
  have hhigh_eq : Ghigh =
      ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        (∀ v ∈ s, T.card ^ 2 < (2 * c) * (degSet v).card ^ 2) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
          line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
          (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
            p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter
        (fun s => ¬ clash s) := by
    ext s
    simp only [Ghigh, G, Finset.mem_filter]
    tauto
  have hhigh_bound : (2 * c) * Ghigh.card < T.card ^ 3 := by
    rw [hhigh_eq]
    exact hhigh_raw
  have hsum : 2 * (c * G.card) < 2 * T.card ^ 3 := by
    calc 2 * (c * G.card)
        = (2 * c) * G.card := by ring
      _ ≤ (2 * c) * (Glow.card + Ghigh.card) := Nat.mul_le_mul_left _ hGcard
      _ = (2 * c) * Glow.card + (2 * c) * Ghigh.card := Nat.mul_add ..
      _ < T.card ^ 3 + T.card ^ 3 := Nat.add_lt_add_of_le_of_lt hlow_bound hhigh_bound
      _ = 2 * T.card ^ 3 := by ring
  exact Nat.lt_of_mul_lt_mul_left (a := 2) hsum

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2
