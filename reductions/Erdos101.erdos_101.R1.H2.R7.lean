import OMAReductions.R_Erdos101_erdos_101_R1

/-!
# Minimum-degree reduction of the curve bound `Erdos101.erdos_101.R1.H2`

- `H1` (extraction, curve-free): a no-five-collinear set `S` with at least `δ |S|^2` four-point
  lines contains `S' ⊆ S`, `|S'| ≥ η |S|`, on which every point lies on at least `η |S'|`
  four-point lines of `S'`. Subsets of a curve stay on the curve, so this needs no algebra.
- `H2` (minimum-degree core on curves): a large no-five-collinear set on a curve of degree
  `4 ≤ deg F ≤ d` has a point on fewer than `η |S|` of its own four-point lines.

`main`: if `|S| ≤ n` and `t₄(S) > ε n^2`, then `t₄(S) ≤ |S|^2` forces `|S| > ε n`, so `S'` is
large, lies on the same curve and has no poor point, contradicting `H2`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos101_erdos_101_R1_H2_R7

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Extraction of a rich linear-size subset from a quadratic family of four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      ∃ S' ⊆ S, η * (S.card : ℝ) ≤ (S'.card : ℝ) ∧
        ∀ p ∈ S', η * (S'.card : ℝ) ≤
          (({L | L ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧ p ∈ L} :
            Set (AffineSubspace ℝ ℝ²)).ncard : ℝ)

/-- Minimum-degree form of the curve bound: a large no-five-collinear set on a curve of degree
between four and `d` has a point on few of its own four-point lines. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, eval (fun i => p i) F = 0) →
      ∃ p ∈ S, (({L | L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ p ∈ L} :
        Set (AffineSubspace ℝ ℝ²)).ncard : ℝ) < η * (S.card : ℝ)

private lemma lines_subset_image (k : ℕ) (S : Finset ℝ²) :
    linesWithPointsFor k (S : Set ℝ²) ⊆
      ↑((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) := by
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

private lemma t4_le_sq (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * S.card := by
  calc (linesWithPointsFor 4 (S : Set ℝ²)).ncard
      ≤ ((↑((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) :
          Set (AffineSubspace ℝ ℝ²))).ncard :=
        Set.ncard_le_ncard (lines_subset_image 4 S) (Finset.finite_toSet _)
    _ = ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).card := Set.ncard_coe_finset _
    _ ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = S.card * S.card := Finset.card_product _ _

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H2 := by
  intro h1 h2 d ε hε
  obtain ⟨η, hη, hH1⟩ := h1 ε hε
  obtain ⟨N₂, hN₂⟩ := h2 d η hη
  refine ⟨⌈(N₂ : ℝ) / (η * ε)⌉₊ + 1, fun n hn S hSn hNC F hF hd4 hdd hSF => ?_⟩
  by_contra hlt
  push_neg at hlt
  have ht4 : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ (S.card : ℝ) * S.card := by
    exact_mod_cast t4_le_sq S
  have hSn' : (S.card : ℝ) ≤ n := by exact_mod_cast hSn
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    push_neg at h
    have hn' : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    have hS' : (S.card : ℝ) = 0 := le_antisymm (hn' ▸ hSn') hS0
    rw [hS'] at ht4
    rw [hn'] at hlt
    linarith
  have hεn : ε * n * n < (S.card : ℝ) * n := by
    have h3 : (S.card : ℝ) * S.card ≤ (S.card : ℝ) * n := mul_le_mul_of_nonneg_left hSn' hS0
    nlinarith
  have hSbig : ε * n < S.card := lt_of_mul_lt_mul_right hεn hn0.le
  have hdense : ε * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
    have h3 : (S.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hS0 hSn' 2
    nlinarith
  obtain ⟨S', hS'S, hsize, hdeg⟩ := hH1 S hNC hdense
  have hnN : (N₂ : ℝ) < η * ε * n := by
    have h1' : (N₂ : ℝ) / (η * ε) ≤ ⌈(N₂ : ℝ) / (η * ε)⌉₊ := Nat.le_ceil _
    have h2' : ((⌈(N₂ : ℝ) / (η * ε)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2'
    have h3 : (N₂ : ℝ) / (η * ε) < n := by linarith
    rw [div_lt_iff₀ (mul_pos hη hε)] at h3
    linarith
  have hNS' : N₂ ≤ S'.card := by
    have h4 : η * (ε * n) ≤ η * S.card := mul_le_mul_of_nonneg_left hSbig.le hη.le
    have h5 : (N₂ : ℝ) ≤ S'.card := by nlinarith
    exact_mod_cast h5
  obtain ⟨p, hp, hlow⟩ := hN₂ S' hNS' (NonCollinearFor.subset (Finset.coe_subset.mpr hS'S) hNC)
    F hF hd4 hdd (fun q hq => hSF q (hS'S hq))
  have h6 := hdeg p hp
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R7
