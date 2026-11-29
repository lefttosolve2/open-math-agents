import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2

/-!
# Uniformly Dense 4-Partite Core Extraction and Part-Wise Polynomial Product Reduction

This reduction splits `Erdos101.erdos_101.R3.H2.R1.H2.R2.H1` into two clean steps:

1. `H1` (Uniformly dense 4-partite core extraction): given a 4-partite rainbow family `A`
   of at least `η |V|²` four-point lines in `V`, iterative deletion of low-degree vertices
   across all four parts yields subsets `V0' ⊆ V0`, `V1' ⊆ V1`, `V2' ⊆ V2`, `V3' ⊆ V3` and
   `A' ⊆ A` with `|A'| ≥ (η / 2) |V|²` such that every line in `A'` still hits each `Vi'`
   once and every vertex in all four parts `V0' ∪ V1' ∪ V2' ∪ V3'` lies on at least
   `(η / 8) |V|` lines of `A'`.
2. `H2` (Part-wise bounded-degree polynomial capture on a uniformly dense 4-partite core):
   on a uniformly dense 4-partite core where every point in all four parts has linear degree
   at least `η' |V|` in `A'`, there exist four nonzero polynomials `F0, F1, F2, F3 ∈ ℝ[X, Y]`
   of total degree at most `d0` capturing at least `c |V|²` rainbow lines of `A'` part-wise.

Inside `main`, we unconditionally prove in Lean:
- Exact rainbow partition: for any `L ∈ A`, every point of `V` on `L` belongs to
  `V0 ∪ V1 ∪ V2 ∪ V3`, and for any `L ∈ A'`, the unique point of `Vi` on `L` lies in `Vi'`.
- Product polynomial lifting: `F = F0 * F1 * F2 * F3` is nonzero in the integral domain
  `MvPolynomial (Fin 2) ℝ`, has `totalDegree ≤ 4 * d0`, and vanishes on all four points of
  every line captured by `H2`.
-/

-- Reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R2 of step Erdos101.erdos_101.R3.H2.R1.H2.R2.H1
-- Credit: @mjsechrest2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma filter_card_eq_four_of_mem_linesWithPointsFor
    {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (V.filter (fun p => p ∈ L)).card = 4 := by
  have hnc : ((L : Set ℝ²) ∩ (V : Set ℝ²)).ncard = 4 := hL.2
  have hset : ((V.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (V : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, hset, hnc]

private lemma rainbow_line_points_in_parts
    {V V0 V1 V2 V3 : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hsub : V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V)
    (hdisj : Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3)
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hc0 : (V0.filter (fun p => p ∈ L)).card = 1)
    (hc1 : (V1.filter (fun p => p ∈ L)).card = 1)
    (hc2 : (V2.filter (fun p => p ∈ L)).card = 1)
    (hc3 : (V3.filter (fun p => p ∈ L)).card = 1)
    {p : ℝ²} (hpV : p ∈ V) (hpL : p ∈ L) :
    p ∈ V0 ∨ p ∈ V1 ∨ p ∈ V2 ∨ p ∈ V3 := by
  let S0 := V0.filter (fun q => q ∈ L)
  let S1 := V1.filter (fun q => q ∈ L)
  let S2 := V2.filter (fun q => q ∈ L)
  let S3 := V3.filter (fun q => q ∈ L)
  let U := S0 ∪ S1 ∪ S2 ∪ S3
  have hUsub : U ⊆ V.filter (fun q => q ∈ L) := by
    intro q hq
    simp only [U, S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter] at hq ⊢
    rcases hq with (((⟨h, hL'⟩ | ⟨h, hL'⟩) | ⟨h, hL'⟩) | ⟨h, hL'⟩)
    · exact ⟨hsub.1 h, hL'⟩
    · exact ⟨hsub.2.1 h, hL'⟩
    · exact ⟨hsub.2.2.1 h, hL'⟩
    · exact ⟨hsub.2.2.2 h, hL'⟩
  have hd01 : Disjoint S0 S1 := Finset.disjoint_filter_filter hdisj.1
  have hd02 : Disjoint S0 S2 := Finset.disjoint_filter_filter hdisj.2.1
  have hd03 : Disjoint S0 S3 := Finset.disjoint_filter_filter hdisj.2.2.1
  have hd12 : Disjoint S1 S2 := Finset.disjoint_filter_filter hdisj.2.2.2.1
  have hd13 : Disjoint S1 S3 := Finset.disjoint_filter_filter hdisj.2.2.2.2.1
  have hd23 : Disjoint S2 S3 := Finset.disjoint_filter_filter hdisj.2.2.2.2.2
  have hUcard : U.card = 4 := by
    have h1 : (S0 ∪ S1).card = 2 := by rw [Finset.card_union_of_disjoint hd01, hc0, hc1]
    have h2 : (S0 ∪ S1 ∪ S2).card = 3 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), h1, hc2]
    have h3 : (S0 ∪ S1 ∪ S2 ∪ S3).card = 4 := by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
        h2, hc3]
    exact h3
  have hVcard : (V.filter (fun q => q ∈ L)).card = 4 :=
    filter_card_eq_four_of_mem_linesWithPointsFor hL
  have hEq : U = V.filter (fun q => q ∈ L) :=
    Finset.eq_of_subset_of_card_le hUsub (by omega)
  have hpU : p ∈ U := hEq ▸ Finset.mem_filter.mpr ⟨hpV, hpL⟩
  simp only [U, S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter] at hpU
  rcases hpU with (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Uniformly dense 4-partite core extraction: iterative deletion of vertices of degree
below `(η / 8) |V|` across all four parts preserves at least `(η / 2) |V|²` rainbow lines
while enforcing linear minimum degree on every surviving vertex in `V0', V1', V2', V3'`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ V V0 V1 V2 V3 : Finset ℝ²,
    V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
    Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
    Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (V0.filter (fun p => p ∈ L)).card = 1 ∧
        (V1.filter (fun p => p ∈ L)).card = 1 ∧
        (V2.filter (fun p => p ∈ L)).card = 1 ∧
        (V3.filter (fun p => p ∈ L)).card = 1) →
      η * (V.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
      ∃ V0' V1' V2' V3' : Finset ℝ², ∃ A' : Finset (AffineSubspace ℝ ℝ²),
        V0' ⊆ V0 ∧ V1' ⊆ V1 ∧ V2' ⊆ V2 ∧ V3' ⊆ V3 ∧ A' ⊆ A ∧
        (∀ L ∈ A',
          (V0'.filter (fun p => p ∈ L)).card = 1 ∧
          (V1'.filter (fun p => p ∈ L)).card = 1 ∧
          (V2'.filter (fun p => p ∈ L)).card = 1 ∧
          (V3'.filter (fun p => p ∈ L)).card = 1) ∧
        (∀ p ∈ V0', (η / 8) * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) ∧
        (∀ p ∈ V1', (η / 8) * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) ∧
        (∀ p ∈ V2', (η / 8) * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) ∧
        (∀ p ∈ V3', (η / 8) * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) ∧
        (η / 2) * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ)

/-- Part-wise bounded-degree polynomial capture on a uniformly dense 4-partite core:
when every vertex in all four parts has linear degree at least `η' |V|` in `A'`, there exist
four nonzero plane polynomials `F0, F1, F2, F3` of total degree at most `d0` vanishing
part-wise on at least `c |V|²` rainbow lines of `A'`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ η' : ℝ, 0 < η' → ∃ d0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ V0' V1' V2' V3' : Finset ℝ²,
      V0' ⊆ V ∧ V1' ⊆ V ∧ V2' ⊆ V ∧ V3' ⊆ V →
      Disjoint V0' V1' ∧ Disjoint V0' V2' ∧ Disjoint V0' V3' ∧
      Disjoint V1' V2' ∧ Disjoint V1' V3' ∧ Disjoint V2' V3' →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0'.filter (fun p => p ∈ L)).card = 1 ∧
          (V1'.filter (fun p => p ∈ L)).card = 1 ∧
          (V2'.filter (fun p => p ∈ L)).card = 1 ∧
          (V3'.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ V0', η' * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ V1', η' * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ V2', η' * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ V3', η' * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        η' * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ) →
        ∃ F0 F1 F2 F3 : MvPolynomial (Fin 2) ℝ,
          F0 ≠ 0 ∧ F1 ≠ 0 ∧ F2 ≠ 0 ∧ F3 ≠ 0 ∧
          F0.totalDegree ≤ d0 ∧ F1.totalDegree ≤ d0 ∧ F2.totalDegree ≤ d0 ∧ F3.totalDegree ≤ d0 ∧
          c * (V.card : ℝ) ^ 2 ≤
            (A'.filter (fun L =>
              (∀ p ∈ V0', p ∈ L → MvPolynomial.eval (fun i => p i) F0 = 0) ∧
              (∀ p ∈ V1', p ∈ L → MvPolynomial.eval (fun i => p i) F1 = 0) ∧
              (∀ p ∈ V2', p ∈ L → MvPolynomial.eval (fun i => p i) F2 = 0) ∧
              (∀ p ∈ V3', p ∈ L → MvPolynomial.eval (fun i => p i) F3 = 0))).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2.H1 := by
  intro h1 h2 K η hη
  obtain ⟨d0, c, hc, N, hN⟩ := h2 K (η / 8) (by linarith)
  refine ⟨4 * d0, c, hc, N, ?_⟩
  intro V B hNV hVB hcol hB2 hcap hanch V0 V1 V2 V3 hsub hdisj A hA _hdeg0 hAcard
  obtain ⟨V0', V1', V2', V3', A', hV0', hV1', hV2', hV3', hA'sub, hA'hit,
    hdeg0', hdeg1', hdeg2', hdeg3', hA'card⟩ := h1 η hη V V0 V1 V2 V3 hsub hdisj A hA hAcard
  have hsub' : V0' ⊆ V ∧ V1' ⊆ V ∧ V2' ⊆ V ∧ V3' ⊆ V :=
    ⟨hV0'.trans hsub.1, hV1'.trans hsub.2.1, hV2'.trans hsub.2.2.1, hV3'.trans hsub.2.2.2⟩
  have hdisj' : Disjoint V0' V1' ∧ Disjoint V0' V2' ∧ Disjoint V0' V3' ∧
      Disjoint V1' V2' ∧ Disjoint V1' V3' ∧ Disjoint V2' V3' :=
    ⟨hdisj.1.mono hV0' hV1', hdisj.2.1.mono hV0' hV2', hdisj.2.2.1.mono hV0' hV3',
     hdisj.2.2.2.1.mono hV1' hV2', hdisj.2.2.2.2.1.mono hV1' hV3', hdisj.2.2.2.2.2.mono hV2' hV3'⟩
  have hA'lines : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (V0'.filter (fun p => p ∈ L)).card = 1 ∧
      (V1'.filter (fun p => p ∈ L)).card = 1 ∧
      (V2'.filter (fun p => p ∈ L)).card = 1 ∧
      (V3'.filter (fun p => p ∈ L)).card = 1 := fun L hL =>
    ⟨(hA L (hA'sub hL)).1, hA'hit L hL⟩
  have hA'card' : (η / 8) * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ) := by
    have hVsq : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  obtain ⟨F0, F1, F2, F3, hF0, hF1, hF2, hF3, hd0, hd1, hd2, hd3, hcapF⟩ :=
    hN V B hNV hVB hcol hB2 hcap hanch V0' V1' V2' V3' hsub' hdisj' A' hA'lines
      hdeg0' hdeg1' hdeg2' hdeg3' hA'card'
  let F : MvPolynomial (Fin 2) ℝ := F0 * F1 * F2 * F3
  have hFne : F ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hF0 hF1) hF2) hF3
  have hFdeg : F.totalDegree ≤ 4 * d0 := by
    have h12 : (F0 * F1).totalDegree ≤ d0 + d0 :=
      (MvPolynomial.totalDegree_mul F0 F1).trans (Nat.add_le_add hd0 hd1)
    have h123 : (F0 * F1 * F2).totalDegree ≤ d0 + d0 + d0 :=
      (MvPolynomial.totalDegree_mul (F0 * F1) F2).trans (Nat.add_le_add h12 hd2)
    have h1234 : (F0 * F1 * F2 * F3).totalDegree ≤ d0 + d0 + d0 + d0 :=
      (MvPolynomial.totalDegree_mul (F0 * F1 * F2) F3).trans (Nat.add_le_add h123 hd3)
    dsimp only [F]; omega
  refine ⟨F, hFne, hFdeg, hcapF.trans ?_⟩
  have hfilt_sub :
      A'.filter (fun L =>
        (∀ p ∈ V0', p ∈ L → MvPolynomial.eval (fun i => p i) F0 = 0) ∧
        (∀ p ∈ V1', p ∈ L → MvPolynomial.eval (fun i => p i) F1 = 0) ∧
        (∀ p ∈ V2', p ∈ L → MvPolynomial.eval (fun i => p i) F2 = 0) ∧
        (∀ p ∈ V3', p ∈ L → MvPolynomial.eval (fun i => p i) F3 = 0)) ⊆
      A.filter (fun L => ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) F = 0) := by
    intro L hL
    obtain ⟨hLA', h0, h1', h2', h3'⟩ := Finset.mem_filter.mp hL
    refine Finset.mem_filter.mpr ⟨hA'sub hLA', fun p hpV hpL => ?_⟩
    obtain ⟨hL4, hc0, hc1, hc2, hc3⟩ := hA'lines L hLA'
    have hparts := rainbow_line_points_in_parts hsub' hdisj' hL4 hc0 hc1 hc2 hc3 hpV hpL
    dsimp only [F]
    rw [map_mul, map_mul, map_mul]
    rcases hparts with hp0 | hp1 | hp2 | hp3
    · rw [h0 p hp0 hpL, zero_mul, zero_mul, zero_mul]
    · rw [h1' p hp1 hpL, mul_zero, zero_mul, zero_mul]
    · rw [h2' p hp2 hpL, mul_zero, zero_mul]
    · rw [h3' p hp3 hpL, mul_zero]
  exact_mod_cast Finset.card_le_card hfilt_sub

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2
