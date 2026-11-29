import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Send the side joining two centers to infinity and the third center to the origin.
Discard the side and the rays from the third center that lost a point. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ,
  ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ W.card →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ Q : Finset ℝ², Q ⊆ S → Q.card = 3 → ¬ Collinear ℝ (Q : Set ℝ²) →
    (∀ p ∈ W, ∀ q ∈ Q, p ≠ q ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →

    ∃ (T U : Finset ℝ²) (M : Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ² → ℝ²),
      M.det ≠ 0 ∧ Set.InjOn f (↑T) ∧ T ⊆ W ∧
      (∀ p ∈ T, let v := M.mulVec ![p 0, p 1, 1]
                v 2 ≠ 0 ∧ f p 0 = v 0 / v 2 ∧ f p 1 = v 1 / v 2) ∧
      S.card ≤ 2 * U.card ∧ U.card ≤ S.card ∧
      let V := T.image f
      V ⊆ U ∧ a * U.card ≤ V.card ∧ NonCollinearFor 5 (U : Set ℝ²) ∧
      (∀ p ∈ V, 3 ≤ (U.filter (fun z => z 0 = p 0)).card ∧
        3 ≤ (U.filter (fun z => z 1 = p 1)).card ∧
        p ≠ 0 ∧ 4 ≤ (U.filter (fun z => z 0 * p 1 = z 1 * p 0)).card) ∧
      (∀ p ∈ V, ∃ A : Finset (AffineSubspace ℝ ℝ²), a * U.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²))

/-- In the affine chart the first two pencils give repeated coordinate values,
and the third gives repeated ratios. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ d : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ K : ℕ,
  ∀ U V : Finset ℝ², K ≤ U.card → V ⊆ U → a * U.card ≤ V.card →
    NonCollinearFor 5 (U : Set ℝ²) →
    (∀ p ∈ V, 3 ≤ (U.filter (fun z => z 0 = p 0)).card ∧
      3 ≤ (U.filter (fun z => z 1 = p 1)).card ∧
      p ≠ 0 ∧ 4 ≤ (U.filter (fun z => z 0 * p 1 = z 1 * p 0)).card) →
    (∀ p ∈ V, ∃ A : Finset (AffineSubspace ℝ ℝ²), a * U.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      b * U.card ≤ (V.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Homogenization and an invertible linear substitution pull back a plane curve. -/
def H3 : Prop :=
  ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M.det ≠ 0 →
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ F.totalDegree ∧
      ∀ p z : ℝ², let v := M.mulVec ![p 0, p 1, 1]
        v 2 ≠ 0 → z 0 = v 0 / v 2 → z 1 = v 1 / v 2 →
        eval (fun i => z i) F = 0 → eval (fun i => p i) G = 0

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1.H2 := by
  classical
  intro chart curve pull η hη
  obtain ⟨a, ha, N, hn⟩ := chart η hη
  obtain ⟨d, b, hb, K, hk⟩ := curve a ha
  refine ⟨d, b / 2, by positivity, max N (2 * K), ?_⟩
  intro S W hs hw hcap hd hr Q hq h3 hnc hp
  obtain ⟨T, U, M, f, hm, _, htw, hcoord, hsize, _, hv, hmass, hu, hfib, hrich⟩ :=
    hn S W ((le_max_left ..).trans hs) hw hcap hd hr Q hq h3 hnc hp
  obtain ⟨F, hF, hdeg, hz⟩ := hk U (T.image f) (by omega) hv hmass hu hfib hrich
  obtain ⟨G, hG, hgdeg, hzero⟩ := pull M hm F hF
  refine ⟨G, hG, hgdeg.trans hdeg, ?_⟩
  let Z := W.filter (fun p => eval (fun i => p i) G = 0)
  have sub : (T.image f).filter (fun p => eval (fun i => p i) F = 0) ⊆ Z.image f := by
    intro z hz
    obtain ⟨hzt, hzf⟩ := Finset.mem_filter.mp hz
    obtain ⟨p, ht, rfl⟩ := Finset.mem_image.mp hzt
    obtain ⟨hden, hx, hy⟩ := hcoord p ht
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
      ⟨htw ht, hzero p (f p) hden hx hy hzf⟩, rfl⟩
  have hcard := (Finset.card_le_card sub).trans Finset.card_image_le
  have hscale : (S.card : ℝ) ≤ 2 * U.card := by exact_mod_cast hsize
  have hle : b * U.card ≤ (Z.card : ℝ) := hz.trans (by exact_mod_cast hcard)
  change b / 2 * S.card ≤ (Z.card : ℝ)
  nlinarith [mul_le_mul_of_nonneg_left hscale hb.le]

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1
