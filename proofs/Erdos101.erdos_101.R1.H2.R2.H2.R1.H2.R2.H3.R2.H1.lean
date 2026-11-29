import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R2
import Mathlib

open scoped Classical in
open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro S A τ hτ hA
  have hpeel : ∀ k : ℕ, ∀ (U : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      U.card ≤ k →
      (∀ L ∈ B, L ∈ EuclideanGeometry.linesWithPointsFor 4 (U : Set ℝ²)) →
      ∃ U' ⊆ U, ∃ B' ⊆ B,
        (B.card : ℝ) ≤ (B'.card : ℝ) + τ * (U.card : ℝ) ∧
        (∀ L ∈ B', L ∈ EuclideanGeometry.linesWithPointsFor 4 (U' : Set ℝ²)) ∧
        (∀ p ∈ U', τ ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro U B hU hB
      have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
      refine ⟨U, Finset.Subset.refl _, B, Finset.Subset.refl _, by simp [hU0], hB, ?_⟩
      intro p hp; simp [hU0] at hp
    | succ k ih =>
      intro U B hU hB
      by_cases hok : ∀ p ∈ U, τ ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)
      · refine ⟨U, Finset.Subset.refl _, B, Finset.Subset.refl _, ?_, hB, hok⟩
        have hnn : 0 ≤ τ * (U.card : ℝ) := by positivity
        linarith
      · push Not at hok
        rcases hok with ⟨p₀, hp₀U, hlt⟩
        let U₁ : Finset ℝ² := U.erase p₀
        let B₁ : Finset (AffineSubspace ℝ ℝ²) := B.filter (fun L => p₀ ∉ L)
        have hU₁card : U₁.card + 1 = U.card := Finset.card_erase_add_one hp₀U
        have hB₁ : ∀ L ∈ B₁, L ∈ EuclideanGeometry.linesWithPointsFor 4 (U₁ : Set ℝ²) := by
          intro L hL
          rcases Finset.mem_filter.mp hL with ⟨hLB, hp₀L⟩
          rcases hB L hLB with ⟨⟨p, hpU, q, hqU, hpq, rfl⟩, hnc⟩
          refine ⟨⟨p, ?_, q, ?_, hpq, rfl⟩, ?_⟩
          · refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_coe.mp hpU⟩)
            intro heq; subst heq
            exact hp₀L (subset_affineSpan ℝ {p, q} (by simp))
          · refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_coe.mp hqU⟩)
            intro heq; subst heq
            exact hp₀L (subset_affineSpan ℝ {p, q} (by simp))
          · convert hnc using 2
            ext x
            simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe, U₁, Finset.mem_erase]
            constructor
            · rintro ⟨hxL, _, hxU⟩; exact ⟨hxL, hxU⟩
            · rintro ⟨hxL, hxU⟩; exact ⟨hxL, fun h0 => hp₀L (h0 ▸ hxL), hxU⟩
        obtain ⟨U', hU'sub, B', hB'sub, hcard, hB'4, hdeg'⟩ := ih U₁ B₁ (by omega) hB₁
        have hsplit : (B.filter (fun L => p₀ ∈ L)).card + B₁.card = B.card :=
          Finset.card_filter_add_card_filter_not (s := B) (p := fun L => p₀ ∈ L)
        have hsplitR : ((B.filter (fun L => p₀ ∈ L)).card : ℝ) + (B₁.card : ℝ) = (B.card : ℝ) := by
          exact_mod_cast hsplit
        have hU₁R : (U₁.card : ℝ) + 1 = (U.card : ℝ) := by exact_mod_cast hU₁card
        refine ⟨U', hU'sub.trans (Finset.erase_subset _ _), B', hB'sub.trans (Finset.filter_subset _ _), ?_, hB'4, hdeg'⟩
        nlinarith
  exact hpeel S.card S A le_rfl hA
