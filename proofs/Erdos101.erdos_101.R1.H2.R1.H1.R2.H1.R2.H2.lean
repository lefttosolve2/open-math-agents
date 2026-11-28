import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2
import Mathlib

/-!
# Proof of `H2` for `Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2`
and `H1, H2` for `Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R3`
Credit: @DPS0340
-/

namespace ScratchR1H2R1H1R2H1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private def QRel (S : Finset ℝ²) (u v : ℝ² × ℝ²) : Prop :=
  ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
    z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]

private lemma collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

private lemma line_card_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset _ _)))
  · exact T.finite_toSet
  · rw [Set.ncard_coe_finset]; exact hTcard
  · exact collinear_finset_of_subset_line (fun p hp => (Finset.mem_filter.mp (hTsub hp)).2)

private lemma vert_card_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (x₀ : ℝ) :
    (S.filter (fun p => p 0 = x₀)).card ≤ 4 := by
  let a : ℝ² := !₂[x₀, 0]
  let b : ℝ² := !₂[x₀, 1]
  have hsub : S.filter (fun p => p 0 = x₀) ⊆ S.filter (fun p => p ∈ line[ℝ, a, b]) := by
    intro p hp
    obtain ⟨hpS, hp0⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpS, ?_⟩
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨p 1, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · simp [a, b, hp0]; ring
    · simp [a, b]
  exact le_trans (Finset.card_le_card hsub) (line_card_le_four hcap a b)

theorem r2_h2 :
    ∀ S B : Finset ℝ², B ⊆ S →
      ((S ×ˢ S).filter (fun v => v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2)).card ≤
        (2 * B.card + 1) * S.card := by
  intro S B _
  let D := S.image (fun p => (p, p))
  have hcov : (S ×ˢ S).filter (fun v => v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2) ⊆
      (B ×ˢ S) ∪ ((S ×ˢ B) ∪ D) := by
    intro v hv
    obtain ⟨hvP, h3⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hvP
    rcases h3 with h1 | h2 | heq
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, hv2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hv1, h2⟩))
    · refine Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨v.1, hv1, ?_⟩))
      cases v; simp only at heq; subst heq; rfl
  have hD : D.card ≤ S.card := Finset.card_image_le
  calc ((S ×ˢ S).filter (fun v => v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2)).card
      ≤ ((B ×ˢ S) ∪ ((S ×ˢ B) ∪ D)).card := Finset.card_le_card hcov
    _ ≤ (B ×ˢ S).card + ((S ×ˢ B) ∪ D).card := Finset.card_union_le _ _
    _ ≤ (B ×ˢ S).card + ((S ×ˢ B).card + D.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ B.card * S.card + (S.card * B.card + S.card) := by
        rw [Finset.card_product, Finset.card_product]; omega
    _ = (2 * B.card + 1) * S.card := by ring

theorem r3_h1 :
    ∀ M : ℕ, ∀ S : Finset ℝ², ∀ v v' : ℝ² × ℝ²,
      M < ((S ×ˢ S).filter (fun u => QRel S u v ∧ QRel S u v')).card →
      M < ((S ×ˢ S).filter (fun u => QRel S u v)).card ∧
      M < ((S ×ˢ S).filter (fun u => QRel S u v')).card := by
  intro M S v v' hgt
  refine ⟨lt_of_lt_of_le hgt (Finset.card_le_card fun u hu => ?_),
          lt_of_lt_of_le hgt (Finset.card_le_card fun u hu => ?_)⟩
  · obtain ⟨huP, h1, _⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huP, h1⟩
  · obtain ⟨huP, _, h2⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huP, h2⟩

theorem r3_h2 :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ((S ×ˢ S).filter (fun v => v.1 0 = v.2 0)).card ≤ 4 * S.card := by
  intro S hcap
  rw [Finset.card_filter, Finset.sum_product]
  calc ∑ p ∈ S, ∑ q ∈ S, (if p 0 = q 0 then 1 else 0)
      = ∑ p ∈ S, (S.filter (fun q => q 0 = p 0)).card := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun q _ => by simp [eq_comm]
    _ ≤ ∑ _p ∈ S, 4 := Finset.sum_le_sum fun p _ => vert_card_le_four hcap (p 0)
    _ = 4 * S.card := by simp [mul_comm]

end ScratchR1H2R1H1R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2.H2 := ScratchR1H2R1H1R2H1.r2_h2
