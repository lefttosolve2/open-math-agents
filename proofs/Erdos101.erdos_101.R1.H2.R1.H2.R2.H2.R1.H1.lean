import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R1.H1`

Distinct vertical triple lines of `S` have distinct x-coordinates and are therefore pairwise
disjoint on `S` (giving both `3 * |Bv| ≤ |S|` and at most one vertical line through any point).
-/

namespace Erdos101R1H2R1H2R2H2R1H1

open EuclideanGeometry
open scoped Classical

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 = p 0} := by
  have h1 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact (sub_eq_zero.mp h).symm
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 0 = p 0
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]
  · intro hu0
    refine ⟨(u 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h0' : q 0 = p 0 := h0.symm
      change (u 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = u 0
      rw [h0', sub_self, mul_zero, zero_add]; exact hu0.symm
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = u 1
      rw [div_mul_cancel₀ _ h1]; ring

end Erdos101R1H2R1H2R2H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro S B hB
  let Bv := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have hline_eq : ∀ L ∈ Bv, ∃ c : ℝ, (L : Set ℝ²) = {u : ℝ² | u 0 = c} := by
    intro L hL
    obtain ⟨hLB, p, _, q, _, hpL, hqL, hpq, h0⟩ := Finset.mem_filter.mp hL
    obtain ⟨x, _, y, _, _, _, _, _, _, hLxy, _⟩ := hB L hLB
    have hLeq : line[ℝ, p, q] = L := by
      rw [← hLxy] at hpL hqL ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
    exact ⟨p 0, hLeq ▸ Erdos101R1H2R1H2R2H2R1H1.vertical_line_eq hpq h0⟩
  have huniq : ∀ L₁ ∈ Bv, ∀ L₂ ∈ Bv, ∀ r : ℝ², r ∈ L₁ → r ∈ L₂ → L₁ = L₂ := by
    intro L₁ hL₁ L₂ hL₂ r hr₁ hr₂
    obtain ⟨c₁, hc₁⟩ := hline_eq L₁ hL₁
    obtain ⟨c₂, hc₂⟩ := hline_eq L₂ hL₂
    have h1 : r 0 = c₁ := by
      have : r ∈ (L₁ : Set ℝ²) := hr₁
      rw [hc₁] at this; exact this
    have h2 : r 0 = c₂ := by
      have : r ∈ (L₂ : Set ℝ²) := hr₂
      rw [hc₂] at this; exact this
    apply SetLike.coe_injective
    rw [hc₁, hc₂, ← h1, ← h2]
  constructor
  · have hdisj : (Bv : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => S.filter (fun r => r ∈ L)) := by
      intro L₁ hL₁ L₂ hL₂ hne
      apply Finset.disjoint_left.mpr
      intro r hr₁ hr₂
      exact hne (huniq L₁ hL₁ L₂ hL₂ r (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2)
    have hcard3 : ∀ L ∈ Bv, 3 ≤ (S.filter (fun r => r ∈ L)).card := by
      intro L hL
      obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩ := hB L (Finset.mem_filter.mp hL).1
      have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun r => r ∈ L) := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with hr | hr | hr
        · rw [hr]; exact Finset.mem_filter.mpr ⟨hx, hLxy ▸ left_mem_affineSpan_pair ℝ x y⟩
        · rw [hr]; exact Finset.mem_filter.mpr ⟨hy, hLxy ▸ right_mem_affineSpan_pair ℝ x y⟩
        · rw [hr]; exact Finset.mem_filter.mpr ⟨hz, hzL⟩
      have h3 : ({x, y, z} : Finset ℝ²).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hzy.symm]
        · simp [hxy, hzx.symm]
      exact h3 ▸ Finset.card_le_card hsub
    have hsubS : Bv.biUnion (fun L => S.filter (fun r => r ∈ L)) ⊆ S := by
      intro r hr
      obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
      exact (Finset.mem_filter.mp hrL).1
    calc 3 * Bv.card = ∑ _L ∈ Bv, 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ Bv, (S.filter (fun r => r ∈ L)).card := Finset.sum_le_sum hcard3
      _ = (Bv.biUnion (fun L => S.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsubS
  · intro p _
    exact Finset.card_le_one.mpr (fun L₁ hL₁ L₂ hL₂ =>
      huniq L₁ (Finset.mem_filter.mp hL₁).1 L₂ (Finset.mem_filter.mp hL₂).1 p
        (Finset.mem_filter.mp hL₁).2 (Finset.mem_filter.mp hL₂).2)
