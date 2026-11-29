import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3
import Mathlib

namespace E101W46192
open EuclideanGeometry

lemma line_eq_of_mem_pair {u v x p : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) (hxp : x ≠ p)
    (hx : x ∈ line[ℝ, u, v]) (hp : p ∈ line[ℝ, u, v]) :
    line[ℝ, x, p] = line[ℝ, u, v] := by
  have h1 : Module.finrank ℝ (line[ℝ, u, v]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr huv)
  have h2 : Module.finrank ℝ (line[ℝ, x, p]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxp)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ x p) hx).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hx hp)
  · exact h2.trans h1.symm

end E101W46192

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H1 := by
  classical
  open EuclideanGeometry in
  intro B p a b c₁ d hpB haB hbB hcB hdB hab hcd hline hpab hpcd
  have h_no_common : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ B →
      x ∈ line[ℝ, a, b] → x ∈ line[ℝ, c₁, d] → False := by
    intro x hxB hx1 hx2
    have hxp : x ≠ p := fun heq => hpB (heq ▸ hxB)
    have hl1 := E101W46192.line_eq_of_mem_pair hab hxp hx1 hpab
    have hl2 := E101W46192.line_eq_of_mem_pair hcd hxp hx2 hpcd
    exact hline (hl1.symm.trans hl2)
  have hac : a ≠ c₁ := fun h => h_no_common a haB (left_mem_affineSpan_pair ℝ a b)
    (h ▸ left_mem_affineSpan_pair ℝ c₁ d)
  have had : a ≠ d := fun h => h_no_common a haB (left_mem_affineSpan_pair ℝ a b)
    (h ▸ right_mem_affineSpan_pair ℝ c₁ d)
  have hbc : b ≠ c₁ := fun h => h_no_common b hbB (right_mem_affineSpan_pair ℝ a b)
    (h ▸ left_mem_affineSpan_pair ℝ c₁ d)
  have hbd : b ≠ d := fun h => h_no_common b hbB (right_mem_affineSpan_pair ℝ a b)
    (h ▸ right_mem_affineSpan_pair ℝ c₁ d)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]),
      Finset.card_singleton]
