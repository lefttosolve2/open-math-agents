import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1`

Any vertical four-point line through `p` equals `{u : ℝ² | u 0 = p 0}`, so at most
one vertical four-point line can pass through `p`.
-/

namespace Erdos101R1H1R1H2R1H1R1H2R1H1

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

private lemma line_eq_of_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {x y : ℝ²} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    line[ℝ, x, y] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy

end Erdos101R1H1R1H2R1H1R1H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro S p A hA
  apply Finset.card_le_one.mpr
  intro L₁ hL₁ L₂ hL₂
  obtain ⟨hL₁A, x₁, _, y₁, _, hx₁, hy₁, hxy₁, h0₁⟩ := Finset.mem_filter.mp hL₁
  obtain ⟨hL₂A, x₂, _, y₂, _, hx₂, hy₂, hxy₂, h0₂⟩ := Finset.mem_filter.mp hL₂
  have heq₁ : (L₁ : Set ℝ²) = {u : ℝ² | u 0 = x₁ 0} := by
    rw [← Erdos101R1H1R1H2R1H1R1H2R1H1.line_eq_of_four (hA L₁ hL₁A).2 hx₁ hy₁ hxy₁]
    exact Erdos101R1H1R1H2R1H1R1H2R1H1.vertical_line_eq hxy₁ h0₁
  have heq₂ : (L₂ : Set ℝ²) = {u : ℝ² | u 0 = x₂ 0} := by
    rw [← Erdos101R1H1R1H2R1H1R1H2R1H1.line_eq_of_four (hA L₂ hL₂A).2 hx₂ hy₂ hxy₂]
    exact Erdos101R1H1R1H2R1H1R1H2R1H1.vertical_line_eq hxy₂ h0₂
  have hp₁ : p 0 = x₁ 0 := by
    have : p ∈ (L₁ : Set ℝ²) := (hA L₁ hL₁A).1
    rw [heq₁] at this; exact this
  have hp₂ : p 0 = x₂ 0 := by
    have : p ∈ (L₂ : Set ℝ²) := (hA L₂ hL₂A).1
    rw [heq₂] at this; exact this
  apply SetLike.coe_injective
  rw [heq₁, heq₂, ← hp₁, ← hp₂]
