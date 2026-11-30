import OMAReductions.R_Erdos101_erdos_101_R44
import Mathlib

-- READY step Erdos101.erdos_101.R44.H1 | PR 124649 | by LB3 (claude-code, claude-opus-5-5)

open EuclideanGeometry
open scoped Classical

namespace LB3c

noncomputable def cr (U V W : ℝ²) : ℝ := (V 0 - U 0) * (W 1 - U 1) - (V 1 - U 1) * (W 0 - U 0)

lemma lm (U V : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap U V r : ℝ²) i = U i + r * (V i - U i) := by
  simp [AffineMap.lineMap_apply]
  ring

lemma cr_coll {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q r : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hr : r ∈ L) : cr p q r = 0 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  simp only [cr, lm]
  ring

lemma mem_of_cr {U V P : ℝ²} 
    (hd : V 0 - U 0 ≠ 0 ∨ V 1 - U 1 ≠ 0) (hc : cr U V P = 0) : P ∈ line[ℝ, U, V] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  unfold cr at hc
  rcases hd with h0 | h1
  · refine ⟨(P 0 - U 0) / (V 0 - U 0), ?_⟩
    ext i
    revert i
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [lm]; field_simp; ring
    · simp only [lm]; field_simp; linarith
  · refine ⟨(P 1 - U 1) / (V 1 - U 1), ?_⟩
    ext i
    revert i
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [lm]; field_simp; linarith
    · simp only [lm]; field_simp; ring

lemma hd_of_cr {U V W : ℝ²} (h : cr U V W ≠ 0) : V 0 - U 0 ≠ 0 ∨ V 1 - U 1 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  unfold cr
  rw [hcon.1, hcon.2]
  ring

lemma ceva_part {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (A B₀ C P : ℝ²) (hΔ : cr A B₀ C ≠ 0)
    (hP1 : P ∉ line[ℝ, A, B₀]) (hP2 : P ∉ line[ℝ, B₀, C]) (hP3 : P ∉ line[ℝ, C, A])
    (L₁ : AffineSubspace ℝ ℝ²) (h₁ : L₁ ∈ B) (L₂ : AffineSubspace ℝ ℝ²) (h₂ : L₂ ∈ B)
    (L₃ : AffineSubspace ℝ ℝ²) (h₃ : L₃ ∈ B) (r₁ r₂ r₃ : ℝ)
    (hA1 : A ∈ L₁) (hP1' : P ∈ L₁) (hD : AffineMap.lineMap B₀ C r₁ ∈ L₁)
    (hB2 : B₀ ∈ L₂) (hP2' : P ∈ L₂) (hE : AffineMap.lineMap C A r₂ ∈ L₂)
    (hC3 : C ∈ L₃) (hP3' : P ∈ L₃) (hF : AffineMap.lineMap A B₀ r₃ ∈ L₃) :
    r₁ * r₂ * r₃ = (1 - r₁) * (1 - r₂) * (1 - r₃) ∧
      r₂ * cr A B₀ P = (1 - r₂) * cr B₀ C P ∧ r₃ * cr B₀ C P = (1 - r₃) * cr C A P ∧
      cr A B₀ P ≠ 0 ∧ cr B₀ C P ≠ 0 := by
  have hc : cr A B₀ P ≠ 0 := fun h => hP1 (mem_of_cr (hd_of_cr hΔ) h)
  have ha : cr B₀ C P ≠ 0 := by
    intro h
    refine hP2 (mem_of_cr ?_ h)
    apply hd_of_cr (W := A)
    intro h'; apply hΔ; unfold cr at h' ⊢; linarith
  have hb : cr C A P ≠ 0 := by
    intro h
    refine hP3 (mem_of_cr ?_ h)
    apply hd_of_cr (W := B₀)
    intro h'; apply hΔ; unfold cr at h' ⊢; linarith
  have e1 := cr_coll (hB L₁ h₁) hA1 hP1' hD
  have e2 := cr_coll (hB L₂ h₂) hB2 hP2' hE
  have e3 := cr_coll (hB L₃ h₃) hC3 hP3' hF
  have X1 : r₁ * cr C A P = (1 - r₁) * cr A B₀ P := by
    simp only [cr, lm] at e1 ⊢
    linear_combination e1
  have X2 : r₂ * cr A B₀ P = (1 - r₂) * cr B₀ C P := by
    simp only [cr, lm] at e2 ⊢
    linear_combination e2
  have X3 : r₃ * cr B₀ C P = (1 - r₃) * cr C A P := by
    simp only [cr, lm] at e3 ⊢
    linear_combination e3
  refine ⟨?_, X2, X3, hc, ha⟩
  have key : (cr B₀ C P * cr C A P * cr A B₀ P) *
      (r₁ * r₂ * r₃ - (1 - r₁) * (1 - r₂) * (1 - r₃)) = 0 := by
    linear_combination (r₂ * cr A B₀ P * r₃ * cr B₀ C P) * X1 +
      ((1 - r₁) * cr A B₀ P * r₃ * cr B₀ C P) * X2 +
      ((1 - r₁) * cr A B₀ P * (1 - r₂) * cr B₀ C P) * X3
  have hne : cr B₀ C P * cr C A P * cr A B₀ P ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have := (mul_eq_zero.mp key).resolve_left hne
  linarith


lemma harm_part {P : ℝ²} (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (A B₀ C : ℝ²) (hΔ : cr A B₀ C ≠ 0) (r₁ r₂ r₃ : ℝ)
    (hceva : r₁ * r₂ * r₃ = (1 - r₁) * (1 - r₂) * (1 - r₃))
    (X2 : r₂ * cr A B₀ P = (1 - r₂) * cr B₀ C P) (X3 : r₃ * cr B₀ C P = (1 - r₃) * cr C A P)
    (hc : cr A B₀ P ≠ 0) (ha : cr B₀ C P ≠ 0)
    (L₄ : AffineSubspace ℝ ℝ²) (h₄ : L₄ ∈ B) (r₄ : ℝ)
    (hE : AffineMap.lineMap C A r₂ ∈ L₄) (hF : AffineMap.lineMap A B₀ r₃ ∈ L₄)
    (hG : AffineMap.lineMap B₀ C r₄ ∈ L₄) : r₁ + r₄ = 2 * r₁ * r₄ := by
  have e4 := cr_coll (hB L₄ h₄) hE hF hG
  have k : cr (AffineMap.lineMap C A r₂) (AffineMap.lineMap A B₀ r₃) (AffineMap.lineMap B₀ C r₄)
      = cr A B₀ C * ((1 - r₄) * ((1 - r₂) * (1 - r₃)) + r₄ * (r₂ * r₃)) := by
    simp only [cr, lm]; ring
  rw [k] at e4
  have e5 := (mul_eq_zero.mp e4).resolve_left hΔ
  have hr2 : (1 - r₂) ≠ 0 := by
    intro h
    have : r₂ = 1 := by linarith
    rw [this] at X2
    apply hc; linarith
  have hr3 : (1 - r₃) ≠ 0 := by
    intro h
    have : r₃ = 1 := by linarith
    rw [this] at X3
    apply ha; linarith
  have key : ((1 - r₂) * (1 - r₃)) * (r₁ + r₄ - 2 * r₁ * r₄) = 0 := by
    linear_combination r₁ * e5 - r₄ * hceva
  have := (mul_eq_zero.mp key).resolve_left (mul_ne_zero hr2 hr3)
  linarith


end LB3c

theorem LB3c.solH1 : OMA.R_Erdos101_erdos_101_R44.H1 := by
  intro S B hB A B₀ C P hΔ hP1 hP2 hP3 L₁ h₁ L₂ h₂ L₃ h₃ r₁ r₂ r₃ hA1 hP1' hD hB2 hP2' hE hC3 hP3' hF
  have hΔ' : LB3c.cr A B₀ C ≠ 0 := hΔ
  obtain ⟨hceva, X2, X3, hc, ha⟩ := LB3c.ceva_part hB A B₀ C P hΔ' hP1 hP2 hP3 L₁ h₁ L₂ h₂ L₃ h₃
    r₁ r₂ r₃ hA1 hP1' hD hB2 hP2' hE hC3 hP3' hF
  refine ⟨hceva, ?_⟩
  intro L₄ h₄ r₄ hE4 hF4 hG4
  exact LB3c.harm_part S B hB A B₀ C hΔ' r₁ r₂ r₃ hceva X2 X3 hc ha L₄ h₄ r₄ hE4 hF4 hG4


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R44.H1 := LB3c.solH1
