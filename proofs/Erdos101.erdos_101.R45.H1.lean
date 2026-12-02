import OMAReductions.R_Erdos101_erdos_101_R45
import Mathlib

-- READY step Erdos101.erdos_101.R45.H1 | PR 125261 | by LB3 (claude-code, claude-opus-5-5)


open EuclideanGeometry
open scoped Classical

namespace LB3rc

noncomputable def cr (U V W : ℝ²) : ℝ := (V 0 - U 0) * (W 1 - U 1) - (V 1 - U 1) * (W 0 - U 0)

lemma lm (U V : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap U V r : ℝ²) i = U i + r * (V i - U i) := by
  simp [AffineMap.lineMap_apply]
  ring

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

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

lemma line_iff {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {U V : ℝ²} (hne : U ≠ V)
    (hU : U ∈ L) (hV : V ∈ L) {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hU' : a * U 0 + b * U 1 + c = 0) (hV' : a * V 0 + b * V 1 + c = 0) :
    ∀ X : ℝ², X ∈ L ↔ a * X 0 + b * X 1 + c = 0 := by
  intro X
  rw [← line_through hL hU hV hne]
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    rw [lm, lm]
    linear_combination (1 - s) * hU' + s * hV'
  · intro h
    apply mem_of_cr
    · by_contra hcon
      push Not at hcon
      apply hne
      ext i
      fin_cases i
      · simp only [Fin.zero_eta]; linarith [hcon.1]
      · simp only [Fin.mk_one]; linarith [hcon.2]
    · unfold cr
      rcases hab with ha | hb
      · apply mul_left_cancel₀ ha
        linear_combination (X 1 - U 1) * (hV' - hU') - (V 1 - U 1) * (h - hU')
      · apply mul_left_cancel₀ hb
        linear_combination (V 0 - U 0) * (h - hU') - (X 0 - U 0) * (hV' - hU')

lemma cramer (a1 b1 c1 a2 b2 c2 : ℝ) (hD : a1 * b2 - a2 * b1 ≠ 0) :
    ∃ x y : ℝ, a1 * x + b1 * y + c1 = 0 ∧ a2 * x + b2 * y + c2 = 0 ∧
      ∀ x' y' : ℝ, a1 * x' + b1 * y' + c1 = 0 → a2 * x' + b2 * y' + c2 = 0 →
        x' = x ∧ y' = y := by
  have hinv : (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1)⁻¹ = 1 := mul_inv_cancel₀ hD
  have e1 : a1 * ((-c1 * b2 + c2 * b1) / (a1 * b2 - a2 * b1)) +
      b1 * ((-a1 * c2 + a2 * c1) / (a1 * b2 - a2 * b1)) + c1 = 0 := by
    simp only [div_eq_mul_inv]
    linear_combination (-c1) * hinv
  have e2 : a2 * ((-c1 * b2 + c2 * b1) / (a1 * b2 - a2 * b1)) +
      b2 * ((-a1 * c2 + a2 * c1) / (a1 * b2 - a2 * b1)) + c2 = 0 := by
    simp only [div_eq_mul_inv]
    linear_combination (-c2) * hinv
  refine ⟨(-c1 * b2 + c2 * b1) / (a1 * b2 - a2 * b1),
    (-a1 * c2 + a2 * c1) / (a1 * b2 - a2 * b1), e1, e2, ?_⟩
  intro x' y' h1 h2
  constructor
  · apply mul_left_cancel₀ hD
    linear_combination b2 * (h1 - e1) - b1 * (h2 - e2)
  · apply mul_left_cancel₀ hD
    linear_combination a1 * (h2 - e2) - a2 * (h1 - e1)

end LB3rc

theorem LB3rc.solH1 : OMA.R_Erdos101_erdos_101_R45.H1 := by
  intro S B hB
  refine ⟨?_, ?_⟩
  · intro O P Q ρ t hP hQ
    rw [LB3rc.lm, LB3rc.lm]
    linear_combination (1 - t) * hP + t * hQ
  · intro O₁ O₂ O₃ ρ₁ ρ₂ ρ₃ hcr L₁₂ h₁₂ L₂₃ h₂₃ L₃₁ h₃₁ U₁₂ V₁₂ U₂₃ V₂₃ U₃₁ V₃₁
      hne12 hU12 hV12 e1 e2 hne23 hU23 hV23 e3 e4 hne31 hU31 hV31 e5 e6
    have hab12 : 2 * (O₂ 0 - O₁ 0) ≠ 0 ∨ 2 * (O₂ 1 - O₁ 1) ≠ 0 := by
      by_contra h
      push Not at h
      apply hcr
      have k1 : O₂ 0 - O₁ 0 = 0 := by linarith [h.1]
      have k2 : O₂ 1 - O₁ 1 = 0 := by linarith [h.2]
      linear_combination (O₃ 1 - O₁ 1) * k1 - (O₃ 0 - O₁ 0) * k2
    have hab23 : 2 * (O₃ 0 - O₂ 0) ≠ 0 ∨ 2 * (O₃ 1 - O₂ 1) ≠ 0 := by
      by_contra h
      push Not at h
      apply hcr
      have k1 : O₃ 0 - O₂ 0 = 0 := by linarith [h.1]
      have k2 : O₃ 1 - O₂ 1 = 0 := by linarith [h.2]
      linear_combination (O₂ 0 - O₁ 0) * k2 - (O₂ 1 - O₁ 1) * k1
    have hab31 : 2 * (O₁ 0 - O₃ 0) ≠ 0 ∨ 2 * (O₁ 1 - O₃ 1) ≠ 0 := by
      by_contra h
      push Not at h
      apply hcr
      have k1 : O₃ 0 - O₁ 0 = 0 := by linarith [h.1]
      have k2 : O₃ 1 - O₁ 1 = 0 := by linarith [h.2]
      linear_combination (O₂ 0 - O₁ 0) * k2 - (O₂ 1 - O₁ 1) * k1
    have i12 := LB3rc.line_iff (hB L₁₂ h₁₂) hne12 hU12 hV12
      (a := 2 * (O₂ 0 - O₁ 0)) (b := 2 * (O₂ 1 - O₁ 1))
      (c := O₁ 0 ^ 2 + O₁ 1 ^ 2 - O₂ 0 ^ 2 - O₂ 1 ^ 2 - ρ₁ + ρ₂) hab12
      (by linear_combination e1) (by linear_combination e2)
    have i23 := LB3rc.line_iff (hB L₂₃ h₂₃) hne23 hU23 hV23
      (a := 2 * (O₃ 0 - O₂ 0)) (b := 2 * (O₃ 1 - O₂ 1))
      (c := O₂ 0 ^ 2 + O₂ 1 ^ 2 - O₃ 0 ^ 2 - O₃ 1 ^ 2 - ρ₂ + ρ₃) hab23
      (by linear_combination e3) (by linear_combination e4)
    have i31 := LB3rc.line_iff (hB L₃₁ h₃₁) hne31 hU31 hV31
      (a := 2 * (O₁ 0 - O₃ 0)) (b := 2 * (O₁ 1 - O₃ 1))
      (c := O₃ 0 ^ 2 + O₃ 1 ^ 2 - O₁ 0 ^ 2 - O₁ 1 ^ 2 - ρ₃ + ρ₁) hab31
      (by linear_combination e5) (by linear_combination e6)
    have hD : (2 * (O₂ 0 - O₁ 0)) * (2 * (O₃ 1 - O₂ 1)) -
        (2 * (O₃ 0 - O₂ 0)) * (2 * (O₂ 1 - O₁ 1)) ≠ 0 := by
      intro h
      apply hcr
      linear_combination h / 4
    obtain ⟨x, y, hx1, hx2, huniq⟩ := LB3rc.cramer _ _ _ _ _ _ hD
    have hR0 : (!₂[x, y] : ℝ²) 0 = x := by simp
    have hR1 : (!₂[x, y] : ℝ²) 1 = y := by simp
    refine ⟨!₂[x, y], ?_, ?_, ?_, ?_⟩
    · rw [i12, hR0, hR1]; exact hx1
    · rw [i23, hR0, hR1]; exact hx2
    · rw [i31, hR0, hR1]; linear_combination -(hx1 + hx2)
    · intro R' h1 h2
      rw [i12] at h1
      rw [i23] at h2
      obtain ⟨q1, q2⟩ := huniq _ _ h1 h2
      ext i
      fin_cases i
      · simpa using q1
      · simpa using q2


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R45.H1 := LB3rc.solH1
