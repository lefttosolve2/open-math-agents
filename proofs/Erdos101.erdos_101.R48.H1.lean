import OMAReductions.R_Erdos101_erdos_101_R48
import Mathlib

-- READY step Erdos101.erdos_101.R48.H1 | PR 127507 | by LB3 (claude-code, claude-opus-5-5)


open EuclideanGeometry
open scoped Classical

namespace LB3eu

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

lemma alt {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {V X : ℝ²} (hne : X ≠ V)
    (hV : V ∈ L) (hX : X ∈ L) {p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0)
    (hperp : (X 0 - V 0) * p + (X 1 - V 1) * q = 0) :
    ∀ Y : ℝ², Y ∈ L ↔ (Y 0 - V 0) * p + (Y 1 - V 1) * q = 0 := by
  intro Y
  rw [line_iff hL hne.symm hV hX (c := -(V 0 * p + V 1 * q)) hpq
    (by ring) (by linear_combination hperp) Y]
  constructor <;> intro h <;> linear_combination h

end LB3eu

theorem LB3eu.solH1 : OMA.R_Erdos101_erdos_101_R48.H1 := by
  intro S B hB A B₀ C hΔ
  have hD : (2 * (B₀ 0 - A 0)) * (2 * (C 1 - A 1)) - (2 * (C 0 - A 0)) * (2 * (B₀ 1 - A 1)) ≠ 0 := by
    intro h; apply hΔ; linear_combination h / 4
  obtain ⟨x, y, hx1, hx2, _⟩ := LB3eu.cramer (2 * (B₀ 0 - A 0)) (2 * (B₀ 1 - A 1))
    (A 0 ^ 2 + A 1 ^ 2 - B₀ 0 ^ 2 - B₀ 1 ^ 2) (2 * (C 0 - A 0)) (2 * (C 1 - A 1))
    (A 0 ^ 2 + A 1 ^ 2 - C 0 ^ 2 - C 1 ^ 2) hD
  obtain ⟨O, hO0, hO1⟩ : ∃ O : ℝ², O 0 = x ∧ O 1 = y := ⟨!₂[x, y], by simp, by simp⟩
  obtain ⟨H, hH0, hH1⟩ : ∃ H : ℝ², H 0 = A 0 + B₀ 0 + C 0 - 2 * x ∧
      H 1 = A 1 + B₀ 1 + C 1 - 2 * y :=
    ⟨!₂[A 0 + B₀ 0 + C 0 - 2 * x, A 1 + B₀ 1 + C 1 - 2 * y], by simp, by simp⟩
  refine ⟨O, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hO0, hO1]; linear_combination -hx1
  · rw [hO0, hO1]; linear_combination -hx2
  · rw [LB3eu.lm, hO0, hH0]; ring
  · rw [LB3eu.lm, hO1, hH1]; ring
  · simp only [LB3eu.lm, hO0, hO1, hH0, hH1]; ring
  · simp only [LB3eu.lm, hO0, hO1, hH0, hH1]; linear_combination -hx1
  · simp only [LB3eu.lm, hO0, hO1, hH0, hH1]; linear_combination -hx2
  · intro L₁ h₁ L₂ h₂ L₃ h₃ X₁ X₂ X₃ hA1 hX1 hne1 hp1 hB2 hX2 hne2 hp2 hC3 hX3 hne3 hp3
    have hpq1 : C 0 - B₀ 0 ≠ 0 ∨ C 1 - B₀ 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hΔ
      have k0 : C 0 = B₀ 0 := by linarith [hcon.1]
      have k1 : C 1 = B₀ 1 := by linarith [hcon.2]
      rw [k0, k1]; ring
    have hpq2 : A 0 - C 0 ≠ 0 ∨ A 1 - C 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hΔ
      have k0 : A 0 = C 0 := by linarith [hcon.1]
      have k1 : A 1 = C 1 := by linarith [hcon.2]
      rw [k0, k1]; ring
    have hpq3 : B₀ 0 - A 0 ≠ 0 ∨ B₀ 1 - A 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hΔ
      have k0 : B₀ 0 = A 0 := by linarith [hcon.1]
      have k1 : B₀ 1 = A 1 := by linarith [hcon.2]
      rw [k0, k1]; ring
    have i1 := LB3eu.alt (hB L₁ h₁) hne1 hA1 hX1 hpq1 hp1
    have i2 := LB3eu.alt (hB L₂ h₂) hne2 hB2 hX2 hpq2 hp2
    have i3 := LB3eu.alt (hB L₃ h₃) hne3 hC3 hX3 hpq3 hp3
    have e1 := hx1
    have e2 := hx2
    have hm1 : H ∈ L₁ := by
      rw [i1, hH0, hH1]; linear_combination e1 - e2
    have hm2 : H ∈ L₂ := by
      rw [i2, hH0, hH1]; linear_combination e2
    have hm3 : H ∈ L₃ := by
      rw [i3, hH0, hH1]; linear_combination -e1
    refine ⟨hm1, hm2, hm3, ?_⟩
    intro H' h1 h2
    have hD2 : (C 0 - B₀ 0) * (A 1 - C 1) - (A 0 - C 0) * (C 1 - B₀ 1) ≠ 0 := by
      intro h; apply hΔ; linear_combination h
    obtain ⟨u, v, _, _, huniq⟩ := LB3eu.cramer (C 0 - B₀ 0) (C 1 - B₀ 1)
      (-(A 0 * (C 0 - B₀ 0) + A 1 * (C 1 - B₀ 1))) (A 0 - C 0) (A 1 - C 1)
      (-(B₀ 0 * (A 0 - C 0) + B₀ 1 * (A 1 - C 1))) hD2
    have g1 := (i1 H').mp h1
    have g2 := (i2 H').mp h2
    have f1 := (i1 H).mp hm1
    have f2 := (i2 H).mp hm2
    obtain ⟨q1, q2⟩ := huniq (H' 0) (H' 1) (by linear_combination g1) (by linear_combination g2)
    obtain ⟨r1, r2⟩ := huniq (H 0) (H 1) (by linear_combination f1) (by linear_combination f2)
    ext i
    fin_cases i
    · simp only [Fin.zero_eta]; rw [q1]; exact r1.symm
    · simp only [Fin.mk_one]; rw [q2]; exact r2.symm


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R48.H1 := LB3eu.solH1
