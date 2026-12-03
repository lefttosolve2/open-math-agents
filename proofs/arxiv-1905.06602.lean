import OMAStatements.S_arxiv_1905_06602
import Mathlib

namespace OMA.PEquil

open OMA.S_arxiv_1905_06602

lemma d_pos {xC xD yC yD : ℝ} (hxC : xC ∈ Set.Ioo (0 : ℝ) 1) (hxD : xD ∈ Set.Ioo (0 : ℝ) 1)
    (hyC : yC ∈ Set.Ioo (0 : ℝ) 1) (hyD : yD ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - (xC - xD) * (yC - yD) := by
  obtain ⟨a1, a2⟩ := hxC
  obtain ⟨b1, b2⟩ := hxD
  obtain ⟨c1, c2⟩ := hyC
  obtain ⟨e1, e2⟩ := hyD
  have h1 : |xC - xD| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h2 : |yC - yD| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h3 : |(xC - xD) * (yC - yD)| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (xC - xD), abs_nonneg (yC - yD)]
  have := (abs_lt.mp h3).2
  linarith

lemma mulVec_eq (xC xD yC yD : ℝ) (p : Fin 4 → ℝ) :
    (transition xC xD yC yD).mulVec p =
      ![xC * yC * p 0 + xD * yC * p 1 + xC * yD * p 2 + xD * yD * p 3,
        xC * (1 - yC) * p 0 + xD * (1 - yC) * p 1 + xC * (1 - yD) * p 2 + xD * (1 - yD) * p 3,
        (1 - xC) * yC * p 0 + (1 - xD) * yC * p 1 + (1 - xC) * yD * p 2 + (1 - xD) * yD * p 3,
        (1 - xC) * (1 - yC) * p 0 + (1 - xD) * (1 - yC) * p 1 + (1 - xC) * (1 - yD) * p 2
          + (1 - xD) * (1 - yD) * p 3] := by
  funext i
  fin_cases i <;> simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma gen (xC xD yC yD x y : ℝ) (hd : 1 - (xC - xD) * (yC - yD) ≠ 0)
    (hx : xC * y + xD * (1 - y) = x) (hy : yC * x + yD * (1 - x) = y)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (p : Fin 4 → ℝ) :
    ((∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (transition xC xD yC yD).mulVec p = p) ↔
      p = ![x * y, x * (1 - y), (1 - x) * y, (1 - x) * (1 - y)] := by
  rw [mulVec_eq]
  constructor
  · rintro ⟨-, hs, hT⟩
    have r0 : xC * yC * p 0 + xD * yC * p 1 + xC * yD * p 2 + xD * yD * p 3 = p 0 :=
      congrFun hT 0
    have r1 : xC * (1 - yC) * p 0 + xD * (1 - yC) * p 1 + xC * (1 - yD) * p 2
        + xD * (1 - yD) * p 3 = p 1 := congrFun hT 1
    have r2 : (1 - xC) * yC * p 0 + (1 - xD) * yC * p 1 + (1 - xC) * yD * p 2
        + (1 - xD) * yD * p 3 = p 2 := congrFun hT 2
    simp only [Fin.sum_univ_four] at hs
    have E1 : p 0 + p 1 = xD + (xC - xD) * (p 0 + p 2) := by
      linear_combination -r0 - r1 + xD * hs
    have E2 : p 0 + p 2 = yD + (yC - yD) * (p 0 + p 1) := by
      linear_combination -r0 - r2 + yD * hs
    have hX : p 0 + p 1 = x := by
      have h : (1 - (xC - xD) * (yC - yD)) * (p 0 + p 1 - x) = 0 := by
        linear_combination E1 + hx + (xC - xD) * (E2 + hy)
      have := (mul_eq_zero.mp h).resolve_left hd
      linarith
    have hY : p 0 + p 2 = y := by
      have h : (1 - (xC - xD) * (yC - yD)) * (p 0 + p 2 - y) = 0 := by
        linear_combination E2 + hy + (yC - yD) * (E1 + hx)
      have := (mul_eq_zero.mp h).resolve_left hd
      linarith
    have ha : p 0 = x * y := by
      have h : (1 - (xC - xD) * (yC - yD)) * (p 0 - x * y) = 0 := by
        linear_combination -r0 + xD * yD * hs + (yC * x + yD * (1 - x)) * hx + x * hy
          + (xD * yC - xD * yD) * hX + (xC * yD - xD * yD) * hY
      have := (mul_eq_zero.mp h).resolve_left hd
      linarith
    funext i
    fin_cases i
    · show p 0 = x * y
      exact ha
    · show p 1 = x * (1 - y)
      linear_combination hX - ha
    · show p 2 = (1 - x) * y
      linear_combination hY - ha
    · show p 3 = (1 - x) * (1 - y)
      linear_combination hs - hX - hY + ha
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · have h1x : 0 ≤ 1 - x := by linarith
      have h1y : 0 ≤ 1 - y := by linarith
      intro i
      fin_cases i
      · exact mul_nonneg hx0 hy0
      · exact mul_nonneg hx0 h1y
      · exact mul_nonneg h1x hy0
      · exact mul_nonneg h1x h1y
    · rw [Fin.sum_univ_four]
      show x * y + x * (1 - y) + (1 - x) * y + (1 - x) * (1 - y) = 1
      ring
    · funext i
      fin_cases i
      · show xC * yC * (x * y) + xD * yC * (x * (1 - y)) + xC * yD * ((1 - x) * y)
          + xD * yD * ((1 - x) * (1 - y)) = x * y
        linear_combination (yC * x + yD * (1 - x)) * hx + x * hy
      · show xC * (1 - yC) * (x * y) + xD * (1 - yC) * (x * (1 - y))
          + xC * (1 - yD) * ((1 - x) * y) + xD * (1 - yD) * ((1 - x) * (1 - y)) = x * (1 - y)
        linear_combination (1 - (yC * x + yD * (1 - x))) * hx - x * hy
      · show (1 - xC) * yC * (x * y) + (1 - xD) * yC * (x * (1 - y))
          + (1 - xC) * yD * ((1 - x) * y) + (1 - xD) * yD * ((1 - x) * (1 - y)) = (1 - x) * y
        linear_combination -(yC * x + yD * (1 - x)) * hx + (1 - x) * hy
      · show (1 - xC) * (1 - yC) * (x * y) + (1 - xD) * (1 - yC) * (x * (1 - y))
          + (1 - xC) * (1 - yD) * ((1 - x) * y) + (1 - xD) * (1 - yD) * ((1 - x) * (1 - y))
          = (1 - x) * (1 - y)
        linear_combination -(1 - (yC * x + yD * (1 - x))) * hx - (1 - x) * hy

end OMA.PEquil

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06602.main := by
  intro xC xD yC yD hxC hxD hyC hyD p
  have hd := OMA.PEquil.d_pos hxC hxD hyC hyD
  have hd' := hd.ne'
  obtain ⟨a1, a2⟩ := hxC
  obtain ⟨b1, b2⟩ := hxD
  obtain ⟨c1, c2⟩ := hyC
  obtain ⟨e1, e2⟩ := hyD
  have hx : xC * ((yD + (yC - yD) * xD) / (1 - (xC - xD) * (yC - yD)))
      + xD * (1 - (yD + (yC - yD) * xD) / (1 - (xC - xD) * (yC - yD)))
      = (xD + (xC - xD) * yD) / (1 - (xC - xD) * (yC - yD)) := by
    generalize hdd : 1 - (xC - xD) * (yC - yD) = d at hd' ⊢
    field_simp
    rw [← hdd]
    ring
  have hy : yC * ((xD + (xC - xD) * yD) / (1 - (xC - xD) * (yC - yD)))
      + yD * (1 - (xD + (xC - xD) * yD) / (1 - (xC - xD) * (yC - yD)))
      = (yD + (yC - yD) * xD) / (1 - (xC - xD) * (yC - yD)) := by
    generalize hdd : 1 - (xC - xD) * (yC - yD) = d at hd' ⊢
    field_simp
    rw [← hdd]
    ring
  have hx0 : 0 ≤ (xD + (xC - xD) * yD) / (1 - (xC - xD) * (yC - yD)) := by
    apply div_nonneg _ hd.le
    nlinarith [mul_pos b1 (sub_pos.mpr e2), mul_pos a1 e1]
  have hx1 : (xD + (xC - xD) * yD) / (1 - (xC - xD) * (yC - yD)) ≤ 1 := by
    rw [div_le_one hd]
    nlinarith [mul_pos (sub_pos.mpr b2) (sub_pos.mpr c2), mul_pos c1 (sub_pos.mpr a2)]
  have hy0 : 0 ≤ (yD + (yC - yD) * xD) / (1 - (xC - xD) * (yC - yD)) := by
    apply div_nonneg _ hd.le
    nlinarith [mul_pos e1 (sub_pos.mpr b2), mul_pos c1 b1]
  have hy1 : (yD + (yC - yD) * xD) / (1 - (xC - xD) * (yC - yD)) ≤ 1 := by
    rw [div_le_one hd]
    nlinarith [mul_pos (sub_pos.mpr e2) (sub_pos.mpr a2), mul_pos a1 (sub_pos.mpr c2)]
  exact OMA.PEquil.gen xC xD yC yD _ _ hd' hx hy hx0 hx1 hy0 hy1 p
