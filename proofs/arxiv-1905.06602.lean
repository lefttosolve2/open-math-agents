import OMAStatements.S_arxiv_1905_06602
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06602.main := by
  rintro xC xD yC yD ⟨hxC0, hxC1⟩ ⟨hxD0, hxD1⟩ ⟨hyC0, hyC1⟩ ⟨hyD0, hyD1⟩ p
  have hdpos : 0 < 1 - (xC - xD) * (yC - yD) := by
    nlinarith [mul_pos (by linarith : 0 < 1 - (xC - xD)) (by linarith : 0 < 1 + (yC - yD)),
      mul_pos (by linarith : 0 < 1 + (xC - xD)) (by linarith : 0 < 1 - (yC - yD))]
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - (xC - xD) * (yC - yD) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (xD + (xC - xD) * yD) / d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (yD + (yC - yD) * xD) / d := ⟨_, rfl⟩
  have hdp : 0 < d := hd ▸ hdpos
  have hd0 := hdp.ne'
  have hxd : x * d = xD + (xC - xD) * yD := by rw [hx]; field_simp
  have hyd : y * d = yD + (yC - yD) * xD := by rw [hy]; field_simp
  have Ex : x = xC * y + xD * (1 - y) :=
    mul_right_cancel₀ hd0 (by linear_combination hxd - (xC - xD) * hyd - xD * hd)
  have Ey : y = yC * x + yD * (1 - x) :=
    mul_right_cancel₀ hd0 (by linear_combination hyd - (yC - yD) * hxd - yD * hd)
  have heq : OMA.S_arxiv_1905_06602.equilibrium xC xD yC yD
      = ![x * y, x * (1 - y), (1 - x) * y, (1 - x) * (1 - y)] := by
    subst hx hy hd; rfl
  rw [heq]
  constructor
  · rintro ⟨-, hs, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [OMA.S_arxiv_1905_06602.transition, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
    rw [Fin.sum_univ_four] at hs
    have E1 : p 0 + p 1 = xC * (p 0 + p 2) + xD * (1 - (p 0 + p 2)) := by
      linear_combination -h0 - h1 + xD * hs
    have E2 : p 0 + p 2 = yC * (p 0 + p 1) + yD * (1 - (p 0 + p 1)) := by
      linear_combination -h0 - h2 + yD * hs
    have hA : p 0 + p 1 = x := mul_right_cancel₀ hd0
      (by linear_combination (E1 - Ex) + (xC - xD) * (E2 - Ey) + (p 0 + p 1 - x) * hd)
    have hB : p 0 + p 2 = y := by rw [E2, hA]; exact Ey.symm
    have e0 : p 0 = x * y := mul_right_cancel₀ hd0 (by
      linear_combination p 0 * hd - h0 + xD * yC * hA + xC * yD * hB - xD * yD * (hA + hB - hs)
        - (x * y * hd + y * Ex + (xC * y + xD * (1 - y)) * Ey))
    funext i
    fin_cases i
    · simpa using e0
    · simp; linear_combination hA - e0
    · simp; linear_combination hB - e0
    · simp; linear_combination hs - hA - hB + e0
  · rintro rfl
    have hx0 : 0 < x := by rw [hx]; exact div_pos (by nlinarith) hdp
    have hx1 : x < 1 := by rw [hx, div_lt_one hdp, hd]; nlinarith
    have hy0 : 0 < y := by rw [hy]; exact div_pos (by nlinarith) hdp
    have hy1 : y < 1 := by rw [hy, div_lt_one hdp, hd]; nlinarith
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> nlinarith
    · rw [Fin.sum_univ_four]; simp; ring
    · funext i
      fin_cases i <;>
        simp [OMA.S_arxiv_1905_06602.transition, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · linear_combination -(y * Ex) - (xC * y + xD * (1 - y)) * Ey
      · linear_combination -(1 - (yC * x + yD * (1 - x))) * Ex + x * Ey
      · linear_combination (yC * x + yD * (1 - x)) * Ex - (1 - x) * Ey
      · linear_combination (1 - (yC * x + yD * (1 - x))) * Ex + (1 - x) * Ey
