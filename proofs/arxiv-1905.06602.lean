import OMAStatements.S_arxiv_1905_06602
import Mathlib

/-!
With u = xC - xD, v = yC - yD and d = 1 - u * v > 0, the closed forms x, y satisfy the
fixed-point identities x = xD + u * y and y = yD + v * x, and lie in [0, 1]. Each coordinate
of the transition applied to the product vector factors as a product of (xD + u * y) or its
complement with (yD + v * x) or its complement, so the product vector is stationary.
Conversely, the marginals X = p 0 + p 1 and Y = p 0 + p 2 of a stationary probability vector
satisfy the same linear system, hence equal x and y, and the coordinate-0 equation then
forces p 0 = x * y, which determines the other coordinates.
-/

open OMA.S_arxiv_1905_06602 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06602.main := by
  intro xC xD yC yD hxC hxD hyC hyD p
  obtain ⟨hxC0, hxC1⟩ := hxC
  obtain ⟨hxD0, hxD1⟩ := hxD
  obtain ⟨hyC0, hyC1⟩ := hyC
  obtain ⟨hyD0, hyD1⟩ := hyD
  have h1 : 0 < (1 - (xC - xD)) * (1 + (yC - yD)) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < (1 + (xC - xD)) * (1 - (yC - yD)) := mul_pos (by linarith) (by linarith)
  have hd : 0 < 1 - (xC - xD) * (yC - yD) := by nlinarith
  have hdne : 1 - (xC - xD) * (yC - yD) ≠ 0 := hd.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (xD + (xC - xD) * yD) / (1 - (xC - xD) * (yC - yD)) :=
    ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (yD + (yC - yD) * xD) / (1 - (xC - xD) * (yC - yD)) :=
    ⟨_, rfl⟩
  have heq : equilibrium xC xD yC yD = ![x * y, x * (1 - y), (1 - x) * y, (1 - x) * (1 - y)] := by
    rw [hx, hy]
    rfl
  have hxd : x * (1 - (xC - xD) * (yC - yD)) = xD + (xC - xD) * yD := by
    rw [hx, div_mul_cancel₀ _ hdne]
  have hyd : y * (1 - (xC - xD) * (yC - yD)) = yD + (yC - yD) * xD := by
    rw [hy, div_mul_cancel₀ _ hdne]
  have hxfix : x = xD + (xC - xD) * y := by
    apply mul_right_cancel₀ hdne
    linear_combination hxd - (xC - xD) * hyd
  have hyfix : y = yD + (yC - yD) * x := by
    apply mul_right_cancel₀ hdne
    linear_combination hyd - (yC - yD) * hxd
  have hx0 : 0 ≤ x := by
    rw [hx]
    apply div_nonneg _ hd.le
    nlinarith [mul_pos hxC0 hyD0, mul_pos hxD0 (sub_pos.2 hyD1)]
  have hx1 : 0 ≤ 1 - x := by
    rw [sub_nonneg, hx, div_le_one hd]
    nlinarith [mul_pos (sub_pos.2 hxD1) (sub_pos.2 hyC1), mul_pos (sub_pos.2 hxC1) hyC0]
  have hy0 : 0 ≤ y := by
    rw [hy]
    apply div_nonneg _ hd.le
    nlinarith [mul_pos hyC0 hxD0, mul_pos hyD0 (sub_pos.2 hxD1)]
  have hy1 : 0 ≤ 1 - y := by
    rw [sub_nonneg, hy, div_le_one hd]
    nlinarith [mul_pos (sub_pos.2 hyD1) (sub_pos.2 hxC1), mul_pos (sub_pos.2 hyC1) hxC0]
  have hmv : ∀ q : Fin 4 → ℝ, (transition xC xD yC yD).mulVec q =
      ![xC * yC * q 0 + xD * yC * q 1 + xC * yD * q 2 + xD * yD * q 3,
        xC * (1 - yC) * q 0 + xD * (1 - yC) * q 1 + xC * (1 - yD) * q 2 + xD * (1 - yD) * q 3,
        (1 - xC) * yC * q 0 + (1 - xD) * yC * q 1 + (1 - xC) * yD * q 2 + (1 - xD) * yD * q 3,
        (1 - xC) * (1 - yC) * q 0 + (1 - xD) * (1 - yC) * q 1 + (1 - xC) * (1 - yD) * q 2 +
          (1 - xD) * (1 - yD) * q 3] := by
    intro q
    ext i
    fin_cases i <;> simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  constructor
  · rintro ⟨-, hsum, hstat⟩
    rw [Fin.sum_univ_four] at hsum
    rw [hmv] at hstat
    have e0 : xC * yC * p 0 + xD * yC * p 1 + xC * yD * p 2 + xD * yD * p 3 = p 0 :=
      congrFun hstat 0
    have e1 : xC * (1 - yC) * p 0 + xD * (1 - yC) * p 1 + xC * (1 - yD) * p 2 +
        xD * (1 - yD) * p 3 = p 1 := congrFun hstat 1
    have e2 : (1 - xC) * yC * p 0 + (1 - xD) * yC * p 1 + (1 - xC) * yD * p 2 +
        (1 - xD) * yD * p 3 = p 2 := congrFun hstat 2
    have hX : p 0 + p 1 = xD + (xC - xD) * (p 0 + p 2) := by
      linear_combination -(e0 + e1) + xD * hsum
    have hY : p 0 + p 2 = yD + (yC - yD) * (p 0 + p 1) := by
      linear_combination -(e0 + e2) + yD * hsum
    have hXx : p 0 + p 1 = x := by
      rw [hx, eq_div_iff hdne]
      linear_combination hX + (xC - xD) * hY
    have hYy : p 0 + p 2 = y := by
      rw [hy, eq_div_iff hdne]
      linear_combination hY + (yC - yD) * hX
    have hp0 : p 0 = x * y := by
      apply mul_right_cancel₀ hdne
      linear_combination -e0 + xD * yC * hXx + xC * yD * hYy +
        xD * yD * (hsum - hXx - hYy) + (-(yD + (yC - yD) * x)) * hxfix - x * hyfix
    rw [heq]
    funext i
    fin_cases i
    · show p 0 = x * y
      exact hp0
    · show p 1 = x * (1 - y)
      linear_combination hXx - hp0
    · show p 2 = (1 - x) * y
      linear_combination hYy - hp0
    · show p 3 = (1 - x) * (1 - y)
      linear_combination hsum - hXx - hYy + hp0
  · intro hp
    rw [hp, heq]
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · exact mul_nonneg hx0 hy0
      · exact mul_nonneg hx0 hy1
      · exact mul_nonneg hx1 hy0
      · exact mul_nonneg hx1 hy1
    · rw [Fin.sum_univ_four]
      show x * y + x * (1 - y) + (1 - x) * y + (1 - x) * (1 - y) = 1
      ring
    · rw [hmv]
      funext i
      fin_cases i
      · show xC * yC * (x * y) + xD * yC * (x * (1 - y)) + xC * yD * ((1 - x) * y) +
            xD * yD * ((1 - x) * (1 - y)) = x * y
        linear_combination (-(yD + (yC - yD) * x)) * hxfix - x * hyfix
      · show xC * (1 - yC) * (x * y) + xD * (1 - yC) * (x * (1 - y)) +
            xC * (1 - yD) * ((1 - x) * y) + xD * (1 - yD) * ((1 - x) * (1 - y)) = x * (1 - y)
        linear_combination (-(1 - (yD + (yC - yD) * x))) * hxfix + x * hyfix
      · show (1 - xC) * yC * (x * y) + (1 - xD) * yC * (x * (1 - y)) +
            (1 - xC) * yD * ((1 - x) * y) + (1 - xD) * yD * ((1 - x) * (1 - y)) = (1 - x) * y
        linear_combination (yD + (yC - yD) * x) * hxfix - (1 - x) * hyfix
      · show (1 - xC) * (1 - yC) * (x * y) + (1 - xD) * (1 - yC) * (x * (1 - y)) +
            (1 - xC) * (1 - yD) * ((1 - x) * y) + (1 - xD) * (1 - yD) * ((1 - x) * (1 - y)) =
            (1 - x) * (1 - y)
        linear_combination (1 - (yD + (yC - yD) * x)) * hxfix + (1 - x) * hyfix
