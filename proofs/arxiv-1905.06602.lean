import OMAStatements.S_arxiv_1905_06602
import Mathlib
open OMA.S_arxiv_1905_06602 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06602.main := by
  intro xC xD yC yD hxC hxD hyC hyD p
  obtain ⟨hxC0, hxC1⟩ := hxC
  obtain ⟨hxD0, hxD1⟩ := hxD
  obtain ⟨hyC0, hyC1⟩ := hyC
  obtain ⟨hyD0, hyD1⟩ := hyD
  set d := 1 - (xC - xD) * (yC - yD) with hd
  have hd0 : 0 < d := by
    have h1 : |xC - xD| < 1 := by rw [abs_lt]; constructor <;> linarith
    have h2 : |yC - yD| < 1 := by rw [abs_lt]; constructor <;> linarith
    have : |(xC - xD) * (yC - yD)| < 1 := by
      rw [abs_mul]
      calc |xC - xD| * |yC - yD| ≤ |xC - xD| * 1 :=
            mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
        _ < 1 := by linarith
    rw [hd]; linarith [le_abs_self ((xC - xD) * (yC - yD))]
  set x := (xD + (xC - xD) * yD) / d with hx
  set y := (yD + (yC - yD) * xD) / d with hy
  have hfx : xD + (xC - xD) * y = x := by
    rw [hx, hy]; field_simp; rw [hd]; ring
  have hfy : yD + (yC - yD) * x = y := by
    rw [hx, hy]; field_simp; rw [hd]; ring
  have hx0 : 0 < x := by
    rw [hx]; apply div_pos _ hd0; nlinarith
  have hx1 : x < 1 := by
    rw [hx, div_lt_one hd0, hd]; nlinarith
  have hy0 : 0 < y := by
    rw [hy]; apply div_pos _ hd0; nlinarith
  have hy1 : y < 1 := by
    rw [hy, div_lt_one hd0, hd]; nlinarith
  have heq : equilibrium xC xD yC yD = ![x * y, x * (1 - y), (1 - x) * y, (1 - x) * (1 - y)] := rfl
  have hTe : ∀ v : Fin 4 → ℝ, (transition xC xD yC yD).mulVec v =
      ![xC * yC * v 0 + xD * yC * v 1 + xC * yD * v 2 + xD * yD * v 3,
        xC * (1 - yC) * v 0 + xD * (1 - yC) * v 1 + xC * (1 - yD) * v 2 + xD * (1 - yD) * v 3,
        (1 - xC) * yC * v 0 + (1 - xD) * yC * v 1 + (1 - xC) * yD * v 2 + (1 - xD) * yD * v 3,
        (1 - xC) * (1 - yC) * v 0 + (1 - xD) * (1 - yC) * v 1 + (1 - xC) * (1 - yD) * v 2 +
          (1 - xD) * (1 - yD) * v 3] := by
    intro v
    ext i
    fin_cases i <;> simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  constructor
  · rintro ⟨_, hs, hT⟩
    rw [Fin.sum_univ_four] at hs
    rw [hTe] at hT
    have h0 := congrFun hT 0
    have h1 := congrFun hT 1
    have h2 := congrFun hT 2
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_succ] at h0 h1 h2
    have ha : p 0 + p 1 = xD + (xC - xD) * (p 0 + p 2) := by
      linear_combination (-1 : ℝ) * h0 + (-1 : ℝ) * h1 + xD * hs
    have hb : p 0 + p 2 = yD + (yC - yD) * (p 0 + p 1) := by
      linear_combination (-1 : ℝ) * h0 + (-1 : ℝ) * h2 + yD * hs
    have hax : (p 0 + p 1 - x) * d = 0 := by
      have e1 : x = xD + (xC - xD) * y := hfx.symm
      have e2 : y = yD + (yC - yD) * x := hfy.symm
      rw [hd]; linear_combination ha + (xC - xD) * hb - e1 - (xC - xD) * e2
    have ha' : p 0 + p 1 = x := by
      rcases mul_eq_zero.1 hax with h | h
      · linarith
      · linarith
    have hb' : p 0 + p 2 = y := by rw [hb, ha', hfy]
    have hp0 : (p 0 - x * y) * d = 0 := by
      rw [hd]
      linear_combination (-1 : ℝ) * h0 + (xD * yC - xD * yD) * ha' +
        (xC * yD - xD * yD) * hb' + xD * yD * hs -
        ((-((yC - yD) * x) - yD) * hfx - x * hfy)
    have hp0' : p 0 = x * y := by
      rcases mul_eq_zero.1 hp0 with h | h
      · linarith
      · linarith
    rw [heq]
    funext i
    fin_cases i
    · simp [hp0']
    · simp; linarith
    · simp; linarith
    · simp; linarith
  · intro hpe
    rw [hpe, heq]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> nlinarith
    · rw [Fin.sum_univ_four]; simp; ring
    · rw [hTe]
      funext i
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_succ]
        linear_combination (yC * x + yD * (1 - x)) * hfx + x * hfy
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_succ]
        linear_combination ((1 - yC) * x + (1 - yD) * (1 - x)) * hfx - x * hfy
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_succ]
        linear_combination (-(yC * x + yD * (1 - x))) * hfx + (1 - x) * hfy
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_succ]
        linear_combination (-((1 - yC) * x + (1 - yD) * (1 - x))) * hfx - (1 - x) * hfy
