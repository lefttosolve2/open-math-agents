import OMAStatements.S_mo_221751
import Mathlib

open Matrix in
theorem OMA.sp234_mat (a b : ℝ) :
    OMA.S_mo_221751.S + OMA.S_mo_221751.perturbation a b = !![1 + a, 1; 1, 1 + b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_221751.S, OMA.S_mo_221751.perturbation, add_comm]

open Matrix in
theorem OMA.sp234_res (a b : ℝ) (hD : a + b + a * b ≠ 0) :
    OMA.S_mo_221751.residual a b =
      !![1 - b / (a + b + a * b), -a / (a + b + a * b);
        -b / (a + b + a * b), 1 - a / (a + b + a * b)] := by
  have hdet : (!![1 + a, 1; 1, 1 + b] : Matrix (Fin 2) (Fin 2) ℝ).det = a + b + a * b := by
    rw [Matrix.det_fin_two_of]; ring
  rw [OMA.S_mo_221751.residual, OMA.sp234_mat, Matrix.inv_def, hdet, Ring.inverse_eq_inv',
    Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_221751.S, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

open Matrix in
theorem OMA.sp234_quad (a b s u : ℝ) :
    star ![s, u] ⬝ᵥ ((!![1 + a, 1; 1, 1 + b] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![s, u]) =
      (1 + a) * s ^ 2 + 2 * s * u + (1 + b) * u ^ 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_221751.main := by
  constructor
  · rintro a b ⟨ha, hb, hpd⟩
    rw [OMA.sp234_mat] at hpd
    have h1 := hpd.dotProduct_mulVec_pos (x := ![1, 0]) (by
      intro h; have := congrFun h 0; simp at this)
    have h2 := hpd.dotProduct_mulVec_pos (x := ![-1, 1 + a]) (by
      intro h; have := congrFun h 0; simp at this)
    rw [OMA.sp234_quad] at h1 h2
    have hA : 0 < 1 + a := by nlinarith
    have hD : 0 < a + b + a * b := by
      have : (1 + a) * (a + b + a * b) > 0 := by nlinarith
      exact pos_of_mul_pos_right this hA.le
    rw [OMA.sp234_res a b hD.ne', OMA.S_mo_221751.entryNorm]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    by_contra hcon
    push_neg at hcon
    simp only [max_le_iff] at hcon
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hcon
    set D := a + b + a * b with hDdef
    have k1 := (abs_le.1 e1)
    have k2 := (abs_le.1 e2)
    have k3 := (abs_le.1 e3)
    have k4 := (abs_le.1 e4)
    rw [sub_div' hD.ne', le_div_iff₀ hD, div_le_iff₀ hD] at k1 k4
    rw [le_div_iff₀ hD, div_le_iff₀ hD] at k2 k3
    have hb2 : b = D / 2 := by linarith [k1.2, k3.1, k3.2, k1.1]
    have ha2 : a = D / 2 := by linarith [k4.2, k2.1, k2.2, k4.1]
    have : a * b = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact ha h
    · exact hb h
  · intro ε hε
    refine ⟨ε, ε, ⟨hε.ne', hε.ne', ?_⟩, ?_⟩
    · rw [OMA.sp234_mat]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
      · ext i j
        fin_cases i <;> fin_cases j <;> simp
      · intro x hx
        have hx' : x = ![x 0, x 1] := by
          ext i; fin_cases i <;> rfl
        rw [hx', OMA.sp234_quad]
        have : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra h
          push_neg at h
          apply hx; ext i; fin_cases i <;> simp [h.1, h.2]
        rcases this with h | h
        · have := pow_pos (abs_pos.2 h) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
        · have := pow_pos (abs_pos.2 h) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
    · have hD : 0 < ε + ε + ε * ε := by positivity
      rw [OMA.sp234_res ε ε hD.ne', OMA.S_mo_221751.entryNorm]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
      have e1 : 1 - ε / (ε + ε + ε * ε) = (1 + ε) / (2 + ε) := by
        field_simp; ring
      have e2 : -ε / (ε + ε + ε * ε) = -(1 / (2 + ε)) := by
        field_simp; ring
      rw [e1, e2, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have f1 : (1 + ε) / (2 + ε) < 1 / 2 + ε := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      have f2 : 1 / (2 + ε) < 1 / 2 + ε := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      simp only [max_lt_iff]
      exact ⟨⟨f1, f2⟩, f2, f1⟩
