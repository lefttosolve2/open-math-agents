import OMAStatements.S_mo_221751
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_221751.main := by
  have hM : ∀ a b : ℝ, OMA.S_mo_221751.S + OMA.S_mo_221751.perturbation a b = !![1+a, 1; 1, 1+b] := by
    intro a b; ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_221751.S, OMA.S_mo_221751.perturbation]
  have hres : ∀ a b : ℝ, a + b + a*b ≠ 0 → OMA.S_mo_221751.residual a b =
      !![1 - b/(a+b+a*b), -a/(a+b+a*b); -b/(a+b+a*b), 1 - a/(a+b+a*b)] := by
    intro a b hD
    have hd : (1+a)*(1+b) - 1*1 ≠ 0 := by intro h; apply hD; linarith
    rw [OMA.S_mo_221751.residual, hM, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two_of,
      Ring.inverse_eq_inv']
    have e : (1+a)*(1+b) - 1*1 = a+b+a*b := by ring
    rw [e]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_221751.S, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring_nf
  refine ⟨?_, ?_⟩
  · rintro a b ⟨ha, hb, hP⟩
    have hdet := hP.det_pos
    rw [hM, Matrix.det_fin_two_of] at hdet
    have hD : 0 < a + b + a*b := by nlinarith
    rw [hres a b hD.ne', OMA.S_mo_221751.entryNorm]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    by_contra hcon
    push Not at hcon
    simp only [max_le_iff, abs_le] at hcon
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := hcon
    have hx : b / (a+b+a*b) = 1/2 := by simp only [neg_div] at *; linarith
    have hy : a / (a+b+a*b) = 1/2 := by simp only [neg_div] at *; linarith
    rw [div_eq_iff hD.ne'] at hx hy
    nlinarith
  · intro ε hε
    refine ⟨ε, ε, ⟨hε.ne', hε.ne', ?_⟩, ?_⟩
    · rw [hM, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · intro x hx
        have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra hc
          push Not at hc
          apply hx; ext i; fin_cases i <;> simp [hc.1, hc.2]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        rcases h01 with h | h
        · have := pow_pos (abs_pos.mpr h) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
        · have := pow_pos (abs_pos.mpr h) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
    · have hD : ε + ε + ε * ε ≠ 0 := by positivity
      rw [hres ε ε hD, OMA.S_mo_221751.entryNorm]
      have hq : ε / (ε + ε + ε * ε) = 1 / (2 + ε) := by field_simp; ring
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, neg_div, hq]
      have hu : 0 < 1 / (2 + ε) := by positivity
      have hu2 : 1 / (2 + ε) * (2 + ε) = 1 := by field_simp
      simp only [max_lt_iff, abs_lt]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
