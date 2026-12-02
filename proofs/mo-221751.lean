import OMAStatements.S_mo_221751

open Matrix OMA.S_mo_221751

namespace OMA.X_mo_221751

private theorem det_form (a b : ℝ) :
    (S + perturbation a b).det = a + b + a*b := by
  simp [det_fin_two, S, perturbation]
  ring

private theorem residual_form (a b : ℝ) :
    residual a b = !![1-b/(a+b+a*b), -a/(a+b+a*b);
      -b/(a+b+a*b), 1-a/(a+b+a*b)] := by
  rw [OMA.S_mo_221751.residual, Matrix.inv_def, Ring.inverse_eq_inv, det_form, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, S, perturbation, Matrix.one_apply, div_eq_mul_inv] <;> ring

end OMA.X_mo_221751

open OMA.X_mo_221751

theorem OMA.solution : type_of% @OMA.S_mo_221751.main := by
  constructor
  · intro a b ⟨ha, hb, hpd⟩
    have hd : a + b + a*b ≠ 0 := by
      rw [← det_form]
      exact ((isUnit_iff_isUnit_det _).mp hpd.isUnit).ne_zero
    rw [residual_form]
    by_contra! h
    simp only [entryNorm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, max_le_iff, neg_div, abs_neg] at h
    obtain ⟨⟨h00, h01⟩, h10, h11⟩ := h
    have hA : a / (a+b+a*b) = 1/2 := by
      have h01' := (abs_le.mp h01).2
      have h11' := (abs_le.mp h11).2
      linarith
    have hB : b / (a+b+a*b) = 1/2 := by
      have h00' := (abs_le.mp h00).2
      have h10' := (abs_le.mp h10).2
      linarith
    have hA' := (div_eq_iff hd).mp hA
    have hB' := (div_eq_iff hd).mp hB
    have hab : a*b = 0 := by linarith
    exact (mul_ne_zero ha hb) hab
  · intro ε hε
    have hS : S.PosSemidef := by
      let u : Fin 2 → ℝ := fun _ => 1
      have he : S = vecMulVec u (star u) := by
        ext i j
        simp [S, Matrix.vecMulVec_apply, u, Pi.star_apply]
      rw [he]
      exact Matrix.posSemidef_vecMulVec_self_star u
    have hT : (perturbation ε ε).PosDef := by
      apply Matrix.PosDef.diagonal
      intro i
      fin_cases i <;> exact hε
    refine ⟨ε, ε, ⟨hε.ne', hε.ne', Matrix.PosDef.posSemidef_add hS hT⟩, ?_⟩
    have hden : (0 : ℝ) < 2 + ε := by linarith
    have hfrac : ε / (ε+ε+ε*ε) = 1 / (2+ε) := by
      have hn : ε + ε + ε * ε ≠ 0 := by positivity
      field_simp
      ring
    have hpos : (0 : ℝ) ≤ 1 / (2+ε) := by positivity
    have hhalf : 1 / (2+ε) ≤ 1/2 := by
      apply (div_le_iff₀ hden).2
      linarith
    have hclose : 1 - 1/(2+ε) < 1/2 + ε := by
      have hh : 1 - (1/2 + ε) < 1/(2+ε) := by
        apply (lt_div_iff₀ hden).2
        nlinarith [sq_nonneg ε]
      linarith
    rw [residual_form]
    simp only [entryNorm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, max_lt_iff, neg_div, hfrac, abs_neg,
      abs_of_nonneg hpos, abs_of_nonneg (show 0 ≤ 1 - 1/(2+ε) by linarith)]
    have hsmall : 1/(2+ε) < 1/2+ε := by linarith
    exact ⟨⟨hclose, hsmall⟩, hsmall, hclose⟩
