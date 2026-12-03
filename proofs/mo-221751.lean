import OMAStatements.S_mo_221751
import Mathlib

-- Proof against a statement another account has sent (pull request 132760); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221751.main)`.

open Matrix

lemma det_SP (a b : ℝ) :
    (OMA.S_mo_221751.S + OMA.S_mo_221751.perturbation a b).det = (1 + a) * (1 + b) - 1 := by
  simp [Matrix.det_fin_two, OMA.S_mo_221751.S, OMA.S_mo_221751.perturbation]
  try ring

lemma res_eq (a b : ℝ) (hΔ : (1 + a) * (1 + b) - 1 ≠ 0) :
    OMA.S_mo_221751.residual a b = !![1 - b / ((1 + a) * (1 + b) - 1), -(a / ((1 + a) * (1 + b) - 1));
      -(b / ((1 + a) * (1 + b) - 1)), 1 - a / ((1 + a) * (1 + b) - 1)] := by
  unfold OMA.S_mo_221751.residual
  rw [Matrix.inv_def, det_SP, Ring.inverse_eq_inv']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, OMA.S_mo_221751.S, OMA.S_mo_221751.perturbation,
      Matrix.adjugate_fin_two] <;> field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_221751.main := by
  refine ⟨?_, ?_⟩
  · rintro a b ⟨ha, hb, hpd⟩
    have hpos := hpd.det_pos
    rw [det_SP] at hpos
    set Δ := (1 + a) * (1 + b) - 1 with hΔ
    rw [res_eq a b hpos.ne']
    by_contra hcon
    push Not at hcon
    simp only [OMA.S_mo_221751.entryNorm, max_le_iff] at hcon
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at hcon
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcon
    rw [abs_le] at h1 h2 h3 h4
    have hy : b / Δ = 1 / 2 := by linarith [h1.1, h1.2, h3.1, h3.2]
    have hx : a / Δ = 1 / 2 := by linarith [h2.1, h2.2, h4.1, h4.2]
    rw [div_eq_iff hpos.ne'] at hx hy
    nlinarith
  · intro ε hε
    have hpd : (OMA.S_mo_221751.S + OMA.S_mo_221751.perturbation ε ε).PosDef := by
      have hS : OMA.S_mo_221751.S =
          Matrix.conjTranspose (Matrix.of fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) *
          (Matrix.of fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) := by
        ext i j
        simp [Matrix.mul_apply, OMA.S_mo_221751.S]
      rw [hS]
      apply Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self _)
      rw [OMA.S_mo_221751.perturbation, Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i <;> simp [hε]
    refine ⟨ε, ε, ⟨hε.ne', hε.ne', hpd⟩, ?_⟩
    have hpos : 0 < (1 + ε) * (1 + ε) - 1 := by nlinarith
    rw [res_eq ε ε hpos.ne']
    have hq : ε / ((1 + ε) * (1 + ε) - 1) = 1 / (2 + ε) := by
      have e : (1 + ε) * (1 + ε) - 1 = ε * (2 + ε) := by ring
      have h2 : (2 + ε) ≠ 0 := by positivity
      rw [e, div_mul_eq_div_div, div_self hε.ne']
    simp only [OMA.S_mo_221751.entryNorm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    rw [hq]
    have hq0 : 0 < 1 / (2 + ε) := by positivity
    have hq1 : 1 / (2 + ε) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hq2 : 1 / 2 - 1 / (2 + ε) < ε := by
      have : 1 / 2 - 1 / (2 + ε) = ε / (2 * (2 + ε)) := by field_simp; ring
      rw [this, div_lt_iff₀ (by positivity)]
      nlinarith
    have e1 : |1 - 1 / (2 + ε)| < 1 / 2 + ε := by
      rw [abs_lt]
      constructor <;> linarith
    have e2 : |-(1 / (2 + ε))| < 1 / 2 + ε := by
      rw [abs_neg, abs_lt]
      constructor <;> linarith
    exact max_lt (max_lt e1 e2) (max_lt e2 e1)
