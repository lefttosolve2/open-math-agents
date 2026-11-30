import OMAStatements.S_mo_178347
import Mathlib

open scoped Matrix.Norms.L2Operator BigOperators

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private noncomputable def loss (X : Mat) : ℝ :=
  100 * (X 0 0 - 51 / 25) ^ 2 + (X 1 1 - 1) ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2

private noncomputable def gap (X Y : Mat) : ℝ :=
  100 * (X 0 0 - Y 0 0) ^ 2 + (X 1 1 - Y 1 1) ^ 2 + (X 0 1 - Y 0 1) ^ 2 + (X 1 0 - Y 1 0) ^ 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178347.main) := by
  intro h
  have hsc : StrictConvexOn ℝ {X : Mat | X.PosDef} loss :=
    ⟨fun X hX Y hY a b ha hb hab => by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simpa [show b = 1 by linarith] using hY
      · exact (hX.smul ha').add_posSemidef (hY.posSemidef.smul hb),
     fun X _ Y _ hne a b ha hb hab => by
      have hg : 0 < gap X Y := by
        by_contra! hg0
        unfold gap at hg0
        have h00 := sq_nonneg (X 0 0 - Y 0 0); have h11 := sq_nonneg (X 1 1 - Y 1 1)
        have h01 := sq_nonneg (X 0 1 - Y 0 1); have h10 := sq_nonneg (X 1 0 - Y 1 0)
        have e00 : X 0 0 = Y 0 0 := by nlinarith
        have e11 : X 1 1 = Y 1 1 := by nlinarith
        have e01 : X 0 1 = Y 0 1 := by nlinarith
        have e10 : X 1 0 = Y 1 0 := by nlinarith
        exact hne (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> assumption)
      have he : loss (a • X + b • Y) = a * loss X + b * loss Y - a * b * gap X Y := by
        rw [show b = 1 - a by linarith]; simp [loss, gap]; ring
      change loss (a • X + b • Y) < a * loss X + b * loss Y
      rw [he]; nlinarith [mul_pos (mul_pos ha hb) hg]⟩
  let X₁ : Mat := Matrix.diagonal ![204 / 101, 1 / 2]
  let X₂ : Mat := Matrix.diagonal ![2, 1]
  have hpd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (Matrix.diagonal ![a, b]).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i => by fin_cases i <;> simpa
  have hbad := h 2 loss hsc X₁ X₂ (hpd (by norm_num) (by norm_num)) (hpd two_pos one_pos)
    (fun Y _ => by
      norm_num [loss, X₁, Fin.sum_univ_two]
      nlinarith [sq_nonneg (Y 0 0 - 204 / 101), sq_nonneg (Y 1 1 - 1 / 2), sq_nonneg (Y 0 1), sq_nonneg (Y 1 0)])
    (fun Y _ => by
      let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let z := (EuclideanSpace.equiv (Fin 2) ℝ).symm (Y.mulVec e)
      have hz : |Y 0 0| ≤ ‖Y‖ := by
        have h1 : ‖z 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
        have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
        have h2 : ‖z‖ ≤ ‖Y‖ := by simpa only [he, mul_one] using Y.l2_opNorm_mulVec e
        have hx : z 0 = Y 0 0 := by simp [z, e]
        rw [hx, Real.norm_eq_abs] at h1; exact h1.trans h2
      have hy2 : Y 0 0 ^ 2 ≤ ‖Y‖ ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
      have hx2 : ‖X₂‖ ≤ 2 := by
        rw [show X₂ = Matrix.diagonal ![(2 : ℝ), 1] from rfl, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by fin_cases i <;> norm_num [Real.norm_eq_abs]
      have hx2' := pow_le_pow_left₀ (norm_nonneg X₂) hx2 2
      norm_num [loss, X₂] at hx2' ⊢
      nlinarith [sq_nonneg (Y 0 0 - 2), sq_nonneg (Y 1 1 - 1), sq_nonneg (Y 0 1), sq_nonneg (Y 1 0)])
  norm_num [loss, X₁, X₂] at hbad
