import OMAStatements.S_mo_178347

/-!
# MathOverflow 178347: the inequality `f(X₁) ≤ f(X₂)` fails

Counterexample with `n = 2`. Take

  `f(X) = (X₀₀ - 1)² + 10 (X₁₁ - 1)² + X₀₁² + X₁₀²`,

a strictly convex function of the matrix `X`.

* Problem 1, `min f(X) + ‖X‖_F²`, is solved by `X₁ = diag(1/2, 10/11)`, because
  `f(Y) + ‖Y‖_F² = 2 (Y₀₀ - 1/2)² + 11 (Y₁₁ - 10/11)² + 2 Y₀₁² + 2 Y₁₀² + 1/2 + 10/11`.
* Problem 2, `min f(X) + 2 ‖X‖_2²`, is solved by `X₂ = (11/13) I`. Indeed the spectral norm of a
  positive definite `Y` is at least each diagonal entry, hence at least `(Y₀₀ + 10 Y₁₁) / 11 > 0`,
  and `(a - 1)² + 10 (d - 1)² + 2 ((a + 10 d) / 11)² ≥ 22/13` for all real `a, d`, with equality at
  `a = d = 11/13`, where also `‖X₂‖_2 = 11/13`.

Then `f(X₁) = 161/484 > 44/169 = f(X₂)`.
-/

namespace OMA

open scoped Matrix.Norms.L2Operator
open Matrix

/-- The strictly convex function of the counterexample. -/
def fC (X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (X 0 0 - 1) ^ 2 + 10 * (X 1 1 - 1) ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2

/-- The solution of Problem 1. -/
noncomputable def X1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 10 / 11]

/-- The solution of Problem 2. -/
noncomputable def X2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ => 11 / 13

theorem convex_posDef : Convex ℝ {X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} := by
  intro X hX Y hY a b ha hb hab
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hY
  · rcases hb.eq_or_lt with h1 | h1
    · subst h1
      have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hX
    · exact Matrix.PosDef.add (hX.smul h0) (hY.smul h1)

theorem strictConvexOn_fC :
    StrictConvexOn ℝ {X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} fC := by
  refine ⟨convex_posDef, ?_⟩
  intro X _ Y _ hne a b ha hb hab
  have hdiff : 0 < (X 0 0 - Y 0 0) ^ 2 + 10 * (X 1 1 - Y 1 1) ^ 2 + (X 0 1 - Y 0 1) ^ 2 +
      (X 1 0 - Y 1 0) ^ 2 := by
    by_contra hcon
    have h00 := sq_nonneg (X 0 0 - Y 0 0)
    have h11 := sq_nonneg (X 1 1 - Y 1 1)
    have h01 := sq_nonneg (X 0 1 - Y 0 1)
    have h10 := sq_nonneg (X 1 0 - Y 1 0)
    have e00 : X 0 0 - Y 0 0 = 0 := by
      have : (X 0 0 - Y 0 0) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have e11 : X 1 1 - Y 1 1 = 0 := by
      have : (X 1 1 - Y 1 1) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have e01 : X 0 1 - Y 0 1 = 0 := by
      have : (X 0 1 - Y 0 1) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have e10 : X 1 0 - Y 1 0 = 0 := by
      have : (X 1 0 - Y 1 0) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    apply hne
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hb' : b = 1 - a := by linarith
  subst hb'
  have key : a • fC X + (1 - a) • fC Y - fC (a • X + (1 - a) • Y) =
      a * (1 - a) * ((X 0 0 - Y 0 0) ^ 2 + 10 * (X 1 1 - Y 1 1) ^ 2 + (X 0 1 - Y 0 1) ^ 2 +
        (X 1 0 - Y 1 0) ^ 2) := by
    simp only [fC, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hpos : 0 < a * (1 - a) * ((X 0 0 - Y 0 0) ^ 2 + 10 * (X 1 1 - Y 1 1) ^ 2 +
      (X 0 1 - Y 0 1) ^ 2 + (X 1 0 - Y 1 0) ^ 2) := mul_pos (mul_pos ha hb) hdiff
  linarith

theorem posDef_X1 : X1.PosDef := by
  rw [X1, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem posDef_X2 : X2.PosDef := by
  rw [X2, Matrix.posDef_diagonal_iff]
  intro i
  norm_num

/-- `X1` solves Problem 1. -/
theorem opt_X1 (Y : Matrix (Fin 2) (Fin 2) ℝ) :
    fC X1 + ∑ i, ∑ j, X1 i j ^ 2 ≤ fC Y + ∑ i, ∑ j, Y i j ^ 2 := by
  simp only [Fin.sum_univ_two, fC, X1, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have e01 : (Matrix.diagonal ![(1 : ℝ) / 2, 10 / 11]) 0 1 = 0 := by simp
  have e10 : (Matrix.diagonal ![(1 : ℝ) / 2, 10 / 11]) 1 0 = 0 := by simp
  rw [e01, e10]
  nlinarith [sq_nonneg (Y 0 0 - 1 / 2), sq_nonneg (Y 1 1 - 10 / 11), sq_nonneg (Y 0 1),
    sq_nonneg (Y 1 0)]

/-- A diagonal entry of a real square matrix is at most its spectral norm. -/
theorem entry_le_norm (Y : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) : Y i i ≤ ‖Y‖ := by
  have h := Matrix.l2_opNorm_mulVec Y (EuclideanSpace.single i (1 : ℝ))
  have hn : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  rw [hn, mul_one] at h
  have h2 := PiLp.norm_apply_le
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Y *ᵥ (EuclideanSpace.single i (1 : ℝ)))) i
  have h3 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (Y *ᵥ (EuclideanSpace.single i (1 : ℝ)))) i = Y i i := by simp
  rw [h3] at h2
  exact (le_abs_self _).trans (h2.trans h)

theorem norm_X2 : ‖X2‖ = 11 / 13 := by
  rw [X2, Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_of_nonneg (by norm_num)]

/-- `X2` solves Problem 2. -/
theorem opt_X2 (Y : Matrix (Fin 2) (Fin 2) ℝ) (hY : Y.PosDef) :
    fC X2 + ((2 : ℕ) : ℝ) * ‖X2‖ ^ 2 ≤ fC Y + ((2 : ℕ) : ℝ) * ‖Y‖ ^ 2 := by
  have ha : 0 < Y 0 0 := hY.diag_pos
  have hd : 0 < Y 1 1 := hY.diag_pos
  have h0 := entry_le_norm Y 0
  have h1 := entry_le_norm Y 1
  have hN : (Y 0 0 + 10 * Y 1 1) / 11 ≤ ‖Y‖ := by linarith
  have hN0 : 0 ≤ (Y 0 0 + 10 * Y 1 1) / 11 := by positivity
  have hsq : ((Y 0 0 + 10 * Y 1 1) / 11) ^ 2 ≤ ‖Y‖ ^ 2 := pow_le_pow_left₀ hN0 hN 2
  have hfX2 : fC X2 = 44 / 169 := by
    simp only [fC, X2, Matrix.diagonal_apply_eq]
    have e01 : (Matrix.diagonal fun _ : Fin 2 => (11 : ℝ) / 13) 0 1 = 0 := by simp
    have e10 : (Matrix.diagonal fun _ : Fin 2 => (11 : ℝ) / 13) 1 0 = 0 := by simp
    rw [e01, e10]
    norm_num
  rw [hfX2, norm_X2]
  have hq : (22 : ℝ) / 13 ≤ (Y 0 0 - 1) ^ 2 + 10 * (Y 1 1 - 1) ^ 2 +
      2 * ((Y 0 0 + 10 * Y 1 1) / 11) ^ 2 := by
    nlinarith [sq_nonneg (123 * (Y 0 0 - 11 / 13) + 20 * (Y 1 1 - 11 / 13)),
      sq_nonneg (Y 1 1 - 11 / 13)]
  have hfY : (Y 0 0 - 1) ^ 2 + 10 * (Y 1 1 - 1) ^ 2 ≤ fC Y := by
    simp only [fC]
    nlinarith [sq_nonneg (Y 0 1), sq_nonneg (Y 1 0)]
  push_cast
  nlinarith

theorem fC_X1 : fC X1 = 161 / 484 := by
  simp only [fC, X1, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e01 : (Matrix.diagonal ![(1 : ℝ) / 2, 10 / 11]) 0 1 = 0 := by simp
  have e10 : (Matrix.diagonal ![(1 : ℝ) / 2, 10 / 11]) 1 0 = 0 := by simp
  rw [e01, e10]
  norm_num

theorem fC_X2 : fC X2 = 44 / 169 := by
  simp only [fC, X2, Matrix.diagonal_apply_eq]
  have e01 : (Matrix.diagonal fun _ : Fin 2 => (11 : ℝ) / 13) 0 1 = 0 := by simp
  have e10 : (Matrix.diagonal fun _ : Fin 2 => (11 : ℝ) / 13) 1 0 = 0 := by simp
  rw [e01, e10]
  norm_num

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178347.main) := by
  intro h
  have key := h 2 OMA.fC OMA.strictConvexOn_fC OMA.X1 OMA.X2 OMA.posDef_X1 OMA.posDef_X2
    (fun Y _ => OMA.opt_X1 Y) (fun Y hY => OMA.opt_X2 Y hY)
  rw [OMA.fC_X1, OMA.fC_X2] at key
  norm_num at key
