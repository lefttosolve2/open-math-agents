import OMAStatements.S_mo_282596

/-!
# Polynomial factors in all Gaussian derivatives

Every derivative of `x ↦ exp (-(x^2))` is a polynomial times the Gaussian.
The polynomial `P n` is defined by the recurrence `P 0 = 1` and
`P (n+1) = (P n)' - 2 X (P n)`, and it has degree exactly `n`.
-/

namespace Mo282596

open Polynomial

/-- The polynomial attached to the `n`-th derivative of the Gaussian. -/
noncomputable def P : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => (P n).derivative - C 2 * X * P n

theorem differentiable_gaussian : Differentiable ℝ OMA.S_mo_282596.gaussian := by
  unfold OMA.S_mo_282596.gaussian
  fun_prop

theorem deriv_gaussian (x : ℝ) :
    deriv OMA.S_mo_282596.gaussian x = (-2 * x) * OMA.S_mo_282596.gaussian x := by
  have h := ((hasDerivAt_pow 2 x).neg).exp
  have hd := h.deriv
  have hg : OMA.S_mo_282596.gaussian
      = fun y : ℝ => Real.exp ((-fun z : ℝ => z ^ 2) y) := by
    funext y
    simp [OMA.S_mo_282596.gaussian]
  rw [hg, hd]
  simp
  ring

/-- The `n`-th derivative of the Gaussian is `P n` times the Gaussian. -/
theorem key (n : ℕ) : ∀ x : ℝ,
    iteratedDeriv n OMA.S_mo_282596.gaussian x = (P n).eval x * OMA.S_mo_282596.gaussian x := by
  induction n with
  | zero =>
      intro x
      simp [iteratedDeriv_zero, P]
  | succ n ih =>
      intro x
      have hfun : iteratedDeriv n OMA.S_mo_282596.gaussian
          = fun y => (P n).eval y * OMA.S_mo_282596.gaussian y := funext ih
      have hmul : deriv ((fun y : ℝ => (P n).eval y) * OMA.S_mo_282596.gaussian) x =
          deriv (fun y : ℝ => (P n).eval y) x * OMA.S_mo_282596.gaussian x
            + (P n).eval x * deriv OMA.S_mo_282596.gaussian x :=
        deriv_mul ((Polynomial.differentiable (P n)) x) (differentiable_gaussian x)
      rw [iteratedDeriv_succ, hfun]
      rw [show (fun y : ℝ => (P n).eval y * OMA.S_mo_282596.gaussian y)
          = ((fun y : ℝ => (P n).eval y) * OMA.S_mo_282596.gaussian) from rfl]
      rw [hmul, Polynomial.deriv (x := x) (P n), deriv_gaussian]
      rw [show P (n + 1) = (P n).derivative - C 2 * X * P n from rfl]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring

/-- Each `P n` is nonzero of degree exactly `n`. -/
theorem P_natDegree : ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0 := by
  intro n
  induction n with
  | zero =>
      constructor <;> simp [P]
  | succ n ih =>
      obtain ⟨hdeg, hne⟩ := ih
      have hderiv : (P n).derivative.natDegree ≤ n - 1 := by
        have := Polynomial.natDegree_derivative_le (P n)
        omega
      have hC : (C (2 : ℝ) * X * P n).natDegree = n + 1 := by
        rw [Polynomial.natDegree_mul (by simp) hne]
        rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (by norm_num)) Polynomial.X_ne_zero]
        simp [Polynomial.natDegree_C, Polynomial.natDegree_X, hdeg]
        omega
      have hlt : (P n).derivative.natDegree < (C (2 : ℝ) * X * P n).natDegree := by
        rw [hC]
        omega
      have hdeg' : (P (n + 1)).natDegree = n + 1 := by
        rw [show P (n + 1) = (P n).derivative - C 2 * X * P n from rfl]
        rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hC]
      refine ⟨hdeg', ?_⟩
      intro h
      rw [h] at hdeg'
      simp at hdeg'

end Mo282596

theorem OMA.solution : type_of% @OMA.S_mo_282596.main := by
  intro n
  exact ⟨Mo282596.P n, (Mo282596.P_natDegree n).2, (Mo282596.P_natDegree n).1, Mo282596.key n⟩
