import OMAStatements.S_mse_3142145
import Mathlib.Tactic

-- Problem: How is this not a proof of the Jacobian conjecture in the complex case?
-- Upstream: formal-conjectures statements/mse-3142145.lean:0 (declaration OMA.S_mse_3142145.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- Differentiating a polynomial function that agrees with `Real.exp` keeps the
agreement: the analytic derivative of `fun y => q.eval y` is `q.derivative.eval y`
(`Polynomial.hasDerivAt`), and it equals `deriv Real.exp y = Real.exp y`. -/
lemma mse3142145_step (q : Polynomial ℝ) (hq : ∀ x, q.eval x = Real.exp x) :
    ∀ x, q.derivative.eval x = Real.exp x := by
  intro x
  have h1 : (fun y => q.eval y) = Real.exp := funext hq
  have h2 : deriv (fun y => q.eval y) x = q.derivative.eval x :=
    (Polynomial.hasDerivAt q x).deriv
  rw [h1] at h2
  exact h2.symm.trans (congrFun Real.deriv_exp x)

/-- Every iterated formal derivative of such a polynomial still agrees with `Real.exp`. -/
lemma mse3142145_chain (p : Polynomial ℝ) (hp : ∀ x, p.eval x = Real.exp x) :
    ∀ k x, (Polynomial.derivative^[k] p).eval x = Real.exp x := by
  intro k
  induction k with
  | zero => simpa using hp
  | succ k ih =>
      intro x
      have hiter : Polynomial.derivative^[k + 1] p =
          (Polynomial.derivative^[k] p).derivative :=
        Function.iterate_succ_apply' Polynomial.derivative k p
      rw [hiter]
      exact mse3142145_step _ ih x

/-- Applying the formal derivative `natDegree p + 1` times kills any polynomial. -/
lemma mse3142145_vanish (p : Polynomial ℝ) :
    Polynomial.derivative^[p.natDegree + 1] p = 0 := by
  have h := Polynomial.natDegree_iterate_derivative p p.natDegree
  have h0 : (Polynomial.derivative^[p.natDegree] p).natDegree = 0 := by
    simpa using h
  have hC : Polynomial.derivative^[p.natDegree] p = Polynomial.C _ :=
    Polynomial.eq_C_of_natDegree_eq_zero h0
  have hiter : Polynomial.derivative^[p.natDegree + 1] p =
      (Polynomial.derivative^[p.natDegree] p).derivative :=
    Function.iterate_succ_apply' Polynomial.derivative p.natDegree p
  rw [hiter, hC, Polynomial.derivative_C]

/-- No real polynomial equals the exponential on the whole real line:
iterating the derivative `natDegree p + 1` times would give both the zero
polynomial and `Real.exp`, forcing `Real.exp 0 = 0`. -/
lemma mse3142145_noPoly :
    ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x = Real.exp x := by
  rintro ⟨p, hp⟩
  have h1 := mse3142145_chain p hp (p.natDegree + 1) 0
  rw [mse3142145_vanish p, Polynomial.eval_zero] at h1
  rw [Real.exp_zero] at h1
  exact zero_ne_one h1

theorem OMA.solution : type_of% @OMA.S_mse_3142145.main := by
  exact ⟨Real.deriv_exp, mse3142145_noPoly⟩
