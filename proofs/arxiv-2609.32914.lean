import OMAStatements.S_arxiv_2609_32914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32914.main := by
  intro u hu hper
  have hd : ∀ k : ℕ, k < 4 → ∀ x,
      HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u x) x := by
    intro k hk x
    rw [iteratedDeriv_succ]
    exact ((hu.differentiable_iteratedDeriv k (by exact_mod_cast hk)) x).hasDerivAt
  have hc : ∀ k : ℕ, k ≤ 4 → Continuous (iteratedDeriv k u) := fun k hk =>
    hu.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hp : ∀ k : ℕ, iteratedDeriv k u (2 * Real.pi) = iteratedDeriv k u 0 := by
    intro k
    have h1 : (fun x => u (x + 2 * Real.pi)) = u := funext hper
    have h2 := iteratedDeriv_comp_add_const (n := k) (f := u) (s := 2 * Real.pi)
    rw [h1] at h2
    have h3 := congrFun h2 0
    rw [zero_add] at h3
    exact h3.symm
  have key : ∀ j k : ℕ, j < 4 → k < 4 →
      ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv j u x * iteratedDeriv (k + 1) u x =
      -∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv (j + 1) u x * iteratedDeriv k u x := by
    intro j k hj hk
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hd j hj x)
      (fun x _ => hd k hk x) ((hc (j + 1) (by omega)).intervalIntegrable _ _)
      ((hc (k + 1) (by omega)).intervalIntegrable _ _)]
    rw [hp j, hp k]; ring
  constructor
  · have h : ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 0 u x * iteratedDeriv 2 u x =
        -∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 1 u x * iteratedDeriv 1 u x :=
      key 0 1 (by norm_num) (by norm_num)
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h
    rw [h]
    simp only [sq]
  · have h1 : ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 0 u x * iteratedDeriv 4 u x =
        -∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 1 u x * iteratedDeriv 3 u x :=
      key 0 3 (by norm_num) (by norm_num)
    have h2 : ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 1 u x * iteratedDeriv 3 u x =
        -∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 u x * iteratedDeriv 2 u x :=
      key 1 2 (by norm_num) (by norm_num)
    simp only [iteratedDeriv_zero] at h1
    rw [h1, h2, neg_neg]
    simp only [sq]
