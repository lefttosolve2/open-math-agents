import OMAStatements.S_arxiv_2609_32914
import Mathlib

/-!
Write D k for iteratedDeriv k u. Derivatives of a periodic function are periodic, so every
boundary term in the integration by parts formula for D j * D (k + 1) on [0, 2 pi] cancels.
One integration by parts gives (1); two give (2).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32914.main := by
  intro u h hP
  have hper : ∀ f : ℝ → ℝ, Function.Periodic f (2 * Real.pi) →
      Function.Periodic (deriv f) (2 * Real.pi) := by
    intro f hf x
    rw [← deriv_comp_add_const f (2 * Real.pi) x]
    congr 1
    funext y
    exact hf y
  have hpk : ∀ k : ℕ, Function.Periodic (iteratedDeriv k u) (2 * Real.pi) := by
    intro k
    induction k with
    | zero => rw [iteratedDeriv_zero]; exact hP
    | succ n ih => rw [iteratedDeriv_succ]; exact hper _ ih
  have bnd : ∀ k : ℕ, iteratedDeriv k u (2 * Real.pi) = iteratedDeriv k u 0 := by
    intro k
    have := hpk k 0
    rwa [zero_add] at this
  have hc : ∀ k : ℕ, k ≤ 4 → Continuous (iteratedDeriv k u) := fun k hk =>
    h.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hdiff : ∀ k : ℕ, k < 4 → Differentiable ℝ (iteratedDeriv k u) := fun k hk =>
    h.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hasD : ∀ k : ℕ, k < 4 → ∀ x : ℝ,
      HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u x) x := by
    intro k hk x
    rw [iteratedDeriv_succ]
    exact (hdiff k hk x).hasDerivAt
  have ibp : ∀ j k : ℕ, j < 4 → k < 4 →
      ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv j u x * iteratedDeriv (k + 1) u x =
        -∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv (j + 1) u x * iteratedDeriv k u x := by
    intro j k hj hk
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hasD j hj x)
      (fun x _ => hasD k hk x) ((hc (j + 1) (by omega)).intervalIntegrable _ _)
      ((hc (k + 1) (by omega)).intervalIntegrable _ _), bnd j, bnd k]
    ring
  have e1 : ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 0 u x * iteratedDeriv 2 u x =
      -∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 1 u x * iteratedDeriv 1 u x :=
    ibp 0 1 (by norm_num) (by norm_num)
  have e2 : ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 0 u x * iteratedDeriv 4 u x =
      -∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 1 u x * iteratedDeriv 3 u x :=
    ibp 0 3 (by norm_num) (by norm_num)
  have e3 : ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 1 u x * iteratedDeriv 3 u x =
      -∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 u x * iteratedDeriv 2 u x :=
    ibp 1 2 (by norm_num) (by norm_num)
  rw [iteratedDeriv_zero, iteratedDeriv_one] at e1
  rw [iteratedDeriv_zero] at e2
  refine ⟨?_, ?_⟩
  · rw [e1]
    simp only [sq]
  · rw [e2, e3, neg_neg]
    simp only [sq]
