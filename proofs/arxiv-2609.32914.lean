import OMAStatements.S_arxiv_2609_32914
import Mathlib

lemma oma2609_per (f : ℝ → ℝ) (c : ℝ) (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := by
  intro x
  rw [← deriv_comp_add_const]
  congr 1
  funext y
  exact hf y

lemma oma2609_ibp (f g : ℝ → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Continuous (deriv f)) (hg' : Continuous (deriv g))
    (pf : Function.Periodic f (2 * Real.pi)) (pg : Function.Periodic g (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), f x * deriv g x) =
      -∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x * g x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => (hf x).hasDerivAt)
    (fun x _ => (hg x).hasDerivAt) (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)]
  have h1 : f (2 * Real.pi) = f 0 := by simpa using pf 0
  have h2 : g (2 * Real.pi) = g 0 := by simpa using pg 0
  rw [h1, h2]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32914.main := by
  intro u hu hper
  have hP : ∀ j, Function.Periodic (iteratedDeriv j u) (2 * Real.pi) := by
    intro j
    induction j with
    | zero => simpa using hper
    | succ j ih => rw [iteratedDeriv_succ]; exact oma2609_per _ _ ih
  have hD : ∀ j : ℕ, j < 4 → Differentiable ℝ (iteratedDeriv j u) := fun j hj =>
    hu.differentiable_iteratedDeriv j (by exact_mod_cast hj)
  have hC : ∀ j : ℕ, j < 4 → Continuous (deriv (iteratedDeriv j u)) := fun j hj => by
    rw [← iteratedDeriv_succ]
    exact hu.continuous_iteratedDeriv (j + 1) (by exact_mod_cast hj)
  have e1 : ∀ j, deriv (iteratedDeriv j u) = iteratedDeriv (j + 1) u := fun j =>
    (iteratedDeriv_succ).symm
  constructor
  · have := oma2609_ibp (iteratedDeriv 0 u) (iteratedDeriv 1 u) (hD 0 (by norm_num))
      (hD 1 (by norm_num)) (hC 0 (by norm_num)) (hC 1 (by norm_num)) (hP 0) (hP 1)
    rw [e1, e1] at this
    simp only [zero_add, Nat.reduceAdd, iteratedDeriv_zero] at this
    rw [this]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [iteratedDeriv_one, pow_two]
  · have h1 := oma2609_ibp (iteratedDeriv 0 u) (iteratedDeriv 3 u) (hD 0 (by norm_num))
      (hD 3 (by norm_num)) (hC 0 (by norm_num)) (hC 3 (by norm_num)) (hP 0) (hP 3)
    have h2 := oma2609_ibp (iteratedDeriv 1 u) (iteratedDeriv 2 u) (hD 1 (by norm_num))
      (hD 2 (by norm_num)) (hC 1 (by norm_num)) (hC 2 (by norm_num)) (hP 1) (hP 2)
    rw [e1, e1] at h1 h2
    simp only [zero_add, Nat.reduceAdd, iteratedDeriv_zero] at h1 h2
    rw [h1, h2, neg_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [pow_two]
