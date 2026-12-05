import OMAStatements.S_arxiv_2609_32914

namespace OMA.Q260932914

lemma ibp (f g f' g' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hf' : Continuous f') (hg' : Continuous g') (pf : Function.Periodic f (2 * Real.pi))
    (pg : Function.Periodic g (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), f x * g' x) = -∫ x in (0 : ℝ)..(2 * Real.pi), f' x * g x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hf x) (fun x _ => hg x)
    (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)]
  have h1 := pf 0
  have h2 := pg 0
  rw [zero_add] at h1 h2
  rw [h1, h2]
  ring

lemma per_iter (u : ℝ → ℝ) (pu : Function.Periodic u (2 * Real.pi)) :
    ∀ k : ℕ, Function.Periodic (iteratedDeriv k u) (2 * Real.pi)
  | 0 => by simpa using pu
  | k + 1 => by
    rw [iteratedDeriv_succ]
    intro x
    have h := per_iter u pu k
    rw [← deriv_comp_add_const]
    congr 1
    funext y
    exact h y

lemma hasDeriv_iter (u : ℝ → ℝ) (hu : ContDiff ℝ 4 u) (k : ℕ) (hk : k < 4) (x : ℝ) :
    HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u x) x := by
  rw [iteratedDeriv_succ]
  exact ((hu.differentiable_iteratedDeriv k (by exact_mod_cast hk)) x).hasDerivAt

lemma cont_iter (u : ℝ → ℝ) (hu : ContDiff ℝ 4 u) (k : ℕ) (hk : k ≤ 4) :
    Continuous (iteratedDeriv k u) :=
  hu.continuous_iteratedDeriv k (by exact_mod_cast hk)

end OMA.Q260932914

open OMA.Q260932914 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32914.main := by
  intro u hu pu
  have e1 : deriv u = iteratedDeriv 1 u := by rw [iteratedDeriv_one]
  have e0 : u = iteratedDeriv 0 u := by rw [iteratedDeriv_zero]
  constructor
  · have := ibp (iteratedDeriv 0 u) (iteratedDeriv 1 u) (iteratedDeriv 1 u) (iteratedDeriv 2 u)
      (hasDeriv_iter u hu 0 (by norm_num)) (hasDeriv_iter u hu 1 (by norm_num))
      (cont_iter u hu 1 (by norm_num)) (cont_iter u hu 2 (by norm_num))
      (per_iter u pu 0) (per_iter u pu 1)
    rw [iteratedDeriv_zero] at this
    rw [this, e1]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  · have h1 := ibp (iteratedDeriv 0 u) (iteratedDeriv 3 u) (iteratedDeriv 1 u) (iteratedDeriv 4 u)
      (hasDeriv_iter u hu 0 (by norm_num)) (hasDeriv_iter u hu 3 (by norm_num))
      (cont_iter u hu 1 (by norm_num)) (cont_iter u hu 4 (by norm_num))
      (per_iter u pu 0) (per_iter u pu 3)
    have h2 := ibp (iteratedDeriv 1 u) (iteratedDeriv 2 u) (iteratedDeriv 2 u) (iteratedDeriv 3 u)
      (hasDeriv_iter u hu 1 (by norm_num)) (hasDeriv_iter u hu 2 (by norm_num))
      (cont_iter u hu 2 (by norm_num)) (cont_iter u hu 3 (by norm_num))
      (per_iter u pu 1) (per_iter u pu 2)
    rw [iteratedDeriv_zero] at h1
    rw [h1, h2, neg_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
