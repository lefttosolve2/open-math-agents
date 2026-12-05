import OMAStatements.S_arxiv_2609_32914

namespace OMA.X_arxiv_2609_32914

theorem per_deriv {u : ℝ → ℝ} {T : ℝ} (h : Function.Periodic u T) :
    Function.Periodic (deriv u) T := by
  intro x
  have e : (fun y => u (y + T)) = u := funext h
  rw [← deriv_comp_add_const, e]

theorem ibp {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Continuous (deriv f)) (hg' : Continuous (deriv g))
    (pf : Function.Periodic f (2 * Real.pi)) (pg : Function.Periodic g (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), f x * deriv g x) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x * g x) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => (hf x).hasDerivAt)
    (fun x _ => (hg x).hasDerivAt) (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)]
  have h1 : f (2 * Real.pi) = f 0 := by simpa using pf 0
  have h2 : g (2 * Real.pi) = g 0 := by simpa using pg 0
  rw [h1, h2]; ring

end OMA.X_arxiv_2609_32914

open OMA.X_arxiv_2609_32914 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32914.main := by
  intro u hu hp
  have c4 : ContDiff ℝ (3 + 1) u := hu
  obtain ⟨d0, -, c3⟩ := contDiff_succ_iff_deriv.mp c4
  have c3' : ContDiff ℝ (2 + 1) (deriv u) := c3
  obtain ⟨d1, -, c2⟩ := contDiff_succ_iff_deriv.mp c3'
  have c2' : ContDiff ℝ (1 + 1) (deriv (deriv u)) := c2
  obtain ⟨d2, -, c1⟩ := contDiff_succ_iff_deriv.mp c2'
  have c1' : ContDiff ℝ (0 + 1) (deriv (deriv (deriv u))) := c1
  obtain ⟨d3, -, c0⟩ := contDiff_succ_iff_deriv.mp c1'
  have p1 := per_deriv hp
  have p2 := per_deriv p1
  have p3 := per_deriv p2
  have i2 : iteratedDeriv 2 u = deriv (deriv u) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have i4 : iteratedDeriv 4 u = deriv (deriv (deriv (deriv u))) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, i2]
  rw [i2, i4]
  refine ⟨?_, ?_⟩
  · rw [ibp d0 d1 c3.continuous c2.continuous hp p1]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    simp only; ring
  · rw [ibp d0 d3 c3.continuous c0.continuous hp p3,
      ibp d1 d2 c2.continuous c1.continuous p1 p2]
    simp only [neg_neg]
    apply intervalIntegral.integral_congr
    intro x _
    simp only; ring
