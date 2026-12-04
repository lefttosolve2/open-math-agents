import OMAStatements.S_arxiv_2403_03158
import Mathlib

namespace OMA.P_arxiv_2403_03158

/-- With `u = 1 - r ^ α`, the function
`(u' ^ 2 + u * u'') * (2 - r) ^ 2 + 2 * (u * u') * (2 - r) + u ^ 2`
is an explicit antiderivative of the integrand on `(0, ∞)`. -/
lemma hasDerivAt_G (α r : ℝ) (hr : 0 < r) :
    HasDerivAt
      (fun x : ℝ =>
        ((-(α * x ^ (α - 1))) ^ 2 + (1 - x ^ α) * (-(α * (α - 1) * x ^ (α - 2)))) * (2 - x) ^ 2
          + 2 * ((1 - x ^ α) * (-(α * x ^ (α - 1)))) * (2 - x) + (1 - x ^ α) ^ 2)
      ((3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
        (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2) r := by
  have hr0 : r ≠ 0 := hr.ne'
  have h0 : HasDerivAt (fun x : ℝ => x ^ α) (α * r ^ (α - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr0)
  have h1 : HasDerivAt (fun x : ℝ => x ^ (α - 1)) ((α - 1) * r ^ (α - 2)) r := by
    have h := Real.hasDerivAt_rpow_const (x := r) (p := α - 1) (Or.inl hr0)
    have e : α - 1 - 1 = α - 2 := by ring
    rwa [e] at h
  have h2 : HasDerivAt (fun x : ℝ => x ^ (α - 2)) ((α - 2) * r ^ (α - 3)) r := by
    have h := Real.hasDerivAt_rpow_const (x := r) (p := α - 2) (Or.inl hr0)
    have e : α - 2 - 1 = α - 3 := by ring
    rwa [e] at h
  have hu : HasDerivAt (fun x : ℝ => 1 - x ^ α) (-(α * r ^ (α - 1))) r := h0.const_sub 1
  have hu1 : HasDerivAt (fun x : ℝ => -(α * x ^ (α - 1)))
      (-(α * ((α - 1) * r ^ (α - 2)))) r := (h1.const_mul α).neg
  have hu2 : HasDerivAt (fun x : ℝ => -(α * (α - 1) * x ^ (α - 2)))
      (-(α * (α - 1) * ((α - 2) * r ^ (α - 3)))) r := (h2.const_mul (α * (α - 1))).neg
  have hl : HasDerivAt (fun x : ℝ => 2 - x) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub 2
  have key := ((((hu1.pow 2).add (hu.mul hu2)).mul (hl.pow 2)).add
    (((hu.mul hu1).const_mul 2).mul hl)).add (hu.pow 2)
  refine (key.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · intro x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]

end OMA.P_arxiv_2403_03158

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158.main := by
  intro α hα _
  have hc : ∀ p : ℝ, ContinuousOn (fun r : ℝ => r ^ p) (Set.uIcc (1 : ℝ) 2) := by
    intro p
    refine continuousOn_id.rpow_const (fun x hx => Or.inl ?_)
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have := hx.1
    simp only [id]
    linarith
  have hint : (∫ r in (1 : ℝ)..2,
      (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
        (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2)
      = (1 - 2 ^ α) ^ 2 - α ^ 2 := by
    have hpos : ∀ x ∈ Set.uIcc (1 : ℝ) 2, 0 < x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      linarith [hx.1]
    have hii : IntervalIntegrable (fun r : ℝ =>
        (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
          (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2)
        MeasureTheory.volume 1 2 := by
      apply ContinuousOn.intervalIntegrable
      exact (((continuousOn_const.mul (continuousOn_const.mul (hc _))).mul
        (continuousOn_const.mul (hc _))).sub
        ((continuousOn_const.sub (hc _)).mul (continuousOn_const.mul (hc _)))).mul
        ((continuousOn_const.sub continuousOn_id).pow 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => OMA.P_arxiv_2403_03158.hasDerivAt_G α x (hpos x hx)) hii]
    norm_num
  rw [hint]
  have h2 : (1 : ℝ) < 2 ^ α := Real.one_lt_rpow (by norm_num) hα
  have hne : (1 : ℝ) - 2 ^ α ≠ 0 := by linarith
  have := sq_pos_of_ne_zero hne
  linarith
