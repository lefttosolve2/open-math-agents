import OMAStatements.S_mo_258539
import Mathlib
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_258539.main := by
  intro M _ μ K hom x n c origin V A vel acc
  have normeq (z : M) : ‖K z‖ = ‖K x‖ := by
    obtain ⟨s,h,e⟩ := hom x z
    rw [e, Lp.norm_compMeasurePreserving]
  have orth (i : Fin n) (t : ℝ) : inner ℝ (K (c i t)) (V i t) = 0 := by
    have d := (vel i t).inner ℝ (vel i t)
    have eq : (fun r => inner ℝ (K (c i r)) (K (c i r))) = fun _ : ℝ => ‖K x‖^2 := funext fun r => (real_inner_self_eq_norm_sq _).trans (congrArg (fun u : ℝ => u^2) (normeq _))
    rw [eq] at d
    have u := d.unique (hasDerivAt_const t _)
    rw [real_inner_comm (K (c i t)) (V i t)] at u
    linarith
  have ri (a b : ℝ) : inner ℝ a b = a * b := by simp [mul_comm]
  have term (i : Fin n) : (∫ y, (V i 0 y)^2 ∂μ) = -(∫ y, K x y * A i y ∂μ) := by
    have d := (vel i 0).inner ℝ (acc i)
    rw [show (fun r => inner ℝ (K (c i r)) (V i r)) = fun _ => 0 from funext (orth i)] at d
    have u := d.unique (hasDerivAt_const 0 _)
    rw [origin] at u
    simp only [L2.inner_def, ri] at u
    simp only [pow_two]
    linarith
  have inte (f g : Lp ℝ 2 μ) : Integrable (fun y => f y * g y) μ := by
    simpa only [ri] using (L2.integrable_inner (𝕜 := ℝ) f g)
  simp_rw [mul_neg, Finset.mul_sum]
  rw [integral_neg, integral_finsetSum, integral_finsetSum]
  · simp_rw [term, Finset.sum_neg_distrib]
  · intro i _; exact inte _ _
  · intro i _; simpa [pow_two] using inte (V i 0) (V i 0)
