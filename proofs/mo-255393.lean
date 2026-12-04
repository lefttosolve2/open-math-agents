import OMAStatements.S_mo_255393
import Mathlib

-- Problem: mo-255393, the oscillatory integrand has modulus t^(-2) and is not integrable near 0
-- Upstream: formal-conjectures statements/mo-255393.lean:0 (declaration OMA.S_mo_255393.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have hnorm : ∀ t : ℝ, 0 < t → ‖OMA.S_mo_255393.integrand Y L t‖ = t ^ (-2 : ℝ) := by
    intro t ht
    unfold OMA.S_mo_255393.integrand
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, Real.rpow_neg ht.le,
      Real.rpow_two, one_div]
  refine ⟨hnorm, ?_⟩
  intro h
  have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.congr_fun h.norm (fun t ht => hnorm t ht.1) measurableSet_Ioo
  have h2 := (intervalIntegral.integrableOn_Ioo_rpow_iff (zero_lt_one' ℝ)).mp h1
  norm_num at h2
