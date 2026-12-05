import OMAStatements.S_mo_376074
import Mathlib

open MeasureTheory Set

theorem mo376074_key (n : ℕ) (t : ℝ) :
    (∫ r in Icc 0 (Real.sqrt n), Real.exp (-t^2 * r^2)
      ∂(Measure.map (fun x : Fin n → ℝ => Real.sqrt (∑ i, (x i)^2))
        (volume.restrict (Set.pi Set.univ (fun _ => Icc (0:ℝ) 1))))) =
      (∫ x in (0:ℝ)..1, Real.exp (-(t * x)^2)) ^ n := by
  have hRm : Measurable (fun x : Fin n → ℝ => Real.sqrt (∑ i, (x i)^2)) :=
    (Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ =>
      (continuous_apply i).pow 2)).measurable
  have hf : Continuous (fun r : ℝ => Real.exp (-t^2 * r^2)) := by fun_prop
  rw [Measure.restrict_map hRm measurableSet_Icc,
    integral_map hRm.aemeasurable hf.aestronglyMeasurable,
    Measure.restrict_restrict (hRm measurableSet_Icc)]
  have hC : (fun x : Fin n → ℝ => Real.sqrt (∑ i, (x i)^2)) ⁻¹' Icc 0 (Real.sqrt n) ∩
      (Set.pi Set.univ (fun _ => Icc (0:ℝ) 1)) = Set.pi Set.univ (fun _ => Icc (0:ℝ) 1) := by
    apply Set.inter_eq_right.mpr
    intro x hx
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
    calc ∑ i, (x i)^2 ≤ ∑ _i : Fin n, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have := hx i (Set.mem_univ i)
          nlinarith [this.1, this.2]
      _ = (n:ℝ) := by simp
  rw [hC]
  have hfun : ∀ x : Fin n → ℝ, Real.exp (-t^2 * (Real.sqrt (∑ i, (x i)^2))^2) =
      ∏ i, Real.exp (-(t * x i)^2) := by
    intro x
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    ring
  simp_rw [hfun]
  rw [volume_pi, Measure.restrict_pi_pi]
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Icc (0:ℝ) 1))
    (fun (_ : Fin n) (x : ℝ) => Real.exp (-(t * x)^2))
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem OMA.solution : type_of% @OMA.S_mo_376074.main := by
  intro n hn t C R ν
  have hk : (∫ r in Icc 0 (Real.sqrt n), Real.exp (-t^2 * r^2) ∂ν) =
      (∫ x in (0:ℝ)..1, Real.exp (-(t * x)^2)) ^ n := mo376074_key n t
  have hsub : (t * ∫ x in (0:ℝ)..1, Real.exp (-(t * x)^2)) = ∫ y in (0:ℝ)..t, Real.exp (-y^2) := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
      (f := fun y : ℝ => Real.exp (-y^2)) (c := t)
    simpa using this
  have hJ : (0:ℝ) ≤ ∫ x in (0:ℝ)..1, Real.exp (-(t * x)^2) :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => (Real.exp_pos _).le
  rw [hk, ← hsub]
  refine ⟨by rw [mul_pow], ?_⟩
  congr 1
  have := Real.pow_rpow_inv_natCast hJ hn.ne'
  rw [← one_div] at this
  exact this.symm
