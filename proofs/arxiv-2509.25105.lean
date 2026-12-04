import OMAStatements.S_arxiv_2509_25105

open scoped ContDiff
open MeasureTheory OMA.S_arxiv_2509_25105

namespace OMA.PeriodicConvection

theorem continuous_coordDeriv (i : Fin 3) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (coordDeriv i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem integral_divergence_zero (f : Fin 3 → Space → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hp : ∀ i, UnitPeriodic (f i)) :
    (∫ x in Set.Icc (0 : Space) 1, ∑ i, coordDeriv i (f i) x) = 0 := by
  have hi : IntegrableOn (fun x => ∑ i, coordDeriv i (f i) x) (Set.Icc (0 : Space) 1) :=
    (continuous_finsetSum _ fun i _ => continuous_coordDeriv i (hf i)).integrableOn_Icc
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 2)
    (0 : Space) (1 : Space) zero_le_one f (fun i x => fderiv ℝ (f i) x) ∅ Set.countable_empty
    (fun i => (hf i).continuous.continuousOn)
    (fun x _ i => ((hf i).differentiable (by simp) x).hasFDerivAt) hi
  change (∫ x in Set.Icc (0 : Space) 1, ∑ i, coordDeriv i (f i) x) = _ at h
  rw [h]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hface : (fun x : Fin 2 → ℝ => f i (i.insertNth (1 : ℝ) x)) =
      (fun x : Fin 2 → ℝ => f i (i.insertNth (0 : ℝ) x)) := by
    funext x
    simpa using hp i i (i.insertNth (0 : ℝ) x)
  simp only [Pi.one_apply, Pi.zero_apply, hface, sub_self]

theorem coordDeriv_mul (i : Fin 3) {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv i (fun y => f y * g y) x = f x * coordDeriv i g x + g x * coordDeriv i f x := by
  simp only [coordDeriv, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]

theorem coordDeriv_sum (i : Fin 3) {f : Fin 3 → Space → ℝ} {x : Space}
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    coordDeriv i (fun y => ∑ j, f j y) x = ∑ j, coordDeriv i (f j) x := by
  rw [coordDeriv, fderiv_fun_sum (fun j _ => hf j)]
  simp only [sum_apply, coordDeriv]

end OMA.PeriodicConvection

open OMA.PeriodicConvection

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw hpu hpv hpw hdiv
  let dot : Space → ℝ := fun x => ∑ j, v j x * w j x
  let flux : Fin 3 → Space → ℝ := fun i x => u i x * dot x
  let integrand (a b : Fin 3 → Space → ℝ) (x : Space) : ℝ :=
    ∑ i, u i x * ∑ j, a j x * coordDeriv i (b j) x
  have hdot : ContDiff ℝ ∞ dot := ContDiff.sum fun j _ => (hv j).mul (hw j)
  have hflux (i : Fin 3) : ContDiff ℝ ∞ (flux i) := (hu i).mul hdot
  have hpflux (i : Fin 3) : UnitPeriodic (flux i) := by
    intro k x
    simp only [flux, dot, hpu i k x, hpv _ k x, hpw _ k x]
  have hdot_deriv (i : Fin 3) (x : Space) :
      coordDeriv i dot x = (∑ j, v j x * coordDeriv i (w j) x) +
        ∑ j, w j x * coordDeriv i (v j) x := by
    have dv (j : Fin 3) := (hv j).differentiable (by simp) x
    have dw (j : Fin 3) := (hw j).differentiable (by simp) x
    change coordDeriv i (fun y => ∑ j, v j y * w j y) x = _
    rw [coordDeriv_sum i (f := fun j y => v j y * w j y) (fun j => (dv j).mul (dw j))]
    have hprod (j : Fin 3) := coordDeriv_mul i (dv j) (dw j)
    simp only [hprod, Finset.sum_add_distrib]
  have hdiv_flux (x : Space) :
      (∑ i, coordDeriv i (flux i) x) = integrand v w x + integrand w v x := by
    have hprod (i : Fin 3) : coordDeriv i (flux i) x =
        u i x * (∑ j, v j x * coordDeriv i (w j) x) +
        u i x * (∑ j, w j x * coordDeriv i (v j) x) + coordDeriv i (u i) x * dot x := by
      change coordDeriv i (fun y => u i y * dot y) x = _
      rw [coordDeriv_mul i ((hu i).differentiable (by simp) x)
        (hdot.differentiable (by simp) x), hdot_deriv, mul_add, mul_comm (dot x)]
    simp only [hprod, Finset.sum_add_distrib, ← Finset.sum_mul, hdiv x, zero_mul,
      add_zero, integrand]
  have hi (a b : Fin 3 → Space → ℝ) (ha : ∀ j, ContDiff ℝ ∞ (a j))
      (hb : ∀ j, ContDiff ℝ ∞ (b j)) : IntegrableOn (integrand a b) (Set.Icc (0 : Space) 1) :=
    (continuous_finsetSum _ fun i _ => (hu i).continuous.mul
      (continuous_finsetSum _ fun j _ => (ha j).continuous.mul
        (continuous_coordDeriv i (hb j)))).integrableOn_Icc
  have hzero := integral_divergence_zero flux hflux hpflux
  rw [funext hdiv_flux, integral_add (hi v w hv hw) (hi w v hw hv)] at hzero
  change -(∫ x in Set.Icc (0 : Space) 1, integrand v w x) =
    -(-(∫ x in Set.Icc (0 : Space) 1, integrand w v x))
  linarith only [hzero]
