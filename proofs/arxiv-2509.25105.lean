import OMAStatements.S_arxiv_2509_25105
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

open MeasureTheory
open scoped ContDiff
open OMA.S_arxiv_2509_25105

namespace OMA.PeriodicConvection

private theorem continuousCoordinate {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    Continuous (coordDeriv i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem coordinateProduct (i : Fin 3) {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space) :
    coordDeriv i (fun y => f y * g y) x =
      f x * coordDeriv i g x + g x * coordDeriv i f x := by
  unfold coordDeriv
  rw [fderiv_fun_mul ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
  rfl

private theorem integralOfDivergence (F : Fin 3 → Space → ℝ)
    (smooth : ∀ i, ContDiff ℝ ∞ (F i)) (periodic : ∀ i, UnitPeriodic (F i)) :
    (∫ x in Set.Icc (0 : Space) 1, ∑ i, coordDeriv i (F i) x) = 0 := by
  have faces (i : Fin 3) (y : Fin 2 → ℝ) :
      F i (i.insertNth (1 : ℝ) y) = F i (i.insertNth (0 : ℝ) y) := by
    simpa using periodic i i (i.insertNth (0 : ℝ) y)
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) (E := ℝ)
    (0 : Space) (1 : Space) (fun _ => zero_le_one) F
    (fun i => fderiv ℝ (F i)) ∅ Set.countable_empty
    (fun i => (smooth i).continuous.continuousOn)
    (fun x _ i => ((smooth i).differentiable (by simp) x).hasFDerivAt)
    ((continuous_finsetSum _ fun i _ => continuousCoordinate (smooth i) i).integrableOn_Icc)
  simpa only [coordDeriv, Pi.one_apply, Pi.zero_apply, faces, sub_self, Finset.sum_const_zero] using h

end OMA.PeriodicConvection

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  classical
  intro u v w hu hv hw pu pv pw div
  let P : Space → ℝ := fun x => ∑ j, v j x * w j x
  have hp : ContDiff ℝ ∞ P := ContDiff.sum fun j _ => (hv j).mul (hw j)
  have hpPer : UnitPeriodic P := by
    intro i x
    change (∑ j, v j _ * w j _) = ∑ j, v j x * w j x
    exact Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (pv j i x) (pw j i x)
  let A (v w : Fin 3 → Space → ℝ) (x : Space) :=
    ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x
  have hi (v w : Fin 3 → Space → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
      (hw : ∀ j, ContDiff ℝ ∞ (w j)) : IntegrableOn (A v w) (Set.Icc (0 : Space) 1) := by
    apply Continuous.integrableOn_Icc
    exact continuous_finsetSum _ fun i _ => (hu i).continuous.mul
      (continuous_finsetSum _ fun j _ => (hv j).continuous.mul
        (PeriodicConvection.continuousCoordinate (hw j) i))
  have dP (i : Fin 3) (x : Space) :
      coordDeriv i P x =
        (∑ j, v j x * coordDeriv i (w j) x) + ∑ j, w j x * coordDeriv i (v j) x := by
    unfold coordDeriv P
    rw [fderiv_fun_sum (fun j _ => (((hv j).mul (hw j)).differentiable (by simp)) x)]
    rw [sum_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact PeriodicConvection.coordinateProduct i (hv j) (hw j) x
  have flux (x : Space) :
      (∑ i, coordDeriv i (fun y => u i y * P y) x) = A v w x + A w v x := by
    simp only [PeriodicConvection.coordinateProduct _ (hu _) hp, dP, mul_add,
      Finset.sum_add_distrib, ← Finset.mul_sum, div x, mul_zero, add_zero, A]
  have h := PeriodicConvection.integralOfDivergence (fun i x => u i x * P x)
    (fun i => (hu i).mul hp) (fun i j x => congrArg₂ (· * ·) (pu i j x) (hpPer j x))
  simp_rw [flux] at h
  rw [integral_add (hi v w hv hw) (hi w v hw hv)] at h
  change -(∫ x in Set.Icc (0 : Space) 1, A v w x) =
    -(-(∫ x in Set.Icc (0 : Space) 1, A w v x))
  linarith
