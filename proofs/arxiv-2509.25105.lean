import OMAStatements.S_arxiv_2509_25105
import Mathlib

namespace OMA.S_arxiv_2509_25105

open scoped ContDiff
open MeasureTheory

lemma per_mul {f g : Space → ℝ} (hf : UnitPeriodic f) (hg : UnitPeriodic g) :
    UnitPeriodic (fun x => f x * g x) := fun i x => by simp only [hf i x, hg i x]

lemma per_sum {f : Fin 3 → Space → ℝ} (hf : ∀ j, UnitPeriodic (f j)) :
    UnitPeriodic (fun x => ∑ j, f j x) := fun i x => by simp only [fun j => hf j i x]

lemma div_zero_periodic (F : Fin 3 → Space → ℝ) (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hP : ∀ i, UnitPeriodic (F i)) :
    ∫ x in Set.Icc (0 : Space) 1, ∑ i, coordDeriv i (F i) x = 0 := by
  have hle : (0 : Space) ≤ 1 := fun _ => zero_le_one
  have hdiff : ∀ i, Differentiable ℝ (F i) := fun i => (hF i).differentiable (by simp)
  have hcont : ∀ i, Continuous (fun x => fderiv ℝ (F i) x) := fun i =>
    (hF i).continuous_fderiv (by simp)
  have h := integral_divergence_of_hasFDerivAt_off_countable' (0 : Space) 1 hle F
    (fun i x => fderiv ℝ (F i) x) ∅ Set.countable_empty
    (fun i => (hF i).continuous.continuousOn)
    (fun x _ i => (hdiff i x).hasFDerivAt)
    (by
      apply Continuous.integrableOn_Icc
      exact continuous_finset_sum _ fun i _ => (hcont i).clm_apply continuous_const)
  simp only [coordDeriv]
  rw [h]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sub_eq_zero]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  have := hP i i (Fin.insertNth i (0 : ℝ) y)
  simp only [Fin.insertNth_apply_same, zero_add, Fin.update_insertNth] at this
  simpa using this

lemma cd_mul (i : Fin 3) {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : Space) : coordDeriv i (fun y => f y * g y) x =
      coordDeriv i f x * g x + f x * coordDeriv i g x := by
  unfold coordDeriv
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma cd_sum (i : Fin 3) {f : Fin 3 → Space → ℝ} (hf : ∀ j, Differentiable ℝ (f j))
    (x : Space) : coordDeriv i (fun y => ∑ j, f j y) x = ∑ j, coordDeriv i (f j) x := by
  unfold coordDeriv
  rw [fderiv_fun_sum (fun j _ => hf j x)]
  simp

end OMA.S_arxiv_2509_25105

open MeasureTheory OMA.S_arxiv_2509_25105 in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw pu pv pw hdiv
  have dfu : ∀ i, Differentiable ℝ (u i) := fun i => (hu i).differentiable (by simp)
  have dfv : ∀ i, Differentiable ℝ (v i) := fun i => (hv i).differentiable (by simp)
  have dfw : ∀ i, Differentiable ℝ (w i) := fun i => (hw i).differentiable (by simp)
  set φ : Space → ℝ := fun x => ∑ j, v j x * w j x with hφ
  have hφs : ContDiff ℝ ∞ φ := ContDiff.sum fun j _ => (hv j).mul (hw j)
  have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hφp : UnitPeriodic φ := per_sum fun j => per_mul (pv j) (pw j)
  let F : Fin 3 → Space → ℝ := fun i x => u i x * φ x
  have hzero := div_zero_periodic F (fun i => (hu i).mul hφs) (fun i => per_mul (pu i) hφp)
  have hcd : ∀ (g : Space → ℝ), ContDiff ℝ ∞ g → ∀ i, Continuous (coordDeriv i g) := by
    intro g hg i
    exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hpt : ∀ x, ∑ i, coordDeriv i (F i) x =
      (∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x) +
        ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x := by
    intro x
    have h1 : ∀ i, coordDeriv i (F i) x = coordDeriv i (u i) x * φ x +
        u i x * ∑ j, (coordDeriv i (v j) x * w j x + v j x * coordDeriv i (w j) x) := by
      intro i
      rw [cd_mul i (dfu i) hφd, hφ,
        cd_sum i (f := fun j y => v j y * w j y) (fun j => (dfv j).mul (dfw j))]
      congr 2
      exact Finset.sum_congr rfl fun j _ => cd_mul i (dfv j) (dfw j) x
    calc ∑ i, coordDeriv i (F i) x
        = ∑ i, (coordDeriv i (u i) x * φ x +
            u i x * ∑ j, (coordDeriv i (v j) x * w j x + v j x * coordDeriv i (w j) x)) :=
          Finset.sum_congr rfl fun i _ => h1 i
      _ = (∑ i, coordDeriv i (u i) x) * φ x +
            ∑ i, u i x * ∑ j, (coordDeriv i (v j) x * w j x + v j x * coordDeriv i (w j) x) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = ∑ i, u i x * ∑ j, (coordDeriv i (v j) x * w j x + v j x * coordDeriv i (w j) x) := by
          rw [hdiv x, zero_mul, zero_add]
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
  have hA : Continuous (fun x => ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x) :=
    continuous_finset_sum _ fun i _ => (hu i).continuous.mul
      (continuous_finset_sum _ fun j _ => (hv j).continuous.mul (hcd _ (hw j) i))
  have hB : Continuous (fun x => ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x) :=
    continuous_finset_sum _ fun i _ => (hu i).continuous.mul
      (continuous_finset_sum _ fun j _ => (hw j).continuous.mul (hcd _ (hv j) i))
  have hsum : (∫ x in Set.Icc (0 : Space) 1, ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x) +
      (∫ x in Set.Icc (0 : Space) 1, ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x) = 0 := by
    rw [← integral_add (hA.integrableOn_Icc) (hB.integrableOn_Icc), ← hzero]
    exact setIntegral_congr_fun measurableSet_Icc fun x _ => (hpt x).symm
  unfold convection
  linarith
