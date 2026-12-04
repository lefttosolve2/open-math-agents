import OMAStatements.S_arxiv_2509_25105
import Mathlib

open MeasureTheory Set
open OMA.S_arxiv_2509_25105
open scoped ContDiff

private lemma dc {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) : Continuous (coordDeriv i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma flux (F : Fin 3 → Space → ℝ) (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp : ∀ i, UnitPeriodic (F i)) :
    (∫ x in Icc (0 : Space) 1, ∑ i, coordDeriv i (F i) x) = 0 := by
  have hb (i : Fin 3) (x : Fin 2 → ℝ) : F i (i.insertNth 1 x) = F i (i.insertNth 0 x) := by
    simpa only [Fin.insertNth_apply_same, zero_add, Fin.update_insertNth] using hp i i (i.insertNth 0 x)
  have h := integral_divergence_of_hasFDerivAt_off_countable (n := 2) 0 1 (by norm_num) (fun x i => F i x)
    (fun x => ContinuousLinearMap.pi fun i => fderiv ℝ (F i) x) ∅ countable_empty
    (continuous_pi (fun i => (hF i).continuous)).continuousOn
    (fun x _ => hasFDerivAt_pi.mpr fun i => ((hF i).differentiable (by simp) x).hasFDerivAt)
    ((continuous_finset_sum _ fun i _ => dc (hF i) i).integrableOn_Icc)
  simpa only [ContinuousLinearMap.pi_apply, Pi.one_apply, Pi.zero_apply, hb, sub_self, Finset.sum_const_zero, coordDeriv] using h

private lemma dm {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space) : coordDeriv i (fun y => f y * g y) x = f x * coordDeriv i g x + g x * coordDeriv i f x := by
  simp [coordDeriv, fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

private lemma ds (f : Fin 3 → Space → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (i : Fin 3) (x : Space) : coordDeriv i (fun y => ∑ j, f j y) x = ∑ j, coordDeriv i (f j) x := by
  simp [coordDeriv, fderiv_fun_sum (fun j _ => (hf j).differentiable (by simp) x)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw pu pv pw hd
  let F := fun i (x : Space) => u i x * ∑ j, v j x * w j x
  have hs : ContDiff ℝ ∞ (fun x => ∑ j, v j x * w j x) := ContDiff.sum fun j _ => (hv j).mul (hw j)
  have h := flux F (fun i => (hu i).mul hs) (by
    intro i k x
    simp only [F, pu i k x, pv _ k x, pw _ k x])
  let A := fun (v w : Fin 3 → Space → ℝ) (x : Space) => ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x
  have he (x : Space) : ∑ i, coordDeriv i (F i) x = A v w x + A w v x := by
    simp only [F, dm (hu _) hs, ds (fun j x => v j x * w j x) (fun j => (hv j).mul (hw j)), dm (hv _) (hw _), A, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, hd, mul_zero, add_zero]
  have hi (v w : Fin 3 → Space → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hw : ∀ j, ContDiff ℝ ∞ (w j)) : IntegrableOn (A v w) (Icc (0 : Space) 1) :=
    (continuous_finset_sum _ fun i _ => (hu i).continuous.mul (continuous_finset_sum _ fun j _ => (hv j).continuous.mul (dc (hw j) i))).integrableOn_Icc
  simp_rw [he] at h
  rw [integral_add (hi v w hv hw) (hi w v hw hv)] at h
  change -(∫ x in Icc (0 : Space) 1, A v w x) = - -(∫ x in Icc (0 : Space) 1, A w v x)
  linarith
