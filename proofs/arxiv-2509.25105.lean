import OMAStatements.S_arxiv_2509_25105

open scoped ContDiff
open MeasureTheory
open OMA.S_arxiv_2509_25105

namespace OMA.X_arxiv_2509_25105

theorem coordDeriv_mul (i : Fin 3) {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv i (fun y => f y * g y) x = coordDeriv i f x * g x + f x * coordDeriv i g x := by
  unfold coordDeriv
  rw [fderiv_fun_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem coordDeriv_sum (i : Fin 3) {F : Fin 3 → Space → ℝ} {x : Space}
    (hF : ∀ j, DifferentiableAt ℝ (F j) x) :
    coordDeriv i (fun y => ∑ j, F j y) x = ∑ j, coordDeriv i (F j) x := by
  unfold coordDeriv
  rw [fderiv_fun_sum (fun j _ => hF j)]
  simp

theorem continuous_coordDeriv (i : Fin 3) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => coordDeriv i f x) := by
  unfold coordDeriv
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem periodic_face (i : Fin 3) {f : Space → ℝ} (hf : UnitPeriodic f) (y : Fin 2 → ℝ) :
    f (Fin.insertNth i (1 : ℝ) y) = f (Fin.insertNth i (0 : ℝ) y) := by
  have := hf i (Fin.insertNth i (0 : ℝ) y)
  rw [Fin.insertNth_apply_same, Fin.update_insertNth, zero_add] at this
  exact this

end OMA.X_arxiv_2509_25105

open OMA.X_arxiv_2509_25105 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw pu pv pw hdiv
  -- the flux field
  set S : Space → ℝ := fun x => ∑ j, v j x * w j x with hS
  set f : Fin 3 → Space → ℝ := fun i x => u i x * S x with hf
  have hSd : ContDiff ℝ ∞ S := ContDiff.sum fun j _ => (hv j).mul (hw j)
  have hfd : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (hu i).mul hSd
  set A : Space → ℝ := fun x => ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x with hA
  set B : Space → ℝ := fun x => ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x with hB
  have hdivf : ∀ x, ∑ i, fderiv ℝ (f i) x (Pi.single i 1) = A x + B x := by
    intro x
    have h1 : ∀ i, fderiv ℝ (f i) x (Pi.single i 1) =
        coordDeriv i (u i) x * S x + u i x * ∑ j, (coordDeriv i (v j) x * w j x +
          v j x * coordDeriv i (w j) x) := by
      intro i
      have := coordDeriv_mul i (f := u i) (g := S) (x := x)
        ((hu i).differentiable (by simp) x) (hSd.differentiable (by simp) x)
      rw [show fderiv ℝ (f i) x (Pi.single i 1) = coordDeriv i (fun y => u i y * S y) x from rfl,
        this]
      congr 2
      rw [hS, coordDeriv_sum i (fun j => ((hv j).mul (hw j)).differentiable (by simp) x)]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact coordDeriv_mul i ((hv j).differentiable (by simp) x) ((hw j).differentiable (by simp) x)
    simp only [h1, hA, hB, Finset.sum_add_distrib, ← Finset.sum_mul, hdiv x, zero_mul, zero_add,
      mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have pS : UnitPeriodic S := by
    intro i x
    exact Finset.sum_congr rfl fun j _ => by rw [pv j i x, pw j i x]
  have pf : ∀ i, UnitPeriodic (f i) := by
    intro i k x
    show u i _ * S _ = u i x * S x
    rw [pu i k x, pS k x]
  have hAc : Continuous A := continuous_finsetSum _ fun i _ => (hu i).continuous.mul
    (continuous_finsetSum _ fun j _ => (hw j).continuous.mul (continuous_coordDeriv i (hv j)))
  have hBc : Continuous B := continuous_finsetSum _ fun i _ => (hu i).continuous.mul
    (continuous_finsetSum _ fun j _ => (hv j).continuous.mul (continuous_coordDeriv i (hw j)))
  have hdc : Continuous (fun x => ∑ i, fderiv ℝ (f i) x (Pi.single i 1)) :=
    continuous_finsetSum _ fun i _ => continuous_coordDeriv i (hfd i)
  have hthm := integral_divergence_of_hasFDerivAt_off_countable' (0 : Space) 1
    (fun i => by simp) f (fun i x => fderiv ℝ (f i) x) ∅ Set.countable_empty
    (fun i => (hfd i).continuous.continuousOn)
    (fun x _ i => ((hfd i).differentiable (by simp) x).hasFDerivAt)
    (hdc.integrableOn_Icc)
  have hzero : ∀ i : Fin 3, ∀ y : Fin 2 → ℝ,
      f i (Fin.insertNth i ((1 : Space) i) y) = f i (Fin.insertNth i ((0 : Space) i) y) := by
    intro i y
    simp only [Pi.one_apply, Pi.zero_apply]
    exact periodic_face i (pf i) y
  simp only [hzero, sub_self, Finset.sum_const_zero] at hthm
  simp only [hdivf] at hthm
  rw [integral_add hAc.integrableOn_Icc hBc.integrableOn_Icc] at hthm
  show -(∫ x in Set.Icc (0 : Space) 1, B x) = -(-(∫ x in Set.Icc (0 : Space) 1, A x))
  linarith
