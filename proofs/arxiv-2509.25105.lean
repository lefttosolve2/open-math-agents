import OMAStatements.S_arxiv_2509_25105
import Mathlib

-- Credit: @Oceanswave
-- Apply the divergence theorem to u (v · w). The integrals on opposite
-- faces of the cube agree by periodicity. The derivative of u contributes
-- its divergence, leaving the two convection terms with opposite signs.

open OMA.S_arxiv_2509_25105 MeasureTheory Set
open scoped ContDiff
namespace PeriodicConvection

private theorem derivative_cont (g : Space → ℝ) (h : ContDiff ℝ ∞ g) (i : Fin 3) :
    Continuous (coordDeriv i g) :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem periodic_divergence (g : Fin 3 → Space → ℝ)
    (smooth : ∀ i, ContDiff ℝ ∞ (g i)) (periodic : ∀ i, UnitPeriodic (g i)) :
    (∫ x in Icc (0 : Space) 1, ∑ i, coordDeriv i (g i) x) = 0 := by
  have hc : Continuous (fun x => ∑ i, coordDeriv i (g i) x) :=
    continuous_finsetSum _ (fun i _ => derivative_cont _ (smooth i) i)
  have identity := integral_divergence_of_hasFDerivAt_off_countable' (n := 2)
    (0 : Space) 1 (by intro i;exact zero_le_one) g (fun i => fderiv ℝ (g i)) ∅
    countable_empty (fun i => (smooth i).continuous.continuousOn)
    (fun x _ i => ((smooth i).differentiable (by simp) x).hasFDerivAt)
    (hc.continuousOn.integrableOn_compact isCompact_Icc)
  rw [show (∫ x in Icc (0 : Space) 1, ∑ i, coordDeriv i (g i) x) = _ from identity]
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  change g i (Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 1 x) = g i (Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 x)
  have e := periodic i i (Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 x)
  simpa only [Fin.insertNth_apply_same,zero_add,Fin.update_insertNth] using e

private theorem mul_derivative {a b : Space → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (i : Fin 3) (x : Space) :
    coordDeriv i (fun y => a y*b y) x = b x*coordDeriv i a x + a x*coordDeriv i b x := by
  unfold coordDeriv
  rw [fderiv_fun_mul (ha x) (hb x)]
  simp [add_comm]

theorem skew (u v w : Fin 3 → Space → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (pu : ∀ i, UnitPeriodic (u i))
    (pv : ∀ i, UnitPeriodic (v i)) (pw : ∀ i, UnitPeriodic (w i))
    (div : ∀ x, ∑ i, coordDeriv i (u i) x = 0) :
    convection u v w = -convection u w v := by
  let dot := fun x : Space => ∑ j, v j x*w j x
  let flux := fun i x => u i x*dot x
  have hs : ContDiff ℝ ∞ dot := by
    unfold dot;exact ContDiff.sum (fun j _ => (hv j).mul (hw j))
  have periodic : ∀ i, UnitPeriodic (flux i) := by
    intro i k x
    simp only [flux,dot,pu i k x,fun j => pv j k x,fun j => pw j k x]
  have zero := periodic_divergence flux (fun i => (hu i).mul hs) periodic
  have dd (i : Fin 3) (x : Space) : coordDeriv i dot x =
      ∑ j, (w j x * coordDeriv i (v j) x + v j x * coordDeriv i (w j) x) := by
    change fderiv ℝ (fun x => ∑ j, v j x * w j x) x _ = _
    rw [fderiv_fun_sum (fun j _ => ((hv j).mul (hw j)).differentiable (by simp) x)]
    simp only [sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_derivative ((hv j).differentiable (by simp))
      ((hw j).differentiable (by simp)) i x
  let term (a b : Fin 3 → Space → ℝ) (x : Space) := ∑ i, u i x*∑ j, a j x * coordDeriv i (b j) x
  have balance (x : Space) : ∑ i, coordDeriv i (flux i) x = term v w x + term w v x := by
    simp only [flux,mul_derivative ((hu _).differentiable (by simp)) (hs.differentiable (by simp)),dd,
      Finset.sum_add_distrib,mul_add,←Finset.mul_sum,div,mul_zero,zero_add,term]
    ring
  have integ (a b : Fin 3 → Space → ℝ) (ha : ∀ j, ContDiff ℝ ∞ (a j))
      (hb : ∀ j, ContDiff ℝ ∞ (b j)) : IntegrableOn (term a b) (Icc (0:Space) 1) := by
    have hc : Continuous (term a b) := continuous_finsetSum _ (fun i _ => (hu i).continuous.mul
      (continuous_finsetSum _ (fun j _ => (ha j).continuous.mul (derivative_cont _ (hb j) i))))
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [balance] at zero
  rw [integral_add (integ v w hv hw) (integ w v hw hv)] at zero
  change -(∫ x in Icc (0 : Space) 1, term v w x) = - -(∫ x in Icc (0 : Space) 1, term w v x)
  linarith
end PeriodicConvection

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := PeriodicConvection.skew
