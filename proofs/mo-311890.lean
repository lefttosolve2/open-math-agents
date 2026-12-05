import OMAStatements.S_mo_311890
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace OMA.P_mo_311890

open OMA.S_mo_311890 Filter Topology

private lemma cosh_ne_zero (x : ℝ) : Real.cosh x ≠ 0 :=
  ne_of_gt (Real.cosh_pos x)

private lemma hasDerivAt_Q (x : ℝ) :
    HasDerivAt Q (-Real.sinh x / Real.cosh x ^ 2) x := by
  unfold Q
  have h := (Real.hasDerivAt_cosh x).inv (cosh_ne_zero x)
  exact h.congr_deriv (by ring)

private lemma deriv_Q_eq : deriv Q = fun x => -Real.sinh x / Real.cosh x ^ 2 :=
  funext fun x => (hasDerivAt_Q x).deriv

private lemma hasDerivAt_deriv_Q (x : ℝ) :
    HasDerivAt (deriv Q) (Q x - 2 * Q x ^ 3) x := by
  rw [deriv_Q_eq]
  have hnum : HasDerivAt (fun t => -Real.sinh t) (-Real.cosh x) x :=
    (Real.hasDerivAt_sinh x).neg
  have hden : HasDerivAt (fun t => Real.cosh t ^ 2) (2 * Real.cosh x * Real.sinh x) x := by
    have h := (Real.hasDerivAt_cosh x).pow 2
    exact h.congr_deriv (by ring)
  have hq := hnum.div hden (pow_ne_zero 2 (cosh_ne_zero x))
  refine hq.congr_deriv ?_
  have hc := cosh_ne_zero x
  have hpyth : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  unfold Q
  field_simp [hc]
  rw [hpyth]
  ring

theorem solution : type_of% @OMA.S_mo_311890.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Q
    exact Real.contDiff_cosh.inv (fun x => cosh_ne_zero x)
  · intro x
    rw [(hasDerivAt_deriv_Q x).deriv]
    ring
  · rw [deriv_Q_eq]
    simp
  · intro x
    exact inv_pos.mpr (Real.cosh_pos x)
  · unfold Q
    have hcosh : Tendsto Real.cosh atTop atTop :=
      tendsto_atTop_mono (fun x => by
        have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
        rw [Real.cosh_eq]
        linarith) (Real.tendsto_exp_atTop.atTop_div_const (r := (2 : ℝ)) (by norm_num))
    exact tendsto_inv_atTop_zero.comp hcosh

end OMA.P_mo_311890

theorem OMA.solution : type_of% @OMA.S_mo_311890.main :=
  OMA.P_mo_311890.solution
