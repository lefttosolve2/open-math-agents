import OMAStatements.S_mo_311890
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

-- sech' = -sinh/cosh², sech'' = (-cosh³ + 2 cosh sinh²)/cosh⁴ = sech - 2 sech³ (cosh² - sinh² = 1).

namespace OMA.P311890

open OMA.S_mo_311890 Filter Topology

theorem hQ (x : ℝ) : HasDerivAt Q (-(Real.sinh x) / Real.cosh x ^ 2) x := by
  have := HasDerivAt.inv (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  exact this

theorem dQ : deriv Q = fun x => -(Real.sinh x) / Real.cosh x ^ 2 :=
  funext fun x => (hQ x).deriv

theorem hQ' (x : ℝ) : HasDerivAt (fun x => -(Real.sinh x) / Real.cosh x ^ 2)
    ((-(Real.cosh x) * Real.cosh x ^ 2 - -(Real.sinh x) * (2 * Real.cosh x ^ 1 * Real.sinh x)) /
      (Real.cosh x ^ 2) ^ 2) x := by
  have h1 := HasDerivAt.neg (Real.hasDerivAt_sinh x)
  have h2 := HasDerivAt.pow (n := 2) (Real.hasDerivAt_cosh x)
  have := HasDerivAt.div h1 h2 (pow_ne_zero 2 (Real.cosh_pos x).ne')
  refine HasDerivAt.congr_deriv this ?_
  simp only [Pi.pow_apply, Pi.neg_apply]
  push_cast
  ring

end OMA.P311890

open OMA.S_mo_311890 OMA.P311890 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  refine ⟨?_, fun x => ?_, ?_, fun x => inv_pos.2 (Real.cosh_pos x), ?_⟩
  · exact Real.contDiff_cosh.inv fun x => (Real.cosh_pos x).ne'
  · rw [dQ, (hQ' x).deriv, Q]
    have hc := (Real.cosh_pos x).ne'
    have s2 : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq x]
    have e : -(Real.sinh x) * (2 * Real.cosh x ^ 1 * Real.sinh x) =
        -(2 * Real.cosh x * (Real.cosh x ^ 2 - 1)) := by
      rw [← s2]; ring
    rw [e]
    field_simp
    ring
  · rw [dQ]; simp
  · have h : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun x => ?_) (Real.tendsto_exp_atTop.atTop_div_const two_pos)
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-x)]
    exact tendsto_inv_atTop_zero.comp h
