import OMAStatements.S_mo_311890
import Mathlib
open OMA.S_mo_311890
open Filter Topology
namespace OMAAux_S_mo_311890
open Filter Topology
theorem main_aux :
    ContDiff ℝ 2 Q ∧ (∀ x, deriv (deriv Q) x + 2 * Q x ^ 3 - Q x = 0) ∧ deriv Q 0 = 0 ∧
      (∀ x, 0 < Q x) ∧ Tendsto Q atTop (𝓝 0)  := by
  have hQ : Q = fun x => (Real.cosh x)⁻¹ := rfl
  have hne : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  have h1 : deriv Q = fun x => -Real.sinh x / Real.cosh x ^ 2 := by
    funext x
    rw [hQ]
    exact ((Real.hasDerivAt_cosh x).inv (hne x)).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ]
    exact Real.contDiff_cosh.inv hne
  · intro x
    have h2 : HasDerivAt (fun x => -Real.sinh x / Real.cosh x ^ 2)
        ((-Real.cosh x * Real.cosh x ^ 2 - -Real.sinh x * (2 * Real.cosh x ^ 1 * Real.sinh x)) /
          (Real.cosh x ^ 2) ^ 2) x :=
      (Real.hasDerivAt_sinh x).neg.div ((Real.hasDerivAt_cosh x).pow 2) (pow_ne_zero _ (hne x))
    rw [h1, h2.deriv, hQ]
    have h3 := Real.cosh_sq x
    have h4 := hne x
    field_simp
    linear_combination (-2 : ℝ) * h3
  · rw [h1]; simp
  · intro x
    exact inv_pos.mpr (Real.cosh_pos x)
  · rw [hQ]
    refine tendsto_inv_atTop_zero.comp ?_
    refine tendsto_atTop_mono (fun x => ?_)
      (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))
    rw [Real.cosh_eq]
    have := (Real.exp_pos (-x)).le
    linarith
end OMAAux_S_mo_311890

theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by exact @OMAAux_S_mo_311890.main_aux
