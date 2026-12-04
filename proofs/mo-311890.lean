import OMAStatements.S_mo_311890
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  have hQ : OMA.S_mo_311890.Q = fun x => (Real.cosh x)⁻¹ := rfl
  have hne : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  have hd1 : ∀ x : ℝ, HasDerivAt OMA.S_mo_311890.Q (-Real.sinh x / Real.cosh x ^ 2) x := by
    intro x
    rw [hQ]
    exact (Real.hasDerivAt_cosh x).fun_inv (hne x)
  have hderiv : deriv OMA.S_mo_311890.Q = fun x => -Real.sinh x / Real.cosh x ^ 2 :=
    funext fun x => (hd1 x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (fun x => -Real.sinh x / Real.cosh x ^ 2)
      ((-Real.cosh x * Real.cosh x ^ 2 - (-Real.sinh x) * (2 * Real.cosh x * Real.sinh x))
        / (Real.cosh x ^ 2) ^ 2) x := by
    intro x
    have h := (Real.hasDerivAt_sinh x).fun_neg.fun_div ((Real.hasDerivAt_cosh x).fun_pow 2)
      (pow_ne_zero 2 (hne x))
    exact h.congr_deriv (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ]
    exact Real.contDiff_cosh.inv hne
  · intro x
    rw [hderiv, (hd2 x).deriv]
    simp only [hQ]
    have h := Real.cosh_sq x
    have hc := hne x
    field_simp
    linear_combination (-2 : ℝ) * h
  · rw [hderiv]
    simp
  · intro x
    exact inv_pos.mpr (Real.cosh_pos x)
  · have h : Filter.Tendsto Real.cosh Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun x => ?_)
        (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))
      rw [Real.cosh_eq]
      have := Real.exp_pos (-x)
      linarith
    rw [hQ]
    exact h.inv_tendsto_atTop
