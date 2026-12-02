import OMAStatements.S_mo_311890
import Mathlib

open Filter Topology OMA.S_mo_311890

theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  have hc (x : ℝ) : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hd (x : ℝ) : HasDerivAt Q (-Real.sinh x / Real.cosh x ^ 2) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).div (Real.hasDerivAt_cosh x) (hc x)
    have heq : (fun _ : ℝ => (1 : ℝ)) / Real.cosh = Q := by
      funext y
      simp [Q, Pi.div_apply, one_div]
    rw [heq] at h
    simpa [neg_div] using h
  have hderiv : deriv Q = fun x => -Real.sinh x / Real.cosh x ^ 2 :=
    funext fun x => (hd x).deriv
  refine ⟨Real.contDiff_cosh.inv hc, ?_, ?_, fun x => inv_pos.mpr (Real.cosh_pos x), ?_⟩
  · intro x
    have hdd := (((Real.hasDerivAt_sinh x).neg).div
      ((Real.hasDerivAt_cosh x).pow 2) (pow_ne_zero _ (hc x))).deriv
    change deriv (fun t => -Real.sinh t / Real.cosh t ^ 2) x = _ at hdd
    simp only [Pi.pow_apply, Pi.neg_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat] at hdd
    have hformula : deriv (fun t => -Real.sinh t / Real.cosh t ^ 2) x =
        (2 * Real.sinh x ^ 2 - Real.cosh x ^ 2) / Real.cosh x ^ 3 := by
      rw [hdd]
      field_simp [hc x]
      ring
    rw [hderiv, hformula]
    unfold Q
    field_simp [hc x]
    linarith [Real.cosh_sq_sub_sinh_sq x]
  · simp [hderiv]
  · apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono (fun x => ?_) (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
