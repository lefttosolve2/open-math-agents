import OMAStatements.S_mo_311890
import Mathlib

-- Problem: mo-311890, Q = sech solves Q'' + 2 Q^3 - Q = 0, is even-critical, positive and decays
-- Upstream: formal-conjectures statements/mo-311890.lean:0 (declaration OMA.S_mo_311890.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  have hc : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  have hd1 : ∀ x : ℝ, HasDerivAt OMA.S_mo_311890.Q (-Real.sinh x / Real.cosh x ^ 2) x :=
    fun x => (Real.hasDerivAt_cosh x).inv (hc x)
  have hderiv : deriv OMA.S_mo_311890.Q = fun x => -Real.sinh x / Real.cosh x ^ 2 :=
    funext fun x => (hd1 x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (fun x => -Real.sinh x / Real.cosh x ^ 2)
      ((Real.cosh x ^ 2 - 2) / Real.cosh x ^ 3) x := by
    intro x
    have h1 : HasDerivAt (fun y => -Real.sinh y / Real.cosh y ^ 2)
        ((-Real.cosh x * Real.cosh x ^ 2 -
          (-Real.sinh x) * ((2 : ℕ) * Real.cosh x ^ (2 - 1) * Real.sinh x)) /
            (Real.cosh x ^ 2) ^ 2) x :=
      ((Real.hasDerivAt_sinh x).neg).div ((Real.hasDerivAt_cosh x).pow 2)
        (pow_ne_zero 2 (hc x))
    refine h1.congr_deriv ?_
    have hs2 : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by rw [Real.cosh_sq x]; ring
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 (hc x))) (pow_ne_zero 3 (hc x))]
    push_cast
    simp only [Nat.add_one_sub_one, pow_one]
    linear_combination (2 * Real.cosh x ^ 4) * hs2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_cosh.inv hc
  · intro x
    rw [hderiv, (hd2 x).deriv]
    unfold OMA.S_mo_311890.Q
    have := hc x
    field_simp
    ring
  · rw [hderiv]
    simp
  · intro x
    exact inv_pos.mpr (Real.cosh_pos x)
  · have h1 : Filter.Tendsto Real.cosh Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun x => ?_)
        (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      rw [Real.cosh_eq]
      have h2 := Real.add_one_le_exp x
      have h3 := Real.exp_pos (-x)
      simp only [id]
      linarith
    exact tendsto_inv_atTop_zero.comp h1
