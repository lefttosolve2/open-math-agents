import OMAStatements.S_mo_238329

/-!
The statement is false. Take `z t = t` and `g t = f t` with `f = expNegInvGlue`, the smooth
function that vanishes on `(-∞, 0]` and is positive on `(0, ∞)`. Then
`arcDeriv z g n t = f⁽ⁿ⁾(t)`.

All derivatives of `f` vanish at `0`: they vanish on the negative half-line and are continuous.
So Taylor's formula with Lagrange remainder gives, for `0 < x`, a point `ξ ∈ (0, x)` with
`f x = f⁽ⁿ⁺¹⁾(ξ) xⁿ⁺¹ / (n + 1)!`.

If `|f⁽ⁿ⁾| ≤ C n! rⁿ` on `[0, 1]` for all `n`, take `x = min 1 (1 / (2 r))`. Then
`f x ≤ C (r x)ⁿ⁺¹ ≤ C / 2ⁿ⁺¹` for every `n`, hence `f x ≤ 0`, contradicting `f x > 0`.
-/

namespace MO238329

open OMA.S_mo_238329 Set

theorem iter_neg (k : ℕ) : ∀ t : ℝ, t < 0 → iteratedDeriv k expNegInvGlue t = 0 := by
  induction k with
  | zero =>
    intro t ht
    rw [iteratedDeriv_zero]
    exact expNegInvGlue.zero_of_nonpos ht.le
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv k expNegInvGlue =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with y hy
      exact ih y hy
    rw [h.deriv_eq, deriv_const]

theorem iter_zero (k : ℕ) : iteratedDeriv k expNegInvGlue 0 = 0 := by
  have hcont : Continuous (iteratedDeriv k expNegInvGlue) :=
    ContDiff.continuous_iteratedDeriv' k expNegInvGlue.contDiff
  have hclosed : IsClosed {t : ℝ | iteratedDeriv k expNegInvGlue t = 0} :=
    isClosed_eq hcont continuous_const
  have hsub : Iio (0 : ℝ) ⊆ {t : ℝ | iteratedDeriv k expNegInvGlue t = 0} :=
    fun t ht => iter_neg k t ht
  have h0 : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
    rw [closure_Iio]
    exact Set.mem_Iic.mpr le_rfl
  exact closure_minimal hsub hclosed h0

theorem taylor_step (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ∃ ξ ∈ Ioo 0 x, expNegInvGlue x
      = iteratedDeriv (n + 1) expNegInvGlue ξ * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hu : uIcc 0 x = Icc 0 x := uIcc_of_le hx.le
  have huo : uIoo 0 x = Ioo 0 x := uIoo_of_lt hx
  have hud : UniqueDiffOn ℝ (Icc 0 x) := uniqueDiffOn_Icc hx
  have heq : ∀ m : ℕ, ∀ y ∈ Icc 0 x,
      iteratedDerivWithin m expNegInvGlue (Icc 0 x) y = iteratedDeriv m expNegInvGlue y :=
    fun m y hy => iteratedDerivWithin_eq_iteratedDeriv hud expNegInvGlue.contDiff.contDiffAt hy
  have hd : DifferentiableOn ℝ (iteratedDerivWithin n expNegInvGlue (Icc 0 x)) (Ioo 0 x) :=
    ((ContDiff.differentiable_iteratedDeriv' n expNegInvGlue.contDiff).differentiableOn).congr
      fun y hy => heq n y (Ioo_subset_Icc_self hy)
  have hT := taylor_mean_remainder_lagrange (f := expNegInvGlue) (x₀ := 0) (x := x) (n := n)
    hx.ne (by rw [hu]; exact expNegInvGlue.contDiff.contDiffOn) (by rw [hu, huo]; exact hd)
  rw [hu, huo] at hT
  obtain ⟨ξ, hξ, h⟩ := hT
  have ht : taylorWithinEval expNegInvGlue n (Icc 0 x) 0 x = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [heq k 0 (left_mem_Icc.mpr hx.le), iter_zero, smul_zero]
  rw [ht, sub_zero, heq (n + 1) ξ (Ioo_subset_Icc_self hξ), sub_zero] at h
  exact ⟨ξ, hξ, h⟩

theorem deriv_z (t : ℝ) : deriv (fun y : ℝ => (y : ℂ)) t = 1 := by
  have h : HasDerivAt (fun y : ℝ => ((id y : ℝ) : ℂ)) ((1 : ℝ) : ℂ) t :=
    (hasDerivAt_id t).ofReal_comp
  rw [Complex.ofReal_one] at h
  exact h.deriv

theorem arc_eq (n : ℕ) :
    arcDeriv (fun t : ℝ => (t : ℂ)) (fun t : ℝ => (expNegInvGlue t : ℂ)) n
      = fun t : ℝ => ((iteratedDeriv n expNegInvGlue t : ℝ) : ℂ) := by
  induction n with
  | zero =>
    funext t
    show ((expNegInvGlue t : ℝ) : ℂ) = ((iteratedDeriv 0 expNegInvGlue t : ℝ) : ℂ)
    rw [iteratedDeriv_zero]
  | succ n ih =>
    funext t
    show deriv (arcDeriv (fun t : ℝ => (t : ℂ)) (fun t : ℝ => (expNegInvGlue t : ℂ)) n) t
        / deriv (fun t : ℝ => (t : ℂ)) t
      = ((iteratedDeriv (n + 1) expNegInvGlue t : ℝ) : ℂ)
    have hF : HasDerivAt (iteratedDeriv n expNegInvGlue)
        (iteratedDeriv (n + 1) expNegInvGlue t) t := by
      rw [iteratedDeriv_succ]
      exact ((ContDiff.differentiable_iteratedDeriv' n expNegInvGlue.contDiff) t).hasDerivAt
    rw [ih, hF.ofReal_comp.deriv, deriv_z, div_one]

end MO238329

open Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238329.main) := by
  intro h
  obtain ⟨C, r, hC, hr, hb⟩ := h (fun t : ℝ => (t : ℂ)) (fun t : ℝ => (expNegInvGlue t : ℂ))
    (fun n => Complex.ofRealCLM.contDiff)
    (fun n => Complex.ofRealCLM.contDiff.comp expNegInvGlue.contDiff)
    Complex.ofReal_injective.injOn
    (fun t _ => by
      rw [MO238329.deriv_z]
      exact one_ne_zero)
  have hb' : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv n expNegInvGlue t| ≤ C * (n.factorial : ℝ) * r ^ n := by
    intro n t ht
    have h1 := hb n t ht
    rw [MO238329.arc_eq n, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have hx0 : 0 < min 1 (1 / (2 * r)) := lt_min one_pos (by positivity)
  have hx1 : min 1 (1 / (2 * r)) ≤ 1 := min_le_left _ _
  have hrx : r * min 1 (1 / (2 * r)) ≤ 1 / 2 := by
    have h1 : min 1 (1 / (2 * r)) ≤ 1 / (2 * r) := min_le_right _ _
    calc r * min 1 (1 / (2 * r)) ≤ r * (1 / (2 * r)) := mul_le_mul_of_nonneg_left h1 hr.le
      _ = 1 / 2 := by field_simp
  have hrx0 : 0 ≤ r * min 1 (1 / (2 * r)) := mul_nonneg hr.le hx0.le
  have hfx : 0 < expNegInvGlue (min 1 (1 / (2 * r))) := expNegInvGlue.pos_of_pos hx0
  have hbound : ∀ n : ℕ, expNegInvGlue (min 1 (1 / (2 * r))) ≤ C * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    obtain ⟨ξ, hξ, hT⟩ := MO238329.taylor_step _ hx0 n
    have hξ1 : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ.1.le, le_trans hξ.2.le hx1⟩
    have h1 := hb' (n + 1) ξ hξ1
    have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    have hxn : (0 : ℝ) ≤ min 1 (1 / (2 * r)) ^ (n + 1) := pow_nonneg hx0.le _
    have h2 : iteratedDeriv (n + 1) expNegInvGlue ξ * min 1 (1 / (2 * r)) ^ (n + 1)
        ≤ (C * ((n + 1).factorial : ℝ) * r ^ (n + 1)) * min 1 (1 / (2 * r)) ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) h1) hxn
    calc expNegInvGlue (min 1 (1 / (2 * r)))
        = iteratedDeriv (n + 1) expNegInvGlue ξ * min 1 (1 / (2 * r)) ^ (n + 1)
            / ((n + 1).factorial : ℝ) := hT
      _ ≤ (C * ((n + 1).factorial : ℝ) * r ^ (n + 1)) * min 1 (1 / (2 * r)) ^ (n + 1)
            / ((n + 1).factorial : ℝ) := div_le_div_of_nonneg_right h2 hfac.le
      _ = C * (r * min 1 (1 / (2 * r))) ^ (n + 1) := by
          rw [mul_pow]
          field_simp
      _ ≤ C * (1 / 2 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrx0 hrx _) hC.le
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < expNegInvGlue (min 1 (1 / (2 * r))) / C by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h3 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  have h4 : C * (1 / 2 : ℝ) ^ n < expNegInvGlue (min 1 (1 / (2 * r))) := by
    rw [lt_div_iff₀ hC] at hn
    linarith
  have h5 := hbound n
  nlinarith
