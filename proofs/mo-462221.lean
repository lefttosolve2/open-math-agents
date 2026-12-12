import OMAStatements.S_mo_462221
namespace OMAProof_mo_462221
open OMA.S_mo_462221 MeasureTheory Real Set

lemma cubic (t y : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    exp (t*y) ≤ 1 + t*y + (t^2/2) * y^2 + (6*t^3) * exp (2*|y|) := by
  have series (x : ℝ) : exp x - (1 + x + x^2/2) ≤ |x|^3 * exp |x| := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) 3
    norm_num [Finset.sum_range_succ, Nat.factorial, ← Complex.ofReal_exp,
      ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    have he : ((exp x : ℂ) - (1 + (x:ℂ) + ((x^2:ℝ):ℂ)/2)) =
        ((exp x - (1 + x + x^2/2) : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hy := Real.pow_div_factorial_le_exp |y| (abs_nonneg _) 3
  norm_num [Nat.factorial] at hy
  have e : exp (t * |y|) ≤ exp |y| :=
    exp_le_exp.mpr (mul_le_of_le_one_left (abs_nonneg _) ht')
  have p := mul_le_mul (show |y|^3 ≤ 6 * exp |y| by linarith) e
    (exp_pos _).le (by positivity)
  have q := mul_le_mul_of_nonneg_left p (pow_nonneg ht 3)
  have s := series (t*y)
  rw [abs_mul, abs_of_nonneg ht] at s
  rw [two_mul, exp_add]
  linarith


lemma bound {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : E → X → ℝ} {a C : ℝ}
    (h : Moments μ F a C) (u : E) (ht : 0 < ‖u‖) (ht' : ‖u‖ ≤ 1) :
    log (∫ x, exp (F u x) ∂μ) ≤ ‖u‖^2/2 * a + 6*‖u‖^3 * C := by
  obtain ⟨v,hv,hi,hz,hi2,ha,hi3,hc,he⟩ := h u ht ht'
  have h1 : Integrable (fun _ : X => (1:ℝ)) μ := integrable_const _
  have h2 := hi.const_mul ‖u‖
  have h3 := hi2.const_mul (‖u‖^2/2)
  have h4 := hi3.const_mul (6*‖u‖^3)
  have lo := integral_mono (h1.add h2) he (by
    intro x
    change 1 + ‖u‖ * v x ≤ exp (F u x)
    rw [hv, add_comm]
    exact Real.add_one_le_exp _)
  have up := integral_mono he (((h1.add h2).add h3).add h4) (by
    intro x
    change exp (F u x) ≤ _
    rw [hv]
    exact cubic _ _ ht.le ht')
  rw [integral_add' ((h1.add h2).add h3) h4, integral_add' (h1.add h2) h3,
    integral_add' h1 h2] at up
  simp only [Pi.add_apply, integral_add h1 h2, integral_const_mul, hz, mul_zero, add_zero, integral_const,
    probReal_univ, one_smul] at lo up
  have hp := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one lo)
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ ‖u‖^2/2 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 6*‖u‖^3 by positivity)]

end OMAProof_mo_462221


open OMA.S_mo_462221 OMAProof_mo_462221 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_462221.main := by
  intro X E _ _ μ _ F a b C hb hc hgap hm w hw _
  let ρ := min (min 1 (‖w‖ / 2)) ((1 - b*a) / (24*b*C))
  have hg : 0 < 1 - b*a := sub_pos.mpr hgap
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall : ρ ≤ min 1 (‖w‖ / 2) := min_le_left _ _
  have hrad : ρ < ‖w‖ := (hsmall.trans (min_le_right _ _)).trans_lt (by linarith)
  have ball : ∀ u, 0 < ‖u‖ → ‖u‖ ≤ ρ →
      (1 - b * a) / 4 * ‖u‖ ^ 2 ≤ energy μ F b u := by
    intro u hu h
    have l := bound hm u hu (h.trans (hsmall.trans (min_le_left _ _)))
    have hcut : ‖u‖ ≤ (1 - b*a) / (24*b*C) := h.trans (min_le_right _ _)
    have hc' := (le_div_iff₀ (by positivity : 0 < 24*b*C)).mp hcut
    unfold energy
    linarith only [mul_le_mul_of_nonneg_left l hb.le,
      mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖u‖)]
  have sphere : ∀ u : E, ‖u‖ = ρ → (1 - b*a) / 4 * ρ^2 ≤ energy μ F b u := by
    intro u hu
    simpa only [hu] using ball u (hu.symm ▸ hρ) hu.le
  refine ⟨ρ, (1-b*a)/4*ρ^2, hρ, hrad, by positivity, ball, sphere, ?_⟩
  intro γ hγ h0 h1
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hγ.norm
    (show ρ ∈ Icc ‖γ 0‖ ‖γ 1‖ by rw [h0, h1, norm_zero]; exact ⟨hρ.le, hrad.le⟩)
  exact ⟨t, ht, sphere _ he⟩

