import OMAStatements.S_mo_464624

namespace OMA.S_mo_464624

theorem kernel_cont : Continuous kernel := by
  unfold kernel
  have h1 : Continuous fun x : ℝ => (1 - x) * Real.log (1 - x) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  fun_prop

theorem kernel_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ kernel x := by
  unfold kernel
  apply mul_nonneg _ (Real.exp_pos _).le
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · positivity
  · nlinarith [Real.pi_pos]

noncomputable def H (q : ℕ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..1, y^q * kernel (x*y)

noncomputable def G (q : ℕ) (x : ℝ) : ℝ := ∫ z in (0:ℝ)..x, z^q * kernel z

theorem H_cont (q : ℕ) : Continuous (H q) := by
  unfold H
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have := kernel_cont
  fun_prop

theorem H_eq (q : ℕ) {x : ℝ} (hx : x ≠ 0) : H q x = G q x / x^(q+1) := by
  unfold H G
  have : ∀ y : ℝ, y^q * kernel (x*y) = (fun z => (z/x)^q * kernel z) (x*y) := by
    intro y; simp only; congr 2; field_simp
  rw [intervalIntegral.integral_congr (fun y _ => this y),
    intervalIntegral.integral_comp_mul_left (fun z => (z/x)^q * kernel z) hx]
  simp only [mul_zero, mul_one, smul_eq_mul]
  have h2 : ∀ z : ℝ, (z/x)^q * kernel z = (z^q * kernel z) / x^q := by
    intro z; rw [div_pow]; ring
  simp_rw [h2]
  rw [intervalIntegral.integral_div]
  field_simp
  ring

theorem G_deriv (q : ℕ) (x : ℝ) : HasDerivAt (G q) (x^q * kernel x) x := by
  unfold G
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (by have := kernel_cont; fun_prop : Continuous fun z : ℝ => z^q * kernel z).intervalIntegrable _ _
  · exact (by have := kernel_cont; fun_prop : Continuous fun z : ℝ => z^q * kernel z).stronglyMeasurableAtFilter _ _
  · exact (by have := kernel_cont; fun_prop : Continuous fun z : ℝ => z^q * kernel z).continuousAt

theorem mixed_eq (p q : ℕ) : mixed p q = ∫ x in (0:ℝ)..1, x^p * H q x := by
  unfold mixed H
  congr 1; ext x
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext y; ring

theorem Phi_deriv (p q : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y^(p+1) * H q y) (((p:ℝ) - q) * (x^p * H q x) + x^p * kernel x) x := by
  have hev : (fun y => y^(p+1) * G q y / y^(q+1)) =ᶠ[nhds x] (fun y => y^(p+1) * H q y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [H_eq q hy.ne']; ring
  have hd := (((hasDerivAt_pow (p+1) x).mul (G_deriv q x)).div (hasDerivAt_pow (q+1) x)
    (pow_ne_zero _ hx.ne'))
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [H_eq q hx.ne']
  have hx0 := hx.ne'
  simp only [Pi.mul_apply, Pi.div_apply, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

theorem key (p q : ℕ) : ((p:ℝ) - q) * mixed p q + moment p = moment q := by
  have hc : Continuous fun x => ((p:ℝ) - q) * (x^p * H q x) + x^p * kernel x := by
    have := kernel_cont; have := H_cont q; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one' ℝ)
    (f := fun y => y^(p+1) * H q y)
    (by have := H_cont q; exact (by fun_prop : Continuous fun y : ℝ => y^(p+1) * H q y).continuousOn)
    (fun x hx => Phi_deriv p q hx.1) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul] at hftc
  · simp only [one_pow, one_mul, ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_mul, sub_zero] at hftc
    have h1 : H q 1 = moment q := by unfold H moment; simp
    rw [mixed_eq, ← h1, ← hftc]
    rfl
  · have := H_cont q; exact (by fun_prop : Continuous fun x : ℝ => ((p:ℝ) - q) * (x^p * H q x)).intervalIntegrable _ _
  · have := kernel_cont; exact (by fun_prop : Continuous fun x : ℝ => x^p * kernel x).intervalIntegrable _ _

theorem part1 (p q : ℕ) (hpq : p ≠ q) : mixed p q = divided p q := by
  have h := key p q
  have hne : ((p:ℝ) - q) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
  unfold divided
  field_simp
  linarith

theorem diff_eq (p : ℕ) : ∀ j i, difference (fun i => ∫ x in (0:ℝ)..1, x^(p+1+i) * H p x) j i
    = ∫ x in (0:ℝ)..1, x^(p+1+i) * (1-x)^j * H p x := by
  intro j
  induction j with
  | zero => intro i; simp [difference]
  | succ j ih =>
    intro i
    simp only [difference, ih]
    rw [← intervalIntegral.integral_sub]
    · congr 1; ext x; ring
    all_goals
      have := H_cont p
      exact (by fun_prop : Continuous fun x : ℝ => _).intervalIntegrable _ _

theorem H_nonneg (p : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ H p x := by
  unfold H
  apply intervalIntegral.integral_nonneg zero_le_one
  intro y hy
  exact mul_nonneg (pow_nonneg hy.1 _) (kernel_nonneg (mul_nonneg h0 hy.1)
    (by nlinarith [hy.1, hy.2]))

theorem int_one_sub_pow (N : ℕ) : ∫ x in (0:ℝ)..1, (1-x)^N = 1 / ((N:ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x^N)]
  simp [integral_pow]

end OMA.S_mo_464624

open OMA.S_mo_464624 in
theorem OMA.solution : type_of% @OMA.S_mo_464624.main := by
  refine ⟨fun p q _ _ hpq => part1 p q hpq, ?_⟩
  intro p hp
  have hfun : (fun i => divided (p+1+i) p) = fun i => ∫ x in (0:ℝ)..1, x^(p+1+i) * H p x := by
    funext i; rw [← part1 _ _ (by omega), mixed_eq]
  rw [hfun]
  simp only [diff_eq, add_zero]
  have hHc := H_cont p
  have hnn : ∀ j, 0 ≤ ∫ x in (0:ℝ)..1, x^(p+1) * (1-x)^j * H p x := by
    intro j
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    exact mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (by linarith [hx.2]) _))
      (H_nonneg p hx.1 hx.2)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  set R : ℕ → ℝ := fun N => ∫ x in (0:ℝ)..1, x^p * (1-x)^N * H p x with hR
  have hsum : ∀ N, ∑ j ∈ Finset.range N, ∫ x in (0:ℝ)..1, x^(p+1) * (1-x)^j * H p x
      = mixed p p - R N := by
    intro N
    rw [← intervalIntegral.integral_finset_sum, mixed_eq, hR, ← intervalIntegral.integral_sub]
    · congr 1; ext x
      have hg := geom_sum_mul (1-x) N
      rw [show ∑ j ∈ Finset.range N, x^(p+1) * (1-x)^j * H p x
          = x^(p+1) * (∑ j ∈ Finset.range N, (1-x)^j) * H p x by
        rw [Finset.mul_sum, Finset.sum_mul]]
      linear_combination (-x^p * H p x) * hg
    · exact (by fun_prop : Continuous fun x : ℝ => x^p * H p x).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun x : ℝ => x^p * (1-x)^N * H p x).intervalIntegrable _ _
    · intro j _
      exact (by fun_prop : Continuous fun x : ℝ => x^(p+1) * (1-x)^j * H p x).intervalIntegrable _ _
  simp_rw [hsum]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun x => x^p * H p x) (by fun_prop)
  have hR0 : ∀ N, 0 ≤ R N := by
    intro N
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    exact mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (by linarith [hx.2]) _))
      (H_nonneg p hx.1 hx.2)
  have hRM : ∀ N, R N ≤ M * (1 / ((N:ℝ)+1)) := by
    intro N
    rw [← int_one_sub_pow, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (by fun_prop : Continuous fun x : ℝ => x^p * (1-x)^N * H p x).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun x : ℝ => M * (1-x)^N).intervalIntegrable _ _
    · intro x hx
      have h1 := hM x hx
      have h2 : x^p * H p x ≤ M := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using h1)
      have h3 : 0 ≤ (1-x)^N := pow_nonneg (by linarith [hx.2]) _
      nlinarith
  have hRt : Filter.Tendsto R Filter.atTop (nhds 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hR0 hRM
  simpa using (tendsto_const_nhds (x := mixed p p)).sub hRt
