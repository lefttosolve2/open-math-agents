import OMAStatements.S_mo_336959

open Filter
open scoped Topology

namespace OMA.X_mo_336959

open OMA.S_mo_336959

lemma phase_norm (n : ℕ) : ‖phase n‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma exp_diff (s t : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ ≤ |s - t| := by
  have heq : Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one, Complex.ofReal_sub]
    congr 2
    ring
  rw [heq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)

lemma log_difference {s t : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    0 ≤ Real.log s - Real.log t ∧ Real.log s - Real.log t ≤ (s - t) / t := by
  have hs0 := ht.trans_le hs
  refine ⟨sub_nonneg.mpr (Real.log_le_log ht hs), ?_⟩
  rw [← Real.log_div hs0.ne' ht.ne', sub_div, div_self ht.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hs0 ht)

lemma weighted_phase_step {n : ℕ} (hn : 2 ≤ n) :
    ‖((n : ℂ) + 1) * (phase (n + 1) - phase n)‖ ≤
      (2 * Real.pi) / Real.log n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have h₁ := log_difference hn0 (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
  have h₂ := log_difference hl (sub_nonneg.mp h₁.1)
  have h₂' : Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) ≤
      (1 / (n : ℝ)) / Real.log n := by
    apply h₂.2.trans (div_le_div_of_nonneg_right _ hl.le)
    simpa using h₁.2
  have hphase : ‖phase (n + 1) - phase n‖ ≤ Real.pi * ((1 / (n : ℝ)) / Real.log n) := by
    simpa only [phase, Nat.cast_succ] using
      (exp_diff (Real.pi * Real.log (Real.log ((n : ℝ) + 1))) (Real.pi * Real.log (Real.log n))).trans
        (by rw [← mul_sub, abs_of_nonneg (mul_nonneg Real.pi_pos.le h₂.1)]
            exact mul_le_mul_of_nonneg_left h₂' Real.pi_pos.le)
  calc
    _ = ((n : ℝ) + 1) * ‖phase (n + 1) - phase n‖ := by
      rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ ((n : ℝ) + 1) * (Real.pi * ((1 / (n : ℝ)) / Real.log n)) :=
      mul_le_mul_of_nonneg_left hphase (by positivity)
    _ ≤ _ := by
      rw [show ((n : ℝ) + 1) * (Real.pi * ((1 / (n : ℝ)) / Real.log n)) =
        Real.pi / Real.log n * (((n : ℝ) + 1) / n) by ring]
      have hratio : ((n : ℝ) + 1) / n ≤ 2 := (div_le_iff₀ hn0).mpr (by linarith)
      simpa only [mul_comm (Real.pi / Real.log n) 2, mul_div_assoc] using
        mul_le_mul_of_nonneg_left hratio (div_nonneg Real.pi_pos.le hl.le)

noncomputable def trimmed (n : ℕ) : ℂ := if 2 ≤ n then phase n else 0

noncomputable def difference (n : ℕ) : ℂ := ((n : ℂ) + 1) * (trimmed (n + 1) - trimmed n)

lemma difference_limit : Tendsto difference atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_inv_atTop_zero.comp hlog).const_mul (2 * Real.pi)
  have h' : Tendsto (fun n : ℕ => (2 * Real.pi) / Real.log n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using h
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ h'
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [difference, trimmed, if_pos hn, if_pos (hn.trans (Nat.le_succ n))]
  exact weighted_phase_step hn

lemma summation_by_parts (n : ℕ) :
    (∑ j ∈ Finset.range n, difference j) =
      (n : ℂ) * trimmed n - ∑ j ∈ Finset.range n, trimmed j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, difference, Nat.cast_succ]
    ring

lemma partial_as_trimmed (n : ℕ) :
    partialSum n = ∑ j ∈ Finset.range (n + 1), trimmed j := by
  unfold partialSum trimmed
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
  omega

lemma inv_nat_complex : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ))

lemma phase_quotient_limit : Tendsto (fun n : ℕ => phase n / (n : ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_div, phase_norm, Complex.norm_natCast] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma normalised_limit : Tendsto (fun n : ℕ => partialSum n / (n : ℂ) - phase n) atTop (𝓝 0) := by
  have hc := difference_limit.cesaro_smul
  have hs : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, difference j) / (n : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]
      using hc
  have hh := phase_quotient_limit.sub hs
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [partial_as_trimmed, Finset.sum_range_succ, summation_by_parts, trimmed, if_pos hn]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  <;> ring

end OMA.X_mo_336959

theorem OMA.solution : type_of% @OMA.S_mo_336959.main := by
  open OMA.S_mo_336959 OMA.X_mo_336959 in
  refine ⟨?_, normalised_limit⟩
  rintro ⟨z, hz⟩
  have hzero : Tendsto (fun n : ℕ => partialSum n / (n : ℂ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hz.mul inv_nat_complex
  have hphas := hzero.sub normalised_limit
  simp only [sub_zero, sub_sub_cancel] at hphas
  have hnorm := hphas.norm
  simp only [phase_norm, norm_zero] at hnorm
  exact zero_ne_one (tendsto_nhds_unique hnorm tendsto_const_nhds)
