import OMAStatements.S_mo_353785
import Mathlib

open OMA.S_mo_353785 MeasureTheory

namespace OMA.X_mo_353785

theorem sqw_piece (q : ℕ) (hq : 0 < q) (j : ℕ) (x : ℝ)
    (h1 : (j : ℝ) / (2 * q) < x) (h2 : x < ((j : ℝ) + 1) / (2 * q)) :
    sqw (q * x) = (-1) ^ j := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [lt_div_iff₀ (by positivity)] at h2
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · have hfl : ⌊(q : ℝ) * x⌋ = (i : ℤ) :=
      Int.floor_eq_iff.2 ⟨by push_cast at h1 ⊢; nlinarith, by push_cast at h2 ⊢; nlinarith⟩
    have hf : Int.fract ((q : ℝ) * x) = q * x - i := by rw [← Int.self_sub_floor, hfl]; simp
    unfold sqw
    rw [hf, if_pos ⟨by push_cast at h1; nlinarith, by push_cast at h2; nlinarith⟩, pow_mul]
    simp
  · have hfl : ⌊(q : ℝ) * x⌋ = (i : ℤ) :=
      Int.floor_eq_iff.2 ⟨by push_cast at h1 ⊢; nlinarith, by push_cast at h2 ⊢; nlinarith⟩
    have hf : Int.fract ((q : ℝ) * x) = q * x - i := by rw [← Int.self_sub_floor, hfl]; simp
    unfold sqw
    rw [hf, if_neg (by push_cast at h1; intro h; nlinarith [h.2]),
      if_pos (by push_cast at h1; nlinarith), pow_succ, pow_mul]
    simp

theorem sqw_meas : Measurable sqw := by
  unfold sqw
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact (measurableSet_lt measurable_const measurable_fract).inter
      (measurableSet_lt measurable_fract measurable_const)
  · exact measurableSet_lt measurable_const measurable_fract

theorem sqw_abs (x : ℝ) : |sqw x| ≤ 1 := by
  unfold sqw; split_ifs <;> norm_num

noncomputable def E (n : ℤ) (x : ℝ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * n) * x)

theorem cne (n : ℤ) (hn : n ≠ 0) : -(2 * (Real.pi : ℂ) * Complex.I * n) ≠ 0 := by
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [this, Complex.I_ne_zero, hn]

theorem intE (n : ℤ) (hn : n ≠ 0) (a b : ℝ) :
    ∫ x in a..b, E n x = (E n b - E n a) / (-(2 * Real.pi * Complex.I * n)) := by
  unfold E; exact integral_exp_mul_complex (cne n hn)

theorem E_cont (n : ℤ) : Continuous (E n) := by
  unfold E; fun_prop

theorem E_norm (n : ℤ) (x : ℝ) : ‖E n x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  simp

theorem prod_ii (n : ℤ) (q : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => E n x * (sqw (q * x) : ℂ)) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · exact ((E_cont n).measurable.mul (Complex.measurable_ofReal.comp
      (sqw_meas.comp (measurable_const.mul measurable_id)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    show ‖E n x * (sqw (q * x) : ℂ)‖ ≤ 1
    rw [norm_mul, E_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact sqw_abs _

theorem J_split (q : ℕ) (hq : 0 < q) (n : ℤ) :
    ∫ x in (0 : ℝ)..1, E n x * (sqw (q * x) : ℂ) =
      ∑ j ∈ Finset.range (2 * q), (-1 : ℂ) ^ j *
        ∫ x in ((j : ℝ) / (2 * q))..(((j : ℝ) + 1) / (2 * q)), E n x := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) / (2 * q)) (n := 2 * q) (μ := volume)
    (f := fun x => E n x * (sqw (q * x) : ℂ)) (fun k _ => prod_ii n q _ _)
  simp only [Nat.cast_zero, zero_div] at hs
  rw [show ((2 * q : ℕ) : ℝ) / (2 * q) = 1 by push_cast; field_simp] at hs
  rw [← hs]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← intervalIntegral.integral_const_mul]
  rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring]
  have hle : (j : ℝ) / (2 * q) ≤ ((j : ℝ) + 1) / (2 * q) := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ ((j : ℝ) + 1) / (2 * q) := by
    rw [ae_iff]; simp
  filter_upwards [hne] with x hx hmem
  rw [Set.uIoc_of_le (by push_cast; exact hle)] at hmem
  push_cast at hmem
  rw [sqw_piece q hq j x hmem.1 (lt_of_le_of_ne hmem.2 hx)]
  push_cast; ring

theorem negω (q : ℕ) (hq : 0 < q) (n : ℤ) :
    -Complex.exp (-(2 * Real.pi * Complex.I * n) / (2 * q)) = 1 ↔ ∃ k : ℤ, n = q * (2 * k + 1) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  have e : -Complex.exp (-(2 * Real.pi * Complex.I * n) / (2 * q)) =
      Complex.exp (Real.pi * Complex.I + -(2 * Real.pi * Complex.I * n) / (2 * q)) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have h2 : (Real.pi : ℂ) * Complex.I * ((q : ℂ) - n - 2 * m * q) = 0 := by
      have : (Real.pi : ℂ) * Complex.I + -(2 * Real.pi * Complex.I * n) / (2 * q) =
          (Real.pi : ℂ) * Complex.I * ((q : ℂ) - n) / q := by field_simp; ring
      rw [this, div_eq_iff hq0] at hm
      linear_combination hm
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hpi
    · have : ((q : ℤ) - n - 2 * m * q : ℤ) = 0 := by exact_mod_cast h
      linarith
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    push_cast
    field_simp
    ring

open Classical in
theorem geo (q : ℕ) (hq : 0 < q) (n : ℤ) (hn : n ≠ 0) :
    ∑ j ∈ Finset.range (2 * q), (-1 : ℂ) ^ j *
        ((E n (((j : ℝ) + 1) / (2 * q)) - E n ((j : ℝ) / (2 * q))) /
          (-(2 * Real.pi * Complex.I * n))) =
      if ∃ k : ℤ, n = q * (2 * k + 1) then 2 * q / (Real.pi * Complex.I * n) else 0 := by
  set c : ℂ := -(2 * Real.pi * Complex.I * n) with hc
  set ω := Complex.exp (c / (2 * q)) with hω
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hE : ∀ j : ℕ, E n ((j : ℝ) / (2 * q)) = ω ^ j := fun j => by
    unfold E; rw [hω, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp; rw [hc]; ring
  have hE1 : ∀ j : ℕ, E n (((j : ℝ) + 1) / (2 * q)) = ω ^ (j + 1) := fun j => by
    rw [← hE (j + 1)]; push_cast; rfl
  have hterm : ∀ j : ℕ, (-1 : ℂ) ^ j * ((E n (((j : ℝ) + 1) / (2 * q)) - E n ((j : ℝ) / (2 * q))) / c)
      = (ω - 1) / c * (-ω) ^ j := fun j => by
    rw [hE, hE1, neg_pow]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hcne : c ≠ 0 := cne n hn
  by_cases h : -ω = 1
  · rw [if_pos ((negω q hq n).1 h)]
    have hω1 : ω = -1 := by linear_combination -h
    have hs : ∑ j ∈ Finset.range (2 * q), (-ω) ^ j = 2 * q := by rw [h]; simp
    rw [hs, hω1, hc]
    have : (Real.pi : ℂ) * Complex.I * n ≠ 0 := by
      have := hcne; rw [hc] at this; intro h0; apply this; linear_combination -2 * h0
    field_simp; ring
  · rw [if_neg (fun h' => h ((negω q hq n).2 h')), geom_sum_eq h]
    have : (-ω) ^ (2 * q) = 1 := by
      rw [pow_mul, neg_sq, ← pow_mul, hω, ← Complex.exp_nat_mul]
      rw [show ((2 * q : ℕ) : ℂ) * (c / (2 * q)) = (-n : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; rw [hc]; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [this, sub_self, zero_div, mul_zero]

theorem alt_sum (q : ℕ) : ∑ j ∈ Finset.range (2 * q), (-1 : ℂ) ^ j = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      pow_succ, pow_mul]
    simp

theorem E_zero (x : ℝ) : E 0 x = 1 := by simp [E]

open Classical in
theorem J_eq (q : ℕ) (hq : 0 < q) (n : ℤ) :
    ∫ x in (0 : ℝ)..1, E n x * (sqw (q * x) : ℂ) =
      if ∃ k : ℤ, n = q * (2 * k + 1) then 2 * q / (Real.pi * Complex.I * n) else 0 := by
  rw [J_split q hq n]
  by_cases hn : n = 0
  · subst hn
    have hc : ¬ ∃ k : ℤ, (0 : ℤ) = q * (2 * k + 1) := by
      rintro ⟨k, hk⟩
      rcases mul_eq_zero.1 hk.symm with h | h
      · exact hq.ne' (by exact_mod_cast h)
      · omega
    rw [if_neg hc]
    simp only [E_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : ∀ j : ℕ, (((j : ℝ) + 1) / (2 * q) - (j : ℝ) / (2 * q)) = 1 / (2 * q) := fun j => by
      field_simp; ring
    simp only [this]
    rw [← Finset.sum_mul]
    push_cast
    rw [alt_sum, zero_mul]
  · simp only [intE n hn]
    exact geo q hq n hn

theorem int01 (k : ℤ) : ∫ x in (0 : ℝ)..1, E k x = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [E_zero]
  · rw [if_neg hk, intE k hk]
    have h1 : E k 1 = 1 := by
      unfold E
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * k) * ((1 : ℝ) : ℂ) =
        (-k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have h0 : E k 0 = 1 := by simp [E]
    rw [h1, h0, sub_self, zero_div]

theorem sin_split (n : ℤ) (x : ℝ) :
    E n x * (Real.sin (2 * Real.pi * x) : ℂ) = (E (n + 1) x - E (n - 1) x) * Complex.I / 2 := by
  rw [Complex.ofReal_sin, Complex.sin]
  unfold E
  push_cast
  have e1 : Complex.exp (-(2 * Real.pi * Complex.I * n) * x) *
      Complex.exp (-(2 * Real.pi * x) * Complex.I) =
      Complex.exp (-(2 * Real.pi * Complex.I * (n + 1)) * x) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (-(2 * Real.pi * Complex.I * n) * x) *
      Complex.exp (2 * Real.pi * x * Complex.I) =
      Complex.exp (-(2 * Real.pi * Complex.I * (n - 1)) * x) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← e1, ← e2]; ring

theorem S_eq (n : ℤ) :
    ∫ x in (0 : ℝ)..1, E n x * (Real.sin (2 * Real.pi * x) : ℂ) =
      ((if n = -1 then 1 else 0) - (if n = 1 then 1 else 0)) * Complex.I / 2 := by
  simp_rw [sin_split]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub ((E_cont _).intervalIntegrable _ _)
      ((E_cont _).intervalIntegrable _ _), int01, int01]
  congr 2
  congr 1
  · congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem card_div_le (N : ℕ) : (N.divisors.card : ℝ) ≤ 2 * Real.sqrt N + 2 := by
  classical
  let f : ℕ → ℕ × Bool := fun d => if d * d ≤ N then (d, true) else (N / d, false)
  have hmaps : ∀ d ∈ N.divisors, f d ∈ (Finset.range (Nat.sqrt N + 1)) ×ˢ (Finset.univ : Finset Bool) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hN⟩ := hd
    simp only [f, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    split_ifs with h
    · exact Nat.lt_succ_of_le (Nat.le_sqrt.2 h)
    · have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hN he)
      have : N / d = e := by rw [he]; exact Nat.mul_div_cancel_left e hd0
      rw [this]
      apply Nat.lt_succ_of_le
      apply Nat.le_sqrt.2
      rw [he]
      have : e < d := by
        by_contra hc; push_neg at hc
        apply h; rw [he]; exact Nat.mul_le_mul_left d hc
      exact Nat.mul_le_mul_right e this.le
  have hinj : Set.InjOn f N.divisors := by
    intro d hd d' hd' h
    simp only [Finset.mem_coe, Nat.mem_divisors] at hd hd'
    simp only [f] at h
    split_ifs at h with h1 h2 h2
    · exact (Prod.mk.inj h).1
    · exact absurd (Prod.mk.inj h).2 (by simp)
    · exact absurd (Prod.mk.inj h).2 (by simp)
    · have e1 := (Prod.mk.inj h).1
      obtain ⟨⟨e, he⟩, hN⟩ := hd
      obtain ⟨⟨e', he'⟩, _⟩ := hd'
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hN he)
      have hd0' : 0 < d' := Nat.pos_of_ne_zero (by rintro rfl; simp at he'; exact hN he')
      have a1 : N / d = e := by rw [he]; exact Nat.mul_div_cancel_left e hd0
      have a2 : N / d' = e' := by rw [he']; exact Nat.mul_div_cancel_left e' hd0'
      rw [a1, a2] at e1; subst e1
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hN he)
      exact Nat.eq_of_mul_eq_mul_right he0 (he.symm.trans he')
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool] at hc
  have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have : (N.divisors.card : ℝ) ≤ ((Nat.sqrt N + 1) * 2 : ℕ) := by exact_mod_cast hc
  push_cast at this
  linarith

theorem summ32 : Summable (fun n : ℕ => (n.divisors.card : ℝ) / ((n : ℝ) * Real.sqrt n)) := by
  have h1 : LSeriesSummable (1 : ℕ → ℂ) (3 / 2) := LSeriesSummable_one_iff.2 (by norm_num)
  have h := h1.convolution h1
  have e : (fun n : ℕ => (((n.divisors.card : ℝ) / ((n : ℝ) * Real.sqrt n) : ℝ) : ℂ)) =
      LSeries.term (LSeries.convolution (1 : ℕ → ℂ) (1 : ℕ → ℂ)) (3 / 2) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne', LSeries.convolution_def]
      simp only [Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul]
      rw [← Nat.map_div_right_divisors, Finset.card_map]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have : (n : ℂ) ^ (3 / 2 : ℂ) = (((n : ℝ) * Real.sqrt n : ℝ) : ℂ) := by
        rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
          show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hn'.le]
        congr 1
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn',
          Real.rpow_one]
      rw [this]; push_cast; ring
  have h' : Summable (LSeries.term (LSeries.convolution (1 : ℕ → ℂ) (1 : ℕ → ℂ)) (3 / 2)) := h
  rw [← e] at h'
  exact Complex.summable_ofReal.1 h'

theorem summ_bnd : Summable (fun n : ℕ =>
    ((2 / Real.pi) * ((n.divisors.card : ℝ) + 1) / (n : ℝ)) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    (summ32.mul_left (64 / Real.pi ^ 2))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hn.ne'⟩
  have hb := card_div_le n
  have hsq : (1 : ℝ) ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  have hpi : 0 < Real.pi := Real.pi_pos
  set d : ℝ := (n.divisors.card : ℝ)
  set r := Real.sqrt n
  have hr : 0 < r := by linarith
  have key : (d + 1) ^ 2 * (n * r) ≤ 16 * d * n ^ 2 := by
    have : (d + 1) ^ 2 ≤ 4 * d * (2 * r + 2) := by nlinarith
    have h4 : 2 * r + 2 ≤ 4 * r := by linarith
    calc (d + 1) ^ 2 * (n * r) ≤ 4 * d * (4 * r) * (n * r) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
      _ = 16 * d * n * (r * r) := by ring
      _ = 16 * d * n ^ 2 := by rw [hss]; ring
  have lhs : ((2 / Real.pi) * (d + 1) / n) ^ 2 =
      4 * ((d + 1) ^ 2 * (n * r)) / (Real.pi ^ 2 * n ^ 2 * (n * r)) := by
    field_simp; norm_num
  have rhs : 64 / Real.pi ^ 2 * (d / (n * r)) =
      4 * (16 * d * n ^ 2) / (Real.pi ^ 2 * n ^ 2 * (n * r)) := by
    field_simp; ring
  rw [lhs, rhs]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

noncomputable def fM (M : ℕ) (x : ℝ) : ℂ :=
  ((partialSum M x - 4 / Real.pi * Real.sin (2 * Real.pi * x) : ℝ) : ℂ)

open Classical in
noncomputable def CM (M : ℕ) (n : ℤ) : ℂ :=
  ∑ m ∈ Finset.range M, if ∃ k : ℤ, n = ((2 * m + 1 : ℕ) : ℤ) * (2 * k + 1) then
    ((ArithmeticFunction.moebius (2 * m + 1) : ℤ) : ℂ) else 0

theorem fourier_E (n : ℤ) (x : ℝ) : fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) = E n x := by
  rw [fourier_coe_apply]; unfold E; congr 1; push_cast; ring

theorem ghat_eq (M : ℕ) (n : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) (fM M) n =
      2 / (Real.pi * Complex.I * n) * CM M n -
        4 / Real.pi * (((if n = -1 then 1 else 0) - (if n = 1 then 1 else 0)) * Complex.I / 2) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, fourier_E, smul_eq_mul]
  have hx : ∀ x, E n x * fM M x = ∑ m ∈ Finset.range M,
      ((ArithmeticFunction.moebius (2 * m + 1) : ℤ) : ℂ) / ((2 * m + 1 : ℕ) : ℂ) *
        (E n x * (sqw (((2 * m + 1 : ℕ) : ℝ) * x) : ℂ))
      - 4 / Real.pi * (E n x * (Real.sin (2 * Real.pi * x) : ℂ)) := by
    intro x; unfold fM partialSum; push_cast; rw [mul_sub, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro m _; ring
    · ring
  simp_rw [hx]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_finset_sum,
    intervalIntegral.integral_const_mul, S_eq]
  · congr 1
    unfold CM
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [intervalIntegral.integral_const_mul, J_eq _ (by omega)]
    have hq : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
    split_ifs with h
    · rw [div_mul_div_comm, mul_div_assoc]
      field_simp
    · simp
  · intro m _; exact (prod_ii n _ 0 1).const_mul _
  · have := IntervalIntegrable.sum (Finset.range M) (fun m _ => (prod_ii n (2 * m + 1) 0 1).const_mul
      (((ArithmeticFunction.moebius (2 * m + 1) : ℤ) : ℂ) / ((2 * m + 1 : ℕ) : ℂ)))
    simp only [Finset.sum_fn] at this
    exact this
  · exact (((E_cont n).mul (Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1).const_mul _

theorem CM_bound (M : ℕ) (n : ℤ) : ‖CM M n‖ ≤ n.natAbs.divisors.card := by
  classical
  unfold CM
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ m ∈ Finset.range M, ‖(if ∃ k : ℤ, n = ((2 * m + 1 : ℕ) : ℤ) * (2 * k + 1) then
      ((ArithmeticFunction.moebius (2 * m + 1) : ℤ) : ℂ) else 0)‖ ≤
      if ∃ k : ℤ, n = ((2 * m + 1 : ℕ) : ℤ) * (2 * k + 1) then (1 : ℝ) else 0 := by
    intro m _
    split_ifs
    · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_boole]
  simp only [Nat.cast_le]
  apply Finset.card_le_card_of_injOn (fun m => 2 * m + 1)
  · intro m hm
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hm
    obtain ⟨-, k, hk⟩ := hm
    simp only [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨⟨(2 * k + 1).natAbs, ?_⟩, ?_⟩
    · rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    · intro h0; rw [Int.natAbs_eq_zero] at h0; rw [h0] at hk
      rcases mul_eq_zero.1 hk.symm with h | h
      · omega
      · omega
  · intro a _ b _ h; simp only at h; omega

theorem ghat_zero (M : ℕ) : fourierCoeffOn (zero_lt_one' ℝ) (fM M) 0 = 0 := by
  rw [ghat_eq]; simp

theorem ghat_bound (M : ℕ) (n : ℤ) (hn : n ≠ 0) :
    ‖fourierCoeffOn (zero_lt_one' ℝ) (fM M) n‖ ≤
      (2 / Real.pi) * ((n.natAbs.divisors.card : ℝ) + 1) / (n.natAbs : ℝ) := by
  rw [ghat_eq]
  have hpi := Real.pi_pos
  have hna : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.2 hn
  have e1 : ‖2 / ((Real.pi : ℂ) * Complex.I * n)‖ = 2 / (Real.pi * n.natAbs) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_intCast,
      Real.norm_eq_abs, abs_of_pos hpi, mul_one]
    simp [Nat.cast_natAbs]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, e1]
  have hC := CM_bound M n
  have h2 : ‖(4 / (Real.pi : ℂ)) * (((if n = -1 then 1 else 0) - (if n = 1 then 1 else 0)) *
      Complex.I / 2)‖ ≤ 2 / Real.pi / n.natAbs := by
    by_cases h : n = 1 ∨ n = -1
    · rcases h with rfl | rfl
      · simp [abs_of_pos hpi]; apply le_of_eq; ring
      · simp [abs_of_pos hpi]; apply le_of_eq; ring
    · push_neg at h
      rw [if_neg h.2, if_neg h.1]; simp; positivity
  calc 2 / (Real.pi * n.natAbs) * ‖CM M n‖ + _ ≤
      2 / (Real.pi * n.natAbs) * (n.natAbs.divisors.card : ℝ) + 2 / Real.pi / n.natAbs := by
        gcongr
    _ = _ := by field_simp

theorem mu_sum (N : ℕ) : ∑ d ∈ N.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
    if N = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f N) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]; split_ifs <;> simp

theorem ghat_vanish (M : ℕ) (n : ℤ) (hM : n.natAbs < M) :
    fourierCoeffOn (zero_lt_one' ℝ) (fM M) n = 0 := by
  classical
  rw [ghat_eq]
  rcases Int.even_or_odd n with he | ho
  · have hC : CM M n = 0 := by
      unfold CM
      apply Finset.sum_eq_zero
      intro m _
      rw [if_neg]
      rintro ⟨k, hk⟩
      have : Odd n := by
        rw [hk]; exact Int.odd_mul.2 ⟨by push_cast; exact ⟨m, by ring⟩, ⟨k, by ring⟩⟩
      exact (Int.not_even_iff_odd.2 this) he
    have h1 : n ≠ 1 := by rintro rfl; exact absurd he (by decide)
    have h2 : n ≠ -1 := by rintro rfl; exact absurd he (by decide)
    rw [hC, if_neg h1, if_neg h2]; simp
  · set N := n.natAbs
    have hNodd : Odd N := Int.natAbs_odd.2 ho
    have hcond : ∀ m : ℕ, (∃ k : ℤ, n = ((2 * m + 1 : ℕ) : ℤ) * (2 * k + 1)) ↔ (2 * m + 1) ∣ N := by
      intro m
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨(2 * k + 1).natAbs, by show n.natAbs = _; rw [hk, Int.natAbs_mul, Int.natAbs_natCast]⟩
      · intro hd
        have hd' : ((2 * m + 1 : ℕ) : ℤ) ∣ n := Int.natCast_dvd.2 hd
        obtain ⟨t, ht⟩ := hd'
        have : Odd t := (Int.odd_mul.1 (ht ▸ ho)).2
        obtain ⟨k, hk⟩ := this
        exact ⟨k, by rw [ht, hk]⟩
    have hC : CM M n = if N = 1 then 1 else 0 := by
      unfold CM
      simp_rw [hcond]
      rw [← Finset.sum_filter, ← mu_sum N]
      have hN0 : N ≠ 0 := by intro h; rw [h] at hNodd; exact absurd hNodd (by decide)
      apply Finset.sum_nbij' (fun m => 2 * m + 1) (fun d => d / 2)
      · intro m hm
        simp only [Finset.mem_filter] at hm
        simp only [Nat.mem_divisors]; exact ⟨hm.2, hN0⟩
      · intro d hd
        simp only [Finset.mem_coe, Nat.mem_divisors] at hd
        have hdo : Odd d := Odd.of_dvd_nat hNodd hd.1
        have hdle : d ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd.1
        obtain ⟨e, he⟩ := hdo
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [show 2 * (d / 2) + 1 = d by omega]; exact hd.1
      · intro m _; omega
      · intro d hd
        simp only [Finset.mem_coe, Nat.mem_divisors] at hd
        obtain ⟨e, he⟩ := Odd.of_dvd_nat hNodd hd.1
        omega
      · intro m _; rfl
    rw [hC]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    by_cases h1 : n = 1
    · subst h1
      have hN : N = 1 := by simp [N]
      rw [if_pos hN, if_pos rfl, if_neg (by decide)]
      rw [div_eq_mul_inv (2 : ℂ), mul_inv, mul_inv, Complex.inv_I]; push_cast; field_simp; ring
    · by_cases h2 : n = -1
      · subst h2
        have hN : N = 1 := by simp [N]
        rw [if_pos hN, if_pos rfl, if_neg (by decide)]
        rw [div_eq_mul_inv (2 : ℂ), mul_inv, mul_inv, Complex.inv_I]; push_cast; field_simp; ring
      · have hN1 : N ≠ 1 := by
          intro h; rcases Int.natAbs_eq_iff.1 h with h | h
          · exact h1 (by exact_mod_cast h)
          · exact h2 (by rw [h]; rfl)
        rw [if_neg hN1, if_neg h1, if_neg h2]; simp

theorem ps_meas (M : ℕ) : Measurable (partialSum M) := by
  unfold partialSum
  refine Finset.measurable_sum _ (fun m _ => ?_)
  exact (measurable_const.mul (sqw_meas.comp (measurable_const.mul measurable_id))).div_const _

theorem ps_bound (M : ℕ) (x : ℝ) : |partialSum M x| ≤ M := by
  unfold partialSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ m ∈ Finset.range M, |(ArithmeticFunction.moebius (2 * m + 1) : ℝ) *
      sqw ((2 * m + 1 : ℝ) * x) / (2 * m + 1)| ≤ 1 := by
    intro m _
    have h1 : |(ArithmeticFunction.moebius (2 * m + 1) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h2 := sqw_abs ((2 * m + 1 : ℝ) * x)
    have h3 : (1 : ℝ) ≤ 2 * m + 1 := by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * m + 1), div_le_one (by linarith)]
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  refine (Finset.sum_le_sum this).trans ?_
  simp

theorem fM_memLp (M : ℕ) : MemLp (fM M) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  refine MemLp.of_bound ?_ ((M : ℝ) + 2) (Filter.Eventually.of_forall (fun x => ?_))
  · unfold fM
    exact (Complex.measurable_ofReal.comp ((ps_meas M).sub (measurable_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable))).aestronglyMeasurable
  · unfold fM
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    have h1 := ps_bound M x
    have h2 : |4 / Real.pi * Real.sin (2 * Real.pi * x)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
      have := Real.abs_sin_le_one (2 * Real.pi * x)
      have hp : 4 / Real.pi ≤ 2 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
      nlinarith [abs_nonneg (Real.sin (2 * Real.pi * x))]
    linarith

noncomputable def bnd (n : ℤ) : ℝ :=
  ((2 / Real.pi) * ((n.natAbs.divisors.card : ℝ) + 1) / (n.natAbs : ℝ)) ^ 2

theorem bnd_summable : Summable bnd := by
  apply Summable.of_nat_of_neg
  · simpa [bnd] using summ_bnd
  · simpa [bnd] using summ_bnd

end OMA.X_mo_353785

open OMA.X_mo_353785 in
theorem OMA.solution : type_of% @OMA.S_mo_353785.main := by
  have hP : ∀ M : ℕ, ∫ x in (0 : ℝ)..1,
      (partialSum M x - 4 / Real.pi * Real.sin (2 * Real.pi * x)) ^ 2 =
      ∑' n : ℤ, ‖fourierCoeffOn (zero_lt_one' ℝ) (fM M) n‖ ^ 2 := by
    intro M
    rw [tsum_sq_fourierCoeffOn (zero_lt_one' ℝ) (fM_memLp M)]
    simp only [sub_zero, inv_one, one_smul]
    congr 1; funext x
    unfold fM
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hP]
  have := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
    (f := fun (M : ℕ) (n : ℤ) => ‖fourierCoeffOn (zero_lt_one' ℝ) (fM M) n‖ ^ 2)
    (g := fun _ => 0) bnd_summable ?_ ?_
  · simpa using this
  · intro n
    apply tendsto_const_nhds.congr'
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨n.natAbs + 1, fun M hM => by rw [ghat_vanish M n (by omega)]; simp⟩
  · refine Filter.Eventually.of_forall (fun M n => ?_)
    by_cases hn : n = 0
    · subst hn; rw [ghat_zero]; simp [bnd]
    · rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (ghat_bound M n hn) 2
