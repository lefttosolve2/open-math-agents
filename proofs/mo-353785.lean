import Mathlib
import OMAStatements.S_mo_353785



/-!
# MathOverflow 353785: Reconstructing a sine wave using square waves and Möbius inversion: L² convergence?

Source: https://mathoverflow.net/questions/353785
Credit: @YevhenDiachenko0

Let `s` be the 1-periodic square wave: `s x = 1` if `0 < fract x < 1/2`, `s x = -1` if
`1/2 < fract x < 1`, and `s x = 0` when `fract x ∈ {0, 1/2}` (as in the post; these values form a
null set and do not matter). The main question asks whether the series
`Σ_{m ≥ 0} μ(2m+1) s((2m+1)x)/(2m+1)` converges in norm in `L²(ℝ/ℤ)` to `(4/π) sin(2πx)`.
We state norm convergence literally: the squared `L²(ℝ/ℤ)` distance
`∫_0^1 (P_M x - (4/π) sin(2πx))^2 dx` tends to `0` as `M → ∞`, where `P_M` is the partial sum
over `m < M` (the functions are 1-periodic, so `[0,1]` is one period).
-/
namespace OMA.S_mo_353785

open Real Filter Topology

open MeasureTheory Set Finset
open scoped ArithmeticFunction.Moebius

/-- Square waves have a uniform bound, including at their jump points. -/
lemma abs_sqw_le_one (x : ℝ) : |sqw x| ≤ 1 := by
  unfold sqw
  split_ifs <;> norm_num

lemma measurable_sqw : Measurable sqw := by
  have h1 : MeasurableSet {x : ℝ | 0 < Int.fract x ∧ Int.fract x < 1/2} :=
    (measurableSet_lt measurable_const measurable_fract).inter
      (measurableSet_lt measurable_fract measurable_const)
  have h2 : MeasurableSet {x : ℝ | (1/2 : ℝ) < Int.fract x} :=
    measurableSet_lt measurable_const measurable_fract
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)

private noncomputable abbrev unitMeasure := volume.restrict (Set.Ioc (0 : ℝ) 1)

lemma memLp_sqw_mul (c : ℝ) : MemLp (fun x => sqw (c*x)) 2 unitMeasure := by
  apply MemLp.of_bound (C := 1)
  · exact (measurable_sqw.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun x => abs_sqw_le_one (c*x)

lemma memLp_partialSum (M : ℕ) : MemLp (partialSum M) 2 unitMeasure := by
  unfold partialSum
  apply memLp_finsetSum
  intro m _
  have h := (memLp_sqw_mul (2*m+1)).const_mul ((μ (2*m+1) : ℝ) / (2*m+1))
  simpa only [div_mul_eq_mul_div₀] using h

lemma memLp_target : MemLp (fun x : ℝ => 4 / π * Real.sin (2 * π * x)) 2 unitMeasure := by
  have h : MemLp (fun x : ℝ => Real.sin (2 * π * x)) 2 unitMeasure := by
    apply MemLp.of_bound (C := 1)
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · exact ae_of_all _ fun x => Real.abs_sin_le_one _
  exact h.const_mul _

/-- The integral in the conjecture equals the sum of the squared Fourier coefficient errors. -/
lemma squared_error_parseval (M : ℕ) :
    HasSum (fun h : ℤ => ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
      (fun x => (↑(partialSum M x - 4 / π * Real.sin (2 * π * x)) : ℂ)) h‖ ^ 2)
      (∫ x in (0 : ℝ)..1, (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2) := by
  have hf : MemLp (fun x => (↑(partialSum M x - 4 / π * Real.sin (2 * π * x)) : ℂ)) 2 unitMeasure :=
    ((memLp_partialSum M).sub memLp_target).ofReal
  have hp := hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hf
  simpa only [sub_zero, inv_one, one_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hp

/-- Once the cutoff passes an odd frequency, its truncated divisor sum is the usual
Möbius cancellation, even though the square-wave expansion indexes by the odd integers. -/
lemma truncated_moebius_odd (M n : ℕ) (hn : Odd n) (hMn : n ≤ M) :
    ∑ m ∈ (range M).filter (fun m => 2*m+1 ∣ n), μ (2*m+1) = if n = 1 then 1 else 0 := by
  have hn0 : n ≠ 0 := by
    obtain ⟨j,hj⟩ := hn
    omega
  calc
    _ = ∑ d ∈ n.divisors, μ d := by
      refine sum_bij (fun m _ => 2*m+1) ?_ ?_ ?_ ?_
      · intro m hm
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hm).2, hn0⟩
      · intro a _ b _ h
        omega
      · intro d hd
        have hdiv := Nat.dvd_of_mem_divisors hd
        have hodd : Odd d := Nat.not_even_iff_odd.mp fun h =>
          (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h).trans hdiv))
        obtain ⟨j,hj⟩ := hodd
        have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdiv
        have he : 2*j+1 = d := by omega
        refine ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [he] using hdiv⟩, he⟩
      · intro m _
        rfl
    _ = _ := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]


open intervalIntegral

private noncomputable def kappa (h : ℤ) : ℂ := -2 * ↑π * Complex.I * h

private noncomputable def kern (h : ℤ) (x : ℝ) : ℂ := Complex.exp (kappa h * x)

private noncomputable def amp (h : ℤ) : ℂ := 2 / (↑π * Complex.I * h)

private lemma kern_add (h : ℤ) (x y : ℝ) : kern h (x+y) = kern h x * kern h y := by
  simp only [kern, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma kern_one (h : ℤ) : kern h 1 = 1 := by
  rw [kern, Complex.ofReal_one, mul_one, kappa]
  rw [show (-2 * (↑π : ℂ) * Complex.I * h) = (↑(-h) : ℂ) * (2 * ↑π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-h)

private lemma kern_half (h : ℤ) : kern h (1/2) = if Odd h then -1 else 1 := by
  unfold kern kappa
  rw [show (-2 * (↑π : ℂ) * Complex.I * h * (↑(1/2 : ℝ) : ℂ)) =
       (↑(-h) : ℂ) * (↑π * Complex.I) by push_cast; ring]
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  by_cases hh : Odd h
  · rw [if_pos hh, hh.neg.neg_one_zpow]
  · rw [if_neg hh, (Int.not_odd_iff_even.mp hh).neg.neg_one_zpow]

private lemma norm_kern (h : ℤ) (x : ℝ) : ‖kern h x‖ = 1 := by
  unfold kern kappa
  rw [show (-2 * (↑π : ℂ) * Complex.I * h * x) =
      (↑(-2 * π * (h : ℝ) * x) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma kern_meas (h : ℤ) : Measurable (kern h) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul Complex.continuous_ofReal.measurable)

private lemma kappa_ne (h : ℤ) (hh : h ≠ 0) : kappa h ≠ 0 := by
  have hp : (↑π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold kappa
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
    (Int.cast_ne_zero.mpr hh)

private lemma fourier_as_integral (f : ℝ → ℂ) (h : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f h =
      ∫ x in (0 : ℝ)..1, kern h x * f x := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, fourier_coe_apply, Complex.ofReal_one, div_one,
    smul_eq_mul, Int.cast_neg, kern, kappa]
  congr 1
  funext x
  congr 2
  ring

private lemma sqw_periodic : Function.Periodic sqw 1 := by
  intro x
  simp only [sqw, Int.fract_add_one]

private lemma wave_periodic (d : ℕ) : Function.Periodic (fun x : ℝ => sqw ((d:ℝ)*x)) 1 := by
  intro x
  change sqw ((d:ℝ)*(x+1)) = sqw ((d:ℝ)*x)
  rw [mul_add, mul_one]
  simpa only [nsmul_eq_mul, mul_one] using sqw_periodic.nsmul d ((d:ℝ)*x)

private lemma wave_local_int (h : ℤ) (d : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => kern h x * (↑(sqw ((d:ℝ)*x)) : ℂ)) volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (Set.Ioc (min a b) (max a b))))
  have hm : Measurable (fun x => kern h x * (↑(sqw ((d:ℝ)*x)) : ℂ)) :=
    (kern_meas h).mul (Complex.continuous_ofReal.measurable.comp
      (measurable_sqw.comp (measurable_const.mul measurable_id)))
  have hLp : MemLp (fun x => kern h x * (↑(sqw ((d:ℝ)*x)) : ℂ)) 1
      (volume.restrict (Set.uIoc a b)) := by
    apply MemLp.of_bound hm.aestronglyMeasurable 1
    apply ae_of_all
    intro x
    simp only [norm_mul, norm_kern, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sqw_le_one _
  exact (memLp_one_iff_integrable.mp hLp)

private lemma sqw_half_pos {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) (1/2)) : sqw x = 1 := by
  have hlt : x < 1 := lt_trans hx.2 (by norm_num)
  rw [sqw, Int.fract_eq_self.mpr ⟨hx.1.le, hlt⟩, if_pos (show 0 < x ∧ x < 1/2 from ⟨hx.1,hx.2⟩)]

private lemma sqw_half_neg {x : ℝ} (hx : x ∈ Set.Ioo (1/2:ℝ) 1) : sqw x = -1 := by
  have hp : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 1/2).trans hx.1.le
  rw [sqw, Int.fract_eq_self.mpr ⟨hp, hx.2⟩, if_neg (fun h => hx.1.not_gt h.2), if_pos hx.1]

lemma coefficient_sqw (h : ℤ) :
    (∫ x in (0 : ℝ)..1, kern h x * (↑(sqw x) : ℂ)) =
      if Odd h then amp h else 0 := by
  have hi (a b : ℝ) : IntervalIntegrable (fun x => kern h x * (↑(sqw x) : ℂ)) volume a b := by
    simpa using wave_local_int h 1 a b
  rw [← integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) 1)]
  have hl : (∫ x in (0:ℝ)..1/2, kern h x * (↑(sqw x) : ℂ)) = ∫ x in (0:ℝ)..1/2, kern h x := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    change kern h x * (↑(sqw x) : ℂ) = kern h x
    rw [sqw_half_pos hx, Complex.ofReal_one, mul_one]
  have hr : (∫ x in (1/2:ℝ)..1, kern h x * (↑(sqw x) : ℂ)) = -(∫ x in (1/2:ℝ)..1, kern h x) := by
    rw [← intervalIntegral.integral_neg]
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    change kern h x * (↑(sqw x) : ℂ) = -kern h x
    rw [sqw_half_neg hx, Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one]
  rw [hl, hr]
  by_cases hh : h = 0
  · subst h
    simp [kern, kappa, intervalIntegral.integral_const]
    norm_num [Algebra.smul_def]
  · have hk : kappa h ≠ 0 := kappa_ne _ hh
    simp_rw [kern, integral_exp_mul_complex hk]
    change (kern h (1/2) - kern h 0) / kappa h +
      -((kern h 1 - kern h (1/2)) / kappa h) = _
    rw [kern_half, kern_one, show kern h 0 = 1 by simp [kern]]
    by_cases ho : Odd h
    · simp only [if_pos ho]
      unfold kappa amp
      ring
    · simp [ho]

private lemma kern_nat_scale (h : ℤ) (d : ℕ) (x : ℝ) :
    kern ((d:ℤ)*h) x = kern h ((d:ℝ)*x) := by
  unfold kern kappa
  congr 1
  push_cast
  ring

private lemma wave_int_of_dvd (d : ℕ) (hd : 0 < d) (h : ℤ) :
    (∫ x in (0:ℝ)..1, kern ((d:ℤ)*h) x * (↑(sqw ((d:ℝ)*x)) : ℂ)) =
      ∫ x in (0:ℝ)..1, kern h x * (↑(sqw x) : ℂ) := by
  let F : ℝ → ℂ := fun x => kern h x * (↑(sqw x) : ℂ)
  have hp : Function.Periodic F 1 := by
    intro x
    simp [F, kern_add, kern_one, sqw_periodic x]
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := by simpa [F] using wave_local_int h 1 a b
  have hh : (∫ x in 0..(d:ℝ), F x) = (d:ℤ) • ∫ x in 0..1, F x := by
    simpa only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] using
      hp.intervalIntegral_add_zsmul_eq (d:ℤ) 0 hi
  have hd' : (d:ℝ) ≠ 0 := by positivity
  simp_rw [kern_nat_scale]
  change (∫ x in (0:ℝ)..1, F ((d:ℝ)*x)) = ∫ x in 0..1, F x
  rw [integral_comp_mul_left F hd', mul_zero, mul_one, hh]
  have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, zsmul_eq_mul, Int.cast_natCast]
  rw [← mul_assoc, inv_mul_cancel₀ hdc, one_mul]

private lemma kern_one_div_ne_one (d : ℕ) (hd : 0 < d) (h : ℤ)
    (hh : ¬(d:ℤ) ∣ h) : kern h (1/(d:ℝ)) ≠ 1 := by
  intro he
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp he
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hpi : (↑π : ℂ) ≠ 0 := by exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI := Complex.I_ne_zero
  simp only [kappa, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] at hj
  field_simp at hj
  have hh' : (h:ℂ) = (d:ℂ)*((-j:ℤ):ℂ) := by
    rw [Int.cast_neg, mul_neg, ← hj, neg_neg]
  apply hh
  use -j
  exact_mod_cast hh'

private lemma wave_int_of_not_dvd (d : ℕ) (hd : 0 < d) (h : ℤ)
    (hh : ¬(d:ℤ) ∣ h) :
    (∫ x in (0:ℝ)..1, kern h x * (↑(sqw ((d:ℝ)*x)) : ℂ)) = 0 := by
  let F : ℝ → ℂ := fun x => kern h x * (↑(sqw ((d:ℝ)*x)) : ℂ)
  let δ : ℝ := 1/(d:ℝ)
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hp : Function.Periodic F 1 := by
    intro x
    simp only [F, kern_add, kern_one, mul_one]
    have hx := wave_periodic d x
    change sqw ((d:ℝ)*(x+1)) = sqw ((d:ℝ)*x) at hx
    rw [hx]
  have hsh (x : ℝ) : F (x+δ) = kern h δ * F x := by
    have hs : (d:ℝ)*(x+δ) = (d:ℝ)*x+1 := by
      dsimp [δ]
      rw [mul_add, mul_one_div, div_self hd']
    simp only [F, kern_add, hs, sqw_periodic _]
    ring
  have hf : (∫ x in (0:ℝ)..1, F x) = kern h δ * (∫ x in (0:ℝ)..1, F x) := by
    calc
      _ = ∫ x in δ..δ+1, F x := by simpa using hp.intervalIntegral_add_eq 0 δ
      _ = ∫ x in (0:ℝ)..1, F (x+δ) := by rw [integral_comp_add_right]; simp [add_comm]
      _ = _ := by simp_rw [hsh, intervalIntegral.integral_const_mul]
  change (∫ x in (0:ℝ)..1, F x) = 0
  have hm : (kern h δ - 1) * (∫ x in (0:ℝ)..1, F x) = 0 := by
    rw [sub_mul, one_mul, ← hf, sub_self]
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (kern_one_div_ne_one d hd h hh))

lemma coefficient_dilated_sqw (d : ℕ) (hd : Odd d) (h : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
      (fun x => (↑(sqw ((d:ℝ)*x)) : ℂ)) h =
      if Odd h ∧ ((d:ℤ) ∣ h) then (d:ℂ) * amp h else 0 := by
  have hdpos : 0 < d := by obtain ⟨j,hj⟩ := hd; omega
  rw [fourier_as_integral]
  by_cases hh : (d:ℤ) ∣ h
  · obtain ⟨j,rfl⟩ := hh
    rw [wave_int_of_dvd d hdpos, coefficient_sqw]
    have hodd : Odd ((d:ℤ)*j) ↔ Odd j := by rw [Int.odd_mul]; simp [hd]
    simp only [hodd, and_iff_left (dvd_mul_right _ _)]
    by_cases hj : Odd j
    · simp only [if_pos hj, amp, Int.cast_mul, Int.cast_natCast]
      have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hpi : (↑π : ℂ) ≠ 0 := by exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hj' : (j:ℂ) ≠ 0 := by
        exact_mod_cast (show j ≠ 0 by intro he; simp [he] at hj)
      field_simp
    · simp [hj]
  · rw [wave_int_of_not_dvd d hdpos h hh, if_neg (fun H => hh H.2)]

open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma

private lemma kern_mul (h j : ℤ) (x : ℝ) : kern h x * kern j x = kern (h+j) x := by
  rw [kern, kern, kern, ← Complex.exp_add]
  congr 1
  unfold kappa
  push_cast
  ring

private lemma integral_kern (h : ℤ) :
    (∫ x in (0:ℝ)..1, kern h x) = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst h
    simp [kern, kappa, intervalIntegral.integral_const]
  · simp_rw [kern, integral_exp_mul_complex (kappa_ne h hh)]
    change (kern h 1 - kern h 0) / kappa h = _
    simp [kern_one, show kern h 0 = 1 by simp [kern], hh]

private lemma kern_intervalInt (h : ℤ) (a b : ℝ) : IntervalIntegrable (kern h) volume a b :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _

private lemma target_decomp (x : ℝ) :
    (↑(4 / π * Real.sin (2 * π * x)) : ℂ) = amp 1 * kern (-1) x + amp (-1) * kern 1 x := by
  have hs := Complex.two_sin (x := (↑(2 * π * x) : ℂ))
  have h1 : Complex.exp (-(↑(2 * π * x) : ℂ) * Complex.I) = kern 1 x := by
    unfold kern kappa
    congr 1
    push_cast
    ring
  have h2 : Complex.exp ((↑(2 * π * x) : ℂ) * Complex.I) = kern (-1) x := by
    unfold kern kappa
    congr 1
    push_cast
    ring
  rw [h1,h2] at hs
  have hpi : (↑π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI := Complex.I_ne_zero
  have ha : amp 1 = -2 * Complex.I / ↑π := by
    simp only [amp, Int.cast_one, mul_one]
    field_simp
    linear_combination Complex.I_mul_I
  have hb : amp (-1) = -amp 1 := by simp [amp, div_neg]
  calc
    _ = (2 / (↑π : ℂ)) * (2 * Complex.sin (↑(2 * π * x) : ℂ)) := by
      push_cast
      ring
    _ = (2 / (↑π : ℂ)) * ((kern 1 x - kern (-1) x) * Complex.I) := by rw [hs]
    _ = _ := by rw [hb, ha]; ring

private lemma target_fourier (h : ℤ) :
    fourierCoeffOn (by norm_num : (0:ℝ)<1) (fun x => (↑(4 / π * Real.sin (2 * π * x)) : ℂ)) h =
      if h.natAbs = 1 then amp h else 0 := by
  rw [fourier_as_integral]
  simp_rw [target_decomp, mul_add, mul_left_comm (kern h _), kern_mul]
  rw [intervalIntegral.integral_add ((kern_intervalInt _ 0 1).const_mul _) ((kern_intervalInt _ 0 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_kern, integral_kern]
  by_cases h1 : h = 1
  · subst h; simp
  by_cases h2 : h = -1
  · subst h; simp
  have h₁ : h + -1 ≠ 0 := by omega
  have h₂ : h + 1 ≠ 0 := by omega
  have h₃ : h.natAbs ≠ 1 := by omega
  simp [h₁,h₂,h₃]

private noncomputable def cut (M n : ℕ) : ℤ :=
  ∑ m ∈ (range M).filter (fun m => 2*m+1 ∣ n), μ (2*m+1)

private lemma partial_fourier (M : ℕ) (h : ℤ) :
    fourierCoeffOn (by norm_num : (0:ℝ)<1) (fun x => (↑(partialSum M x) : ℂ)) h =
      if Odd h then amp h * (cut M h.natAbs : ℂ) else 0 := by
  let c (m : ℕ) : ℂ := (μ (2*m+1) : ℂ) / (2*m+1)
  have hi (m : ℕ) :
      IntervalIntegrable (fun x => c m * (kern h x * (↑(sqw ((2*m+1:ℝ)*x)) : ℂ))) volume 0 1 := by
    simpa using (wave_local_int h (2*m+1) 0 1).const_mul (c m)
  rw [fourier_as_integral]
  have he (x : ℝ) : kern h x * (↑(partialSum M x) : ℂ) =
      ∑ m ∈ range M, c m * (kern h x * (↑(sqw ((2*m+1:ℝ)*x)) : ℂ)) := by
    simp only [partialSum, Complex.ofReal_sum, mul_sum]
    apply sum_congr rfl
    intro m _
    push_cast
    unfold c
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun m _ => hi m)]
  have hd (m : ℕ) : Odd (2*m+1) := ⟨m, by omega⟩
  have hterm (m : ℕ) : (∫ x in (0:ℝ)..1, kern h x * (↑(sqw ((2*m+1:ℝ)*x)) : ℂ)) =
      if Odd h ∧ 2*m+1 ∣ h.natAbs then (2*m+1:ℂ) * amp h else 0 := by
    rw [← fourier_as_integral]
    have hh := coefficient_dilated_sqw (2*m+1) (hd m) h
    simp only [Int.natCast_dvd] at hh
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hh
  simp_rw [intervalIntegral.integral_const_mul, hterm]
  by_cases ho : Odd h
  · rw [if_pos ho]
    simp only [ho, true_and, mul_ite, mul_zero]
    rw [cut, Int.cast_sum, mul_sum, sum_filter]
    apply sum_congr rfl
    intro m _
    split_ifs with hm
    · have hn : ((2*m+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*m)
      push_cast at hn ⊢
      unfold c
      field_simp
      <;> ring
    · rfl
  · simp [ho]

private lemma target_local_int (h : ℤ) :
    IntervalIntegrable (fun x => kern h x * (↑(4 / π * Real.sin (2 * π * x)) : ℂ)) volume 0 1 :=
  ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _

private lemma partial_local_int (M : ℕ) (h : ℤ) :
    IntervalIntegrable (fun x => kern h x * (↑(partialSum M x) : ℂ)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  have hi : Integrable (fun x => (↑(partialSum M x) : ℂ)) unitMeasure :=
    MemLp.integrable (by norm_num : (1:ENNReal) ≤ 2) ((memLp_partialSum M).ofReal)
  exact hi.bdd_mul (kern_meas h).aestronglyMeasurable (ae_of_all _ fun x => (norm_kern h x).le)

private noncomputable def errorCoeff (M : ℕ) (h : ℤ) : ℂ :=
  fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
    (fun x => (↑(partialSum M x - 4 / π * Real.sin (2 * π * x)) : ℂ)) h

private lemma errorCoeff_eq (M : ℕ) (h : ℤ) :
    errorCoeff M h = (if Odd h then amp h * (cut M h.natAbs : ℂ) else 0) -
      (if h.natAbs = 1 then amp h else 0) := by
  rw [errorCoeff, fourier_as_integral]
  simp_rw [Complex.ofReal_sub, mul_sub]
  rw [intervalIntegral.integral_sub (partial_local_int M h) (target_local_int h)]
  rw [← fourier_as_integral, ← fourier_as_integral, partial_fourier, target_fourier]

private lemma coeff_zeros (M : ℕ) (h : ℤ) (hM : h.natAbs ≤ M) : errorCoeff M h = 0 := by
  rw [errorCoeff_eq]
  by_cases ho : Odd h
  · rw [if_pos ho, cut, truncated_moebius_odd M h.natAbs (Int.natAbs_odd.mpr ho) hM]
    split_ifs <;> simp
  · have he : h.natAbs ≠ 1 := by
      intro he
      apply ho
      exact Int.natAbs_odd.mp (he.symm ▸ (show Odd (1:ℕ) by decide))
    simp [ho, he]

private lemma norm_amp (h : ℤ) : ‖amp h‖ = (2/π) / (h.natAbs:ℝ) := by
  have ha : |(h:ℝ)| = (h.natAbs:ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  unfold amp
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, mul_one, Complex.norm_intCast, ha]
  norm_num [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm]

private lemma norm_cut (M n : ℕ) (hn : n ≠ 0) : ‖(cut M n : ℂ)‖ ≤ (n.divisors.card:ℝ) := by
  unfold cut
  rw [Int.cast_sum]
  apply (norm_sum_le _ _).trans
  have hc : ((range M).filter fun m => 2*m+1 ∣ n).card ≤ n.divisors.card := by
    refine card_le_card_of_injOn (fun m => 2*m+1) (fun m hm => ?_) (fun a ha b hb hab => ?_)
    · exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hm).2, hn⟩
    · change 2*a+1 = 2*b+1 at hab
      omega
  calc
    _ ≤ ∑ m ∈ (range M).filter (fun m => 2*m+1 ∣ n), (1:ℝ) := by
      apply sum_le_sum
      intro m _
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := 2*m+1))
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc

private lemma error_coeff_bound (M : ℕ) (h : ℤ) (hM : 1 ≤ M) :
    ‖errorCoeff M h‖^2 ≤ ((2/π)^2) * (((h.natAbs.divisors.card:ℝ)^2) / ((h.natAbs:ℝ)^2)) := by
  by_cases h₁ : h.natAbs = 1
  · rw [coeff_zeros M h (h₁.symm ▸ hM)]
    simp only [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  rw [errorCoeff_eq, if_neg h₁, sub_zero]
  by_cases ho : Odd h
  · rw [if_pos ho, norm_mul, norm_amp, mul_pow, div_pow]
    have hn : h.natAbs ≠ 0 := by
      intro hn
      have hh : h = 0 := by omega
      simp [hh] at ho
    have hle := norm_cut M h.natAbs hn
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) hle 2
    calc
      _ ≤ ((2/π)^2 / ((h.natAbs:ℝ)^2)) * (h.natAbs.divisors.card:ℝ)^2 :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = _ := by ring
  · rw [if_neg ho]
    simp only [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity

open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma


private lemma zeta_two_pp (p i : ℕ) (hp : p.Prime) :
    (((ζ:ArithmeticFunction ℕ)^2) (p^i)) = i+1 := by
  rw [show ((ζ : ArithmeticFunction ℕ)^2) = σ 0 from by
    rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta, pow_two]]
  exact sigma_zero_apply_prime_pow hp

private lemma zeta_three_pp (p i : ℕ) (hp : p.Prime) :
    2*i+1 ≤ (((ζ:ArithmeticFunction ℕ)^3) (p^i)) := by
  induction i with
  | zero => simp [pow_zero, (isMultiplicative_zeta.pow (k := 3)).map_one]
  | succ i ih =>
    have he (j : ℕ) :
        ((ζ:ArithmeticFunction ℕ)^3) (p^j) = ∑ t ∈ range (j+1), ((ζ:ArithmeticFunction ℕ)^2) (p^t) := by
      rw [pow_succ (ζ:ArithmeticFunction ℕ) 2, mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    rw [he] at ih ⊢
    rw [sum_range_succ, zeta_two_pp _ _ hp]
    omega

private lemma zeta_four_pp (p i : ℕ) (hp : p.Prime) :
    (i+1)^2 ≤ (((ζ:ArithmeticFunction ℕ)^4) (p^i)) := by
  induction i with
  | zero => simp [pow_zero, (isMultiplicative_zeta.pow (k := 4)).map_one]
  | succ i ih =>
    have he (j : ℕ) :
        ((ζ:ArithmeticFunction ℕ)^4) (p^j) = ∑ t ∈ range (j+1), ((ζ:ArithmeticFunction ℕ)^3) (p^t) := by
      rw [pow_succ (ζ:ArithmeticFunction ℕ) 3, mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    rw [he] at ih ⊢
    rw [sum_range_succ]
    have hh := zeta_three_pp p (i+1) hp
    nlinarith

private lemma tau_sq_le_zeta_four (n : ℕ) : n.divisors.card^2 ≤ ((ζ:ArithmeticFunction ℕ)^4) n := by
  rw [← sigma_zero_apply]
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [(isMultiplicative_zeta.pow (k := 4)).map_one]
  | prime_pow p i hp _ =>
    rw [sigma_zero_apply_prime_pow hp]
    exact zeta_four_pp p i hp
  | coprime a b _ _ hab ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab,
      (isMultiplicative_zeta.pow (k := 4)).map_mul_of_coprime hab, mul_pow]
    exact Nat.mul_le_mul ha hb

private lemma summable_tau_sq_nat :
    Summable fun n : ℕ => ((n.divisors.card : ℝ)^2) / ((n:ℝ)^2) := by
  have hζ : LSeriesSummable (ζ : ArithmeticFunction ℂ) 2 :=
    LSeriesSummable_zeta_iff.mpr (by norm_num)
  have hPow (k : ℕ) :
      LSeriesSummable (↑((ζ : ArithmeticFunction ℕ) ^ (k+1)) : ArithmeticFunction ℂ) 2 := by
    induction k with
    | zero => simpa only [zero_add, pow_one] using hζ
    | succ k ih =>
      rw [pow_succ (ζ : ArithmeticFunction ℕ) (k+1), natCoe_mul]
      exact ArithmeticFunction.LSeriesSummable_mul ih hζ
  have hs := hPow 3
  have hn : Summable fun n : ℕ => (((((ζ:ArithmeticFunction ℕ)^4) n) : ℕ):ℝ) / (n:ℝ)^2 := by
    refine hs.norm.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    by_cases h : n = 0
    · subst n; simp
    · simp [h]
  apply hn.of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (by positivity)]
  have h : ((n.divisors.card:ℝ)^2) ≤ ↑(((ζ:ArithmeticFunction ℕ)^4) n) := by
    exact_mod_cast tau_sq_le_zeta_four n
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma summable_tau_sq_int :
    Summable fun h : ℤ => ((h.natAbs.divisors.card : ℝ)^2) / ((h.natAbs:ℝ)^2) := by
  apply Summable.of_nat_of_neg_add_one
  · simpa only [Int.natAbs_natCast] using summable_tau_sq_nat
  · have hs := summable_tau_sq_nat.comp_injective
        (show Function.Injective Nat.succ from fun _ _ h => Nat.succ.inj h)
    refine hs.congr fun n => ?_
    simp only [Function.comp_apply, Int.natAbs_neg, ← Int.natCast_succ, Int.natAbs_natCast]


lemma convergence_given_divisor_bound
    (summable_tau_sq_int : Summable fun h : ℤ => ((h.natAbs.divisors.card : ℝ)^2) / ((h.natAbs:ℝ)^2)) :
    Tendsto (fun M : ℕ => ∫ x in (0 : ℝ)..1, (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2)
      atTop (𝓝 0) := by
  let f : ℕ → ℤ → ℝ := fun M h => ‖errorCoeff M h‖^2
  have hs := summable_tau_sq_int.mul_left ((2/π)^2)
  have hh (h : ℤ) : Tendsto (fun M : ℕ => f M h) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop h.natAbs] with M hM
    simp only [f, coeff_zeros M h hM, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hbd : ∀ᶠ M : ℕ in atTop, ∀ h : ℤ, ‖f M h‖ ≤
      (2/π)^2 * (((h.natAbs.divisors.card:ℝ)^2) / ((h.natAbs:ℝ)^2)) := by
    filter_upwards [eventually_ge_atTop 1] with M hM h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact error_coeff_bound M h hM
  have ht := tendsto_tsum_of_dominated_convergence hs hh hbd
  simp only [tsum_zero] at ht
  exact ht.congr (fun M => (squared_error_parseval M).tsum_eq)

theorem solution_proof :
    Tendsto (fun M : ℕ => ∫ x in (0 : ℝ)..1, (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2)
      atTop (𝓝 0) := by
  exact convergence_given_divisor_bound summable_tau_sq_int

end OMA.S_mo_353785

open OMA.S_mo_353785 in
theorem OMA.solution : type_of% @OMA.S_mo_353785.main := by
  exact solution_proof
