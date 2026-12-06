import OMAStatements.S_mo_353785
import Mathlib

open Real Filter Topology MeasureTheory BigOperators
open OMA.S_mo_353785

namespace Mo353785Proof

/-! ### Part 1: Basic properties of `sqw` and interval integrals -/

private lemma measurable_sqw : Measurable sqw := by
  unfold sqw
  have h1 : MeasurableSet {x : ℝ | 0 < Int.fract x ∧ Int.fract x < 1 / 2} :=
    (measurableSet_lt measurable_const measurable_fract).inter
      (measurableSet_lt measurable_fract measurable_const)
  have h2 : MeasurableSet {x : ℝ | (1 : ℝ) / 2 < Int.fract x} :=
    measurableSet_lt measurable_const measurable_fract
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)

private lemma abs_sqw_le_one (x : ℝ) : |sqw x| ≤ 1 := by
  unfold sqw
  split_ifs <;> norm_num

private lemma norm_sqw_le_one (x : ℝ) : ‖sqw x‖ ≤ 1 := by
  simpa [Real.norm_eq_abs] using abs_sqw_le_one x

private lemma sqw_add_int (x : ℝ) (k : ℤ) : sqw (x + k) = sqw x := by
  simp [sqw, Int.fract_add_intCast]

private lemma sqw_add_nat (x : ℝ) (k : ℕ) : sqw (x + k) = sqw x := by
  simpa using sqw_add_int x (k : ℤ)

private lemma sqw_add_one (x : ℝ) : sqw (x + 1) = sqw x := by
  simpa using sqw_add_nat x 1

private lemma sqw_on_half_interval (j : ℕ) {y : ℝ}
    (h1 : (j : ℝ) / 2 < y) (h2 : y < ((j + 1 : ℕ) : ℝ) / 2) :
    sqw y = (-1 : ℝ) ^ j := by
  have hdiv : j = 2 * (j / 2) + j % 2 := (Nat.div_add_mod j 2).symm
  have hmod : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
  set q : ℕ := j / 2
  rcases hmod with hr0 | hr1
  · have hj : j = 2 * q := by omega
    have hq1 : (q : ℝ) < y := by
      have : (j : ℝ) / 2 = (q : ℝ) := by rw [hj]; push_cast; ring
      linarith
    have hq2 : y < (q : ℝ) + 1 / 2 := by
      have : ((j + 1 : ℕ) : ℝ) / 2 = (q : ℝ) + 1 / 2 := by rw [hj]; push_cast; ring
      linarith
    have hfl : ⌊y⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfr : Int.fract y = y - (q : ℝ) := by
      rw [Int.fract, hfl]; push_cast; rfl
    have hpos : 0 < Int.fract y := by linarith
    have hlt : Int.fract y < 1 / 2 := by linarith
    rw [sqw, if_pos ⟨hpos, hlt⟩, hj, pow_mul]
    norm_num
  · have hj : j = 2 * q + 1 := by omega
    have hq1 : (q : ℝ) + 1 / 2 < y := by
      have : (j : ℝ) / 2 = (q : ℝ) + 1 / 2 := by rw [hj]; push_cast; ring
      linarith
    have hq2 : y < (q : ℝ) + 1 := by
      have : ((j + 1 : ℕ) : ℝ) / 2 = (q : ℝ) + 1 := by rw [hj]; push_cast; ring
      linarith
    have hfl : ⌊y⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfr : Int.fract y = y - (q : ℝ) := by
      rw [Int.fract, hfl]; push_cast; rfl
    have hgt : 1 / 2 < Int.fract y := by linarith
    have hnot : ¬ (0 < Int.fract y ∧ Int.fract y < 1 / 2) := by intro h; linarith
    rw [sqw, if_neg hnot, if_pos hgt, hj, pow_succ, pow_mul]
    norm_num

private lemma intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} {C a b : ℝ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) : IntervalIntegrable f volume a b := by
  have h : ∀ u v : ℝ, IntegrableOn f (Set.Ioc u v) volume := fun u v =>
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono'
      hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  exact ⟨h a b, h b a⟩

private lemma intervalIntegrable_sqw_mul (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => sqw ((k : ℝ) * x)) volume a b :=
  intervalIntegrable_of_measurable_bounded
    (measurable_sqw.comp (measurable_const.mul measurable_id))
    (fun _ => norm_sqw_le_one _)

private lemma intervalIntegrable_sqw_mul_sqw (k1 k2 : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => sqw ((k1 : ℝ) * x) * sqw ((k2 : ℝ) * x)) volume a b :=
  intervalIntegrable_of_measurable_bounded
    ((measurable_sqw.comp (measurable_const.mul measurable_id)).mul
      (measurable_sqw.comp (measurable_const.mul measurable_id)))
    (fun x => by
      rw [norm_mul]
      calc ‖sqw ((k1 : ℝ) * x)‖ * ‖sqw ((k2 : ℝ) * x)‖ ≤ 1 * 1 :=
            mul_le_mul (norm_sqw_le_one _) (norm_sqw_le_one _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)

private lemma intervalIntegrable_sqw_mul_sin (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => sqw ((k : ℝ) * x) * Real.sin (2 * π * x)) volume a b :=
  intervalIntegrable_of_measurable_bounded
    ((measurable_sqw.comp (measurable_const.mul measurable_id)).mul
      (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)))
    (fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      calc ‖sqw ((k : ℝ) * x)‖ * |Real.sin (2 * π * x)| ≤ 1 * 1 :=
            mul_le_mul (norm_sqw_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)

private lemma integral_eq_of_eq_on_Ioo {u v : ℝ} (huv : u ≤ v) {f g : ℝ → ℝ}
    (hfg : ∀ x, u < x → x < v → f x = g x) :
    (∫ x in u..v, f x) = ∫ x in u..v, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂volume, x ≠ v := by
    rw [MeasureTheory.ae_iff]
    simp
  filter_upwards [hne] with x hxv hx
  rw [Set.uIoc_of_le huv] at hx
  exact hfg x hx.1 (lt_of_le_of_ne hx.2 hxv)

private lemma integral_zero_one_split (N : ℕ) (hN : 0 < N) {F : ℝ → ℝ}
    (hF : ∀ k < N, IntervalIntegrable F volume ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) :
    (∫ x in (0 : ℝ)..1, F x) =
      ∑ k ∈ Finset.range N, ∫ x in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), F x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / N)
    (n := N) (f := F) (μ := volume) (fun k hk => hF k hk)
  simpa [hN0] using hsum.symm

private lemma periodic_add_nat {F : ℝ → ℝ} (hper : ∀ x, F (x + 1) = F x) (j : ℕ) (x : ℝ) :
    F (x + (j : ℝ)) = F x := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [← add_assoc, hper, ih]

private lemma integral_comp_nat_mul_periodic (g : ℕ) (hg : 0 < g) {F : ℝ → ℝ}
    (hper : ∀ x, F (x + 1) = F x)
    (hint : ∀ a b : ℝ, IntervalIntegrable (fun x => F ((g : ℝ) * x)) volume a b) :
    (∫ x in (0 : ℝ)..1, F ((g : ℝ) * x)) = ∫ x in (0 : ℝ)..1, F x := by
  have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
  rw [integral_zero_one_split g hg (fun k _ => hint _ _)]
  have hterm : ∀ k ∈ Finset.range g,
      (∫ x in ((k : ℝ) / g)..(((k + 1 : ℕ) : ℝ) / g), F ((g : ℝ) * x)) =
        (g : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, F x := by
    intro k _
    have hcomp := intervalIntegral.integral_comp_mul_left (f := F) (c := (g : ℝ)) hg0
      (a := (k : ℝ) / g) (b := ((k + 1 : ℕ) : ℝ) / g)
    rw [hcomp]
    have ha : (g : ℝ) * ((k : ℝ) / g) = (k : ℝ) := mul_div_cancel₀ _ hg0
    have hb : (g : ℝ) * (((k + 1 : ℕ) : ℝ) / g) = (k : ℝ) + 1 := by
      rw [mul_div_cancel₀ _ hg0]; push_cast; ring
    rw [ha, hb]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right (f := F) (d := (k : ℝ))
      (a := (0 : ℝ)) (b := 1)
    have hper_eq : (fun x => F (x + (k : ℝ))) = F := funext (periodic_add_nat hper k)
    rw [hper_eq, zero_add, add_comm (1 : ℝ) (k : ℝ)] at hshift
    exact hshift.symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hg0, one_mul]

/-! ### Part 2: Integrals involving `sin (2 * π * x)` -/

private lemma integral_sin_sq_two_pi :
    (∫ x in (0 : ℝ)..1, (4 / π * Real.sin (2 * π * x)) ^ 2) = 8 / π ^ 2 := by
  let G : ℝ → ℝ := fun x => (4 / π) ^ 2 * (x / 2 - Real.sin (4 * π * x) / (8 * π))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((4 / π * Real.sin (2 * π * x)) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => 4 * π * t) (4 * π) x := by
      simpa using (hasDerivAt_id x).const_mul (4 * π)
    have h3 : HasDerivAt (fun t : ℝ => Real.sin (4 * π * t) / (8 * π))
        (Real.cos (4 * π * x) * (4 * π) / (8 * π)) x :=
      (h2.sin).div_const (8 * π)
    have h4 : HasDerivAt G ((4 / π) ^ 2 * (1 / 2 - Real.cos (4 * π * x) * (4 * π) / (8 * π))) x :=
      (h1.sub h3).const_mul ((4 / π) ^ 2)
    convert h4 using 1
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hcos : Real.cos (4 * π * x) = 1 - 2 * Real.sin (2 * π * x) ^ 2 := by
      have harg : 4 * π * x = 2 * (2 * π * x) := by ring
      rw [harg, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (2 * π * x)
      linarith
    rw [hcos]
    field_simp [hpi]
    ring
  have hint : IntervalIntegrable (fun x => (4 / π * Real.sin (2 * π * x)) ^ 2) volume 0 1 := by
    have hc : Continuous (fun x => (4 / π * Real.sin (2 * π * x)) ^ 2) :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).pow 2
    exact hc.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin4 : Real.sin (4 * π * 1) = 0 := by
    rw [mul_one]
    have : (4 : ℝ) * π = ((4 : ℕ) : ℝ) * π := by norm_num
    rw [this]
    exact Real.sin_nat_mul_pi 4
  dsimp only [G]
  rw [hsin4]
  simp
  ring

private lemma integral_sqw_mul_sin (k : ℕ) (hk : 0 < k) :
    (∫ x in (0 : ℝ)..1, sqw ((k : ℝ) * x) * Real.sin (2 * π * x)) =
      if k = 1 then 2 / π else 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have h2k : 0 < 2 * k := by omega
  have h2k0 : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h2k)
  rw [integral_zero_one_split (2 * k) h2k (fun j _ => intervalIntegrable_sqw_mul_sin k _ _)]
  have hpiece : ∀ j ∈ Finset.range (2 * k),
      (∫ x in ((j : ℝ) / ((2 * k : ℕ) : ℝ))..(((j + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)),
        sqw ((k : ℝ) * x) * Real.sin (2 * π * x)) =
      (-1 : ℝ) ^ j * (Real.cos (π * (j : ℝ) / (k : ℝ)) -
        Real.cos (π * ((j + 1 : ℕ) : ℝ) / (k : ℝ))) / (2 * π) := by
    intro j _
    set u : ℝ := (j : ℝ) / ((2 * k : ℕ) : ℝ)
    set v : ℝ := ((j + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)
    have huv : u ≤ v := by
      dsimp only [u, v]
      gcongr
      exact_mod_cast Nat.le_succ j
    have heq : (∫ x in u..v, sqw ((k : ℝ) * x) * Real.sin (2 * π * x)) =
        ∫ x in u..v, (-1 : ℝ) ^ j * Real.sin (2 * π * x) := by
      refine integral_eq_of_eq_on_Ioo huv ?_
      intro x hx1 hx2
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hy1 : (j : ℝ) / 2 < (k : ℝ) * x := by
        have : (k : ℝ) * u = (j : ℝ) / 2 := by
          dsimp only [u]; push_cast; field_simp [hk0]
        nlinarith
      have hy2 : (k : ℝ) * x < ((j + 1 : ℕ) : ℝ) / 2 := by
        have : (k : ℝ) * v = ((j + 1 : ℕ) : ℝ) / 2 := by
          dsimp only [v]; push_cast; field_simp [hk0]
        nlinarith
      rw [sqw_on_half_interval j hy1 hy2]
    rw [heq, intervalIntegral.integral_const_mul]
    let H : ℝ → ℝ := fun x => -Real.cos (2 * π * x) / (2 * π)
    have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt H (Real.sin (2 * π * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * π)
      have h2 : HasDerivAt H (-(-Real.sin (2 * π * x) * (2 * π)) / (2 * π)) x :=
        ((h1.cos).neg).div_const (2 * π)
      convert h2 using 1
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    have hint : IntervalIntegrable (fun x => Real.sin (2 * π * x)) volume u v :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable u v
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2u : 2 * π * u = π * (j : ℝ) / (k : ℝ) := by
      dsimp only [u]; push_cast; field_simp [hk0]
    have h2v : 2 * π * v = π * ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
      dsimp only [v]; push_cast; field_simp [hk0]
    dsimp only [H]
    rw [h2u, h2v]
    ring
  rw [Finset.sum_congr rfl hpiece]
  by_cases hk1 : k = 1
  · subst hk1
    rw [if_pos rfl]
    simp only [Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hc2 : Real.cos (π * 2) = 1 := by
      rw [mul_comm]
      exact Real.cos_two_pi
    rw [hc2]
    field_simp [hpi]
    ring
  · rw [if_neg hk1]
    have hk2 : 2 ≤ k := by omega
    let θ : ℝ := π / (k : ℝ)
    let ω : ℂ := -Complex.exp (Complex.I * (θ : ℂ))
    have hω_ne : ω ≠ 1 := by
      intro h
      have h1 : Complex.exp (Complex.I * (θ : ℂ)) = -1 := by
        dsimp only [ω] at h
        linear_combination -h
      have hre := congrArg Complex.re h1
      have hexpre : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
        ring
      rw [hexpre] at hre
      simp only [Complex.neg_re, Complex.one_re] at hre
      have hθ0 : 0 ≤ θ := by
        dsimp only [θ]
        exact div_nonneg (le_of_lt Real.pi_pos) (Nat.cast_nonneg k)
      have hθpi2 : θ ≤ π / 2 := by
        dsimp only [θ]
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hk2r
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi2⟩
      linarith
    have hω_pow : ω ^ (2 * k) = 1 := by
      dsimp only [ω]
      rw [neg_pow, ← Complex.exp_nat_mul]
      have hneg : (-1 : ℂ) ^ (2 * k) = 1 := by
        rw [pow_mul]; norm_num
      have harg : ((2 * k : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) = (2 * π : ℂ) * Complex.I := by
        dsimp only [θ]
        push_cast
        have hk0c : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
        field_simp [hk0c]
      rw [hneg, one_mul, harg, Complex.exp_two_pi_mul_I]
    have hgeom : ∑ j ∈ Finset.range (2 * k), ω ^ j = 0 := by
      rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]
    have hωj_re : ∀ j : ℕ, (ω ^ j).re = (-1 : ℝ) ^ j * Real.cos (π * (j : ℝ) / (k : ℝ)) := by
      intro j
      dsimp only [ω]
      rw [neg_pow, ← Complex.exp_nat_mul]
      have harg : (j : ℂ) * (Complex.I * (θ : ℂ)) = ((π * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
        dsimp only [θ]; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hneg_cast : ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
      rw [hneg_cast]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im]
      ring
    have hωj1_re : ∀ j : ℕ,
        (Complex.exp (Complex.I * (θ : ℂ)) * ω ^ j).re =
          (-1 : ℝ) ^ j * Real.cos (π * ((j + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      intro j
      dsimp only [ω]
      rw [neg_pow, ← Complex.exp_nat_mul]
      have hmul : Complex.exp (Complex.I * (θ : ℂ)) * ((-1 : ℂ) ^ j * Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ)))) =
          (-1 : ℂ) ^ j * Complex.exp (((j + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ))) := by
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hmul]
      have harg : ((j + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
          ((π * ((j + 1 : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
        dsimp only [θ]; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hneg_cast : ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
      rw [hneg_cast]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im]
      ring
    have hsum1 : ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * Real.cos (π * (j : ℝ) / (k : ℝ)) = 0 := by
      have := congrArg Complex.re hgeom
      simp only [Complex.re_sum, Complex.zero_re] at this
      simpa only [hωj_re] using this
    have hsum2 : ∑ j ∈ Finset.range (2 * k),
        (-1 : ℝ) ^ j * Real.cos (π * ((j + 1 : ℕ) : ℝ) / (k : ℝ)) = 0 := by
      have h0 : Complex.exp (Complex.I * (θ : ℂ)) * ∑ j ∈ Finset.range (2 * k), ω ^ j = 0 := by
        rw [hgeom, mul_zero]
      rw [Finset.mul_sum] at h0
      have := congrArg Complex.re h0
      simp only [Complex.re_sum, Complex.zero_re] at this
      simpa only [hωj1_re] using this
    have hcomb : ∑ j ∈ Finset.range (2 * k),
        (-1 : ℝ) ^ j * (Real.cos (π * (j : ℝ) / (k : ℝ)) -
          Real.cos (π * ((j + 1 : ℕ) : ℝ) / (k : ℝ))) / (2 * π) =
        (∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * Real.cos (π * (j : ℝ) / (k : ℝ)) -
          ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * Real.cos (π * ((j + 1 : ℕ) : ℝ) / (k : ℝ))) /
          (2 * π) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hcomb, hsum1, hsum2, sub_self, zero_div]

/-! ### Part 3: Inner product `∫_0^1 sqw(a*x) sqw(b*x) = gcd(a,b)^2 / (a*b)` for odd `a, b` -/

private def tri (a m : ℕ) : ℤ :=
  let r := m % (2 * a)
  if r ≤ a then (r : ℤ) else (2 * a - r : ℤ)

private lemma tri_zero (a : ℕ) : tri a 0 = 0 := by
  simp [tri]

private lemma tri_succ (a : ℕ) (ha : 0 < a) (m : ℕ) :
    tri a (m + 1) - tri a m = (-1 : ℤ) ^ (m / a) := by
  have h2a : 0 < 2 * a := by omega
  set q := m / (2 * a)
  set r := m % (2 * a)
  have hrm : 2 * a * q + r = m := Nat.div_add_mod m (2 * a)
  have hrlt : r < 2 * a := Nat.mod_lt m h2a
  by_cases h1 : r < a
  · have hdiv : m / a = 2 * q := by
      have : m = a * (2 * q) + r := by rw [← hrm]; ring
      rw [this, Nat.mul_add_div ha, Nat.div_eq_of_lt h1, add_zero]
    have hmod1 : (m + 1) % (2 * a) = r + 1 := by
      have : m + 1 = (r + 1) + (2 * a) * q := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hle0 : r ≤ a := by omega
    have hle1 : r + 1 ≤ a := by omega
    simp only [tri, hmod1, show m % (2 * a) = r from rfl, hle0, hle1, ↓reduceIte, hdiv, pow_mul]
    push_cast
    norm_num
  · have hdiv : m / a = 2 * q + 1 := by
      have : m = a * (2 * q + 1) + (r - a) := by
        have hmul : a * (2 * q + 1) = 2 * a * q + a := by ring
        omega
      rw [this, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega), add_zero]
    have hpow : (-1 : ℤ) ^ (2 * q + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    by_cases h2 : r + 1 < 2 * a
    · have hmod1 : (m + 1) % (2 * a) = r + 1 := by
        have : m + 1 = (r + 1) + (2 * a) * q := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
      by_cases hra : r = a
      · simp only [tri, hmod1, show m % (2 * a) = r from rfl, hra, le_refl, ↓reduceIte,
          hdiv, hpow]
        omega
      · have hnot0 : ¬ (r ≤ a) := by omega
        have hnot1 : ¬ (r + 1 ≤ a) := by omega
        simp only [tri, hmod1, show m % (2 * a) = r from rfl, hnot0, hnot1, ↓reduceIte, hdiv, hpow]
        omega
    · have hrend : r + 1 = 2 * a := by omega
      have hmod1 : (m + 1) % (2 * a) = 0 := by
        have : m + 1 = (2 * a) * (q + 1) := by rw [mul_add, mul_one]; omega
        rw [this, Nat.mul_mod_right]
      by_cases hra : r = a
      · simp only [tri, hmod1, show m % (2 * a) = r from rfl, hra, le_refl, Nat.zero_le,
          ↓reduceIte, hdiv, hpow]
        omega
      · have hnot0 : ¬ (r ≤ a) := by omega
        simp only [tri, hmod1, show m % (2 * a) = r from rfl, hnot0, Nat.zero_le, ↓reduceIte,
          hdiv, hpow]
        omega

private lemma sum_neg_one_div_block (a b j : ℕ) (ha : 0 < a) :
    ∑ r ∈ Finset.range b, (-1 : ℤ) ^ ((j * b + r) / a) =
      tri a ((j + 1) * b) - tri a (j * b) := by
  have hgen : ∀ n : ℕ, ∑ r ∈ Finset.range n, (-1 : ℤ) ^ ((j * b + r) / a) =
      tri a (j * b + n) - tri a (j * b) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← tri_succ a ha (j * b + n)]
      have : j * b + (n + 1) = j * b + n + 1 := by omega
      rw [this]
      ring
  have := hgen b
  have hmul : (j + 1) * b = j * b + b := by ring
  rw [hmul]
  exact this

private lemma sum_range_mul_eq {α : Type*} [AddCommMonoid α] (a b : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (a * b), f k =
      ∑ j ∈ Finset.range a, ∑ r ∈ Finset.range b, f (j * b + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_alt_diff (F : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (F (j + 1) - F j) =
      (-1 : ℤ) ^ (n - 1) * F n - F 0 -
        2 * ∑ j ∈ Finset.Ico 1 n, (-1 : ℤ) ^ j * F j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : 1 ≤ n := by omega
      rw [Finset.sum_range_succ, ih hn1]
      have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : n ∉ Finset.Ico 1 n := by simp
      rw [hIco, Finset.sum_insert hnotmem]
      have hpow : (-1 : ℤ) ^ n = -((-1 : ℤ) ^ (n - 1)) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp [pow_succ]
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      linear_combination (F n) * hpow

private lemma sum_alt_Ico_odd (k : ℕ) :
    ∑ u ∈ Finset.Ico 1 (2 * k + 1), (-1 : ℤ) ^ u * (u : ℤ) = (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Finset.Ico 1 (2 * (k + 1) + 1) =
        insert (2 * k + 2) (insert (2 * k + 1) (Finset.Ico 1 (2 * k + 1))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hm1 : 2 * k + 1 ∉ Finset.Ico 1 (2 * k + 1) := by simp
    have hm2 : 2 * k + 2 ∉ insert (2 * k + 1) (Finset.Ico 1 (2 * k + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_insert hm2, Finset.sum_insert hm1, ih]
    have hp1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℤ) ^ (2 * k + 2) = 1 := by
      have : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [this, pow_mul]; norm_num
    rw [hp1, hp2]
    push_cast
    ring

private lemma sum_neg_one_div_coprime_odd {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hcop : Nat.Coprime a b) :
    ∑ k ∈ Finset.range (a * b), (-1 : ℤ) ^ (k / a + k / b) = 1 := by
  obtain ⟨ka, rfl⟩ := ha
  obtain ⟨kb, rfl⟩ := hb
  set a := 2 * ka + 1
  set b := 2 * kb + 1
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have h1 : ∑ k ∈ Finset.range (a * b), (-1 : ℤ) ^ (k / a + k / b) =
      ∑ j ∈ Finset.range a, (-1 : ℤ) ^ j * (tri a ((j + 1) * b) - tri a (j * b)) := by
    rw [sum_range_mul_eq]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hinner : ∑ r ∈ Finset.range b, (-1 : ℤ) ^ ((j * b + r) / a + (j * b + r) / b) =
        (-1 : ℤ) ^ j * ∑ r ∈ Finset.range b, (-1 : ℤ) ^ ((j * b + r) / a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hr' : r < b := Finset.mem_range.mp hr
      have hdivb : (j * b + r) / b = j := by
        rw [mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hr', add_zero]
      rw [hdivb, pow_add, mul_comm]
    rw [hinner, sum_neg_one_div_block a b j ha_pos]
  rw [h1, sum_alt_diff (fun j => tri a (j * b)) a (by omega)]
  have hpow_a : (-1 : ℤ) ^ (a - 1) = 1 := by
    have : a - 1 = 2 * ka := by omega
    rw [this, pow_mul]; norm_num
  have htri_ab : tri a (a * b) = (a : ℤ) := by
    have hmod : (a * b) % (2 * a) = a := by
      have : a * b = a + (2 * a) * kb := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp [tri, hmod]
  have htri0 : tri a (0 * b) = 0 := by simp [tri_zero]
  rw [hpow_a, one_mul, htri_ab, htri0, sub_zero]
  let f : ℕ → ℕ := fun j =>
    let r := (j * b) % (2 * a)
    if r ≤ a then r else 2 * a - r
  have hf_tri : ∀ j : ℕ, (f j : ℤ) = tri a (j * b) := by
    intro j
    dsimp only [f, tri]
    split_ifs with h
    · rfl
    · have hrlt : (j * b) % (2 * a) < 2 * a := Nat.mod_lt _ (by omega)
      omega
  have hf_parity : ∀ j : ℕ, (-1 : ℤ) ^ j = (-1 : ℤ) ^ (f j) := by
    intro j
    have h2 : (f j) % 2 = j % 2 := by
      dsimp only [f]
      have hmod2 : ((j * b) % (2 * a)) % 2 = (j * b) % 2 := by
        have h2d : 2 ∣ 2 * a := ⟨a, rfl⟩
        exact Nat.mod_mod_of_dvd (j * b) h2d
      have hjb2 : (j * b) % 2 = j % 2 := by
        rw [Nat.mul_mod, show b % 2 = 1 by omega, mul_one, Nat.mod_mod]
      split_ifs with h
      · omega
      · have hrlt : (j * b) % (2 * a) < 2 * a := Nat.mod_lt _ (by omega)
        omega
    have hpow_mod : ∀ n : ℕ, (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
      intro n
      have := Nat.div_add_mod n 2
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · rw [if_pos h0]; have hn : n = 2 * (n / 2) := by omega
        rw [hn, pow_mul]; norm_num
      · rw [if_neg (by omega)]; have hn : n = 2 * (n / 2) + 1 := by omega
        rw [hn, pow_succ, pow_mul]; norm_num
    rw [hpow_mod j, hpow_mod (f j), h2]
  have hcop2ab : Nat.Coprime (2 * a) b := by
    have h2b : Nat.Coprime 2 b := by
      rw [Nat.coprime_two_left]
      exact ⟨kb, rfl⟩
    exact h2b.mul_left hcop
  have hf_maps : Set.MapsTo f (Finset.Ico 1 a) (Finset.Ico 1 a) := by
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_Ico] at hj ⊢
    dsimp only [f]
    set r := (j * b) % (2 * a)
    have hrlt : r < 2 * a := Nat.mod_lt _ (by omega)
    have hr0 : r ≠ 0 := by
      intro h0
      have hdvd : a ∣ j * b := dvd_trans ⟨2, by ring⟩ (Nat.dvd_of_mod_eq_zero h0)
      have hdvdj : a ∣ j := hcop.dvd_of_dvd_mul_right hdvd
      have := Nat.le_of_dvd (by omega) hdvdj
      omega
    have hra : r ≠ a := by
      intro hEq
      have hmod_a : (j * b) % a = 0 := by
        have h1 : (j * b) % a = r % a := (Nat.mod_mod_of_dvd (j * b) ⟨2, by ring⟩).symm
        rw [h1, hEq, Nat.mod_self]
      have hdvdj : a ∣ j := hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod_a)
      have := Nat.le_of_dvd (by omega) hdvdj
      omega
    split_ifs with h <;> omega
  have hf_inj : Set.InjOn f (Finset.Ico 1 a) := by
    intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hj1 hj2
    set r1 := (j1 * b) % (2 * a)
    set r2 := (j2 * b) % (2 * a)
    have hr1 : r1 < 2 * a := Nat.mod_lt _ (by omega)
    have hr2 : r2 < 2 * a := Nat.mod_lt _ (by omega)
    have hcase : r1 = r2 ∨ r1 + r2 = 2 * a := by
      dsimp only [f] at heq
      split_ifs at heq <;> omega
    rcases hcase with hEq | hSum
    · by_cases hle : j1 ≤ j2
      · have hdvd : 2 * a ∣ (j2 - j1) * b := by
          have : (j2 - j1) * b = j2 * b - j1 * b := Nat.sub_mul j2 j1 b
          rw [this]
          have h1 : j2 * b = (2 * a) * (j2 * b / (2 * a)) + r2 := (Nat.div_add_mod _ _).symm
          have h2 : j1 * b = (2 * a) * (j1 * b / (2 * a)) + r1 := (Nat.div_add_mod _ _).symm
          have hq : j1 * b / (2 * a) ≤ j2 * b / (2 * a) :=
            Nat.div_le_div_right (Nat.mul_le_mul_right b hle)
          refine ⟨j2 * b / (2 * a) - j1 * b / (2 * a), ?_⟩
          rw [Nat.mul_sub]
          omega
        have hdvd' : 2 * a ∣ j2 - j1 := hcop2ab.dvd_of_dvd_mul_right hdvd
        by_contra hne
        have hpos : 0 < j2 - j1 := by omega
        have := Nat.le_of_dvd hpos hdvd'
        omega
      · have hdvd : 2 * a ∣ (j1 - j2) * b := by
          have : (j1 - j2) * b = j1 * b - j2 * b := Nat.sub_mul j1 j2 b
          rw [this]
          have h1 : j1 * b = (2 * a) * (j1 * b / (2 * a)) + r1 := (Nat.div_add_mod _ _).symm
          have h2 : j2 * b = (2 * a) * (j2 * b / (2 * a)) + r2 := (Nat.div_add_mod _ _).symm
          have hq : j2 * b / (2 * a) ≤ j1 * b / (2 * a) :=
            Nat.div_le_div_right (Nat.mul_le_mul_right b (by omega))
          refine ⟨j1 * b / (2 * a) - j2 * b / (2 * a), ?_⟩
          rw [Nat.mul_sub]
          omega
        have hdvd' : 2 * a ∣ j1 - j2 := hcop2ab.dvd_of_dvd_mul_right hdvd
        have hpos : 0 < j1 - j2 := by omega
        have := Nat.le_of_dvd hpos hdvd'
        omega
    · have hdvd : 2 * a ∣ (j1 + j2) * b := by
        set q1 := j1 * b / (2 * a)
        set q2 := j2 * b / (2 * a)
        have h1 : j1 * b = (2 * a) * q1 + r1 := (Nat.div_add_mod _ _).symm
        have h2 : j2 * b = (2 * a) * q2 + r2 := (Nat.div_add_mod _ _).symm
        refine ⟨q1 + q2 + 1, ?_⟩
        calc (j1 + j2) * b = j1 * b + j2 * b := add_mul j1 j2 b
          _ = ((2 * a) * q1 + r1) + ((2 * a) * q2 + r2) := by rw [h1, h2]
          _ = (2 * a) * q1 + (2 * a) * q2 + (r1 + r2) := by ring
          _ = (2 * a) * q1 + (2 * a) * q2 + 2 * a := by rw [hSum]
          _ = 2 * a * (q1 + q2 + 1) := by ring
      have hdvd' : 2 * a ∣ j1 + j2 := hcop2ab.dvd_of_dvd_mul_right hdvd
      have := Nat.le_of_dvd (by omega) hdvd'
      omega
  have hf_bij : Set.BijOn f (Finset.Ico 1 a) (Finset.Ico 1 a) :=
    ⟨hf_maps, hf_inj, Finset.surjOn_of_injOn_of_card_le f hf_maps hf_inj le_rfl⟩
  have hsum_eq : ∑ j ∈ Finset.Ico 1 a, (-1 : ℤ) ^ j * tri a (j * b) =
      ∑ u ∈ Finset.Ico 1 a, (-1 : ℤ) ^ u * (u : ℤ) := by
    refine Finset.sum_nbij f (fun j hj => hf_maps hj) hf_inj hf_bij.2.2 ?_
    intro j _
    rw [hf_parity j, ← hf_tri j]
  rw [hsum_eq, sum_alt_Ico_odd ka]
  dsimp only [a]
  push_cast
  ring

private lemma integral_sqw_mul_sqw_coprime_odd {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hcop : Nat.Coprime a b) :
    (∫ x in (0 : ℝ)..1, sqw ((a : ℝ) * x) * sqw ((b : ℝ) * x)) =
      1 / ((a : ℝ) * (b : ℝ)) := by
  have ha_pos : 0 < a := by obtain ⟨k, rfl⟩ := ha; omega
  have hb_pos : 0 < b := by obtain ⟨k, rfl⟩ := hb; omega
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha_pos)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
  set N := 2 * a * b
  have hN_pos : 0 < N := by positivity
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
  rw [integral_zero_one_split N hN_pos (fun _ _ => intervalIntegrable_sqw_mul_sqw a b _ _)]
  have hpiece : ∀ k ∈ Finset.range N,
      (∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
        sqw ((a : ℝ) * x) * sqw ((b : ℝ) * x)) =
      (-1 : ℝ) ^ (k / a + k / b) / (N : ℝ) := by
    intro k _
    set u : ℝ := (k : ℝ) / (N : ℝ)
    set v : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have huv : u ≤ v := by
      dsimp only [u, v]; gcongr; exact_mod_cast Nat.le_succ k
    have heq : (∫ x in u..v, sqw ((a : ℝ) * x) * sqw ((b : ℝ) * x)) =
        ∫ _x in u..v, (-1 : ℝ) ^ (k / a + k / b) := by
      refine integral_eq_of_eq_on_Ioo huv ?_
      intro x hx1 hx2
      have hjb1 : ((k / b : ℕ) : ℝ) / 2 < (a : ℝ) * x := by
        have h1 : (k / b) * b ≤ k := Nat.div_mul_le_self k b
        have h1r : ((k / b : ℕ) : ℝ) * (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        have hax : (k : ℝ) / (2 * (b : ℝ)) < (a : ℝ) * x := by
          have : (a : ℝ) * u = (k : ℝ) / (2 * (b : ℝ)) := by
            dsimp only [u, N]; push_cast; field_simp [ha0, hb0]
          have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
          nlinarith
        have hle : ((k / b : ℕ) : ℝ) / 2 ≤ (k : ℝ) / (2 * (b : ℝ)) := by
          have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        linarith
      have hjb2 : (a : ℝ) * x < ((k / b + 1 : ℕ) : ℝ) / 2 := by
        have h2 : k + 1 ≤ (k / b + 1) * b := by
          have := Nat.lt_div_mul_add (a := k) hb_pos
          rw [add_mul, one_mul]
          omega
        have h2r : ((k + 1 : ℕ) : ℝ) ≤ ((k / b + 1 : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast h2
        have hax : (a : ℝ) * x < ((k + 1 : ℕ) : ℝ) / (2 * (b : ℝ)) := by
          have : (a : ℝ) * v = ((k + 1 : ℕ) : ℝ) / (2 * (b : ℝ)) := by
            dsimp only [v, N]; push_cast; field_simp [ha0, hb0]
          have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
          nlinarith
        have hle : ((k + 1 : ℕ) : ℝ) / (2 * (b : ℝ)) ≤ ((k / b + 1 : ℕ) : ℝ) / 2 := by
          have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      have hja1 : ((k / a : ℕ) : ℝ) / 2 < (b : ℝ) * x := by
        have h1 : (k / a) * a ≤ k := Nat.div_mul_le_self k a
        have h1r : ((k / a : ℕ) : ℝ) * (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        have hbx : (k : ℝ) / (2 * (a : ℝ)) < (b : ℝ) * x := by
          have : (b : ℝ) * u = (k : ℝ) / (2 * (a : ℝ)) := by
            dsimp only [u, N]; push_cast; field_simp [ha0, hb0]
          have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
          nlinarith
        have hle : ((k / a : ℕ) : ℝ) / 2 ≤ (k : ℝ) / (2 * (a : ℝ)) := by
          have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        linarith
      have hja2 : (b : ℝ) * x < ((k / a + 1 : ℕ) : ℝ) / 2 := by
        have h2 : k + 1 ≤ (k / a + 1) * a := by
          have := Nat.lt_div_mul_add (a := k) ha_pos
          rw [add_mul, one_mul]
          omega
        have h2r : ((k + 1 : ℕ) : ℝ) ≤ ((k / a + 1 : ℕ) : ℝ) * (a : ℝ) := by exact_mod_cast h2
        have hbx : (b : ℝ) * x < ((k + 1 : ℕ) : ℝ) / (2 * (a : ℝ)) := by
          have : (b : ℝ) * v = ((k + 1 : ℕ) : ℝ) / (2 * (a : ℝ)) := by
            dsimp only [v, N]; push_cast; field_simp [ha0, hb0]
          have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
          nlinarith
        have hle : ((k + 1 : ℕ) : ℝ) / (2 * (a : ℝ)) ≤ ((k / a + 1 : ℕ) : ℝ) / 2 := by
          have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      rw [sqw_on_half_interval (k / b) hjb1 hjb2, sqw_on_half_interval (k / a) hja1 hja2,
        pow_add, mul_comm]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]
    have hvu : v - u = 1 / (N : ℝ) := by
      dsimp only [u, v]; push_cast; ring
    rw [hvu]
    ring
  rw [Finset.sum_congr rfl hpiece, ← Finset.sum_div]
  have hN_split : N = a * b + a * b := by dsimp only [N]; ring
  have hsum2 : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k / a + k / b) =
      2 * ∑ k ∈ Finset.range (a * b), (-1 : ℝ) ^ (k / a + k / b) := by
    rw [hN_split, Finset.sum_range_add]
    have hshift : ∑ k ∈ Finset.range (a * b), (-1 : ℝ) ^ ((a * b + k) / a + (a * b + k) / b) =
        ∑ k ∈ Finset.range (a * b), (-1 : ℝ) ^ (k / a + k / b) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hd1 : (a * b + k) / a = b + k / a := Nat.mul_add_div ha_pos b k
      have hd2 : (a * b + k) / b = a + k / b := by
        rw [mul_comm a b]; exact Nat.mul_add_div hb_pos a k
      rw [hd1, hd2]
      have heven : Even (b + a) := by
        obtain ⟨ka, hka⟩ := ha
        obtain ⟨kb, hkb⟩ := hb
        exact ⟨ka + kb + 1, by omega⟩
      have hexp : b + k / a + (a + k / b) = (b + a) + (k / a + k / b) := by omega
      rw [hexp, pow_add, heven.neg_one_pow, one_mul]
    rw [hshift]; ring
  have hcast : ∑ k ∈ Finset.range (a * b), (-1 : ℝ) ^ (k / a + k / b) = 1 := by
    have hZ := sum_neg_one_div_coprime_odd ha hb hcop
    have hR := congrArg (Int.cast (R := ℝ)) hZ
    simpa using hR
  rw [hsum2, hcast, mul_one]
  dsimp only [N]
  push_cast
  field_simp [ha0, hb0]

private lemma integral_sqw_mul_sqw_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    (∫ x in (0 : ℝ)..1, sqw ((a : ℝ) * x) * sqw ((b : ℝ) * x)) =
      ((Nat.gcd a b : ℕ) : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ)) := by
  have ha_pos : 0 < a := by obtain ⟨k, rfl⟩ := ha; omega
  have hb_pos : 0 < b := by obtain ⟨k, rfl⟩ := hb; omega
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
  set a' := a / g
  set b' := b / g
  have hga : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgb : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have ha' : Odd a' := by
    rw [← hga, Nat.odd_mul] at ha; exact ha.2
  have hb' : Odd b' := by
    rw [← hgb, Nat.odd_mul] at hb; exact hb.2
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hfn : (fun x : ℝ => sqw ((a : ℝ) * x) * sqw ((b : ℝ) * x)) =
      fun x => sqw ((a' : ℝ) * ((g : ℝ) * x)) * sqw ((b' : ℝ) * ((g : ℝ) * x)) := by
    ext x
    have h1 : (a : ℝ) * x = (a' : ℝ) * ((g : ℝ) * x) := by
      have : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast hga.symm
      rw [this]; ring
    have h2 : (b : ℝ) * x = (b' : ℝ) * ((g : ℝ) * x) := by
      have : (b : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hgb.symm
      rw [this]; ring
    rw [h1, h2]
  rw [hfn]
  have hper : ∀ x : ℝ,
      sqw ((a' : ℝ) * (x + 1)) * sqw ((b' : ℝ) * (x + 1)) =
        sqw ((a' : ℝ) * x) * sqw ((b' : ℝ) * x) := by
    intro x
    rw [mul_add, mul_one, mul_add, mul_one, sqw_add_nat, sqw_add_nat]
  have hint : ∀ u v : ℝ,
      IntervalIntegrable (fun x => sqw ((a' : ℝ) * ((g : ℝ) * x)) * sqw ((b' : ℝ) * ((g : ℝ) * x)))
        volume u v := by
    intro u v
    rw [← hfn]
    exact intervalIntegrable_sqw_mul_sqw a b u v
  rw [integral_comp_nat_mul_periodic (F := fun x => sqw ((a' : ℝ) * x) * sqw ((b' : ℝ) * x))
    g hg_pos hper hint, integral_sqw_mul_sqw_coprime_odd ha' hb' hcop]
  have ha'0 : (a' : ℝ) ≠ 0 := by obtain ⟨k, hk⟩ := ha'; rw [hk]; positivity
  have hb'0 : (b' : ℝ) ≠ 0 := by obtain ⟨k, hk⟩ := hb'; rw [hk]; positivity
  have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
  have hgaR : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast hga.symm
  have hgbR : (b : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hgb.symm
  rw [hgaR, hgbR]
  field_simp [ha'0, hb'0, hg0]

/-! ### Part 4: Jordan totient `J2` and exact rewrite of `∫_0^1 (partialSum M x)^2` -/

private noncomputable def J2 (d : ℕ) : ℝ :=
  ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) * ((d / e : ℕ) : ℝ) ^ 2

private lemma sum_moebius_divisors_real (m : ℕ) :
    ∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℝ) = if m = 1 then 1 else 0 := by
  have hZ : ∑ e ∈ m.divisors, ArithmeticFunction.moebius e = if m = 1 then 1 else 0 := by
    have h1 := ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius) (x := m)
    rw [ArithmeticFunction.moebius_mul_coe_zeta] at h1
    simpa [ArithmeticFunction.one_apply] using h1.symm
  have hR := congrArg (Int.cast (R := ℝ)) hZ
  simpa using hR

private lemma sum_divisors_J2 (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, J2 d = (n : ℝ) ^ 2 := by
  unfold J2
  have hn0 : n ≠ 0 := by omega
  have h1 : ∑ d ∈ n.divisors, ∑ e ∈ d.divisors,
        (ArithmeticFunction.moebius e : ℝ) * ((d / e : ℕ) : ℝ) ^ 2 =
      ∑ p ∈ n.divisors.sigma (fun d => d.divisors),
        (ArithmeticFunction.moebius p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) ^ 2 :=
    (Finset.sum_sigma (s := n.divisors) (t := fun d => d.divisors)
      (f := fun p => (ArithmeticFunction.moebius p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) ^ 2)).symm
  have h2 : ∑ k ∈ n.divisors, ∑ e ∈ (n / k).divisors,
        (ArithmeticFunction.moebius e : ℝ) * (k : ℝ) ^ 2 =
      ∑ q ∈ n.divisors.sigma (fun k => (n / k).divisors),
        (ArithmeticFunction.moebius q.2 : ℝ) * (q.1 : ℝ) ^ 2 :=
    (Finset.sum_sigma (s := n.divisors) (t := fun k => (n / k).divisors)
      (f := fun q => (ArithmeticFunction.moebius q.2 : ℝ) * (q.1 : ℝ) ^ 2)).symm
  have hbij : ∑ p ∈ n.divisors.sigma (fun d => d.divisors),
        (ArithmeticFunction.moebius p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) ^ 2 =
      ∑ q ∈ n.divisors.sigma (fun k => (n / k).divisors),
        (ArithmeticFunction.moebius q.2 : ℝ) * (q.1 : ℝ) ^ 2 := by
    refine Finset.sum_nbij (fun p => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hdn, _⟩, ⟨hed, hd0⟩⟩
      have he0 : p.2 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hed; exact hd0 hed
      have hmul : (p.1 / p.2) * p.2 = p.1 := Nat.div_mul_cancel hed
      have hk_dvd : p.1 / p.2 ∣ n := dvd_trans ⟨p.2, hmul.symm⟩ hdn
      have hk0 : p.1 / p.2 ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact hd0 hmul.symm
      refine ⟨⟨hk_dvd, hn0⟩, ?_, Nat.div_ne_zero_iff.mpr ⟨hk0, Nat.le_of_dvd (by omega) hk_dvd⟩⟩
      rcases hdn with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hnt : n = (p.1 / p.2) * (p.2 * t) := by
        calc n = p.1 * t := ht
          _ = ((p.1 / p.2) * p.2) * t := by rw [hmul]
          _ = (p.1 / p.2) * (p.2 * t) := by ring
      exact Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hk0) hnt
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
      have h2eq : p1.2 = p2.2 := congrArg Sigma.snd heq
      have h1eq : p1.1 / p1.2 = p2.1 / p2.2 := congrArg Sigma.fst heq
      have hmul1 : (p1.1 / p1.2) * p1.2 = p1.1 := Nat.div_mul_cancel hp1.2.1
      have hmul2 : (p2.1 / p2.2) * p2.2 = p2.1 := Nat.div_mul_cancel hp2.2.1
      have hfst : p1.1 = p2.1 := by rw [← hmul1, ← hmul2, h1eq, h2eq]
      exact Sigma.ext hfst (heq_of_eq h2eq)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hq
      rcases hq with ⟨⟨hkn, _⟩, ⟨he, hnk0⟩⟩
      have hk0 : q.1 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hkn; exact hn0 hkn
      have he0 : q.2 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at he; exact hnk0 he
      refine ⟨⟨q.1 * q.2, q.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors]
        have hdn : q.1 * q.2 ∣ n := by
          rcases he with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have hmul : q.1 * (n / q.1) = n := Nat.mul_div_cancel' hkn
          rw [← hmul, ht]; ring
        exact ⟨⟨hdn, hn0⟩, ⟨⟨q.1, mul_comm q.1 q.2⟩, mul_ne_zero hk0 he0⟩⟩
      · exact Sigma.ext (Nat.mul_div_cancel q.1 (Nat.pos_of_ne_zero he0)) (heq_of_eq rfl)
    · intro p _
      rfl
  rw [h1, hbij, ← h2]
  have hinner : ∀ k ∈ n.divisors,
      ∑ e ∈ (n / k).divisors, (ArithmeticFunction.moebius e : ℝ) * (k : ℝ) ^ 2 =
        if k = n then (n : ℝ) ^ 2 else 0 := by
    intro k hk
    rw [← Finset.sum_mul, sum_moebius_divisors_real]
    rw [Nat.mem_divisors] at hk
    have hiff : n / k = 1 ↔ k = n := by
      constructor
      · intro h
        have := Nat.mul_div_cancel' hk.1
        rw [h, mul_one] at this
        exact this
      · intro h; subst h; exact Nat.div_self (by omega)
    by_cases hkn : k = n
    · rw [if_pos (hiff.mpr hkn), if_pos hkn, hkn, one_mul]
    · rw [if_neg (fun h => hkn (hiff.mp h)), if_neg hkn, zero_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  rw [if_pos (Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩)]

private lemma prod_primeFactors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  have hd0 : d ≠ 0 := hd.ne_zero
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst hd1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      set m := d / p
      have hpm : p * m = d := Nat.mul_div_cancel' hpd
      have hm_lt : m < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd0) hp.one_lt
      have hm_sqf : Squarefree m := hd.squarefree_of_dvd ⟨p, by rw [mul_comm, hpm]⟩
      have hm0 : m ≠ 0 := hm_sqf.ne_zero
      have hnot : ¬ p ∣ m := by
        intro hpm'
        have hpp : p * p ∣ d := by
          rcases hpm' with ⟨t, ht⟩
          exact ⟨t, by rw [← hpm, ht]; ring⟩
        exact hp.not_isUnit (hd p hpp)
      have hpf : d.primeFactors = insert p m.primeFactors := by
        ext q
        simp only [Nat.mem_primeFactors, Finset.mem_insert]
        constructor
        · rintro ⟨hq, hqd, _⟩
          rw [← hpm, hq.dvd_mul] at hqd
          rcases hqd with hqp | hqm
          · left; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          · right; exact ⟨hq, hqm, hm0⟩
        · rintro (rfl | ⟨hq, hqm, _⟩)
          · exact ⟨hp, hpd, hd0⟩
          · exact ⟨hq, dvd_trans hqm ⟨p, by rw [mul_comm, hpm]⟩, hd0⟩
      have hp_notmem : p ∉ m.primeFactors := by
        simp only [Nat.mem_primeFactors, not_and]
        intro _ h; exact absurd h hnot
      rw [hpf, Finset.prod_insert hp_notmem, ih m hm_lt hm_sqf hm0, hpm]

private lemma J2_of_squarefree {d : ℕ} (hd : Squarefree d) :
    J2 d = (d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hbase : J2 d = (d : ℝ) ^ 2 * ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2 := by
    unfold J2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [Nat.mem_divisors] at he
    have he0 : (e : ℝ) ≠ 0 := by
      have : e ≠ 0 := fun h => by subst h; simp at he
      exact Nat.cast_ne_zero.mpr this
    have hdiv : ((d / e : ℕ) : ℝ) = (d : ℝ) / (e : ℝ) := by
      rw [Nat.cast_div he.1 he0]
    rw [hdiv]
    field_simp [he0]
  rw [hbase]
  congr 1
  clear hbase
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst hd1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      set m := d / p
      have hpm : p * m = d := Nat.mul_div_cancel' hpd
      have hm_lt : m < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd0) hp.one_lt
      have hm_sqf : Squarefree m := hd.squarefree_of_dvd ⟨p, by rw [mul_comm, hpm]⟩
      have hm0 : m ≠ 0 := hm_sqf.ne_zero
      have hnot : ¬ p ∣ m := by
        intro hpm'
        have hpp : p * p ∣ d := by
          rcases hpm' with ⟨t, ht⟩
          exact ⟨t, by rw [← hpm, ht]; ring⟩
        exact hp.not_isUnit (hd p hpp)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot
      have hdiv_eq : d.divisors = m.divisors ∪ m.divisors.image (fun e => p * e) := by
        ext x
        simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hxd, _⟩
          by_cases hpx : p ∣ x
          · right
            rcases hpx with ⟨e, rfl⟩
            refine ⟨e, ⟨?_, hm0⟩, rfl⟩
            rw [← hpm] at hxd
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp hxd
          · left
            rw [← hpm] at hxd
            exact ⟨(hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hxd, hm0⟩
        · rintro (⟨hxm, _⟩ | ⟨e, ⟨hem, _⟩, rfl⟩)
          · exact ⟨dvd_trans hxm ⟨p, by rw [mul_comm, hpm]⟩, hd0⟩
          · exact ⟨by rw [← hpm]; exact mul_dvd_mul_left p hem, hd0⟩
      have hdisj : Disjoint m.divisors (m.divisors.image (fun e => p * e)) := by
        rw [Finset.disjoint_left]
        intro x hxm hxim
        rw [Nat.mem_divisors] at hxm
        rw [Finset.mem_image] at hxim
        rcases hxim with ⟨e, _, rfl⟩
        exact hnot (dvd_trans ⟨e, rfl⟩ hxm.1)
      rw [hdiv_eq, Finset.sum_union hdisj,
        Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hmul_sum : ∑ e ∈ m.divisors, (ArithmeticFunction.moebius (p * e) : ℝ) / ((p * e : ℕ) : ℝ) ^ 2 =
          -(1 / (p : ℝ) ^ 2) * ∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e he => ?_)
        rw [Nat.mem_divisors] at he
        have hcop_pe : Nat.Coprime p e := hp.coprime_iff_not_dvd.mpr (fun h => hnot (dvd_trans h he.1))
        have hmu : ArithmeticFunction.moebius (p * e) = -ArithmeticFunction.moebius e := by
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pe,
            ArithmeticFunction.moebius_apply_prime hp]
          ring
        rw [hmu]
        push_cast
        ring
      rw [hmul_sum]
      have hpf : d.primeFactors = insert p m.primeFactors := by
        ext q
        simp only [Nat.mem_primeFactors, Finset.mem_insert]
        constructor
        · rintro ⟨hq, hqd, _⟩
          rw [← hpm, hq.dvd_mul] at hqd
          rcases hqd with hqp | hqm
          · left; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          · right; exact ⟨hq, hqm, hm0⟩
        · rintro (rfl | ⟨hq, hqm, _⟩)
          · exact ⟨hp, hpd, hd0⟩
          · exact ⟨hq, dvd_trans hqm ⟨p, by rw [mul_comm, hpm]⟩, hd0⟩
      have hp_notmem : p ∉ m.primeFactors := by
        simp only [Nat.mem_primeFactors, not_and]
        intro _ h; exact absurd h hnot
      rw [hpf, Finset.prod_insert hp_notmem, ← ih m hm_lt hm_sqf hm0]
      ring

private lemma J2_nonneg_le_sq {d : ℕ} (hd : Squarefree d) :
    0 ≤ J2 d ∧ J2 d ≤ (d : ℝ) ^ 2 := by
  rw [J2_of_squarefree hd]
  have hprod_nn : 0 ≤ ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hprod_le : ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) ≤ 1 := by
    refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    · have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
      linarith
  constructor
  · exact mul_nonneg (sq_nonneg _) hprod_nn
  · nlinarith [sq_nonneg (d : ℝ)]

private lemma moebius_sq_real (d : ℕ) :
    (ArithmeticFunction.moebius d : ℝ) ^ 2 = if Squarefree d then 1 else 0 := by
  by_cases h : Squarefree d
  · rw [if_pos h, ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  · rw [if_neg h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    norm_num

private lemma moebius_mul_eq (d c : ℕ) :
    ArithmeticFunction.moebius (d * c) =
      if Nat.Coprime c d then ArithmeticFunction.moebius d * ArithmeticFunction.moebius c else 0 := by
  by_cases h : Nat.Coprime c d
  · rw [if_pos h]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h.symm
  · rw [if_neg h]
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hsqf
    have hg1 : Nat.gcd c d ≠ 1 := h
    by_cases hg0 : Nat.gcd c d = 0
    · have hc0 : c = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
      subst hc0; simp at hsqf
    · obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
      have hpc : p ∣ c := dvd_trans hpg (Nat.gcd_dvd_left c d)
      have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_right c d)
      exact hp.not_isUnit (hsqf p (mul_dvd_mul hpd hpc))

private def oddSet (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * M)).filter Odd

private noncomputable def innerSum (d K : ℕ) : ℝ :=
  ∑ c ∈ (Finset.Icc 1 K).filter (fun c => Odd c ∧ Nat.Coprime c d),
    (ArithmeticFunction.moebius c : ℝ) / (c : ℝ) ^ 2

private noncomputable def termM (M d : ℕ) : ℝ :=
  if 1 ≤ d ∧ d ≤ 2 * M ∧ Odd d ∧ Squarefree d then
    (J2 d / (d : ℝ) ^ 4) * (innerSum d (2 * M / d)) ^ 2
  else 0

private lemma partialSum_eq_oddSet (M : ℕ) (x : ℝ) :
    partialSum M x =
      ∑ a ∈ oddSet M, (ArithmeticFunction.moebius a : ℝ) * sqw ((a : ℝ) * x) / (a : ℝ) := by
  unfold partialSum oddSet
  refine Finset.sum_nbij (fun m => 2 * m + 1) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_range] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨m, rfl⟩⟩
  · intro m1 _ m2 _ h; dsimp only at h; omega
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
    rcases ha.2 with ⟨m, rfl⟩
    exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
  · intro m _; push_cast; rfl

private lemma intervalIntegrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have h := IntervalIntegrable.sum s hf
  have heq : (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x := by ext x; simp
  rwa [heq] at h

private lemma integral_partialSum_sq (M : ℕ) :
    (∫ x in (0 : ℝ)..1, (partialSum M x) ^ 2) = ∑' d : ℕ, termM M d := by
  have hsq : ∀ x : ℝ, (partialSum M x) ^ 2 =
      ∑ a ∈ oddSet M, ∑ b ∈ oddSet M,
        ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) / ((a : ℝ) * (b : ℝ))) *
          (sqw ((a : ℝ) * x) * sqw ((b : ℝ) * x)) := by
    intro x
    rw [partialSum_eq_oddSet, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  simp_rw [hsq]
  rw [intervalIntegral.integral_finsetSum (fun a _ =>
    intervalIntegrable_finsetSum (oddSet M) (fun b _ =>
      (intervalIntegrable_sqw_mul_sqw a b 0 1).const_mul _))]
  have hstep1 : (∑ a ∈ oddSet M, ∫ x in (0 : ℝ)..1, ∑ b ∈ oddSet M,
      ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) / ((a : ℝ) * (b : ℝ))) *
        (sqw ((a : ℝ) * x) * sqw ((b : ℝ) * x))) =
      ∑ a ∈ oddSet M, ∑ b ∈ oddSet M,
        (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) *
          ((Nat.gcd a b : ℕ) : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [intervalIntegral.integral_finsetSum (fun b _ =>
      (intervalIntegrable_sqw_mul_sqw a b 0 1).const_mul _)]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [intervalIntegral.integral_const_mul]
    have ha_odd : Odd a := (Finset.mem_filter.mp ha).2
    have hb_odd : Odd b := (Finset.mem_filter.mp hb).2
    rw [integral_sqw_mul_sqw_odd ha_odd hb_odd]
    ring
  rw [hstep1]
  have hgcd : ∀ a ∈ oddSet M, ∀ b ∈ oddSet M,
      ((Nat.gcd a b : ℕ) : ℝ) ^ 2 = ∑ d ∈ oddSet M, if d ∣ a ∧ d ∣ b then J2 d else 0 := by
    intro a ha b hb
    have ha' := Finset.mem_filter.mp ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha'.1).1
    have ha2 : a ≤ 2 * M := (Finset.mem_Icc.mp ha'.1).2
    have hg1 : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
    rw [← sum_divisors_J2 (Nat.gcd a b) hg1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, oddSet, Finset.mem_Icc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hda, hdb⟩, _⟩
      have hd1 : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0; simp at hda; omega
      have hd2 : d ≤ 2 * M := le_trans (Nat.le_of_dvd (by omega) hda) ha2
      have hd_odd : Odd d := by
        rcases hda with ⟨t, ht⟩
        rw [ht, Nat.odd_mul] at ha'
        exact ha'.2.1
      exact ⟨⟨⟨hd1, hd2⟩, hd_odd⟩, hda, hdb⟩
    · rintro ⟨_, hda, hdb⟩
      exact ⟨⟨hda, hdb⟩, by omega⟩
  have hstep2 : (∑ a ∈ oddSet M, ∑ b ∈ oddSet M,
      (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) *
        ((Nat.gcd a b : ℕ) : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) =
      ∑ d ∈ oddSet M, J2 d *
        (∑ a ∈ (oddSet M).filter (fun a => d ∣ a),
          (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
    have hrw1 : ∀ a ∈ oddSet M, ∀ b ∈ oddSet M,
        (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) *
          ((Nat.gcd a b : ℕ) : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) =
        ∑ d ∈ oddSet M,
          (if d ∣ a ∧ d ∣ b then
            J2 d * ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) *
              ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ 2)
          else 0) := by
      intro a ha b hb
      rw [hgcd a ha b hb, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs <;> ring
    calc ∑ a ∈ oddSet M, ∑ b ∈ oddSet M,
          (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) *
            ((Nat.gcd a b : ℕ) : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)
        = ∑ a ∈ oddSet M, ∑ b ∈ oddSet M, ∑ d ∈ oddSet M,
            if d ∣ a ∧ d ∣ b then
              J2 d * ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) *
                ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ 2)
            else 0 := by
          refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hrw1 a ha b hb))
      _ = ∑ a ∈ oddSet M, ∑ d ∈ oddSet M, ∑ b ∈ oddSet M,
            if d ∣ a ∧ d ∣ b then
              J2 d * ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) *
                ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ 2)
            else 0 := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ d ∈ oddSet M, ∑ a ∈ oddSet M, ∑ b ∈ oddSet M,
            if d ∣ a ∧ d ∣ b then
              J2 d * ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) *
                ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ 2)
            else 0 := Finset.sum_comm
      _ = ∑ d ∈ oddSet M, J2 d *
            (∑ a ∈ (oddSet M).filter (fun a => d ∣ a),
              (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          have h1 : ∀ a ∈ oddSet M,
              (∑ b ∈ oddSet M,
                if d ∣ a ∧ d ∣ b then
                  J2 d * ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) *
                    ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ 2)
                else 0) =
              if d ∣ a then
                J2 d * (((ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) *
                  ∑ b ∈ (oddSet M).filter (fun b => d ∣ b),
                    (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ 2)
              else 0 := by
            intro a _
            by_cases hda : d ∣ a
            · rw [if_pos hda, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              by_cases hdb : d ∣ b
              · rw [if_pos ⟨hda, hdb⟩, if_pos hdb]; ring
              · rw [if_neg (fun h => hdb h.2), if_neg hdb]
            · rw [if_neg hda]
              refine Finset.sum_eq_zero (fun b _ => if_neg (fun h => hda h.1))
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  rw [hstep2]
  have hinner_reindex : ∀ d ∈ oddSet M,
      ∑ a ∈ (oddSet M).filter (fun a => d ∣ a),
        (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2 =
      ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) * innerSum d (2 * M / d) := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd'.1).1
    have hd_pos : 0 < d := by omega
    have hd_odd : Odd d := hd'.2
    have hbij1 : ∑ a ∈ (oddSet M).filter (fun a => d ∣ a),
          (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2 =
        ∑ c ∈ (Finset.Icc 1 (2 * M / d)).filter Odd,
          (ArithmeticFunction.moebius (d * c) : ℝ) / ((d * c : ℕ) : ℝ) ^ 2 := by
      refine (Finset.sum_nbij (fun c => d * c) ?_ ?_ ?_ ?_).symm
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_Icc, oddSet] at hc ⊢
        refine ⟨⟨⟨?_, ?_⟩, hd_odd.mul hc.2⟩, ⟨c, rfl⟩⟩
        · exact Nat.mul_pos hd_pos (by omega)
        · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hc.1.2
      · intro c1 _ c2 _ h; exact Nat.eq_of_mul_eq_mul_left hd_pos h
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, oddSet, Finset.mem_Icc] at ha
        rcases ha.2 with ⟨c, rfl⟩
        refine ⟨c, Finset.mem_coe.mpr ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hc1 : 1 ≤ c := by
          by_contra h0
          have hc0 : c = 0 := by omega
          subst hc0
          simp at ha
        have hc_le : c ≤ 2 * M / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact ha.1.1.2)
        have hc_odd : Odd c := (Nat.odd_mul.mp ha.1.2).2
        exact ⟨⟨hc1, hc_le⟩, hc_odd⟩
      · intro c _; rfl
    rw [hbij1]
    have hfilt : (Finset.Icc 1 (2 * M / d)).filter (fun c => Odd c ∧ Nat.Coprime c d) =
        ((Finset.Icc 1 (2 * M / d)).filter Odd).filter (fun c => Nat.Coprime c d) := by
      ext c; simp [and_assoc]
    have hinner_eq : innerSum d (2 * M / d) =
        ∑ c ∈ (Finset.Icc 1 (2 * M / d)).filter Odd,
          if Nat.Coprime c d then (ArithmeticFunction.moebius c : ℝ) / (c : ℝ) ^ 2 else 0 := by
      unfold innerSum
      rw [hfilt, Finset.sum_filter]
    rw [hinner_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [moebius_mul_eq d c]
    split_ifs with hcop
    · push_cast; ring
    · simp
  have hsum_eq : ∑ d ∈ oddSet M, J2 d *
        (∑ a ∈ (oddSet M).filter (fun a => d ∣ a),
          (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) ^ 2 =
      ∑ d ∈ Finset.Icc 1 (2 * M), termM M d := by
    change ∑ d ∈ (Finset.Icc 1 (2 * M)).filter Odd,
        J2 d * (∑ a ∈ (oddSet M).filter (fun a => d ∣ a),
          (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) ^ 2 = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdI := Finset.mem_Icc.mp hd
    by_cases hodd : Odd d
    · rw [if_pos hodd]
      have hd_mem : d ∈ oddSet M := Finset.mem_filter.mpr ⟨hd, hodd⟩
      rw [hinner_reindex d hd_mem]
      have halg : J2 d * (((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) * innerSum d (2 * M / d)) ^ 2 =
          (ArithmeticFunction.moebius d : ℝ) ^ 2 * ((J2 d / (d : ℝ) ^ 4) * (innerSum d (2 * M / d)) ^ 2) := by
        ring
      rw [halg, moebius_sq_real]
      unfold termM
      by_cases hsqf : Squarefree d
      · rw [if_pos hsqf, if_pos ⟨hdI.1, hdI.2, hodd, hsqf⟩, one_mul]
      · rw [if_neg hsqf, if_neg (fun h => hsqf h.2.2.2), zero_mul]
    · rw [if_neg hodd]
      unfold termM
      rw [if_neg (fun h => hodd h.2.2.1)]
  rw [hsum_eq]
  refine (tsum_eq_sum ?_).symm
  intro d hd
  rw [Finset.mem_Icc] at hd
  unfold termM
  rw [if_neg (fun h => hd ⟨h.1, h.2.1⟩)]

private lemma integral_error_eq (M : ℕ) (hM : 1 ≤ M) :
    (∫ x in (0 : ℝ)..1, (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2) =
      (∑' d : ℕ, termM M d) - 8 / π ^ 2 := by
  have hexp : (fun x : ℝ => (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2) =
      fun x => (partialSum M x) ^ 2 -
        2 * (4 / π) * (partialSum M x * Real.sin (2 * π * x)) +
        (4 / π * Real.sin (2 * π * x)) ^ 2 := by
    ext x; ring
  have hint_P2 : IntervalIntegrable (fun x => (partialSum M x) ^ 2) volume 0 1 := by
    have hsq : (fun x => (partialSum M x) ^ 2) =
        fun x => ∑ a ∈ oddSet M, ∑ b ∈ oddSet M,
          ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) / ((a : ℝ) * (b : ℝ))) *
            (sqw ((a : ℝ) * x) * sqw ((b : ℝ) * x)) := by
      ext x
      rw [partialSum_eq_oddSet, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    rw [hsq]
    exact intervalIntegrable_finsetSum _ (fun a _ => intervalIntegrable_finsetSum _ (fun b _ =>
      (intervalIntegrable_sqw_mul_sqw a b 0 1).const_mul _))
  have hint_Psin : IntervalIntegrable (fun x => partialSum M x * Real.sin (2 * π * x)) volume 0 1 := by
    have hlin : (fun x => partialSum M x * Real.sin (2 * π * x)) =
        fun x => ∑ m ∈ Finset.range M,
          ((ArithmeticFunction.moebius (2 * m + 1) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) *
            (sqw (((2 * m + 1 : ℕ) : ℝ) * x) * Real.sin (2 * π * x)) := by
      ext x
      unfold partialSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => by push_cast; ring)
    rw [hlin]
    exact intervalIntegrable_finsetSum _ (fun m _ =>
      (intervalIntegrable_sqw_mul_sin (2 * m + 1) 0 1).const_mul _)
  have hint_sin2 : IntervalIntegrable (fun x => (4 / π * Real.sin (2 * π * x)) ^ 2) volume 0 1 :=
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).pow 2).intervalIntegrable 0 1
  have hcross : (∫ x in (0 : ℝ)..1, partialSum M x * Real.sin (2 * π * x)) = 2 / π := by
    have hlin : (fun x => partialSum M x * Real.sin (2 * π * x)) =
        fun x => ∑ m ∈ Finset.range M,
          ((ArithmeticFunction.moebius (2 * m + 1) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) *
            (sqw (((2 * m + 1 : ℕ) : ℝ) * x) * Real.sin (2 * π * x)) := by
      ext x
      unfold partialSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => by push_cast; ring)
    rw [hlin, intervalIntegral.integral_finsetSum (fun m _ =>
      (intervalIntegrable_sqw_mul_sin (2 * m + 1) 0 1).const_mul _)]
    have hterm : ∀ m ∈ Finset.range M,
        (∫ x in (0 : ℝ)..1,
          ((ArithmeticFunction.moebius (2 * m + 1) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) *
            (sqw (((2 * m + 1 : ℕ) : ℝ) * x) * Real.sin (2 * π * x))) =
        if m = 0 then 2 / π else 0 := by
      intro m _
      rw [intervalIntegral.integral_const_mul, integral_sqw_mul_sin (2 * m + 1) (by omega)]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hne : 2 * m + 1 ≠ 1 := by omega
        rw [if_neg hne, if_neg hm0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
  rw [hexp, intervalIntegral.integral_add (hint_P2.sub (hint_Psin.const_mul _)) hint_sin2,
    intervalIntegral.integral_sub hint_P2 (hint_Psin.const_mul _),
    intervalIntegral.integral_const_mul, integral_partialSum_sq, hcross, integral_sin_sq_two_pi]
  ring

/-! ### Part 5: Basel sum, inclusion-exclusion, Dirichlet inverse, and radical fiberwise sum -/

private lemma hasSum_one_div_sq : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 6) := by
  simpa using hasSum_zeta_two

private lemma summable_one_div_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  hasSum_one_div_sq.summable

private lemma summable_indicator_one_div_sq (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun n : ℕ => if P n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    summable_one_div_sq
  split_ifs
  · exact le_rfl
  · positivity

private noncomputable def zetaAvoid (S : Finset ℕ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n ∧ ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0

private lemma zetaAvoid_eq (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    zetaAvoid S = (π ^ 2 / 6) * ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one, zetaAvoid, Finset.notMem_empty, false_implies,
      implies_true, and_true]
    have heq : (fun n : ℕ => if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) =
        fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 := by
      ext n
      cases n with
      | zero => simp
      | succ n => simp
    rw [heq]
    exact hasSum_one_div_sq.tsum_eq
  | @insert p S hp ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let fS : ℕ → ℝ := fun n => if 1 ≤ n ∧ ∀ q ∈ S, ¬ q ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0
    let fIns : ℕ → ℝ := fun n =>
      if 1 ≤ n ∧ ∀ q ∈ insert p S, ¬ q ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0
    let fDiv : ℕ → ℝ := fun n =>
      if 1 ≤ n ∧ p ∣ n ∧ ∀ q ∈ S, ¬ q ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0
    have hsplit : ∀ n : ℕ, fS n = fIns n + fDiv n := by
      intro n
      dsimp only [fS, fIns, fDiv]
      by_cases h1 : 1 ≤ n ∧ ∀ q ∈ S, ¬ q ∣ n
      · rw [if_pos h1]
        by_cases hpn : p ∣ n
        · have hnot : ¬ (1 ≤ n ∧ ∀ q ∈ insert p S, ¬ q ∣ n) := by
            rintro ⟨_, hall⟩; exact hall p (Finset.mem_insert_self p S) hpn
          rw [if_neg hnot, if_pos ⟨h1.1, hpn, h1.2⟩, zero_add]
        · have hyes : 1 ≤ n ∧ ∀ q ∈ insert p S, ¬ q ∣ n := by
            refine ⟨h1.1, fun q hq => ?_⟩
            rcases Finset.mem_insert.mp hq with rfl | hqS
            · exact hpn
            · exact h1.2 q hqS
          have hnot : ¬ (1 ≤ n ∧ p ∣ n ∧ ∀ q ∈ S, ¬ q ∣ n) := fun h => hpn h.2.1
          rw [if_pos hyes, if_neg hnot, add_zero]
      · rw [if_neg h1]
        have hnot1 : ¬ (1 ≤ n ∧ ∀ q ∈ insert p S, ¬ q ∣ n) := by
          rintro ⟨hn1, hall⟩
          exact h1 ⟨hn1, fun q hq => hall q (Finset.mem_insert_of_mem hq)⟩
        have hnot2 : ¬ (1 ≤ n ∧ p ∣ n ∧ ∀ q ∈ S, ¬ q ∣ n) := by
          rintro ⟨hn1, _, hall⟩; exact h1 ⟨hn1, hall⟩
        rw [if_neg hnot1, if_neg hnot2, add_zero]
    have hsum_split : zetaAvoid S = zetaAvoid (insert p S) + ∑' n : ℕ, fDiv n := by
      change (∑' n, fS n) = (∑' n, fIns n) + ∑' n, fDiv n
      simp_rw [hsplit]
      exact (summable_indicator_one_div_sq _).tsum_add (summable_indicator_one_div_sq _)
    have hdiv_eq : ∑' n : ℕ, fDiv n = (1 / (p : ℝ) ^ 2) * zetaAvoid S := by
      have hinj : Function.Injective (fun m : ℕ => p * m) :=
        fun m1 m2 h => Nat.eq_of_mul_eq_mul_left hp_prime.pos h
      have hsupp : Function.support fDiv ⊆ Set.range (fun m : ℕ => p * m) := by
        intro n hn
        rw [Function.mem_support] at hn
        dsimp only [fDiv] at hn
        by_contra hnr
        apply hn
        rw [if_neg]
        rintro ⟨_, ⟨m, rfl⟩, _⟩
        exact hnr ⟨m, rfl⟩
      rw [← hinj.tsum_eq hsupp]
      have hterm : ∀ m : ℕ, fDiv (p * m) = (1 / (p : ℝ) ^ 2) * fS m := by
        intro m
        dsimp only [fDiv, fS]
        have hiff : (1 ≤ p * m ∧ p ∣ p * m ∧ ∀ q ∈ S, ¬ q ∣ p * m) ↔
            (1 ≤ m ∧ ∀ q ∈ S, ¬ q ∣ m) := by
          constructor
          · rintro ⟨hpm1, _, hall⟩
            have hm1 : 1 ≤ m := by
              by_contra h0
              have hm0 : m = 0 := by omega
              subst hm0
              simp at hpm1
            exact ⟨hm1, fun q hq hqm => hall q hq (dvd_mul_of_dvd_right hqm p)⟩
          · rintro ⟨hm1, hall⟩
            refine ⟨Nat.mul_pos hp_prime.pos (by omega), ⟨m, rfl⟩, fun q hq hqpm => ?_⟩
            have hq_prime := hS' q hq
            rcases hq_prime.dvd_mul.mp hqpm with hqp | hqm
            · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp
              subst hqp_eq
              exact hp hq
            · exact hall q hq hqm
        by_cases h : 1 ≤ m ∧ ∀ q ∈ S, ¬ q ∣ m
        · rw [if_pos (hiff.mpr h), if_pos h]
          push_cast; ring
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
      simp_rw [hterm, tsum_mul_left]
      rfl
    rw [hdiv_eq] at hsum_split
    rw [Finset.prod_insert hp]
    have hcalc : zetaAvoid (insert p S) = (1 - 1 / (p : ℝ) ^ 2) * zetaAvoid S := by linarith
    rw [hcalc, ih hS']
    ring

private lemma tsum_odd_one_div_sq :
    (∑' n : ℕ, if Odd n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) = π ^ 2 / 8 := by
  have h := zetaAvoid_eq {2} (fun p hp => by simp at hp; subst hp; exact Nat.prime_two)
  simp only [zetaAvoid, Finset.mem_singleton, forall_eq, Finset.prod_singleton] at h
  have heq : (fun n : ℕ => if Odd n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) =
      fun n : ℕ => if 1 ≤ n ∧ ¬ 2 ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
    ext n
    have hiff : Odd n ↔ 1 ≤ n ∧ ¬ 2 ∣ n := by
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨by omega, by omega⟩
      · rintro ⟨hn1, hnd⟩
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
        · exfalso; exact hnd ⟨k, by omega⟩
        · exact ho
    simp only [hiff]
  rw [heq, h]
  norm_num
  ring

private noncomputable def fA (d c : ℕ) : ℝ :=
  if 1 ≤ c ∧ Odd c ∧ Nat.Coprime c d then (ArithmeticFunction.moebius c : ℝ) / (c : ℝ) ^ 2 else 0

private noncomputable def fB (d n : ℕ) : ℝ :=
  if 1 ≤ n ∧ Odd n ∧ Nat.Coprime n d then (1 : ℝ) / (n : ℝ) ^ 2 else 0

private lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    norm_num

private lemma summable_fA_norm (d : ℕ) : Summable (fun c : ℕ => ‖fA d c‖) := by
  refine Summable.of_nonneg_of_le (fun c => norm_nonneg _) (fun c => ?_) summable_one_div_sq
  unfold fA
  split_ifs
  · rw [Real.norm_eq_abs, abs_div, abs_sq]
    exact div_le_div_of_nonneg_right (abs_moebius_le_one c) (sq_nonneg _)
  · simp

private lemma summable_fA (d : ℕ) : Summable (fA d) :=
  (summable_fA_norm d).of_norm

private lemma summable_fB_norm (d : ℕ) : Summable (fun n : ℕ => ‖fB d n‖) := by
  have heq : (fun n : ℕ => ‖fB d n‖) = fB d := by
    ext n
    unfold fB
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · simp
  rw [heq]
  exact summable_indicator_one_div_sq _

private lemma summable_fB (d : ℕ) : Summable (fB d) :=
  (summable_fB_norm d).of_norm

private lemma tsum_fB_eq {d : ℕ} (hd1 : 1 ≤ d) (hd_odd : Odd d) :
    (∑' n : ℕ, fB d n) = (π ^ 2 / 8) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  have h2_notmem : 2 ∉ d.primeFactors := by
    simp only [Nat.mem_primeFactors, not_and]
    intro _ h2d _
    obtain ⟨k, rfl⟩ := hd_odd
    omega
  have hprimes : ∀ p ∈ insert 2 d.primeFactors, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpd
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hpd
  have hz := zetaAvoid_eq (insert 2 d.primeFactors) hprimes
  rw [Finset.prod_insert h2_notmem] at hz
  have heq : fB d = fun n : ℕ =>
      if 1 ≤ n ∧ ∀ p ∈ insert 2 d.primeFactors, ¬ p ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
    ext n
    unfold fB
    have hiff : (1 ≤ n ∧ Odd n ∧ Nat.Coprime n d) ↔
        (1 ≤ n ∧ ∀ p ∈ insert 2 d.primeFactors, ¬ p ∣ n) := by
      constructor
      · rintro ⟨hn1, hodd, hcop⟩
        refine ⟨hn1, fun p hp hpn => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hpd
        · obtain ⟨k, rfl⟩ := hodd; omega
        · have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hpd
          have hp1 : p ∣ Nat.gcd n d := Nat.dvd_gcd hpn hpdvd
          rw [hcop.gcd_eq_one] at hp1
          exact (Nat.prime_of_mem_primeFactors hpd).not_dvd_one hp1
      · rintro ⟨hn1, hall⟩
        refine ⟨hn1, ?_, ?_⟩
        · have h2n : ¬ 2 ∣ n := hall 2 (Finset.mem_insert_self 2 _)
          rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
          · exfalso; exact h2n ⟨k, by omega⟩
          · exact ho
        · by_contra hncop
          have hg1 : Nat.gcd n d ≠ 1 := hncop
          obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
          have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_left n d)
          have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_right n d)
          have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
          exact hall p (Finset.mem_insert_of_mem hpmem) hpn
    simp only [hiff]
  rw [heq]
  change zetaAvoid (insert 2 d.primeFactors) = _
  rw [hz]
  norm_num
  ring

private lemma my_tsum_mul_tsum_nonneg {f g : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    (hf : Summable f) (hg : Summable g)
    (hfg : Summable (fun q : ℕ × ℕ => f q.1 * g q.2)) :
    (∑' k : ℕ, f k) * (∑' m : ℕ, g m) = ∑' q : ℕ × ℕ, f q.1 * g q.2 := by
  apply le_antisymm
  · have hlim : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, f k) * (∑ m ∈ Finset.range N, g m))
        atTop (𝓝 ((∑' k : ℕ, f k) * (∑' m : ℕ, g m))) :=
      hf.hasSum.tendsto_sum_nat.mul hg.hasSum.tendsto_sum_nat
    refine le_of_tendsto hlim (Filter.Eventually.of_forall (fun N => ?_))
    have hprod_eq : (∑ k ∈ Finset.range N, f k) * (∑ m ∈ Finset.range N, g m) =
        ∑ q ∈ Finset.range N ×ˢ Finset.range N, f q.1 * g q.2 := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
    rw [hprod_eq]
    exact hfg.sum_le_tsum (Finset.range N ×ˢ Finset.range N) (fun q _ => mul_nonneg (hf0 q.1) (hg0 q.2))
  · refine le_of_tendsto hfg.hasSum (Filter.Eventually.of_forall (fun s => ?_))
    let N := (s.sup Prod.fst + 1) ⊔ (s.sup Prod.snd + 1)
    have hsub : s ⊆ Finset.range N ×ˢ Finset.range N := by
      intro q hq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have h1 : q.1 ≤ s.sup Prod.fst := Finset.le_sup (f := Prod.fst) hq
      have h2 : q.2 ≤ s.sup Prod.snd := Finset.le_sup (f := Prod.snd) hq
      exact ⟨by omega, by omega⟩
    calc ∑ q ∈ s, f q.1 * g q.2
        ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N, f q.1 * g q.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => mul_nonneg (hf0 q.1) (hg0 q.2))
      _ = (∑ k ∈ Finset.range N, f k) * (∑ m ∈ Finset.range N, g m) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
      _ ≤ (∑' k : ℕ, f k) * (∑' m : ℕ, g m) :=
          mul_le_mul (hf.sum_le_tsum _ (fun k _ => hf0 k)) (hg.sum_le_tsum _ (fun m _ => hg0 m))
            (Finset.sum_nonneg (fun m _ => hg0 m)) (tsum_nonneg hf0)

private lemma my_tsum_fiberwise_nat_nonneg {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf : Summable f) (g : ℕ → ℕ) :
    (∑' d : ℕ, ∑' k : ℕ, if g k = d then f k else 0) = ∑' k : ℕ, f k := by
  let F : ℕ → ℝ := fun d => ∑' k : ℕ, if g k = d then f k else 0
  have hFd : ∀ d : ℕ, Summable (fun k : ℕ => if g k = d then f k else 0) := fun d =>
    Summable.of_nonneg_of_le (fun k => by split_ifs; exact hf0 k; exact le_rfl)
      (fun k => by split_ifs; exact le_rfl; exact hf0 k) hf
  have hF0 : ∀ d : ℕ, 0 ≤ F d := fun d =>
    tsum_nonneg (fun k => by split_ifs; exact hf0 k; exact le_rfl)
  have hfin_le : ∀ D : Finset ℕ, ∑ d ∈ D, F d ≤ ∑' k : ℕ, f k := by
    intro D
    have hsum_eq : ∑ d ∈ D, F d = ∑' k : ℕ, ∑ d ∈ D, (if g k = d then f k else 0) := by
      classical
      induction D using Finset.induction_on with
      | empty => simp
      | @insert d D hd ih =>
        rw [Finset.sum_insert hd, ih]
        have hsumD : Summable (fun k : ℕ => ∑ x ∈ D, if g k = x then f k else 0) :=
          Summable.of_nonneg_of_le
            (fun k => Finset.sum_nonneg (fun x _ => by split_ifs; exact hf0 k; exact le_rfl))
            (fun k => by
              rw [Finset.sum_ite_eq]
              split_ifs; exact le_rfl; exact hf0 k) hf
        rw [← (hFd d).tsum_add hsumD]
        congr 1; ext k; rw [Finset.sum_insert hd]
    rw [hsum_eq]
    have hsumD : Summable (fun k : ℕ => ∑ d ∈ D, if g k = d then f k else 0) :=
      Summable.of_nonneg_of_le
        (fun k => Finset.sum_nonneg (fun x _ => by split_ifs; exact hf0 k; exact le_rfl))
        (fun k => by
          rw [Finset.sum_ite_eq]
          split_ifs; exact le_rfl; exact hf0 k) hf
    refine hsumD.tsum_le_tsum (fun k => ?_) hf
    rw [Finset.sum_ite_eq]
    split_ifs; exact le_rfl; exact hf0 k
  have hF_sum : Summable F := summable_of_sum_le hF0 hfin_le
  apply le_antisymm
  · exact le_of_tendsto hF_sum.hasSum (Filter.Eventually.of_forall hfin_le)
  · refine le_of_tendsto hf.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall (fun N => ?_))
    classical
    let D : Finset ℕ := (Finset.range N).image g
    have hpart : ∑ k ∈ Finset.range N, f k =
        ∑ d ∈ D, ∑ k ∈ (Finset.range N).filter (fun k => g k = d), f k :=
      (Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem g hk) f).symm
    rw [hpart]
    calc ∑ d ∈ D, ∑ k ∈ (Finset.range N).filter (fun k => g k = d), f k
        ≤ ∑ d ∈ D, F d := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          have heq : ∑ k ∈ (Finset.range N).filter (fun k => g k = d), f k =
              ∑ k ∈ Finset.range N, if g k = d then f k else 0 := Finset.sum_filter _ _
          rw [heq]
          exact (hFd d).sum_le_tsum (Finset.range N)
            (fun k _ => by split_ifs; exact hf0 k; exact le_rfl)
      _ ≤ ∑' d : ℕ, F d := hF_sum.sum_le_tsum D (fun d _ => hF0 d)

private lemma tsum_fA_mul_tsum_fB (d : ℕ) :
    (∑' c : ℕ, fA d c) * (∑' n : ℕ, fB d n) = 1 := by
  let PA : ℕ → ℝ := fun N => ∑ c ∈ Finset.range (N + 1), fA d c
  let PB : ℕ → ℝ := fun N => ∑ n ∈ Finset.range (N + 1), fB d n
  have hsucc : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun M => ⟨M, fun N hN => by omega⟩)
  have hPA : Tendsto PA atTop (𝓝 (∑' c : ℕ, fA d c)) := by
    simpa only [PA, Function.comp_def] using (summable_fA d).hasSum.tendsto_sum_nat.comp hsucc
  have hPB : Tendsto PB atTop (𝓝 (∑' n : ℕ, fB d n)) := by
    simpa only [PB, Function.comp_def] using (summable_fB d).hasSum.tendsto_sum_nat.comp hsucc
  have hprod_lim : Tendsto (fun N : ℕ => PA N * PB N) atTop (𝓝 ((∑' c : ℕ, fA d c) * (∑' n : ℕ, fB d n))) :=
    hPA.mul hPB
  let rem : ℕ → ℝ := fun N =>
    ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => ¬ (p.1 * p.2 ≤ N)),
      fA d p.1 * fB d p.2
  have hsplit_eq : ∀ N : ℕ, 1 ≤ N → PA N * PB N = 1 + rem N := by
    intro N hN
    have hmul : PA N * PB N =
        ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), fA d p.1 * fB d p.2 := by
      dsimp only [PA, PB]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.mul_sum]
    rw [hmul, ← Finset.sum_filter_add_sum_filter_not (s := Finset.range (N + 1) ×ˢ Finset.range (N + 1))
      (p := fun p : ℕ × ℕ => p.1 * p.2 ≤ N)]
    congr 1
    set Sle := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 * p.2 ≤ N)
    have hmaps : ∀ p ∈ Sle, p.1 * p.2 ∈ Finset.range (N + 1) := by
      intro p hp
      rw [Finset.mem_range]
      have := (Finset.mem_filter.mp hp).2
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => fA d p.1 * fB d p.2)]
    have hfib : ∀ m ∈ Finset.range (N + 1),
        (∑ p ∈ Sle.filter (fun p => p.1 * p.2 = m), fA d p.1 * fB d p.2) =
          if m = 1 then 1 else 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      by_cases hm0 : m = 0
      · subst hm0
        rw [if_neg (by decide)]
        refine Finset.sum_eq_zero (fun p hp => ?_)
        have hmul0 : p.1 * p.2 = 0 := (Finset.mem_filter.mp hp).2
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · simp [fA, h1]
        · simp [fB, h2]
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hbij : ∑ p ∈ Sle.filter (fun p => p.1 * p.2 = m), fA d p.1 * fB d p.2 =
            ∑ c ∈ m.divisors, fA d c * fB d (m / c) := by
          refine (Finset.sum_nbij (fun c => (c, m / c)) ?_ ?_ ?_ ?_).symm
          · intro c hc
            have hcm : c ∣ m := (Nat.mem_divisors.mp hc).1
            have hmul_c : c * (m / c) = m := Nat.mul_div_cancel' hcm
            have hc_le : c ≤ m := Nat.le_of_dvd hm_pos hcm
            have hmc_le : m / c ≤ m := Nat.div_le_self m c
            simp only [Finset.mem_filter, Sle, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hmul_c⟩
          · intro c1 _ c2 _ h
            exact congrArg Prod.fst h
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Sle] at hp
            have hpm : p.1 * p.2 = m := hp.2
            have hp1_pos : 0 < p.1 := by
              by_contra h0
              have hp0 : p.1 = 0 := by omega
              rw [hp0, zero_mul] at hpm
              exact hm0 hpm.symm
            refine ⟨p.1, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨p.2, hpm.symm⟩, hm0⟩), ?_⟩
            ext
            · rfl
            · dsimp only
              rw [← hpm, Nat.mul_div_cancel_left p.2 hp1_pos]
          · intro c _; rfl
        rw [hbij]
        by_cases hgood : Odd m ∧ Nat.Coprime m d
        · have hterm : ∀ c ∈ m.divisors,
              fA d c * fB d (m / c) = (ArithmeticFunction.moebius c : ℝ) / (m : ℝ) ^ 2 := by
            intro c hc
            have hcm : c ∣ m := (Nat.mem_divisors.mp hc).1
            have hmul_c : c * (m / c) = m := Nat.mul_div_cancel' hcm
            have hc1 : 1 ≤ c := by
              by_contra h0
              have hc0 : c = 0 := by omega
              subst hc0; simp at hmul_c; exact hm0 hmul_c.symm
            have hmc1 : 1 ≤ m / c :=
              Nat.pos_of_ne_zero (fun h0' => by rw [h0', mul_zero] at hmul_c; exact hm0 hmul_c.symm)
            have hodd_pair : Odd c ∧ Odd (m / c) := by
              have := hgood.1; rw [← hmul_c, Nat.odd_mul] at this; exact this
            have hcop_pair : Nat.Coprime c d ∧ Nat.Coprime (m / c) d := by
              have := hgood.2; rw [← hmul_c, Nat.coprime_mul_iff_left] at this; exact this
            unfold fA fB
            rw [if_pos ⟨hc1, hodd_pair.1, hcop_pair.1⟩, if_pos ⟨hmc1, hodd_pair.2, hcop_pair.2⟩]
            have hmulR : (c : ℝ) * ((m / c : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hmul_c
            have hc0R : (c : ℝ) ≠ 0 := by positivity
            have hmc0R : ((m / c : ℕ) : ℝ) ≠ 0 := by positivity
            rw [← hmulR]
            field_simp [hc0R, hmc0R]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sum_moebius_divisors_real]
          by_cases hm1 : m = 1
          · subst hm1; norm_num
          · rw [if_neg hm1, zero_div]
        · have hm_ne1 : m ≠ 1 := by
            intro h1; subst h1
            exact hgood ⟨⟨0, rfl⟩, Nat.coprime_one_left d⟩
          rw [if_neg hm_ne1]
          refine Finset.sum_eq_zero (fun c hc => ?_)
          have hcm : c ∣ m := (Nat.mem_divisors.mp hc).1
          have hmul_c : c * (m / c) = m := Nat.mul_div_cancel' hcm
          unfold fA fB
          split_ifs with h1 h2
          · exfalso
            apply hgood
            rw [← hmul_c]
            exact ⟨h1.2.1.mul h2.2.1, h1.2.2.mul_left h2.2.2⟩
          · ring
          · ring
          · ring
    rw [Finset.sum_congr rfl hfib, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
  have hrem_zero : Tendsto rem atTop (𝓝 0) := by
    let tail : ℕ → ℝ := fun N =>
      2 * (π ^ 2 / 6) * ((∑ c ∈ Finset.range (N + 1), (1 : ℝ) / (c : ℝ) ^ 2) -
        (∑ c ∈ Finset.range (Nat.sqrt N + 1), (1 : ℝ) / (c : ℝ) ^ 2))
    have hsqrt : Tendsto (fun N : ℕ => Nat.sqrt N + 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨M * M, fun N hN => ?_⟩
      have := Nat.le_sqrt.mpr hN
      omega
    have htail_lim : Tendsto tail atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ∑ c ∈ Finset.range (N + 1), (1 : ℝ) / (c : ℝ) ^ 2)
          atTop (𝓝 (π ^ 2 / 6)) := by
        simpa only [Function.comp_def] using hasSum_one_div_sq.tendsto_sum_nat.comp hsucc
      have h2 : Tendsto (fun N : ℕ => ∑ c ∈ Finset.range (Nat.sqrt N + 1), (1 : ℝ) / (c : ℝ) ^ 2)
          atTop (𝓝 (π ^ 2 / 6)) := by
        simpa only [Function.comp_def] using hasSum_one_div_sq.tendsto_sum_nat.comp hsqrt
      have h3 := (h1.sub h2).const_mul (2 * (π ^ 2 / 6))
      simpa only [tail, sub_self, mul_zero] using h3
    refine squeeze_zero_norm ?_ htail_lim
    intro N
    set K := Nat.sqrt N
    set Sgt := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => ¬ (p.1 * p.2 ≤ N))
    set A1 := Finset.Icc (K + 1) N ×ˢ Finset.range (N + 1)
    set A2 := Finset.range (N + 1) ×ˢ Finset.Icc (K + 1) N
    have hsub : Sgt ⊆ A1 ∪ A2 := by
      intro p hp
      simp only [Sgt, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_union, A1, A2, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      have hKK : K * K ≤ N := Nat.sqrt_le N
      by_cases h1 : K + 1 ≤ p.1
      · left; exact ⟨⟨h1, by omega⟩, hp.1.2⟩
      · right
        have hp1_le : p.1 ≤ K := by omega
        have h2 : K + 1 ≤ p.2 := by
          by_contra hle2
          have hp2_le : p.2 ≤ K := by omega
          have := Nat.mul_le_mul hp1_le hp2_le
          omega
        exact ⟨hp.1.1, ⟨h2, by omega⟩⟩
    have hIcc_eq : ∑ c ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (c : ℝ) ^ 2 =
        (∑ c ∈ Finset.range (N + 1), (1 : ℝ) / (c : ℝ) ^ 2) -
          (∑ c ∈ Finset.range (K + 1), (1 : ℝ) / (c : ℝ) ^ 2) := by
      have hKN : K ≤ N := Nat.sqrt_le_self N
      have hunion : Finset.range (N + 1) = Finset.range (K + 1) ∪ Finset.Icc (K + 1) N := by
        ext c; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (K + 1)) (Finset.Icc (K + 1) N) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rw [Finset.mem_range] at hc1; rw [Finset.mem_Icc] at hc2; omega
      rw [hunion, Finset.sum_union hdisj]
      ring
    have hsum_le_zeta : ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2 ≤ π ^ 2 / 6 := by
      rw [← hasSum_one_div_sq.tsum_eq]
      exact summable_one_div_sq.sum_le_tsum _ (fun _ _ => by positivity)
    have hnorm_ab : ∀ p : ℕ × ℕ, ‖fA d p.1 * fB d p.2‖ ≤ ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
      intro p
      rw [norm_mul]
      have h1 : ‖fA d p.1‖ ≤ 1 / (p.1 : ℝ) ^ 2 := by
        unfold fA
        split_ifs
        · rw [Real.norm_eq_abs, abs_div, abs_sq]
          exact div_le_div_of_nonneg_right (abs_moebius_le_one p.1) (sq_nonneg _)
        · simp
      have h2 : ‖fB d p.2‖ ≤ 1 / (p.2 : ℝ) ^ 2 := by
        unfold fB
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        · simp
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc ‖rem N‖
        ≤ ∑ p ∈ Sgt, ‖fA d p.1 * fB d p.2‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Sgt, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun p _ => hnorm_ab p)
      _ ≤ ∑ p ∈ A1 ∪ A2, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ A1, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) +
          (∑ p ∈ A2, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) := by
          have hu := Finset.sum_union_inter (s₁ := A1) (s₂ := A2)
            (f := fun p : ℕ × ℕ => ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2))
          have hi : 0 ≤ ∑ p ∈ A1 ∩ A2, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          linarith
      _ = 2 * (∑ c ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (c : ℝ) ^ 2) *
            (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2) := by
          have hA1 : ∑ p ∈ A1, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
              (∑ c ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (c : ℝ) ^ 2) *
                (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2) := by
            dsimp only [A1]; rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum])
          have hA2 : ∑ p ∈ A2, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
              (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2) *
                (∑ c ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (c : ℝ) ^ 2) := by
            dsimp only [A2]; rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum])
          rw [hA1, hA2]; ring
      _ ≤ 2 * (∑ c ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (c : ℝ) ^ 2) * (π ^ 2 / 6) := by
          have hIcc_nn : 0 ≤ ∑ c ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (c : ℝ) ^ 2 :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          nlinarith
      _ = tail N := by dsimp only [tail]; rw [hIcc_eq]; ring
  have hlim1 : Tendsto (fun N : ℕ => PA N * PB N) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => 1 + rem N) atTop (𝓝 1) := by
      simpa only [add_zero] using hrem_zero.const_add (1 : ℝ)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hsplit_eq N hN).symm
  exact tendsto_nhds_unique hprod_lim hlim1

private lemma tsum_fA_eq {d : ℕ} (hd1 : 1 ≤ d) (hd_odd : Odd d) :
    (∑' c : ℕ, fA d c) =
      8 / (π ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) := by
  have hB := tsum_fB_eq hd1 hd_odd
  have hmul := tsum_fA_mul_tsum_fB d
  rw [hB] at hmul
  have hP_pos : 0 < ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (1 : ℝ) / (p : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hP_ne : ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) ≠ 0 := ne_of_gt hP_pos
  have hden : (π ^ 2 / 8) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) ≠ 0 := by positivity
  have hA : ∑' c : ℕ, fA d c = ((π ^ 2 / 8) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rw [hA]
  field_simp [hpi, hP_ne]

private lemma tsum_primeFactors_eq (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑' n : ℕ, if 1 ≤ n ∧ n.primeFactors = S then (1 : ℝ) / (n : ℝ) ^ 2 else 0) =
      ∏ p ∈ S, (1 / ((p : ℝ) ^ 2 - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have heq : (fun n : ℕ => if 1 ≤ n ∧ n.primeFactors = ∅ then (1 : ℝ) / (n : ℝ) ^ 2 else 0) =
        fun n : ℕ => if n = 1 then (1 : ℝ) else 0 := by
      ext n
      have hiff : (1 ≤ n ∧ n.primeFactors = ∅) ↔ n = 1 := by
        constructor
        · rintro ⟨hn1, hemp⟩
          by_contra hne1
          obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
          have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty p hmem
        · rintro rfl; simp
      by_cases h : n = 1
      · rw [if_pos (hiff.mpr h), if_pos h, h]; norm_num
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    rw [heq, tsum_ite_eq]
  | @insert p S hp ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let gS : ℕ → ℝ := fun m => if 1 ≤ m ∧ m.primeFactors = S then (1 : ℝ) / (m : ℝ) ^ 2 else 0
    let gIns : ℕ → ℝ := fun n =>
      if 1 ≤ n ∧ n.primeFactors = insert p S then (1 : ℝ) / (n : ℝ) ^ 2 else 0
    let gPow : ℕ → ℝ := fun k => (1 / (p : ℝ) ^ 2) ^ (k + 1)
    have hinv_lt : (1 : ℝ) / (p : ℝ) ^ 2 < 1 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      rw [div_lt_one (by positivity)]; nlinarith
    have hsum_pow : HasSum gPow (1 / ((p : ℝ) ^ 2 - 1)) := by
      have hgeom := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2) hinv_lt
      have hmul := hgeom.mul_left (1 / (p : ℝ) ^ 2)
      have heq_fn : (fun k : ℕ => (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ) ^ 2) ^ k) = gPow := by
        ext k; dsimp only [gPow]; ring
      rw [heq_fn] at hmul
      have hval : (1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ) ^ 2)⁻¹ = 1 / ((p : ℝ) ^ 2 - 1) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have h1 : (p : ℝ) ^ 2 ≠ 0 := by positivity
        have h2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [h1, h2]
      rwa [hval] at hmul
    have hsum_gS : Summable gS := summable_indicator_one_div_sq _
    have hsum_prod : Summable (fun q : ℕ × ℕ => gPow q.1 * gS q.2) :=
      hsum_pow.summable.mul_of_nonneg hsum_gS (fun _ => by dsimp only [gPow]; positivity)
        (fun _ => by dsimp only [gS]; split_ifs <;> positivity)
    have hmul_tsum : (∑' k : ℕ, gPow k) * (∑' m : ℕ, gS m) =
        ∑' q : ℕ × ℕ, gPow q.1 * gS q.2 :=
      my_tsum_mul_tsum_nonneg (fun _ => by dsimp only [gPow]; positivity)
        (fun _ => by dsimp only [gS]; split_ifs <;> positivity)
        hsum_pow.summable hsum_gS hsum_prod
    have hbij : ∑' n : ℕ, gIns n = ∑' q : ℕ × ℕ, gPow q.1 * gS q.2 := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun q => p ^ (q.1.1 + 1) * q.1.2) ?_ ?_ ?_
      · intro q1 q2 heq
        have hq1 : 1 ≤ q1.1.2 ∧ q1.1.2.primeFactors = S := by
          have hnz := q1.2; rw [Function.mem_support] at hnz
          dsimp only [gS] at hnz; by_contra h; rw [if_neg h, mul_zero] at hnz; exact hnz rfl
        have hq2 : 1 ≤ q2.1.2 ∧ q2.1.2.primeFactors = S := by
          have hnz := q2.2; rw [Function.mem_support] at hnz
          dsimp only [gS] at hnz; by_contra h; rw [if_neg h, mul_zero] at hnz; exact hnz rfl
        have hnp1 : ¬ p ∣ q1.1.2 := by
          intro h; have : p ∈ q1.1.2.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, h, by omega⟩
          rw [hq1.2] at this; exact hp this
        have hnp2 : ¬ p ∣ q2.1.2 := by
          intro h; have : p ∈ q2.1.2.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, h, by omega⟩
          rw [hq2.2] at this; exact hp this
        have hvp1 : (p ^ (q1.1.1 + 1) * q1.1.2).factorization p = q1.1.1 + 1 := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp_prime.ne_zero) (by omega),
            Finsupp.add_apply, Nat.Prime.factorization_pow hp_prime, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnp1, add_zero]
        have hvp2 : (p ^ (q2.1.1 + 1) * q2.1.2).factorization p = q2.1.1 + 1 := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp_prime.ne_zero) (by omega),
            Finsupp.add_apply, Nat.Prime.factorization_pow hp_prime, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnp2, add_zero]
        have hk_eq : q1.1.1 = q2.1.1 := by
          have := congrArg (fun n => n.factorization p) heq
          rw [hvp1, hvp2] at this; omega
        have hm_eq : q1.1.2 = q2.1.2 := by
          dsimp only at heq
          rw [hk_eq] at heq
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_prime.pos _) heq
        exact Subtype.ext (Prod.ext hk_eq hm_eq)
      · intro n hn
        rw [Function.mem_support] at hn
        have hn_cond : 1 ≤ n ∧ n.primeFactors = insert p S := by
          by_contra h; dsimp only [gIns] at hn; rw [if_neg h] at hn; exact hn rfl
        have hpn : p ∣ n := by
          have : p ∈ n.primeFactors := by rw [hn_cond.2]; exact Finset.mem_insert_self p S
          exact Nat.dvd_of_mem_primeFactors this
        set e := n.factorization p
        have he_pos : 0 < e := hp_prime.factorization_pos_of_dvd (by omega) hpn
        have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
        set m := n / p ^ e
        have hpm : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
        have hm1 : 1 ≤ m :=
          Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, mul_zero] at hpm; omega)
        have hnpm : ¬ p ∣ m := by
          intro h
          have : p ^ (e + 1) ∣ n := by
            rcases h with ⟨t, ht⟩
            exact ⟨t, by rw [← hpm, ht, pow_succ]; ring⟩
          have hle := (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp this
          omega
        have hm_pf : m.primeFactors = S := by
          ext q
          simp only [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hq, hqm, _⟩
            have hqn : q ∈ n.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hqm ⟨p ^ e, by rw [mul_comm, hpm]⟩, by omega⟩
            rw [hn_cond.2, Finset.mem_insert] at hqn
            rcases hqn with rfl | hqS
            · exact absurd hqm hnpm
            · exact hqS
          · intro hqS
            have hqn : q ∈ n.primeFactors := by
              rw [hn_cond.2]; exact Finset.mem_insert_of_mem hqS
            rcases Nat.mem_primeFactors.mp hqn with ⟨hq, hqd, _⟩
            rw [← hpm, hq.dvd_mul] at hqd
            rcases hqd with hqpe | hqm
            · have hqp : q ∣ p := hq.dvd_of_dvd_pow hqpe
              have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
              subst heq; exact absurd hqS hp
            · exact ⟨hq, hqm, by omega⟩
        have hq_supp : (e - 1, m) ∈ Function.support (fun q : ℕ × ℕ => gPow q.1 * gS q.2) := by
          rw [Function.mem_support]
          dsimp only [gPow, gS]
          rw [if_pos ⟨hm1, hm_pf⟩]
          have : (0 : ℝ) < (1 / (p : ℝ) ^ 2) ^ (e - 1 + 1) * (1 / (m : ℝ) ^ 2) := by
            have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
            have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
            positivity
          exact ne_of_gt this
        refine ⟨⟨(e - 1, m), hq_supp⟩, ?_⟩
        dsimp only
        have : e - 1 + 1 = e := by omega
        rw [this, hpm]
      · intro q
        have hq : 1 ≤ q.1.2 ∧ q.1.2.primeFactors = S := by
          have hnz := q.2; rw [Function.mem_support] at hnz
          dsimp only [gS] at hnz; by_contra h; rw [if_neg h, mul_zero] at hnz; exact hnz rfl
        have hnpf : (p ^ (q.1.1 + 1) * q.1.2).primeFactors = insert p S := by
          rw [Nat.primeFactors_mul (pow_ne_zero _ hp_prime.ne_zero) (by omega),
            Nat.primeFactors_pow _ (Nat.succ_ne_zero _), hp_prime.primeFactors, hq.2]
          ext x; simp
        have hpos : 1 ≤ p ^ (q.1.1 + 1) * q.1.2 :=
          Nat.mul_pos (pow_pos hp_prime.pos _) (by omega)
        dsimp only [gIns, gPow, gS]
        rw [if_pos ⟨hpos, hnpf⟩, if_pos hq]
        push_cast
        rw [div_pow, one_pow, ← pow_mul, mul_comm 2 (q.1.1 + 1), pow_mul]
        ring
    rw [Finset.prod_insert hp, ← ih hS', ← hsum_pow.tsum_eq]
    change ∑' n, gIns n = (∑' k, gPow k) * (∑' m, gS m)
    rw [hmul_tsum, hbij]

private noncomputable def limTerm (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ Odd d ∧ Squarefree d then
    (64 / π ^ 4) * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) ^ 2 - 1))
  else 0

private lemma tsum_limTerm_eq : (∑' d : ℕ, limTerm d) = 8 / π ^ 2 := by
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  let fOdd : ℕ → ℝ := fun n => if Odd n then (1 : ℝ) / (n : ℝ) ^ 2 else 0
  have hsum_odd : Summable fOdd := summable_indicator_one_div_sq _
  have hfib := my_tsum_fiberwise_nat_nonneg (fun n => by dsimp only [fOdd]; split_ifs <;> positivity)
    hsum_odd rad
  rw [tsum_odd_one_div_sq] at hfib
  have hrad_fiber : ∀ d : ℕ,
      (∑' k : ℕ, if rad k = d then fOdd k else 0) =
        if 1 ≤ d ∧ Odd d ∧ Squarefree d then
          ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) ^ 2 - 1))
        else 0 := by
    intro d
    by_cases hd : 1 ≤ d ∧ Odd d ∧ Squarefree d
    · rw [if_pos hd]
      have hprimes : ∀ p ∈ d.primeFactors, Nat.Prime p :=
        fun p hp => Nat.prime_of_mem_primeFactors hp
      rw [← tsum_primeFactors_eq d.primeFactors hprimes]
      have hiff : ∀ k : ℕ, (Odd k ∧ rad k = d) ↔ (1 ≤ k ∧ k.primeFactors = d.primeFactors) := by
        intro k
        constructor
        · rintro ⟨hk_odd, hrad_k⟩
          have hk1 : 1 ≤ k := by obtain ⟨t, rfl⟩ := hk_odd; omega
          refine ⟨hk1, ?_⟩
          have hpf_rad : (rad k).primeFactors = k.primeFactors := by
            ext q
            simp only [Nat.mem_primeFactors]
            constructor
            · rintro ⟨hq, hqrad, _⟩
              have hq_mem : q ∈ k.primeFactors := by
                have := hq.prime.dvd_finsetProd_iff _ |>.mp hqrad
                rcases this with ⟨p, hp, hqp⟩
                have hp_prime := Nat.prime_of_mem_primeFactors hp
                have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
                rwa [hqp_eq]
              exact Nat.mem_primeFactors.mp hq_mem
            · rintro ⟨hq, hqk, _⟩
              have hmem : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqk, by omega⟩
              exact ⟨hq, Finset.dvd_prod_of_mem id hmem, by rw [hrad_k]; omega⟩
          rw [← hpf_rad, hrad_k]
        · rintro ⟨hk1, hpf_eq⟩
          have hrad_k : rad k = d := by
            dsimp only [rad]
            rw [hpf_eq, prod_primeFactors_of_squarefree hd.2.2]
          have hk_odd : Odd k := by
            rcases Nat.even_or_odd k with ⟨t, ht⟩ | ho
            · exfalso
              have h2k : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨t, by omega⟩, by omega⟩
              rw [hpf_eq] at h2k
              have h2d : 2 ∣ d := Nat.dvd_of_mem_primeFactors h2k
              obtain ⟨s, hs⟩ := hd.2.1
              omega
            · exact ho
          exact ⟨hk_odd, hrad_k⟩
      congr 1
      ext k
      dsimp only [fOdd]
      by_cases hcond : 1 ≤ k ∧ k.primeFactors = d.primeFactors
      · have hpair := (hiff k).mpr hcond
        rw [if_pos hpair.2, if_pos hpair.1, if_pos hcond]
      · rw [if_neg hcond]
        by_cases h1 : rad k = d
        · rw [if_pos h1]
          by_cases h2 : Odd k
          · exfalso; exact hcond ((hiff k).mp ⟨h2, h1⟩)
          · rw [if_neg h2]
        · rw [if_neg h1]
    · rw [if_neg hd]
      have hzero : (fun k : ℕ => if rad k = d then fOdd k else 0) = fun _ => 0 := by
        ext k
        dsimp only [fOdd]
        by_cases hrad_eq : rad k = d
        · rw [if_pos hrad_eq]
          by_cases hk_odd : Odd k
          · exfalso
            apply hd
            have hk1 : 1 ≤ k := by obtain ⟨t, rfl⟩ := hk_odd; omega
            rw [← hrad_eq]
            have hrad_pos : 1 ≤ rad k := by
              dsimp only [rad]
              have : 0 < ∏ p ∈ k.primeFactors, p :=
                Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
              omega
            have hrad_odd : Odd (rad k) := by
              dsimp only [rad]
              refine Finset.prod_induction id (fun x => Odd x) (fun a b ha hb => ha.mul hb) ⟨0, rfl⟩ ?_
              intro p hp
              have hp_prime := Nat.prime_of_mem_primeFactors hp
              rcases hp_prime.eq_two_or_odd with rfl | hmod
              · exfalso
                have h2k : 2 ∣ k := Nat.dvd_of_mem_primeFactors hp
                obtain ⟨t, ht⟩ := hk_odd; omega
              · exact Nat.odd_iff.mpr hmod
            have hrad_sqf : Squarefree (rad k) := by
              dsimp only [rad]
              have haux : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → Squarefree (∏ p ∈ S, p) := by
                intro S hSp
                classical
                induction S using Finset.induction_on with
                | empty => simp
                | @insert p S hp ihS =>
                  rw [Finset.prod_insert hp]
                  have hp_prime := hSp p (Finset.mem_insert_self p S)
                  have hS_primes : ∀ q ∈ S, Nat.Prime q := fun q hq => hSp q (Finset.mem_insert_of_mem hq)
                  have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
                    refine Nat.Coprime.prod_right (fun q hq => ?_)
                    have hq_prime := hS_primes q hq
                    exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun h => hp (h ▸ hq))
                  exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ihS hS_primes⟩
              exact haux k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
            exact ⟨hrad_pos, hrad_odd, hrad_sqf⟩
          · rw [if_neg hk_odd]
        · rw [if_neg hrad_eq]
      rw [hzero, tsum_zero]
  simp_rw [hrad_fiber] at hfib
  have hlim_eq : limTerm = fun d : ℕ =>
      (64 / π ^ 4) * (if 1 ≤ d ∧ Odd d ∧ Squarefree d then
        ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) ^ 2 - 1)) else 0) := by
    ext d
    unfold limTerm
    split_ifs <;> ring
  rw [hlim_eq, tsum_mul_left, hfib]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-! ### Part 6: Dominated convergence and main theorem -/

private lemma innerSum_eq_range (d K : ℕ) :
    innerSum d K = ∑ c ∈ Finset.range (K + 1), fA d c := by
  unfold innerSum fA
  rw [Finset.sum_filter]
  have h0 : (Finset.range (K + 1)) = insert 0 (Finset.Icc 1 K) := by
    ext c; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_notmem : 0 ∉ Finset.Icc 1 K := by simp
  rw [h0, Finset.sum_insert h0_notmem]
  have hnot0 : ¬ (1 ≤ (0 : ℕ) ∧ Odd (0 : ℕ) ∧ Nat.Coprime 0 d) := by omega
  rw [if_neg hnot0, zero_add]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  by_cases h : Odd c ∧ Nat.Coprime c d
  · rw [if_pos h, if_pos ⟨hc1, h.1, h.2⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.2)]

private lemma abs_innerSum_le_two (d K : ℕ) : |innerSum d K| ≤ 2 := by
  rw [innerSum_eq_range]
  calc |∑ c ∈ Finset.range (K + 1), fA d c|
      ≤ ∑ c ∈ Finset.range (K + 1), |fA d c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ Finset.range (K + 1), (1 : ℝ) / (c : ℝ) ^ 2 := by
        refine Finset.sum_le_sum (fun c _ => ?_)
        unfold fA
        split_ifs
        · rw [abs_div, abs_sq]
          exact div_le_div_of_nonneg_right (abs_moebius_le_one c) (sq_nonneg _)
        · simp
    _ ≤ ∑' c : ℕ, (1 : ℝ) / (c : ℝ) ^ 2 :=
        summable_one_div_sq.sum_le_tsum (Finset.range (K + 1)) (fun _ _ => by positivity)
    _ = π ^ 2 / 6 := hasSum_one_div_sq.tsum_eq
    _ ≤ 2 := by
        have hpi : π < 3.15 := Real.pi_lt_d2
        have hpi0 : 0 < π := Real.pi_pos
        nlinarith

private lemma norm_termM_le (M d : ℕ) : ‖termM M d‖ ≤ 4 / (d : ℝ) ^ 2 := by
  unfold termM
  split_ifs with h
  · rcases h with ⟨hd1, _, _, hsqf⟩
    have hJ := J2_nonneg_le_sq hsqf
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hJ_div : J2 d / (d : ℝ) ^ 4 ≤ 1 / (d : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hJ.2, sq_nonneg (d : ℝ)]
    have hJ_nn : 0 ≤ J2 d / (d : ℝ) ^ 4 := div_nonneg hJ.1 (by positivity)
    have hI_sq : (innerSum d (2 * M / d)) ^ 2 ≤ 4 := by
      have habs := abs_innerSum_le_two d (2 * M / d)
      nlinarith [sq_abs (innerSum d (2 * M / d)), abs_nonneg (innerSum d (2 * M / d))]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hJ_nn (sq_nonneg _))]
    calc (J2 d / (d : ℝ) ^ 4) * (innerSum d (2 * M / d)) ^ 2
        ≤ (1 / (d : ℝ) ^ 2) * 4 := mul_le_mul hJ_div hI_sq (sq_nonneg _) (by positivity)
      _ = 4 / (d : ℝ) ^ 2 := by ring
  · rw [norm_zero]; positivity

private lemma tendsto_termM (d : ℕ) :
    Tendsto (fun M : ℕ => termM M d) atTop (𝓝 (limTerm d)) := by
  by_cases hd : 1 ≤ d ∧ Odd d ∧ Squarefree d
  · rcases hd with ⟨hd1, hd_odd, hd_sqf⟩
    have hlim_inner : Tendsto (fun M : ℕ => innerSum d (2 * M / d)) atTop (𝓝 (∑' c : ℕ, fA d c)) := by
      have hnat : Tendsto (fun K : ℕ => ∑ c ∈ Finset.range K, fA d c) atTop (𝓝 (∑' c : ℕ, fA d c)) :=
        (summable_fA d).hasSum.tendsto_sum_nat
      have hdiv : Tendsto (fun M : ℕ => 2 * M / d + 1) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro N
        refine ⟨N * d, fun M hM => ?_⟩
        have hd_pos : 0 < d := by omega
        have h1 : N ≤ 2 * M / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
        omega
      simpa only [innerSum_eq_range, Function.comp_def] using hnat.comp hdiv
    have hlim_prod : Tendsto (fun M : ℕ => (J2 d / (d : ℝ) ^ 4) * (innerSum d (2 * M / d)) ^ 2)
        atTop (𝓝 ((J2 d / (d : ℝ) ^ 4) * (∑' c : ℕ, fA d c) ^ 2)) :=
      (hlim_inner.pow 2).const_mul (J2 d / (d : ℝ) ^ 4)
    have hval : (J2 d / (d : ℝ) ^ 4) * (∑' c : ℕ, fA d c) ^ 2 = limTerm d := by
      unfold limTerm
      rw [if_pos ⟨hd1, hd_odd, hd_sqf⟩, J2_of_squarefree hd_sqf, tsum_fA_eq hd1 hd_odd]
      set P : ℝ := ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)
      have hP_pos : 0 < P := by
        refine Finset.prod_pos (fun p hp => ?_)
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : (1 : ℝ) / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
      have hP_ne : P ≠ 0 := ne_of_gt hP_pos
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hpi : π ≠ 0 := Real.pi_ne_zero
      have hd2P : (d : ℝ) ^ 2 * P = ∏ p ∈ d.primeFactors, ((p : ℝ) ^ 2 - 1) := by
        have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hd_sqf]
        rw [hd_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun p hp => ?_)
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
        field_simp [hp0]
      have hinv_prod : ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) ^ 2 - 1)) = ((d : ℝ) ^ 2 * P)⁻¹ := by
        rw [hd2P, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl (fun p _ => one_div _)
      rw [hinv_prod]
      field_simp [hP_ne, hd_ne, hpi]
      norm_num
    rw [hval] at hlim_prod
    refine hlim_prod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop d] with M hM
    unfold termM
    rw [if_pos ⟨hd1, by omega, hd_odd, hd_sqf⟩]
  · have hzero : (fun M : ℕ => termM M d) = fun _ => 0 := by
      ext M
      unfold termM
      rw [if_neg (fun h => hd ⟨h.1, h.2.2.1, h.2.2.2⟩)]
    have hlim0 : limTerm d = 0 := by
      unfold limTerm
      rw [if_neg hd]
    rw [hzero, hlim0]
    exact tendsto_const_nhds

private lemma main_proof :
    Tendsto (fun M : ℕ => ∫ x in (0 : ℝ)..1, (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2)
      atTop (𝓝 0) := by
  have hbound_sum : Summable (fun d : ℕ => (4 : ℝ) / (d : ℝ) ^ 2) := by
    have := summable_one_div_sq.mul_left 4
    simpa [div_eq_mul_inv] using this
  have htsum : Tendsto (fun M : ℕ => ∑' d : ℕ, termM M d) atTop (𝓝 (8 / π ^ 2)) := by
    rw [← tsum_limTerm_eq]
    exact tendsto_tsum_of_dominated_convergence hbound_sum tendsto_termM
      (Filter.Eventually.of_forall (fun M d => norm_termM_le M d))
  have hsub : Tendsto (fun M : ℕ => (∑' d : ℕ, termM M d) - 8 / π ^ 2) atTop (𝓝 0) := by
    have := htsum.sub_const (8 / π ^ 2)
    rwa [sub_self] at this
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  exact (integral_error_eq M hM).symm

end Mo353785Proof

theorem OMA.solution : type_of% @OMA.S_mo_353785.main :=
  Mo353785Proof.main_proof
