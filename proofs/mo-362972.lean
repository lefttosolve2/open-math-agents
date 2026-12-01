import OMAStatements.S_mo_362972
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

namespace OMA.Mo362972

open MeasureTheory Set Finset OMA.S_mo_362972

/-! ### Section 1: 1D Euclidean space embedding and volume preservation -/

noncomputable def e1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  { toFun := fun t => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => t)
    invFun := fun x => x 0
    left_inv := fun _ => rfl
    right_inv := fun x => by ext i; fin_cases i; rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun t => by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] }

lemma e1_apply (t : ℝ) (i : Fin 1) : e1 t i = t := rfl

lemma norm_e1 (t : ℝ) : ‖e1 t‖ = |t| := by
  rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

lemma inner_e1 (a b : ℝ) : inner ℝ (e1 a) (e1 b) = a * b := by
  rw [LinearIsometryEquiv.inner_map_map, RCLike.inner_apply, conj_trivial]
  ring

lemma volume_preserving_e1 : MeasurePreserving e1 volume volume :=
  e1.measurePreserving

/-! ### Section 2: Trigonometric kernel K_N and its uniform weighted L² bound -/

noncomputable def kernel (N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ))

lemma kernel_periodic (N : ℕ) (hN : 0 < N) (t : ℝ) : kernel N (t + (N : ℝ)) = kernel N t := by
  unfold kernel
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * (t + (N : ℝ)) : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    have hmul : (k : ℂ) / (N : ℂ) * (N : ℂ) = (k : ℂ) := by
      rw [div_mul_cancel₀ _ (by exact_mod_cast hN0)]
    calc 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (N : ℂ) * ((t : ℂ) + (N : ℂ)))
        = 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (N : ℂ) * (t : ℂ)) +
          2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (N : ℂ) * (N : ℂ)) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (N : ℂ) * (t : ℂ)) +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by rw [hmul]; ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma norm_kernel_neg (N : ℕ) (t : ℝ) : ‖kernel N (-t)‖ = ‖kernel N t‖ := by
  have hconj : kernel N (-t) = starRingEnd ℂ (kernel N t) := by
    unfold kernel
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_pow, map_neg, map_one, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hconj, Complex.norm_conj]

lemma norm_kernel_le_two {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : |t| ≤ (N : ℝ) / 4) :
    ‖kernel N t‖ ≤ 2 := by
  set ζ : ℂ := -Complex.exp (2 * Real.pi * Complex.I * ((t / (N : ℝ) : ℝ) : ℂ))
  have hker : kernel N t = ∑ k ∈ Finset.range N, ζ ^ k := by
    unfold kernel
    apply Finset.sum_congr rfl
    intro k _
    rw [show ζ = (-1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) by simp [ζ]]
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hgeom : (1 - ζ) * kernel N t = 1 - ζ ^ N := by
    rw [hker, ← geom_sum_mul_neg]
    ring
  have hζnorm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [norm_neg]
    have hre : (2 * Real.pi * Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) =
        ((2 * Real.pi * (t / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖1 - ζ ^ N‖ ≤ 2 := by
    calc ‖1 - ζ ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ N‖ := norm_sub_le _ _
      _ = 1 + ‖ζ‖ ^ N := by rw [norm_one, norm_pow]
      _ = 2 := by rw [hζnorm, one_pow]; norm_num
  have hden : 1 ≤ ‖1 - ζ‖ := by
    have hre_eq : (1 - ζ).re = 1 + Real.cos (2 * Real.pi * (t / (N : ℝ))) := by
      dsimp only [ζ]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((t / (N : ℝ) : ℝ) : ℂ) =
          ((2 * Real.pi * (t / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    have hcos_nonneg : 0 ≤ Real.cos (2 * Real.pi * (t / (N : ℝ))) := by
      apply Real.cos_nonneg_of_mem_Icc
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiv : |t / (N : ℝ)| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
        linarith
      rw [abs_le] at hdiv
      constructor <;> nlinarith [Real.pi_pos]
    calc (1 : ℝ) ≤ 1 + Real.cos (2 * Real.pi * (t / (N : ℝ))) := by linarith
      _ = (1 - ζ).re := hre_eq.symm
      _ ≤ ‖1 - ζ‖ := Complex.re_le_norm (1 - ζ)
  have hmul : ‖1 - ζ‖ * ‖kernel N t‖ ≤ 2 := by
    rw [← norm_mul, hgeom]; exact hnum
  have hden_pos : 0 < ‖1 - ζ‖ := by linarith
  nlinarith [norm_nonneg (kernel N t)]

lemma integral_cos_mul_two_pi_div_zero {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..(N : ℝ), Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ) * t) = 0 := by
  set c : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hm0) hN0
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (N : ℝ),
      HasDerivAt (fun x => Real.sin (c * x) / c) (Real.cos (c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => c * x) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun x => Real.sin (c * x)) (Real.cos (c * t) * c) t :=
      (Real.hasDerivAt_sin (c * t)).comp t h1
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hint : IntervalIntegrable (fun t => Real.cos (c * t)) volume 0 (N : ℝ) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hcN : c * (N : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    dsimp only [c]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
  rw [hcN, mul_zero, Real.sin_zero, zero_div, sub_zero]
  have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    have : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  rw [hsin, zero_div]

lemma intervalIntegral_norm_kernel_sq (N : ℕ) (hN : 0 < N) :
    ∫ t in (0 : ℝ)..(N : ℝ), ‖kernel N t‖ ^ 2 = (N : ℝ) ^ 2 := by
  have hexpand : ∀ t : ℝ, ‖kernel N t‖ ^ 2 =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ (j + k) * Real.cos (2 * Real.pi * ((j : ℤ) - (k : ℤ) : ℝ) / (N : ℝ) * t) := by
    intro t
    have hnsq : (‖kernel N t‖ ^ 2 : ℝ) = (kernel N t * starRingEnd ℂ (kernel N t)).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hnsq]
    unfold kernel
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_pow, map_neg, map_one, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ)) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hterm : (-1 : ℂ) ^ j * Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (N : ℝ) * t : ℝ) : ℂ)) *
        ((-1 : ℂ) ^ k * Complex.exp (-(2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ)))) =
        ((-1 : ℝ) ^ (j + k) : ℂ) *
          Complex.exp (((2 * Real.pi * ((j : ℤ) - (k : ℤ) : ℝ) / (N : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      rw [show (-1 : ℂ) ^ j * Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (N : ℝ) * t : ℝ) : ℂ)) *
          ((-1 : ℂ) ^ k * Complex.exp (-(2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ)))) =
          ((-1 : ℂ) ^ j * (-1 : ℂ) ^ k) *
            (Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (N : ℝ) * t : ℝ) : ℂ)) *
             Complex.exp (-(2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ)))) by ring]
      rw [← pow_add, ← Complex.exp_add]
      congr 1
      · push_cast; rfl
      · congr 1; push_cast; ring
    rw [hterm, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · calc ∑ j ∈ Finset.range N, ∫ t in (0 : ℝ)..(N : ℝ),
          ∑ k ∈ Finset.range N,
            (-1 : ℝ) ^ (j + k) * Real.cos (2 * Real.pi * ((j : ℤ) - (k : ℤ) : ℝ) / (N : ℝ) * t)
        = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            ∫ t in (0 : ℝ)..(N : ℝ),
              (-1 : ℝ) ^ (j + k) * Real.cos (2 * Real.pi * ((j : ℤ) - (k : ℤ) : ℝ) / (N : ℝ) * t) := by
          apply Finset.sum_congr rfl
          intro j _
          exact intervalIntegral.integral_finsetSum (fun k _ =>
            (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      _ = ∑ j ∈ Finset.range N, (N : ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_eq_single j]
          · have heven : (-1 : ℝ) ^ (j + j) = 1 := by
              rw [← two_mul, pow_mul]; norm_num
            simp [heven]
          · intro k _ hkj
            rw [intervalIntegral.integral_const_mul]
            have hne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by omega
            have hzero := integral_cos_mul_two_pi_div_zero hN hne
            have : ∫ t in (0 : ℝ)..(N : ℝ), Real.cos (2 * Real.pi * ((j : ℤ) - (k : ℤ) : ℝ) / (N : ℝ) * t) = 0 := by
              simpa [Int.cast_sub] using hzero
            rw [this, mul_zero]
          · intro hnot; exact absurd hj hnot
      _ = (N : ℝ) ^ 2 := by simp [sq]
  · intro j _
    apply Continuous.intervalIntegrable
    continuity

lemma continuous_kernel (N : ℕ) : Continuous (kernel N) := by
  unfold kernel
  continuity

lemma integrable_norm_kernel_sq_div (N : ℕ) :
    Integrable (fun t : ℝ => ‖kernel N t‖ ^ 2 / (1 + t ^ 2)) := by
  have hbound : ∀ t : ℝ, ‖kernel N t‖ ≤ (N : ℝ) := by
    intro t
    unfold kernel
    calc ‖∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ))‖
        ≤ ∑ k ∈ Finset.range N, ‖(-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _k ∈ Finset.range N, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ) =
              ((2 * Real.pi * ((k : ℝ) / (N : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
      _ = (N : ℝ) := by simp
  refine (integrable_inv_one_add_sq.const_mul ((N : ℝ) ^ 2)).mono' ?_ ?_
  · exact (((continuous_norm.comp (continuous_kernel N)).pow 2).div (by continuity)
      (fun t => by positivity)).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound t) 2) (by positivity)

lemma sum_inv_sq_tail_le (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 : ℝ) / (((m : ℝ) + 1 / 4) ^ 2) ≤ 18 := by
  cases M with
  | zero => norm_num
  | succ M =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1 / 4) ^ 2 = 16 := by norm_num
    rw [h0]
    cases M with
    | zero => norm_num
    | succ M' =>
      rw [Finset.sum_range_succ']
      have h1 : (1 : ℝ) / ((((0 : ℕ) + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 ≤ 1 := by norm_num
      have hrest : ∑ k ∈ Finset.range M', (1 : ℝ) / ((((k + 1 + 1 : ℕ) : ℝ) + 1 / 4) ^ 2) ≤ 1 := by
        have hle : ∑ k ∈ Finset.range M', (1 : ℝ) / ((((k + 1 + 1 : ℕ) : ℝ) + 1 / 4) ^ 2) ≤
            ∑ k ∈ Finset.range M', ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro k _
          have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
          have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
          have hsub : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ) =
              1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
            field_simp
            push_cast
            ring
          rw [hsub]
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          nlinarith
        have htel_all : ∀ n : ℕ, ∑ k ∈ Finset.range n,
            ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) =
            1 - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            ring
        have htel := htel_all M'
        have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((M' + 1 : ℕ) : ℝ) := by positivity
        linarith
      linarith

lemma integral_norm_kernel_sq_div_le (N : ℕ) (hN : 0 < N) :
    ∫ t : ℝ, ‖kernel N t‖ ^ 2 / (1 + t ^ 2) ≤ 4 * Real.pi + 36 := by
  set g : ℝ → ℝ := fun t => ‖kernel N t‖ ^ 2 / (1 + t ^ 2)
  have hg_int : Integrable g := integrable_norm_kernel_sq_div N
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by dsimp only [g]; positivity
  have hg_even : ∀ t, g (-t) = g t := fun t => by
    dsimp only [g]; rw [norm_kernel_neg, neg_sq]
  -- Split ℝ into (-∞, -N/4], (-N/4, N/4], (N/4, ∞) via symmetric Iic/Ioc/Ioi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set a : ℝ := (N : ℝ) / 4
  have ha_pos : 0 < a := by positivity
  -- Bound on Icc (-a) a
  have hmid : ∫ t in Icc (-a) a, g t ≤ 4 * Real.pi := by
    calc ∫ t in Icc (-a) a, g t
        ≤ ∫ t in Icc (-a) a, 4 * (1 + t ^ 2)⁻¹ := by
          apply setIntegral_mono_on (hg_int.integrableOn)
            ((integrable_inv_one_add_sq.const_mul 4).integrableOn) measurableSet_Icc
          intro t ht
          dsimp only [g]
          rw [div_eq_mul_inv]
          have hkt : ‖kernel N t‖ ≤ 2 := norm_kernel_le_two hN (abs_le.mpr ht)
          have hsq : ‖kernel N t‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (kernel N t)]
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ ∫ t : ℝ, 4 * (1 + t ^ 2)⁻¹ :=
          setIntegral_le_integral (integrable_inv_one_add_sq.const_mul 4)
            (Filter.Eventually.of_forall (fun t => by positivity))
      _ = 4 * Real.pi := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
  -- Bound on Ioi a via union of intervals (a + m * N, a + (m + 1) * N]
  have hper : Function.Periodic (fun t => ‖kernel N t‖ ^ 2) (N : ℝ) := fun t => by
    simp only [kernel_periodic N hN t]
  have hpiece : ∀ m : ℕ, ∫ t in Ioc (a + (m : ℝ) * (N : ℝ)) (a + ((m + 1 : ℕ) : ℝ) * (N : ℝ)), g t ≤
      (1 : ℝ) / (((m : ℝ) + 1 / 4) ^ 2) := by
    intro m
    set L := a + (m : ℝ) * (N : ℝ)
    set R := a + ((m + 1 : ℕ) : ℝ) * (N : ℝ)
    have hLR : L ≤ R := by dsimp only [L, R]; push_cast; linarith
    have hL_eq : L = ((m : ℝ) + 1 / 4) * (N : ℝ) := by dsimp only [L, a]; ring
    have hL_pos : 0 < L := by rw [hL_eq]; positivity
    have hR_eq : R = L + (N : ℝ) := by dsimp only [L, R]; push_cast; ring
    calc ∫ t in Ioc L R, g t
        ≤ ∫ t in Ioc L R, ‖kernel N t‖ ^ 2 / L ^ 2 := by
          apply setIntegral_mono_on (hg_int.integrableOn)
            ((((continuous_norm.comp (continuous_kernel N)).pow 2).div_const (L ^ 2)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            measurableSet_Ioc
          intro t ht
          dsimp only [g]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          have hLt : L ≤ t := le_of_lt ht.1
          nlinarith
      _ = (∫ t in L..R, ‖kernel N t‖ ^ 2) / L ^ 2 := by
          rw [← intervalIntegral.integral_of_le hLR, intervalIntegral.integral_div]
      _ = (∫ t in (0 : ℝ)..(N : ℝ), ‖kernel N t‖ ^ 2) / L ^ 2 := by
          rw [hR_eq]
          congr 1
          have h := hper.intervalIntegral_add_eq L 0
          simpa using h
      _ = (N : ℝ) ^ 2 / L ^ 2 := by rw [intervalIntegral_norm_kernel_sq N hN]
      _ = 1 / (((m : ℝ) + 1 / 4) ^ 2) := by
          rw [hL_eq]
          have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
          field_simp
  have htail_pos : ∫ t in Ioi a, g t ≤ 18 := by
    have hunion : Ioi a = ⋃ m : ℕ, Ioc (a + (m : ℝ) * (N : ℝ)) (a + ((m + 1 : ℕ) : ℝ) * (N : ℝ)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro ht
        have hpos : 0 < (t - a) / (N : ℝ) := div_pos (by linarith) hNpos
        let k := Nat.ceil ((t - a) / (N : ℝ))
        have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
          intro hk0
          have : (t - a) / (N : ℝ) ≤ 0 := by simpa [k, hk0] using Nat.le_ceil ((t - a) / (N : ℝ))
          linarith)
        refine ⟨k - 1, ?_, ?_⟩
        · have hlt : ((k - 1 : ℕ) : ℝ) < (t - a) / (N : ℝ) := by
            by_contra hge
            push Not at hge
            have : k ≤ k - 1 := Nat.ceil_le.mpr hge
            omega
          have := (lt_div_iff₀ hNpos).mp hlt
          linarith
        · have hle : (t - a) / (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
          have hkeq : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by
            norm_cast; omega
          rw [hkeq]
          have := (div_le_iff₀ hNpos).mp hle
          linarith
      · rintro ⟨m, h1, _⟩
        have : 0 ≤ (m : ℝ) * (N : ℝ) := by positivity
        linarith
    have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ =>
        Ioc (a + (m : ℝ) * (N : ℝ)) (a + ((m + 1 : ℕ) : ℝ) * (N : ℝ))) := by
      intro m₁ m₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro t h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (m₁ + 1 : ℕ) ≤ m₂ := hlt
        have hle' : ((m₁ + 1 : ℕ) : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hle
        nlinarith [h1.2, h2.1]
      · have hle : (m₂ + 1 : ℕ) ≤ m₁ := hgt
        have hle' : ((m₂ + 1 : ℕ) : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr hle
        nlinarith [h2.2, h1.1]
    have hsum_eq : HasSum (fun m : ℕ => ∫ t in Ioc (a + (m : ℝ) * (N : ℝ)) (a + ((m + 1 : ℕ) : ℝ) * (N : ℝ)), g t)
        (∫ t in Ioi a, g t) := by
      rw [hunion]
      exact hasSum_integral_iUnion (fun m => measurableSet_Ioc) hdisj
        (by rw [← hunion]; exact hg_int.integrableOn)
    have hle_all : ∀ M : ℕ,
        ∑ m ∈ Finset.range M, ∫ t in Ioc (a + (m : ℝ) * (N : ℝ)) (a + ((m + 1 : ℕ) : ℝ) * (N : ℝ)), g t ≤ 18 := by
      intro M
      calc ∑ m ∈ Finset.range M, ∫ t in Ioc (a + (m : ℝ) * (N : ℝ)) (a + ((m + 1 : ℕ) : ℝ) * (N : ℝ)), g t
          ≤ ∑ m ∈ Finset.range M, (1 : ℝ) / (((m : ℝ) + 1 / 4) ^ 2) :=
            Finset.sum_le_sum (fun m _ => hpiece m)
        _ ≤ 18 := sum_inv_sq_tail_le M
    exact le_of_tendsto hsum_eq.tendsto_sum_nat (Filter.Eventually.of_forall hle_all)
  -- Symmetric negative tail: ∫ t in Iio (-a), g t = ∫ t in Ioi a, g t
  have htail_neg : ∫ t in Iio (-a), g t = ∫ t in Ioi a, g t := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi a = Iio (-a) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioi a)
    rw [hpre] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Iio
    intro t _
    exact (hg_even t).symm
  -- Combine all three pieces: univ = Iio (-a) ∪ Icc (-a) a ∪ Ioi a
  have huniv : (univ : Set ℝ) = (Iio (-a) ∪ Icc (-a) a) ∪ Ioi a := by
    ext t
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : t < -a
    · left; left; exact h1
    · by_cases h2 : t ≤ a
      · left; right; exact ⟨by linarith, h2⟩
      · right; linarith
  have hdisj1 : Disjoint (Iio (-a)) (Icc (-a) a) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_Iio, Set.mem_Icc] at h1 h2; linarith
  have hdisj2 : Disjoint (Iio (-a) ∪ Icc (-a) a) (Ioi a) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi] at h1 h2
    rcases h1 with h1 | h1 <;> linarith
  have hsplit : ∫ t : ℝ, g t = (∫ t in Iio (-a), g t) + (∫ t in Icc (-a) a, g t) + (∫ t in Ioi a, g t) := by
    rw [← setIntegral_univ, huniv,
      setIntegral_union hdisj2 measurableSet_Ioi (hg_int.integrableOn) (hg_int.integrableOn),
      setIntegral_union hdisj1 measurableSet_Icc (hg_int.integrableOn) (hg_int.integrableOn)]
  rw [hsplit, htail_neg]
  linarith

/-! ### Section 3: Main Disproof -/

theorem main_disproof : ¬ (
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (α : ℝ), 0 < α → α < 1 →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ (C : ℝ), 0 < C →
      ∃ (C₁ : ℝ), 0 < C₁ ∧
        ∀ (Y : Finset (EuclideanSpace ℝ (Fin n))), (↑Y : Set _) ⊆ Ω →
          ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
            HolderNormLe α Y f C →
            ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
              (∀ y ∈ Y, u y = f y) ∧
              HasSobolevNormLe ((n : ℝ) / 2 + α) C₁ u) := by
  intro hmain
  classical
  have hΩ_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) := Metric.isOpen_ball
  have hΩ_conn : IsConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 2).isConnected
      (Metric.nonempty_ball.mpr (by norm_num))
  have hΩ_bdd : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) :=
    Metric.isBounded_ball
  rcases hmain 1 le_rfl (1 / 2) (by norm_num) (by norm_num)
      (Metric.ball 0 2) hΩ_open hΩ_conn hΩ_bdd 3 (by norm_num) with ⟨C₁, hC₁_pos, hC₁⟩
  -- Choose N > ((2 * Real.pi + 19) * C₁)^2
  let N : ℕ := Nat.floor (((2 * Real.pi + 19) * C₁) ^ 2) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : ((2 * Real.pi + 19) * C₁) ^ 2 < (N : ℝ) := by
    dsimp only [N]
    push_cast
    exact Nat.lt_floor_add_one _
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let pt : ℕ → EuclideanSpace ℝ (Fin 1) := fun k => e1 ((k : ℝ) / (N : ℝ))
  have hpt_inj : Function.Injective pt := by
    intro j k hjk
    have heq : (j : ℝ) / (N : ℝ) = (k : ℝ) / (N : ℝ) := e1.injective hjk
    have hjk' : (j : ℝ) = (k : ℝ) := by
      have hN0 : (N : ℝ) ≠ 0 := hN_real_pos.ne'
      field_simp at heq
      exact heq
    exact Nat.cast_injective hjk'
  let Y : Finset (EuclideanSpace ℝ (Fin 1)) := (Finset.range N).image pt
  have hY_sub : (↑Y : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.ball 0 2 := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    rcases hy with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [pt]
    rw [norm_e1, abs_of_nonneg (by positivity)]
    have hkN : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk
    have : (k : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_real_pos).mpr hkN
    linarith
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x =>
    if h : ∃ k : ℕ, pt k = x then (-1 : ℝ) ^ (Classical.choose h) / Real.sqrt (N : ℝ) else 0
  have hf_pt : ∀ k : ℕ, f (pt k) = (-1 : ℝ) ^ k / Real.sqrt (N : ℝ) := by
    intro k
    dsimp only [f]
    have hex : ∃ j : ℕ, pt j = pt k := ⟨k, rfl⟩
    rw [dif_pos hex]
    have hch : Classical.choose hex = k := hpt_inj (Classical.choose_spec hex)
    rw [hch]
  have hf_holder : HolderNormLe (1 / 2) Y f 3 := by
    refine ⟨1, 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      rw [hf_pt, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (Real.sqrt_pos.mpr hN_real_pos)]
      rw [div_le_one (Real.sqrt_pos.mpr hN_real_pos)]
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1N
    · intro y hy z hz hyz
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      have hjk : j ≠ k := fun h => hyz (congr_arg pt h)
      rw [hf_pt, hf_pt]
      have hnum : |(-1 : ℝ) ^ j / Real.sqrt (N : ℝ) - (-1 : ℝ) ^ k / Real.sqrt (N : ℝ)| ≤ 2 / Real.sqrt (N : ℝ) := by
        calc |(-1 : ℝ) ^ j / Real.sqrt (N : ℝ) - (-1 : ℝ) ^ k / Real.sqrt (N : ℝ)|
            ≤ |(-1 : ℝ) ^ j / Real.sqrt (N : ℝ)| + |(-1 : ℝ) ^ k / Real.sqrt (N : ℝ)| := abs_sub _ _
          _ = 1 / Real.sqrt (N : ℝ) + 1 / Real.sqrt (N : ℝ) := by
              simp [abs_div, abs_of_pos (Real.sqrt_pos.mpr hN_real_pos)]
          _ = 2 / Real.sqrt (N : ℝ) := by ring
      have hdist : 1 / (N : ℝ) ≤ ‖pt j - pt k‖ := by
        dsimp only [pt]
        rw [← map_sub, norm_e1, ← sub_div, abs_div, abs_of_pos hN_real_pos]
        apply div_le_div_of_nonneg_right _ hN_real_pos.le
        have : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := by
          rcases le_or_gt (j : ℤ) (k : ℤ) with h | h
          · rw [abs_of_nonpos (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        exact_mod_cast this
      have hden : 1 / Real.sqrt (N : ℝ) ≤ ‖pt j - pt k‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc 1 / Real.sqrt (N : ℝ) = Real.sqrt (1 / (N : ℝ)) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
          _ ≤ Real.sqrt ‖pt j - pt k‖ := Real.sqrt_le_sqrt hdist
      have hden_pos : 0 < ‖pt j - pt k‖ ^ (1 / 2 : ℝ) := by
        have : 0 < 1 / Real.sqrt (N : ℝ) := by positivity
        linarith
      rw [div_le_iff₀ hden_pos]
      calc |(-1 : ℝ) ^ j / Real.sqrt (N : ℝ) - (-1 : ℝ) ^ k / Real.sqrt (N : ℝ)|
          ≤ 2 / Real.sqrt (N : ℝ) := hnum
        _ = 2 * (1 / Real.sqrt (N : ℝ)) := by ring
        _ ≤ 2 * ‖pt j - pt k‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hden (by norm_num)
  rcases hC₁ Y hY_sub f hf_holder with ⟨u, hu_eq, ⟨uhat, huhat_meas, huhat_int, huhat_le, huhat_inv⟩⟩
  have hs_eq : ((1 : ℕ) : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  rw [hs_eq] at huhat_int huhat_le
  -- Pull back uhat to ℝ via e1
  let v : ℝ → ℂ := fun t => uhat (e1 t)
  have hv_meas : AEStronglyMeasurable v volume :=
    huhat_meas.comp_measurePreserving volume_preserving_e1
  have hv_wint : Integrable (fun t : ℝ => (1 + t ^ 2) * ‖v t‖ ^ 2) := by
    have hcomp := (volume_preserving_e1.integrable_comp_emb
      e1.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr huhat_int
    convert hcomp using 1
    funext t
    simp [v, Real.rpow_one]
  have hv_wle : ∫ t : ℝ, (1 + t ^ 2) * ‖v t‖ ^ 2 ≤ C₁ ^ 2 := by
    have hcomp := volume_preserving_e1.integral_comp
      e1.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun ξ => (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) * ‖uhat ξ‖ ^ 2)
    have heq : ∫ t : ℝ, (1 + t ^ 2) * ‖v t‖ ^ 2 =
        ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) * ‖uhat ξ‖ ^ 2 := by
      rw [← hcomp]
      congr 1; funext t; simp [v, Real.rpow_one]
    linarith
  have hv_int : Integrable v := by
    have hmaj : Integrable (fun t : ℝ => (1 / 2 : ℝ) * ((1 + t ^ 2)⁻¹ + (1 + t ^ 2) * ‖v t‖ ^ 2)) :=
      (integrable_inv_one_add_sq.add hv_wint).const_mul (1 / 2)
    refine hmaj.mono' hv_meas ?_
    filter_upwards with t
    have hw_pos : 0 < 1 + t ^ 2 := by positivity
    have hsq : 0 ≤ (1 - (1 + t ^ 2) * ‖v t‖) ^ 2 := sq_nonneg _
    have h1 : 2 * (1 + t ^ 2) * ‖v t‖ ≤ 1 + (1 + t ^ 2) ^ 2 * ‖v t‖ ^ 2 := by nlinarith
    have h2 : ‖v t‖ ≤ (1 + (1 + t ^ 2) ^ 2 * ‖v t‖ ^ 2) / (2 * (1 + t ^ 2)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : (1 + (1 + t ^ 2) ^ 2 * ‖v t‖ ^ 2) / (2 * (1 + t ^ 2)) =
        (1 / 2 : ℝ) * ((1 + t ^ 2)⁻¹ + (1 + t ^ 2) * ‖v t‖ ^ 2) := by
      field_simp
    linarith
  -- Transfer the Fourier inversion formula at pt k for each k < N
  have hval_k : ∀ k ∈ Finset.range N,
      (((-1 : ℝ) ^ k / Real.sqrt (N : ℝ) : ℝ) : ℂ) =
        ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ)) * v t := by
    intro k hk
    have hu_k : u (pt k) = (-1 : ℝ) ^ k / Real.sqrt (N : ℝ) := by
      rw [hu_eq (pt k) (Finset.mem_image.mpr ⟨k, hk, rfl⟩), hf_pt k]
    rw [← hu_k, huhat_inv (pt k)]
    have hcomp := volume_preserving_e1.integral_comp
      e1.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun ξ => Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (pt k) ξ : ℂ)) * uhat ξ)
    rw [← hcomp]
    congr 1; funext t
    dsimp only [pt, v]
    rw [inner_e1]
  -- Sum (-1)^k * u(pt k) over k ∈ range N
  have hsum_eq : (Real.sqrt (N : ℝ) : ℂ) = ∫ t : ℝ, kernel N t * v t := by
    have hlhs : ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * (((-1 : ℝ) ^ k / Real.sqrt (N : ℝ) : ℝ) : ℂ) =
        (Real.sqrt (N : ℝ) : ℂ) := by
      have hterm : ∀ k : ℕ, (-1 : ℂ) ^ k * (((-1 : ℝ) ^ k / Real.sqrt (N : ℝ) : ℝ) : ℂ) =
          ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
        intro k
        push_cast
        rw [← mul_div_assoc, ← mul_pow]
        norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_cast
      rw [mul_one_div, Real.div_sqrt]
    rw [← hlhs]
    calc ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * (((-1 : ℝ) ^ k / Real.sqrt (N : ℝ) : ℝ) : ℂ)
        = ∑ k ∈ Finset.range N, ∫ t : ℝ,
            (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ)) * v t := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hval_k k hk, ← integral_const_mul]
          congr 1; funext t; ring
      _ = ∫ t : ℝ, ∑ k ∈ Finset.range N,
            (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ)) * v t := by
          rw [integral_finsetSum]
          intro k _
          refine hv_int.norm.mono' ?_ ?_
          · exact ((continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))).aestronglyMeasurable.mul hv_meas)
          · filter_upwards with t
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            have harg : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ) =
                ((2 * Real.pi * ((k : ℝ) / (N : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
      _ = ∫ t : ℝ, kernel N t * v t := by
          congr 1; funext t; unfold kernel; rw [Finset.sum_mul]
  -- Scaled AM-GM with lam = 1 / C₁:
  -- ‖K t‖ * ‖v t‖ ≤ (C₁ / 2) * (‖K t‖^2 / (1 + t^2)) + (1 / (2 * C₁)) * ((1 + t^2) * ‖v t‖^2)
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (2 * Real.pi + 19) * C₁ := by
    have hnorm_lhs : ‖(Real.sqrt (N : ℝ) : ℂ)‖ = Real.sqrt (N : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt (N : ℝ) ≤ ∫ t : ℝ, ‖kernel N t * v t‖ := by
      rw [← hnorm_lhs, hsum_eq]
      exact norm_integral_le_integral_norm _
    have hkv_int : Integrable (fun t : ℝ => ‖kernel N t * v t‖) := by
      refine (hv_int.norm.const_mul (N : ℝ)).mono' ?_ ?_
      · exact (((continuous_kernel N).aestronglyMeasurable).mul hv_meas).norm
      · filter_upwards with t
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
        have hkb : ‖kernel N t‖ ≤ (N : ℝ) := by
          unfold kernel
          calc ‖∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ))‖
              ≤ ∑ k ∈ Finset.range N, ‖(-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ))‖ :=
                norm_sum_le _ _
            _ = ∑ _k ∈ Finset.range N, (1 : ℝ) := by
                apply Finset.sum_congr rfl
                intro k _
                rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
                have harg : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / (N : ℝ) * t : ℝ) : ℂ) =
                    ((2 * Real.pi * ((k : ℝ) / (N : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
            _ = (N : ℝ) := by simp
        exact mul_le_mul_of_nonneg_right hkb (norm_nonneg _)
    have hrhs_int : Integrable (fun t : ℝ =>
        (C₁ / 2) * (‖kernel N t‖ ^ 2 / (1 + t ^ 2)) + (1 / (2 * C₁)) * ((1 + t ^ 2) * ‖v t‖ ^ 2)) :=
      ((integrable_norm_kernel_sq_div N).const_mul (C₁ / 2)).add (hv_wint.const_mul (1 / (2 * C₁)))
    have h2 : ∫ t : ℝ, ‖kernel N t * v t‖ ≤
        ∫ t : ℝ, ((C₁ / 2) * (‖kernel N t‖ ^ 2 / (1 + t ^ 2)) + (1 / (2 * C₁)) * ((1 + t ^ 2) * ‖v t‖ ^ 2)) := by
      apply integral_mono hkv_int hrhs_int
      intro t
      dsimp only
      rw [norm_mul]
      have hw : 0 < 1 + t ^ 2 := by positivity
      have hsq : 0 ≤ (C₁ * ‖kernel N t‖ - (1 + t ^ 2) * ‖v t‖) ^ 2 := sq_nonneg _
      have hineq : 2 * C₁ * (1 + t ^ 2) * (‖kernel N t‖ * ‖v t‖) ≤
          C₁ ^ 2 * ‖kernel N t‖ ^ 2 + (1 + t ^ 2) ^ 2 * ‖v t‖ ^ 2 := by nlinarith
      have hdiv : ‖kernel N t‖ * ‖v t‖ ≤
          (C₁ ^ 2 * ‖kernel N t‖ ^ 2 + (1 + t ^ 2) ^ 2 * ‖v t‖ ^ 2) / (2 * C₁ * (1 + t ^ 2)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have halg : (C₁ ^ 2 * ‖kernel N t‖ ^ 2 + (1 + t ^ 2) ^ 2 * ‖v t‖ ^ 2) / (2 * C₁ * (1 + t ^ 2)) =
          (C₁ / 2) * (‖kernel N t‖ ^ 2 / (1 + t ^ 2)) + (1 / (2 * C₁)) * ((1 + t ^ 2) * ‖v t‖ ^ 2) := by
        have hC0 : C₁ ≠ 0 := hC₁_pos.ne'
        have hw0 : 1 + t ^ 2 ≠ 0 := hw.ne'
        field_simp
      linarith
    have h3 : ∫ t : ℝ, ((C₁ / 2) * (‖kernel N t‖ ^ 2 / (1 + t ^ 2)) + (1 / (2 * C₁)) * ((1 + t ^ 2) * ‖v t‖ ^ 2))
        ≤ (2 * Real.pi + 19) * C₁ := by
      rw [integral_add ((integrable_norm_kernel_sq_div N).const_mul _) (hv_wint.const_mul _),
        integral_const_mul, integral_const_mul]
      have hk_le := integral_norm_kernel_sq_div_le N hN_pos
      have hterm1 : (C₁ / 2) * (∫ t : ℝ, ‖kernel N t‖ ^ 2 / (1 + t ^ 2)) ≤ (C₁ / 2) * (4 * Real.pi + 36) :=
        mul_le_mul_of_nonneg_left hk_le (by positivity)
      have hterm2 : (1 / (2 * C₁)) * (∫ t : ℝ, (1 + t ^ 2) * ‖v t‖ ^ 2) ≤ (1 / (2 * C₁)) * C₁ ^ 2 :=
        mul_le_mul_of_nonneg_left hv_wle (by positivity)
      have hterm2_eq : (1 / (2 * C₁)) * C₁ ^ 2 = C₁ / 2 := by
        have hC0 : C₁ ≠ 0 := hC₁_pos.ne'
        field_simp
      linarith
    linarith
  have hsq_le : (N : ℝ) ≤ ((2 * Real.pi + 19) * C₁) ^ 2 := by
    calc (N : ℝ) = (Real.sqrt (N : ℝ)) ^ 2 := (Real.sq_sqrt hN_real_pos.le).symm
      _ ≤ ((2 * Real.pi + 19) * C₁) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  linarith

end OMA.Mo362972

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362972.main) :=
  OMA.Mo362972.main_disproof
