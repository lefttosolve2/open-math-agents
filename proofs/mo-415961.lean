import OMAStatements.S_mo_415961

/-!
The autocorrelation of the indicator of `[0, 1]` has a nonnegative Fourier transform with
integer samples given by the Kronecker delta. Modulating this autocorrelation at frequencies
`3^n` and summing with coefficients `1 / (n + 1)` gives an integrable counterexample.

For any candidate factor, Fejér averaging gives polynomials supported on the same lacunary
frequencies, with uniformly bounded mean absolute values after normalization. Uniqueness of
unordered pair sums of powers of three bounds the fourth moments, which forces the samples
of the factor to be square-summable. Their squared moduli would be the harmonic sequence.
-/

open MeasureTheory Set AddCircle Filter
open scoped FourierTransform ComplexConjugate Pointwise Convolution Real Topology

noncomputable section

namespace MO415961

private abbrev 𝕋 := UnitAddCircle
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
private abbrev μ : Measure 𝕋 := haarAddCircle
private abbrev χ := fourier (T := 1)

/-! ## Trigonometric polynomials on the unit circle -/

private lemma char_integral (m : ℤ) :
    (∫ x : 𝕋, χ m x ∂μ) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [if_neg hm]
    exact integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index hm zero_lt_one)

private lemma char_norm (m : ℤ) (x : 𝕋) : ‖χ m x‖ = 1 :=
  Circle.norm_coe _

private lemma char_sub_index (i j : ℤ) (x : 𝕋) :
    χ (i - j) x = χ i x * conj (χ j x) := by
  rw [sub_eq_add_neg, fourier_add, fourier_neg]

private lemma char_sub_arg (i : ℤ) (x y : 𝕋) :
    χ i (x - y) = χ i x * χ (-i) y := by
  have h : i • (x - y) = i • x + (-i) • y := by
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  simp only [fourier_apply, h, toCircle_add, Circle.coe_mul]

private def poly {ι : Type*} (s : Finset ι) (m : ι → ℤ) (a : ι → ℂ) (x : 𝕋) : ℂ :=
  ∑ i ∈ s, a i * χ (m i) x

private lemma continuous_poly {ι : Type*} (s : Finset ι) (m : ι → ℤ) (a : ι → ℂ) :
    Continuous (poly s m a) := by
  classical
  unfold poly
  fun_prop

private lemma poly_mul_conj {ι : Type*} (s : Finset ι) (m : ι → ℤ) (a : ι → ℂ) (x : 𝕋) :
    poly s m a x * conj (poly s m a x) =
      poly (s ×ˢ s) (fun p => m p.1 - m p.2) (fun p => a p.1 * conj (a p.2)) x := by
  simp only [poly, Finset.sum_product, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    char_sub_index]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma poly_sq {ι : Type*} (s : Finset ι) (m : ι → ℤ) (a : ι → ℂ) (x : 𝕋) :
    poly s m a x ^ 2 =
      poly (s ×ˢ s) (fun p => m p.1 + m p.2) (fun p => a p.1 * a p.2) x := by
  simp only [poly, pow_two, Finset.sum_product, Finset.sum_mul, Finset.mul_sum, fourier_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma integral_poly {ι : Type*} (s : Finset ι) (m : ι → ℤ) (a : ι → ℂ) :
    (∫ x, poly s m a x ∂μ) = ∑ i ∈ s, if m i = 0 then a i else 0 := by
  unfold poly
  rw [integral_finsetSum]
  · simp only [integral_const_mul, char_integral, mul_ite, mul_one, mul_zero]
  · intro i _
    exact (continuous_const.mul (χ (m i)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma poly_second_complex {ι : Type*} (s : Finset ι) (m : ι → ℤ) (a : ι → ℂ) :
    ((∫ x, ‖poly s m a x‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, if m i = m j then a i * conj (a j) else 0 := by
  rw [← integral_complex_ofReal]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, poly_mul_conj,
    integral_poly, Finset.sum_product, sub_eq_zero]

private lemma poly_second {ι : Type*} (s : Finset ι) (m : ι → ℤ) (a : ι → ℂ)
    (hm : Set.InjOn m ↑s) :
    (∫ x, ‖poly s m a x‖ ^ 2 ∂μ) = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [poly_second_complex, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    (∑ j ∈ s, if m i = m j then a i * conj (a j) else 0) =
        ∑ j ∈ s, if i = j then a i * conj (a j) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [show (m i = m j) ↔ i = j from ⟨hm hi hj, congrArg m⟩]
    _ = _ := by simp [Finset.sum_ite_eq, hi, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private def freq (n : ℕ) : ℤ := (3 : ℤ) ^ n

private lemma freq_strict : StrictMono freq := by
  intro a b hab
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 3) hab

private lemma freq_pos (n : ℕ) : 0 < freq n := by
  unfold freq
  positivity

private lemma freq_step (n : ℕ) : freq (n + 1) = 3 * freq n := by
  simp [freq, pow_succ, mul_comm]

private lemma freq_gt (n : ℕ) : (n : ℤ) < freq n := by
  induction n with
  | zero => norm_num [freq]
  | succ n ih =>
    rw [freq_step, Nat.cast_succ]
    linarith [freq_pos n]

private lemma freq_pair_ordered {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l)
    (h : freq i + freq j = freq k + freq l) : i = k ∧ j = l := by
  have hjl : j = l := by
    rcases lt_trichotomy j l with hjl | hjl | hjl
    · have h₁ := freq_strict.monotone hij
      have h₂ := freq_strict.monotone (show j + 1 ≤ l by omega)
      rw [freq_step] at h₂
      linarith [freq_pos j, freq_pos k]
    · exact hjl
    · have h₁ := freq_strict.monotone hkl
      have h₂ := freq_strict.monotone (show l + 1 ≤ j by omega)
      rw [freq_step] at h₂
      linarith [freq_pos l, freq_pos i]
  exact ⟨freq_strict.injective (by simpa [hjl] using h), hjl⟩

private lemma freq_pair {p q : ℕ × ℕ}
    (h : freq p.1 + freq p.2 = freq q.1 + freq q.2) :
    p = q ∨ (p.2, p.1) = q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  dsimp at h ⊢
  rcases le_total i j with hij | hij <;> rcases le_total k l with hkl | hkl
  · obtain ⟨rfl, rfl⟩ := freq_pair_ordered hij hkl h
    exact Or.inl rfl
  · obtain ⟨rfl, rfl⟩ := freq_pair_ordered hij hkl (by simpa [add_comm (freq l)] using h)
    exact Or.inr rfl
  · obtain ⟨rfl, rfl⟩ := freq_pair_ordered hij hkl (by simpa [add_comm (freq j)] using h)
    exact Or.inr rfl
  · obtain ⟨rfl, rfl⟩ := freq_pair_ordered hij hkl (by
      simpa only [add_comm (freq j), add_comm (freq l)] using h)
    exact Or.inl rfl

private lemma poly_fourth (s : Finset ℕ) (a : ℕ → ℂ) :
    (∫ x, ‖poly s freq a x‖ ^ 4 ∂μ) ≤ 2 * (∑ i ∈ s, ‖a i‖ ^ 2) ^ 2 := by
  classical
  let t := s ×ˢ s
  let m := fun p : ℕ × ℕ => freq p.1 + freq p.2
  let b := fun p : ℕ × ℕ => a p.1 * a p.2
  have hfour : (∫ x, ‖poly s freq a x‖ ^ 4 ∂μ) = ∫ x, ‖poly t m b x‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    change _ = ‖poly (s ×ˢ s) _ _ x‖ ^ 2
    rw [← poly_sq, norm_pow]
    ring
  have hswap (p q : ℕ × ℕ) (h : m p = m q) : ‖b q‖ = ‖b p‖ := by
    rcases freq_pair h with rfl | h
    · rfl
    · rw [← h]
      simp [b, mul_comm]
  have hterm (p q : ℕ × ℕ) :
      (if m p = m q then b p * conj (b q) else 0).re ≤
        (if p = q then ‖b p‖ ^ 2 else 0) +
        (if (p.2, p.1) = q then ‖b p‖ ^ 2 else 0) := by
    by_cases h : m p = m q
    · rw [if_pos h]
      have hle : (b p * conj (b q)).re ≤ ‖b p‖ ^ 2 := by
        apply (Complex.re_le_norm _).trans_eq
        rw [norm_mul, Complex.norm_conj, hswap p q h, pow_two]
      rcases freq_pair h with hp | hp
      · rw [if_pos hp]
        refine hle.trans (le_add_of_nonneg_right ?_)
        split_ifs <;> positivity
      · rw [if_pos hp]
        refine hle.trans (le_add_of_nonneg_left ?_)
        split_ifs <;> positivity
    · rw [if_neg h, Complex.zero_re]
      split_ifs <;> positivity
  rw [hfour]
  have heq := congrArg Complex.re (poly_second_complex t m b)
  simp only [Complex.ofReal_re, Complex.re_sum] at heq
  rw [heq]
  calc
    _ ≤ ∑ p ∈ t, ∑ q ∈ t,
          ((if p = q then ‖b p‖ ^ 2 else 0) +
          (if (p.2, p.1) = q then ‖b p‖ ^ 2 else 0)) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
    _ = ∑ p ∈ t, (‖b p‖ ^ 2 + ‖b p‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hswapmem : (p.2, p.1) ∈ t := by
        simpa [t, Finset.mem_product, and_comm] using hp
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq, hp, hswapmem]
    _ = _ := by
      simp only [two_mul, Finset.sum_add_distrib, pow_two, t, Finset.sum_product, b, norm_mul]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
        apply Finset.sum_congr rfl <;> intro j _ <;> ring

private lemma circle_integrable {E : Type*} [NormedAddCommGroup E]
    {f : 𝕋 → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma poly_mean_le {ι : Type*} (s : Finset ι) (m : ι → ℤ) (a : ι → ℂ)
    (hm : Set.InjOn m ↑s) :
    (∫ x, ‖poly s m a x‖ ∂μ) ≤ √(∑ i ∈ s, ‖a i‖ ^ 2) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := poly s m a)
    (g := fun _ => (1 : ℂ)) hp
    ((continuous_poly s m a).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (continuous_const.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hr (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    exact_mod_cast Real.rpow_natCast x 2
  simpa only [hr, ← Real.sqrt_eq_rpow, poly_second s m a hm, norm_one, mul_one,
    one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] using h

/-- The fourth moment bound gives a lower bound for the mean absolute value. -/
private lemma lacunary_lower (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ i ∈ s, ‖a i‖ ^ 2) ≤ 4 * (∫ x, ‖poly s freq a x‖ ∂μ) ^ 2 := by
  let R := ∑ i ∈ s, ‖a i‖ ^ 2
  let H := fun x => ‖poly s freq a x‖
  let T := ∫ x, H x ∂μ
  change R ≤ 4 * T ^ 2
  have hT : 0 ≤ T := integral_nonneg fun _ => norm_nonneg _
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hR.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  have hs : (√R) ^ 2 = R := Real.sq_sqrt hR
  have hsecond : (∫ x, H x ^ 2 ∂μ) = R :=
    poly_second s freq a freq_strict.injective.injOn
  have hfourth : (∫ x, H x ^ 4 ∂μ) ≤ 2 * R ^ 2 := poly_fourth s a
  have hcont : Continuous H := (continuous_poly s freq a).norm
  have hpt (x : 𝕋) : 3 * R * H x ^ 2 ≤ H x ^ 4 + 2 * R * √R * H x := by
    have hfactor : 0 ≤ H x * (H x - √R) ^ 2 * (H x + 2 * √R) := by
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (add_nonneg (norm_nonneg _) (by positivity))
    have hid : H x * (H x - √R) ^ 2 * (H x + 2 * √R) =
        H x ^ 4 - 3 * (√R) ^ 2 * H x ^ 2 + 2 * (√R) ^ 2 * √R * H x := by ring
    rw [hid, hs] at hfactor
    linarith only [hfactor]
  have hint := integral_mono
    (circle_integrable (continuous_const.mul (hcont.pow 2)))
    (circle_integrable ((hcont.pow 4).add (continuous_const.mul hcont))) hpt
  change (∫ x, (3 * R) * H x ^ 2 ∂μ) ≤ ∫ x, H x ^ 4 + (2 * R * √R) * H x ∂μ at hint
  rw [integral_const_mul, hsecond] at hint
  have hadd := integral_add (μ := μ)
    (circle_integrable (hcont.pow 4))
    (circle_integrable (continuous_const.mul (f := fun _ => 2 * R * √R) hcont))
  change (∫ x, H x ^ 4 + (2 * R * √R) * H x ∂μ) =
    (∫ x, H x ^ 4 ∂μ) + ∫ x, (2 * R * √R) * H x ∂μ at hadd
  rw [hadd, integral_const_mul] at hint
  change 3 * R * R ≤ (∫ x, H x ^ 4 ∂μ) + (2 * R * √R) * T at hint
  have hdiv : R ≤ 2 * √R * T := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [hint, hfourth]
  have hroot : √R ≤ 2 * T := by
    apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.2 hpos)).mp
    nlinarith only [hdiv, hs]
  have := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2 * T)).mpr hroot
  nlinarith only [this, hs]

/-! ## Construction of the counterexample -/

private lemma unit_volume : (volume : Measure 𝕋) = μ := by
  rw [volume_eq_smul_haarAddCircle]
  simp

private def phase (ξ x : ℝ) : ℂ :=
  Complex.exp ((↑(2 * π * x * ξ) : ℂ) * Complex.I)

private lemma phase_int (k : ℤ) (x : ℝ) : phase k x = χ k (x : 𝕋) := by
  rw [fourier_coe_apply]
  unfold phase
  congr 1
  push_cast
  ring

private lemma phase_add (ξ η x : ℝ) : phase (ξ + η) x = phase ξ x * phase η x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_neg_arg (ξ x : ℝ) : phase (-ξ) (-x) = phase ξ x := by
  simp [phase]

private lemma phase_conj (ξ x : ℝ) : conj (phase (-ξ) x) = phase ξ x := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg,
    map_neg, neg_mul, neg_neg]

private lemma fourier_as_phase (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x, phase (-ξ) x * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [phase, smul_eq_mul, neg_mul, mul_neg]

private def box : ℝ → ℂ := (Icc (0 : ℝ) 1).indicator (fun _ => 1)

private lemma box_integrable : Integrable box :=
  (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (isCompact_Icc.measure_lt_top).ne)

private lemma box_norm (x : ℝ) : ‖box x‖ ≤ 1 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [box, hx]

private lemma box_integral_norm : (∫ x, ‖box x‖) = 1 := by
  have heq : (fun x => ‖box x‖) = (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [box, hx]
  rw [heq, integral_indicator measurableSet_Icc, setIntegral_const]
  simp [Measure.real, Real.volume_Icc]

private lemma box_fourier_int (k : ℤ) :
    𝓕 box (k : ℝ) = if k = 0 then 1 else 0 := by
  rw [fourier_as_phase]
  simp_rw [← Int.cast_neg, phase_int]
  have heq : (fun x : ℝ => χ (-k) (x : 𝕋) * box x) =
      (Icc (0 : ℝ) 1).indicator (fun x : ℝ => χ (-k) (x : 𝕋)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [box, hx]
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  have hi := UnitAddCircle.integral_preimage 0 (fun x => χ (-k) x)
  rw [zero_add, unit_volume] at hi
  simp only [hi, char_integral, neg_eq_zero]

private lemma box_reflect_fourier (ξ : ℝ) :
    𝓕 (fun x => box (-x)) ξ = conj (𝓕 box ξ) := by
  rw [fourier_as_phase, fourier_as_phase, ← integral_conj]
  calc
    (∫ x, phase (-ξ) x * box (-x)) = ∫ x : ℝ, phase ξ (-x) * box (-x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← phase_neg_arg (-ξ) x, neg_neg]
    _ = ∫ x, phase ξ x * box x :=
      integral_neg_eq_self (fun x : ℝ => phase ξ x * box x) volume
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [map_mul, phase_conj]
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [box, hx]

private def tent : ℝ → ℂ :=
  box ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun x => box (-x))

private lemma tent_integrable : Integrable tent :=
  box_integrable.integrable_convolution _ box_integrable.comp_neg

private lemma tent_fourier (ξ : ℝ) :
    𝓕 tent ξ = ((‖𝓕 box ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [tent, Real.fourier_mul_convolution_eq box_integrable box_integrable.comp_neg,
    box_reflect_fourier, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma tent_norm (x : ℝ) : ‖tent x‖ ≤ 1 := by
  rw [tent, convolution_mul, ← box_integral_norm]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (f := fun y : ℝ => ‖box y * box (-(x - y))‖)
    (ae_of_all _ fun _ => norm_nonneg _) box_integrable.norm
  filter_upwards with y
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (box_norm _) (norm_nonneg _)).trans_eq (mul_one _)

private lemma tent_eq_zero {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) : tent x = 0 := by
  rw [tent, convolution_mul]
  have heq : (fun y => box y * box (-(x - y))) = fun _ => 0 := by
    funext y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · have hxy : -(x - y) ∉ Icc (0 : ℝ) 1 := by
        intro hz
        exact hx ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
      rw [show box (-(x - y)) = 0 from Set.indicator_of_notMem hxy _, mul_zero]
    · rw [show box y = 0 from Set.indicator_of_notMem hy _, zero_mul]
  change (∫ y : ℝ, (fun z => box z * box (-(x - z))) y) = 0
  rw [heq, integral_zero]

private def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  positivity

private lemma weight_sq_summable : Summable (fun n => weight n ^ 2) := by
  have h := (summable_nat_add_iff (G := ℝ) (f := fun n => 1 / (n : ℝ) ^ 2) 1).2
    (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2))
  simpa [weight, Nat.cast_add, div_pow] using h

private lemma weight_not_summable : ¬ Summable weight := by
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).1
  change Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

private def packetFun (n : ℕ) (x : ℝ) : ℂ :=
  (weight n : ℂ) * χ (freq n) (x : 𝕋) * tent x

private lemma packet_integrable (n : ℕ) : Integrable (packetFun n) := by
  have hc : Continuous (fun x : ℝ => (weight n : ℂ) * χ (freq n) (x : 𝕋)) :=
    continuous_const.mul ((χ (freq n)).continuous.comp (AddCircle.continuous_mk' (1 : ℝ)))
  refine (tent_integrable.norm.const_mul ‖(weight n : ℂ)‖).mono' ?_ ?_
  · exact hc.aestronglyMeasurable.mul tent_integrable.aestronglyMeasurable
  · filter_upwards with x
    simp only [packetFun, norm_mul, char_norm, mul_one, le_refl]

private lemma packet_memLp (n : ℕ) : MemLp (packetFun n) 1 :=
  memLp_one_iff_integrable.2 (packet_integrable n)

private def packet (n : ℕ) : Lp ℂ 1 (volume : Measure ℝ) :=
  (packet_memLp n).toLp (packetFun n)

private noncomputable abbrev transform := Real.Lp.fourierTransformCLM ℝ ℂ

private lemma transform_packet (n : ℕ) (ξ : ℝ) :
    transform (packet n) ξ = ((weight n * ‖𝓕 box (ξ - (freq n : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
  change Real.Lp.fourierTransform ((packet_memLp n).toLp (packetFun n)) ξ = _
  rw [Real.fourierTransform_toLp, fourier_as_phase, Complex.ofReal_mul, ← tent_fourier,
    fourier_as_phase, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [packetFun, ← phase_int, neg_sub, ← neg_add_eq_sub, phase_add]
  ring

private lemma transform_packet_int (n : ℕ) (k : ℤ) :
    transform (packet n) (k : ℝ) = if freq n = k then (weight n : ℂ) else 0 := by
  rw [transform_packet, ← Int.cast_sub, box_fourier_int]
  by_cases h : freq n = k
  · simp [h]
  · have hh : k - freq n ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hh]

private def partialSum (s : Finset ℕ) : Lp ℂ 1 (volume : Measure ℝ) :=
  ∑ n ∈ s, packet n

private lemma partial_ae (s : Finset ℕ) :
    (partialSum s : ℝ → ℂ) =ᵐ[volume]
      (fun x => poly s freq (fun n => (weight n : ℂ)) (x : 𝕋) * tent x) := by
  classical
  have h := ae_all_iff.2 (fun n : ℕ => (packet_memLp n).coeFn_toLp)
  filter_upwards [Lp.coeFn_finsetSum s packet, h] with x hx hpack
  rw [partialSum, hx]
  simp only [Finset.sum_apply]
  simp only [poly, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  exact hpack n

private lemma partial_norm (s : Finset ℕ) :
    ‖partialSum s‖ ≤ 2 * √(∑ n ∈ s, weight n ^ 2) := by
  let P := poly s freq (fun n => (weight n : ℂ))
  let H := fun x : ℝ => ‖P (x : 𝕋)‖
  have hH : Continuous H :=
    ((continuous_poly s freq _).comp (AddCircle.continuous_mk' (1 : ℝ))).norm
  have hiH : IntegrableOn H (Icc (-1 : ℝ) 1) :=
    hH.continuousOn.integrableOn_compact isCompact_Icc
  have hiL : Integrable (fun x : ℝ => P (x : 𝕋) * tent x) := by
    apply (L1.integrable_coeFn (partialSum s)).congr (partial_ae s)
  have heq : (∫ x : ℝ, ‖P (x : 𝕋) * tent x‖) =
      ∫ x in Icc (-1 : ℝ) 1, ‖P (x : 𝕋) * tent x‖ := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · simp [hx]
    · simp [hx, tent_eq_zero hx]
  have hae : (fun x : ℝ => ‖partialSum s x‖) =ᵐ[volume]
      (fun x : ℝ => ‖P (x : 𝕋) * tent x‖) := by
    filter_upwards [partial_ae s] with x hx
    exact congrArg norm hx
  rw [L1.norm_eq_integral_norm, integral_congr_ae hae, heq]
  calc
    _ ≤ ∫ x in Icc (-1 : ℝ) 1, H x := by
      apply setIntegral_mono_on hiL.norm.integrableOn hiH measurableSet_Icc
      intro x _
      rw [norm_mul, ← mul_one (H x)]
      exact mul_le_mul_of_nonneg_left (tent_norm x) (norm_nonneg _)
    _ = 2 * (∫ x, ‖P x‖ ∂μ) := by
      have hleft := UnitAddCircle.integral_preimage (-1) (fun x => ‖P x‖)
      have hright := UnitAddCircle.integral_preimage 0 (fun x => ‖P x‖)
      norm_num at hleft hright
      rw [unit_volume] at hleft hright
      rw [integral_Icc_eq_integral_Ioc]
      have hsplit : Ioc (-1 : ℝ) 1 = Ioc (-1) 0 ∪ Ioc 0 1 := by
        ext x
        simp only [mem_Ioc, mem_union]
        constructor
        · intro hx
          rcases le_or_gt x 0 with h | h
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨h, hx.2⟩
        · rintro (hx | hx)
          · exact ⟨hx.1, hx.2.trans zero_le_one⟩
          · exact ⟨by linarith [hx.1], hx.2⟩
      have hd : Disjoint (Ioc (-1 : ℝ) 0) (Ioc 0 1) :=
        Set.disjoint_left.2 (fun _ hx hy => (not_lt_of_ge hx.2) hy.1)
      have hli : IntegrableOn H (Ioc (-1 : ℝ) 0) :=
        hiH.mono_set (fun _ hx => ⟨hx.1.le, hx.2.trans zero_le_one⟩)
      have hri : IntegrableOn H (Ioc (0 : ℝ) 1) :=
        hiH.mono_set (fun _ hx => ⟨by linarith [hx.1], hx.2⟩)
      rw [hsplit, setIntegral_union hd measurableSet_Ioc hli hri, hleft, hright]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have h := poly_mean_le s freq (fun n => (weight n : ℂ)) freq_strict.injective.injOn
      simpa [P, Complex.norm_real, abs_of_nonneg (weight_nonneg _)] using h

private lemma partial_cauchy : CauchySeq (fun N => partialSum (Finset.range N)) := by
  let R := fun N => ∑ n ∈ Finset.range N, weight n ^ 2
  have hR : CauchySeq R := weight_sq_summable.hasSum.tendsto_sum_nat.cauchySeq
  have hdist {n m : ℕ} (hmn : n ≤ m) :
      dist (partialSum (Finset.range m)) (partialSum (Finset.range n)) ≤
        2 * √(R m - R n) := by
    have hsub := Finset.range_subset_range.2 hmn
    have hscalar : (∑ i ∈ Finset.range m \ Finset.range n, weight i ^ 2) = R m - R n :=
      eq_sub_of_add_eq (Finset.sum_sdiff hsub)
    have hLp : partialSum (Finset.range m \ Finset.range n) =
        partialSum (Finset.range m) - partialSum (Finset.range n) :=
      eq_sub_of_add_eq (Finset.sum_sdiff hsub)
    rw [dist_eq_norm, ← hLp, ← hscalar]
    exact partial_norm _
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hR ((ε / 2) ^ 2) (by positivity)
  have hforward (m n : ℕ) (hm : N ≤ m) (hn : N ≤ n) (hmn : n ≤ m) :
      dist (partialSum (Finset.range m)) (partialSum (Finset.range n)) < ε := by
    have hh := hN m hm n hn
    rw [Real.dist_eq] at hh
    have hroot : √(R m - R n) < ε / 2 :=
      (Real.sqrt_lt' (by positivity)).2 ((le_abs_self _).trans_lt hh)
    exact (hdist hmn).trans_lt (by linarith)
  refine ⟨N, fun m hm n hn => ?_⟩
  rcases le_total n m with h | h
  · exact hforward m n hm hn h
  · rw [dist_comm]
    exact hforward n m hn hm h

private def evaluate (ξ : ℝ) : Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ ξ).comp transform

private lemma evaluate_partial (s : Finset ℕ) (ξ : ℝ) :
    evaluate ξ (partialSum s) =
      ((∑ n ∈ s, weight n * ‖𝓕 box (ξ - (freq n : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
  rw [partialSum, map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun n _ => transform_packet n ξ

private lemma evaluate_partial_int (s : Finset ℕ) (k : ℤ) :
    evaluate (k : ℝ) (partialSum s) =
      ∑ n ∈ s, if freq n = k then (weight n : ℂ) else 0 := by
  rw [partialSum, map_sum]
  exact Finset.sum_congr rfl fun n _ => transform_packet_int n k

/-- Lacunary coefficients in `ℓ²` interpolate to a nonnegative Fourier transform. -/
private lemma witness :
    ∃ f : ℝ → ℂ, Integrable f ∧
      (∀ ξ : ℝ, 0 ≤ (𝓕 f ξ).re ∧ (𝓕 f ξ).im = 0) ∧
      (∀ n : ℕ, 𝓕 f (freq n : ℝ) = (weight n : ℂ)) ∧
      (∀ k : ℤ, k ∉ Set.range freq → 𝓕 f (k : ℝ) = 0) := by
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete partial_cauchy
  have hlim (ξ : ℝ) : Tendsto (fun N => evaluate ξ (partialSum (Finset.range N)))
      atTop (𝓝 (𝓕 (f : ℝ → ℂ) ξ)) :=
    ((evaluate ξ).continuous.tendsto f).comp hf
  refine ⟨f, L1.integrable_coeFn f, ?_, ?_, ?_⟩
  · intro ξ
    constructor
    · apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hlim ξ))
      exact Eventually.of_forall fun N => by
        change 0 ≤ (evaluate ξ (partialSum (Finset.range N))).re
        rw [evaluate_partial, Complex.ofReal_re]
        exact Finset.sum_nonneg fun n _ => mul_nonneg (weight_nonneg _) (sq_nonneg _)
    · apply tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hlim ξ))
      apply tendsto_const_nhds.congr
      intro N
      change 0 = (evaluate ξ (partialSum (Finset.range N))).im
      rw [evaluate_partial, Complex.ofReal_im]
  · intro n
    apply tendsto_nhds_unique (hlim (freq n : ℝ))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (n + 1)] with N hN
    rw [evaluate_partial_int, Finset.sum_eq_single n]
    · simp
    · intro b _ hb
      exact if_neg (fun h => hb (freq_strict.injective h))
    · intro h
      exact (h (Finset.mem_range.2 (by omega))).elim
  · intro k hk
    apply tendsto_nhds_unique (hlim (k : ℝ))
    apply tendsto_const_nhds.congr
    intro N
    rw [evaluate_partial_int]
    symm
    exact Finset.sum_eq_zero fun n _ => if_neg (fun h => hk ⟨n, h⟩)

/-! ## The Fejér estimate for lacunary samples -/

private lemma fourier_sample (g : ℝ → ℂ) (k : ℤ) :
    𝓕 g (k : ℝ) = ∫ y : ℝ, χ (-k) (y : 𝕋) * g y := by
  rw [fourier_as_phase]
  simp_rw [← Int.cast_neg, phase_int]

private def window (N : ℕ) : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N

private def diff (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

private def kernel (N : ℕ) (x : 𝕋) : ℝ :=
  ‖poly (Finset.range N) Int.ofNat (fun _ => 1) x‖ ^ 2

private lemma kernel_nonneg (N : ℕ) (x : 𝕋) : 0 ≤ kernel N x := sq_nonneg _

private lemma kernel_continuous (N : ℕ) : Continuous (kernel N) :=
  (continuous_poly _ _ _).norm.pow 2

private lemma kernel_le (N : ℕ) (x : 𝕋) : kernel N x ≤ (N : ℝ) ^ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).2
  unfold poly
  exact (norm_sum_le _ _).trans_eq (by simp only [one_mul, char_norm, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one])

private lemma kernel_integral (N : ℕ) : (∫ x, kernel N x ∂μ) = (N : ℝ) := by
  unfold kernel
  rw [poly_second _ _ _ Int.ofNat_injective.injOn]
  simp

private lemma kernel_expansion (N : ℕ) (x : 𝕋) :
    (kernel N x : ℂ) = ∑ p ∈ window N, χ (diff p) x := by
  unfold kernel
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, poly_mul_conj]
  simp only [poly, window, diff, Int.ofNat_eq_natCast, map_one, one_mul]

private def sampledPoly (g : ℝ → ℂ) (N : ℕ) : 𝕋 → ℂ :=
  poly (window N) diff (fun p => 𝓕 g (diff p : ℝ))

private lemma sampledPoly_integral {g : ℝ → ℂ} (hg : Integrable g) (N : ℕ) (x : 𝕋) :
    sampledPoly g N x = ∫ y : ℝ, (kernel N (x - (y : 𝕋)) : ℂ) * g y := by
  have heq (y : ℝ) : (kernel N (x - (y : 𝕋)) : ℂ) * g y =
      ∑ p ∈ window N, χ (diff p) x * (χ (-diff p) (y : 𝕋) * g y) := by
    rw [kernel_expansion, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [char_sub_arg, mul_assoc]
  simp_rw [heq]
  rw [integral_finsetSum]
  · unfold sampledPoly poly
    apply Finset.sum_congr rfl
    intro p _
    rw [integral_const_mul, ← fourier_sample, mul_comm]
  · intro p _
    have hc : Continuous (fun y : ℝ => χ (-diff p) (y : 𝕋)) :=
      (χ (-diff p)).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
    apply hg.mono (continuous_const.aestronglyMeasurable.mul
      (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable))
    filter_upwards with y
    change ‖χ (diff p) x * (χ (-diff p) (y : 𝕋) * g y)‖ ≤ ‖g y‖
    simp only [norm_mul, char_norm, one_mul, le_refl]

/-- Fejér averaging bounds the `L¹` norm of the sampled polynomial. -/
private lemma sampledPoly_mean {g : ℝ → ℂ} (hg : Integrable g) (N : ℕ) :
    (∫ x, ‖sampledPoly g N x‖ ∂μ) ≤ (N : ℝ) * ∫ y, ‖g y‖ := by
  have hc : Continuous (fun z : 𝕋 × ℝ => kernel N (z.1 - (z.2 : 𝕋))) :=
    (kernel_continuous N).comp
      (continuous_fst.sub ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))
  have hprod : Integrable (fun z : 𝕋 × ℝ => kernel N (z.1 - (z.2 : 𝕋)) * ‖g z.2‖)
      (Measure.prod μ volume) := by
    apply ((integrable_const ((N : ℝ) ^ 2)).mul_prod hg.norm).mono'
      (hc.aestronglyMeasurable.mul hg.norm.aestronglyMeasurable.comp_snd)
    filter_upwards with z
    change ‖kernel N (z.1 - (z.2 : 𝕋)) * ‖g z.2‖‖ ≤ (N : ℝ) ^ 2 * ‖g z.2‖
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_nonneg _ _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (kernel_le _ _) (norm_nonneg _)
  have hpt (x : 𝕋) :
      ‖sampledPoly g N x‖ ≤ ∫ y : ℝ, kernel N (x - (y : 𝕋)) * ‖g y‖ := by
    rw [sampledPoly_integral hg]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _)]
  calc
    _ ≤ ∫ x, (∫ y : ℝ, kernel N (x - (y : 𝕋)) * ‖g y‖) ∂μ :=
      integral_mono (circle_integrable (continuous_poly _ _ _).norm) hprod.integral_prod_left hpt
    _ = _ := by
      rw [integral_integral_swap hprod]
      simp_rw [integral_mul_const, integral_sub_right_eq_self (kernel N), kernel_integral,
        integral_const_mul]

private def count (N : ℕ) (k : ℤ) : ℕ := ((window N).filter (fun p => diff p = k)).card

private def sampledCoeff (g : ℝ → ℂ) (N n : ℕ) : ℂ :=
  (count N (freq n) : ℂ) * 𝓕 g (freq n : ℝ)

private lemma count_ge (N q : ℕ) (hq : q ≤ N) : N - q ≤ count N (q : ℤ) := by
  rw [← Finset.card_range (N - q)]
  apply Finset.card_le_card_of_injOn (fun i : ℕ => (i + q, i))
  · intro i hi
    have hi' : i < N - q := Finset.mem_range.1 hi
    change (i + q, i) ∈ (window N).filter _
    rw [Finset.mem_filter, window, Finset.mem_product]
    refine ⟨⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, ?_⟩
    simp only [diff, Nat.cast_add, add_sub_cancel_left]
  · intro i _ j _ h
    exact congrArg Prod.snd h

private lemma sampledPoly_lacunary {g : ℝ → ℂ}
    (hzero : ∀ k : ℤ, k ∉ Set.range freq → 𝓕 g (k : ℝ) = 0) (N : ℕ) :
    sampledPoly g N = poly (Finset.range N) freq (sampledCoeff g N) := by
  classical
  let s := (Finset.range N).image freq
  funext x
  let a := fun p : ℕ × ℕ => 𝓕 g (diff p : ℝ) * χ (diff p) x
  change (∑ p ∈ window N, a p) =
    ∑ n ∈ Finset.range N, sampledCoeff g N n * χ (freq n) x
  have hp (p : ℕ × ℕ) (hp : p ∈ window N) (ha : a p ≠ 0) : diff p ∈ s := by
    have hp' : p.1 < N := by
      have hh := (Finset.mem_product.1 hp).1
      exact Finset.mem_range.1 hh
    have hr : diff p ∈ Set.range freq := by
      by_contra hn
      apply ha
      simp [a, hzero _ hn]
    obtain ⟨n, hn⟩ := hr
    have hn' : n < N := by
      have h := freq_gt n
      unfold diff at hn
      omega
    exact Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn', hn⟩
  rw [← Finset.sum_filter_of_ne hp,
    ← Finset.sum_fiberwise_eq_sum_filter (window N) s diff a]
  dsimp only [s]
  rw [Finset.sum_image freq_strict.injective.injOn]
  apply Finset.sum_congr rfl
  intro n _
  calc
    _ = ∑ p ∈ (window N).filter (fun p => diff p = freq n),
          𝓕 g (freq n : ℝ) * χ (freq n) x := by
      apply Finset.sum_congr rfl
      intro p hp
      dsimp only [a]
      rw [(Finset.mem_filter.1 hp).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, sampledCoeff, count, mul_assoc]

/-- An integrable function with lacunary integer samples has square-summable samples. -/
private lemma samples_bound {g : ℝ → ℂ} (hg : Integrable g)
    (hzero : ∀ k : ℤ, k ∉ Set.range freq → 𝓕 g (k : ℝ) = 0) (M : ℕ) :
    (∑ n ∈ Finset.range M, ‖𝓕 g (freq n : ℝ)‖ ^ 2) ≤ 16 * (∫ y, ‖g y‖) ^ 2 := by
  let N := 2 * (freq M).toNat
  let G := ∫ y, ‖g y‖
  let P := ∫ x, ‖sampledPoly g N x‖ ∂μ
  have hG : 0 ≤ G := integral_nonneg fun _ => norm_nonneg _
  have hP : 0 ≤ P := integral_nonneg fun _ => norm_nonneg _
  have hcast (n : ℕ) : ((freq n).toNat : ℤ) = freq n :=
    Int.toNat_of_nonneg (freq_pos n).le
  have hM : M < (freq M).toNat := by
    exact_mod_cast (show (M : ℤ) < ((freq M).toNat : ℤ) by rw [hcast]; exact freq_gt M)
  have hMN : M ≤ N := by dsimp [N]; omega
  have hN : 0 < (N : ℝ) := by
    have : 0 < N := by dsimp [N]; omega
    exact_mod_cast this
  have hcoeff (n : ℕ) (hn : n ∈ Finset.range M) :
      (N : ℝ) * ‖𝓕 g (freq n : ℝ)‖ ≤ 2 * ‖sampledCoeff g N n‖ := by
    have hq : (freq n).toNat ≤ (freq M).toNat := by
      exact_mod_cast (show ((freq n).toNat : ℤ) ≤ ((freq M).toNat : ℤ) by
        rw [hcast, hcast]
        exact freq_strict.monotone (Finset.mem_range.1 hn).le)
    have hNq : (freq n).toNat ≤ N := by dsimp [N]; omega
    have hge := count_ge N (freq n).toNat hNq
    rw [hcast] at hge
    have hcount_nat : N ≤ 2 * count N (freq n) := by
      dsimp [N] at *
      omega
    have hcount : (N : ℝ) ≤ 2 * (count N (freq n) : ℝ) := by exact_mod_cast hcount_nat
    rw [sampledCoeff, norm_mul, Complex.norm_natCast]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hcount (norm_nonneg (𝓕 g (freq n : ℝ)))
  have hcoeff_sq (n : ℕ) (hn : n ∈ Finset.range M) :
      (N : ℝ) ^ 2 * ‖𝓕 g (freq n : ℝ)‖ ^ 2 ≤ 4 * ‖sampledCoeff g N n‖ ^ 2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ (N : ℝ) * ‖𝓕 g (freq n : ℝ)‖)
      (by positivity : 0 ≤ 2 * ‖sampledCoeff g N n‖)).2 (hcoeff n hn)
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  have hmoment : (∑ n ∈ Finset.range N, ‖sampledCoeff g N n‖ ^ 2) ≤ 4 * P ^ 2 := by
    have h := lacunary_lower (Finset.range N) (sampledCoeff g N)
    rw [← sampledPoly_lacunary hzero N] at h
    exact h
  have hmean : P ≤ (N : ℝ) * G := sampledPoly_mean hg N
  have hmean_sq : P ^ 2 ≤ ((N : ℝ) * G) ^ 2 :=
    (sq_le_sq₀ hP (by positivity)).2 hmean
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hN)).mp
  calc
    (N : ℝ) ^ 2 * (∑ n ∈ Finset.range M, ‖𝓕 g (freq n : ℝ)‖ ^ 2) =
        ∑ n ∈ Finset.range M, (N : ℝ) ^ 2 * ‖𝓕 g (freq n : ℝ)‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ ∑ n ∈ Finset.range M, 4 * ‖sampledCoeff g N n‖ ^ 2 :=
      Finset.sum_le_sum hcoeff_sq
    _ ≤ 4 * (∑ n ∈ Finset.range N, ‖sampledCoeff g N n‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hMN)
        fun n _ _ => by positivity
    _ ≤ 16 * P ^ 2 := by linarith only [hmoment]
    _ ≤ 16 * ((N : ℝ) * G) ^ 2 := by gcongr
    _ = (N : ℝ) ^ 2 * (16 * G ^ 2) := by ring

end MO415961

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415961.main) := by
  intro h
  obtain ⟨f, hf, hnonneg, hfreq, hother⟩ := MO415961.witness
  obtain ⟨g, hg, hfactor⟩ := h f hf hnonneg
  have hzero (k : ℤ) (hk : k ∉ Set.range MO415961.freq) : 𝓕 g (k : ℝ) = 0 := by
    have hz := congrArg Complex.re ((hfactor (k : ℝ)).trans (hother k hk))
    simp only [Complex.ofReal_re, Complex.zero_re] at hz
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz)
  have heq (n : ℕ) : ‖𝓕 g (MO415961.freq n : ℝ)‖ ^ 2 = MO415961.weight n := by
    have hh := congrArg Complex.re ((hfactor _).trans (hfreq n))
    simpa only [Complex.ofReal_re] using hh
  apply MO415961.weight_not_summable
  refine summable_of_sum_range_le (c := 16 * (∫ y : ℝ, ‖g y‖) ^ 2) MO415961.weight_nonneg ?_
  intro M
  simpa only [heq] using MO415961.samples_bound hg hzero M
