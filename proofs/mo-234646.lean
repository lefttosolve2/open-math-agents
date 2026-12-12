import OMAStatements.S_mo_234646

open scoped BigOperators ComplexConjugate Pointwise
open Complex Filter Function MeasureTheory Set Topology UnitAddTorus

namespace OMA.S_mo_234646

theorem product_sums {𝕂 : Type*} [NormedCommRing 𝕂] [CompleteSpace 𝕂]
    (f : ℤ → 𝕂) (hf : Summable fun k => ‖f k‖) (n : ℕ) :
    (Summable fun x : Fin n → ℤ => ‖∏ i, f (x i)‖) ∧
      (∑' x : Fin n → ℤ, ∏ i, f (x i)) = (∑' k : ℤ, f k) ^ n := by
  classical
  induction n with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, by simp⟩
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    have he (p : ℤ × (Fin n → ℤ)) :
        (∏ i, f (e p i)) = f p.1 * (∏ i, f (p.2 i)) := by
      rw [Fin.prod_univ_succ]
      rfl
    constructor
    · rw [← e.summable_iff]
      change Summable fun p : ℤ × (Fin n → ℤ) => ‖∏ i, f (e p i)‖
      simpa only [he] using hf.mul_norm ih.1
    · rw [← e.tsum_eq, pow_succ', ← ih.2]
      simpa only [he] using (tsum_mul_tsum_of_summable_norm hf ih.1).symm

theorem gaussian_summable (δ : ℝ) (hδ : 0 < δ) :
    Summable fun k : ℤ => Real.exp (-(δ * (k : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [Int.cast_neg, neg_sq, Int.cast_natCast, and_self]
  have hs : Summable (fun k : ℕ => Real.exp (-δ) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun k => ?_) hs
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk : (k : ℝ) ≤ (k : ℝ)^2 := by
    exact_mod_cast (show k ≤ k^2 by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left hk hδ.le]

private theorem theta_control {a : ℤ → ℝ} (h : Coercive a) :
    (∀ n : ℕ, Summable (fun x : Fin n → ℤ => Real.exp (-toeplitzQ a x))) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ theta a n ∧ theta a n ≤ C ^ n := by
  obtain ⟨δ, hδ, hQ⟩ := h
  let f : ℤ → ℝ := fun z => Real.exp (-(δ * (z : ℝ)^2))
  have hf : Summable f := gaussian_summable δ hδ
  have hf' : Summable fun z => ‖f z‖ := by
    simpa only [f, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hf
  have hdom (n : ℕ) (x : Fin n → ℤ) :
      Real.exp (-toeplitzQ a x) ≤ ∏ i, f (x i) := by
    simp only [f, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (neg_le_neg (hQ n x))
  have hexp (n : ℕ) : Summable (fun x : Fin n → ℤ => Real.exp (-toeplitzQ a x)) :=
    Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (hdom n)
      (product_sums f hf' n).1.of_norm
  refine ⟨hexp, ∑' z, f z, ?_, fun n => ⟨?_, ?_⟩⟩
  · calc
      1 = f 0 := by simp [f]
      _ ≤ ∑' z, f z := hf.le_tsum 0 (fun _ _ => Real.exp_nonneg _)
  · calc
      1 = Real.exp (-toeplitzQ a (0 : Fin n → ℤ)) := by simp [toeplitzQ]
      _ ≤ _ := (hexp n).le_tsum 0 (fun _ _ => Real.exp_nonneg _)
  · exact ((hexp n).tsum_le_tsum (hdom n) (product_sums f hf' n).1.of_norm).trans_eq
      (product_sums f hf' n).2

private def blockEquiv (m n : ℕ) :
    (Fin m → ℤ) × (Fin n → ℤ) ≃ (Fin (m + n) → ℤ) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
  left_inv := by rintro ⟨x, y⟩; simp
  right_inv := by
    intro x
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp

private theorem block_flip (a : ℤ → ℝ) {m n : ℕ} (x : Fin m → ℤ) (y : Fin n → ℤ) :
    toeplitzQ a (Fin.append x y) + toeplitzQ a (Fin.append x (-y)) =
      2 * (toeplitzQ a x + toeplitzQ a y) := by
  simp only [toeplitzQ, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, Int.natCast_add, add_sub_add_left_eq_sub,
    Pi.neg_apply, Int.cast_neg, neg_mul, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

private theorem block_exp_le (a : ℤ → ℝ) {m n : ℕ} (x : Fin m → ℤ) (y : Fin n → ℤ) :
    Real.exp (-toeplitzQ a x) * Real.exp (-toeplitzQ a y) ≤
      (Real.exp (-toeplitzQ a (Fin.append x y)) +
        Real.exp (-toeplitzQ a (Fin.append x (-y)))) / 2 := by
  let b := -(toeplitzQ a x + toeplitzQ a y)
  let d := (toeplitzQ a (Fin.append x (-y)) - toeplitzQ a (Fin.append x y)) / 2
  have hd : 2 ≤ Real.exp d + Real.exp (-d) := by
    linarith [Real.add_one_le_exp d, Real.add_one_le_exp (-d)]
  have hd₁ : b + d = -toeplitzQ a (Fin.append x y) := by
    dsimp [b, d]
    linarith [block_flip a x y]
  have hd₂ : b + (-d) = -toeplitzQ a (Fin.append x (-y)) := by
    dsimp [b, d]
    linarith [block_flip a x y]
  have hmul := mul_le_mul_of_nonneg_left hd (Real.exp_nonneg b)
  rw [mul_add, ← Real.exp_add, ← Real.exp_add, hd₁, hd₂] at hmul
  rw [← Real.exp_add, ← neg_add]
  change Real.exp b ≤ _
  linarith only [hmul]

/-- Averaging over a sign flip cancels the cross terms of the quadratic form. -/
theorem theta_supermul {a : ℤ → ℝ} (h : Coercive a) (m n : ℕ) :
    theta a m * theta a n ≤ theta a (m + n) := by
  let L := Fin m → ℤ
  let R := Fin n → ℤ
  let f : L → ℝ := fun x => Real.exp (-toeplitzQ a x)
  let g : R → ℝ := fun y => Real.exp (-toeplitzQ a y)
  let F : (Fin (m + n) → ℤ) → ℝ := fun x => Real.exp (-toeplitzQ a x)
  let e := blockEquiv m n
  let e' : L × R ≃ (Fin (m + n) → ℤ) :=
    (Equiv.prodCongr (Equiv.refl L) (Equiv.neg R)).trans e
  have hf : Summable f := (theta_control h).1 m
  have hg : Summable g := (theta_control h).1 n
  have hF : Summable F := (theta_control h).1 (m + n)
  have hF₁ : Summable (F ∘ e) := e.summable_iff.mpr hF
  have hF₂ : Summable (F ∘ e') := e'.summable_iff.mpr hF
  have hfg := hf.mul_of_nonneg hg (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have hsum := hfg.tsum_le_tsum (fun p : L × R => block_exp_le a p.1 p.2)
    ((hF₁.add hF₂).div_const 2)
  change (∑' x, f x) * (∑' y, g y) ≤ ∑' x, F x
  rw [hf.tsum_mul_tsum hg hfg]
  refine hsum.trans_eq ?_
  change (∑' p : L × R, ((F ∘ e) p + (F ∘ e') p) / 2) = _
  rw [tsum_div_const, Summable.tsum_add hF₁ hF₂]
  change ((∑' p : L × R, F (e p)) + (∑' p : L × R, F (e' p))) / 2 = _
  rw [e.tsum_eq F, e'.tsum_eq F]
  ring

/-- Fekete's lemma gives a finite logarithmic growth rate by Gaussian domination. -/
theorem theta_log_growth {a : ℤ → ℝ} (h : Coercive a) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => Real.log (theta a n) / n) atTop (𝓝 L) := by
  obtain ⟨C, hC, hB⟩ := (theta_control h).2
  have hP (n : ℕ) : 0 < theta a n := lt_of_lt_of_le zero_lt_one (hB n).1
  let u : ℕ → ℝ := fun n => -Real.log (theta a n)
  have hsub : Subadditive u := by
    intro m n
    have hl := Real.log_le_log (mul_pos (hP m) (hP n)) (theta_supermul h m n)
    rw [Real.log_mul (hP m).ne' (hP n).ne'] at hl
    change -Real.log (theta a (m + n)) ≤ -Real.log (theta a m) + -Real.log (theta a n)
    linarith only [hl]
  have hbelow : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-Real.log C, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst n
      simp [Real.log_nonneg hC]
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hu := Real.log_le_log (hP n) (hB n).2
      rw [Real.log_pow] at hu
      change -Real.log C ≤ -Real.log (theta a n) / (n : ℝ)
      apply (le_div_iff₀ hn').mpr
      nlinarith only [hu]
  exact ⟨-hsub.lim, by simpa only [u, neg_div, neg_neg] using (hsub.tendsto_lim hbelow).neg⟩

private theorem counter_q {n : ℕ} (x : Fin n → ℤ) :
    toeplitzQ counterSymbol x = 2 * (∑ i, (x i : ℝ)^2) + (∑ i, (x i : ℝ))^2 := by
  classical
  have hentry (i j : Fin n) : counterSymbol ((i.val : ℤ) - (j.val : ℤ)) =
      (if i = j then (2 : ℝ) else 0) + 1 := by
    by_cases hij : i = j
    · subst j
      norm_num [counterSymbol]
    · have hv : (i.val : ℤ) ≠ (j.val : ℤ) := by
        exact_mod_cast (fun h => hij (Fin.ext h) : i.val ≠ j.val)
      simp [counterSymbol, hij, sub_ne_zero.mpr hv]
  unfold toeplitzQ
  simp only [hentry, mul_add, add_mul, mul_one]
  have hsq : (∑ i, (x i : ℝ)) ^ 2 = ∑ i, (x i : ℝ) * (∑ j, (x j : ℝ)) := by
    rw [pow_two, Finset.sum_mul]
  rw [hsq]
  have hi (i : Fin n) :
      (∑ j : Fin n, ((x i : ℝ) * (if i = j then 2 else 0) * (x j : ℝ) + (x i : ℝ) * (x j : ℝ))) =
        2 * (x i : ℝ)^2 + (x i : ℝ) * (∑ j, (x j : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j hj hji
      simp [Ne.symm hji]
    · simp
  simp only [hi, Finset.sum_add_distrib, Finset.mul_sum]

theorem counter_coercive : Coercive counterSymbol := by
  refine ⟨2, by norm_num, fun n x => ?_⟩
  rw [counter_q]
  exact le_add_of_nonneg_right (sq_nonneg _)

private noncomputable def g (t : ℝ) : ℝ := Real.exp (-((1 / 4 : ℝ) * t ^ 2))

private theorem g_pos (t : ℝ) : 0 < g t := Real.exp_pos _

private theorem g_integrable : Integrable g volume := by
  unfold g
  simpa only [neg_mul] using (integrable_exp_neg_mul_sq (b := 1/4) (by norm_num))

private theorem g_continuous : Continuous g := by
  unfold g
  fun_prop

private theorem int_g_pos : 0 < ∫ x, g x :=
  integral_exp_pos g_integrable

private theorem gaussian_repr (s : ℝ) :
    (∫ t : ℝ, (g t : ℂ) * Complex.exp ((s * t : ℝ) * I)) =
      (((∫ t, g t) * Real.exp (-s^2) : ℝ) : ℂ) := by
  let B : ℂ := (1 / 4 : ℝ)
  have hB : 0 < B.re := by norm_num [B]
  have rep (z : ℝ) :
      (∫ t : ℝ, (g t : ℂ) * Complex.exp ((z * t : ℝ) * I)) =
        ((Real.pi : ℂ) / B)^((1/2 : ℝ) : ℂ) * Complex.exp (-((z : ℂ)^2)) := by
    have he (t : ℝ) :
        (g t : ℂ) * Complex.exp ((z * t : ℝ) * I) =
          Complex.exp (I * z * t) * Complex.exp (-B * (t : ℂ) ^ 2) := by
      rw [mul_comm, g, Complex.ofReal_exp]
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        unfold B
        push_cast
        norm_num
    simp_rw [he]
    rw [fourierIntegral_gaussian hB]
    have h₄ : (4 : ℂ) * B = 1 := by unfold B; norm_num
    rw [h₄, div_one]
    norm_num
  have h₀ := rep 0
  simp only [zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, integral_complex_ofReal] at h₀
  rw [rep s, ← h₀, Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  rfl

private noncomputable def weight (k : ℤ) : ℝ := Real.exp (-(2 * (k : ℝ)^2))

private theorem weight_pos (k : ℤ) : 0 < weight k := Real.exp_pos _

private theorem sum_weight : Summable weight := gaussian_summable 2 (by norm_num)

private theorem thetaScale_pos : 0 < thetaScale :=
  sum_weight.tsum_pos (fun k => (weight_pos k).le) 0 (weight_pos 0)

private noncomputable def mode (t : ℝ) (k : ℤ) : ℂ :=
  (weight k : ℂ) * Complex.exp (((k : ℝ) * t : ℝ) * I)

private noncomputable def chi (t : ℝ) : ℂ := ∑' k : ℤ, mode t k

private theorem mode_norm (t : ℝ) (k : ℤ) : ‖mode t k‖ = weight k := by
  rw [mode, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (weight_pos k).le]

private theorem chi_continuous : Continuous chi := by
  unfold chi
  refine continuous_tsum (u := weight) (fun k => ?_) sum_weight (fun k t => (mode_norm t k).le)
  unfold mode
  fun_prop

private theorem chi_zero : chi 0 = (thetaScale : ℂ) := by
  simp [chi, mode, thetaScale, weight, Complex.ofReal_tsum]

private theorem chi_real (t : ℝ) : ((chi t).re : ℂ) = chi t := by
  apply Complex.conj_eq_iff_re.mp
  rw [chi, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq (mode t)]
  apply tsum_congr
  intro k
  change conj (mode t k) = mode t (-k)
  have hneg : weight (-k) = weight k := by simp [weight]
  rw [mode, mode, hneg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  push_cast
  simp

private theorem chi_formula (t : ℝ) :
    (chi t).re = ∑' k : ℤ, weight k * Real.cos ((k : ℝ) * t) := by
  have h : Summable fun k => ‖mode t k‖ := by simpa only [mode_norm] using sum_weight
  rw [chi, ← Complex.reCLM_apply, Complex.reCLM.map_tsum h.of_norm]
  simp only [Complex.reCLM_apply, mode, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem chi_abs_le (t : ℝ) : |(chi t).re| ≤ thetaScale := by
  have h : |(chi t).re| = ‖chi t‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, chi_real]
  rw [h, chi]
  have hn : Summable fun k => ‖mode t k‖ := by simpa only [mode_norm] using sum_weight
  simpa only [mode_norm, thetaScale, weight] using norm_tsum_le_tsum_norm hn

private theorem chi_abs_lt (t : ℝ) (ht : |Real.cos t| ≠ 1) : |(chi t).re| < thetaScale := by
  rw [chi_formula]
  have habs (k : ℤ) : |weight k * Real.cos ((k : ℝ) * t)| ≤ weight k := by
    rw [abs_mul, abs_of_nonneg (weight_pos k).le]
    exact mul_le_of_le_one_right (weight_pos k).le (Real.abs_cos_le_one _)
  have h1 : |(weight 1) * Real.cos ((1 : ℤ) * t)| < weight 1 := by
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (weight_pos 1).le]
    exact mul_lt_of_lt_one_right (weight_pos 1) (lt_of_le_of_ne (Real.abs_cos_le_one t) ht)
  have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) habs sum_weight
  have h : |∑' k : ℤ, weight k * Real.cos ((k : ℝ) * t)| ≤
      ∑' k : ℤ, |weight k * Real.cos ((k : ℝ) * t)| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := fun k : ℤ => weight k * Real.cos ((k : ℝ) * t))
        (by simpa only [Real.norm_eq_abs] using hs))
  exact h.trans_lt (hs.tsum_lt_tsum habs h1 sum_weight)

private theorem product_mode {n : ℕ} (x : Fin n → ℤ) (t : ℝ) :
    (∏ i, mode t (x i)) = ((∏ i, weight (x i)) : ℂ) *
      Complex.exp ((((∑ i, (x i : ℝ)) * t : ℝ)) * I) := by
  simp only [mode, Finset.prod_mul_distrib, Complex.exp_sum,
    Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_sum]

private theorem theta_integral (n : ℕ) :
    theta counterSymbol n * (∫ t, g t) =
      ∫ t, g t * (chi t).re ^ n := by
  let F (x : Fin n → ℤ) (t : ℝ) : ℂ := (g t : ℂ) * ∏ i, mode t (x i)
  have hnorm (x : Fin n → ℤ) (t : ℝ) : ‖F x t‖ = g t * ∏ i, weight (x i) := by
    simp [F, norm_prod, mode_norm, abs_of_nonneg (g_pos t).le]
  have hF_cont (x : Fin n → ℤ) : Continuous (F x) := by
    unfold F mode g
    fun_prop
  have hF_int (x : Fin n → ℤ) : Integrable (F x) volume := by
    apply (g_integrable.mul_const (∏ i, weight (x i))).mono' (hF_cont x).aestronglyMeasurable
    exact Eventually.of_forall (fun t => (hnorm x t).le)
  have hweight : Summable fun x : Fin n → ℤ => ∏ i, weight (x i) := by
    have h := (product_sums weight
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (weight_pos _).le] using sum_weight) n).1
    exact h.of_norm
  have hnorm_s : Summable fun x : Fin n → ℤ => ∫ t, ‖F x t‖ := by
    simp_rw [hnorm, integral_mul_const]
    exact hweight.mul_left _
  have hleft (x : Fin n → ℤ) :
      (∫ t, F x t) = ((Real.exp (-toeplitzQ counterSymbol x) * (∫ t, g t) : ℝ) : ℂ) := by
    have hmul (t : ℝ) : F x t = ((∏ i, weight (x i)) : ℂ) *
        ((g t : ℂ) * Complex.exp (((∑ i, (x i : ℝ)) * t : ℝ) * I)) := by
      dsimp only [F]
      rw [product_mode]
      ring
    simp_rw [hmul]
    rw [integral_const_mul, gaussian_repr, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
    congr 1
    rw [counter_q, neg_add, Real.exp_add, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    simp only [weight]
    ring
  have hright (t : ℝ) :
      (∑' x : Fin n → ℤ, F x t) = ((g t * (chi t).re ^ n : ℝ) : ℂ) := by
    unfold F
    have h := product_sums (mode t) (by simpa only [mode_norm] using sum_weight) n
    rw [h.1.of_norm.tsum_mul_left, h.2, ← chi, ← chi_real, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
  have h := integral_tsum_of_summable_integral_norm hF_int hnorm_s
  simp_rw [hleft, hright] at h
  rw [← Complex.ofReal_tsum, integral_complex_ofReal, tsum_mul_right] at h
  exact Complex.ofReal_injective h

private theorem normalized_theta_integral (R : ℝ) (n : ℕ) :
    theta counterSymbol n / R ^ n =
      (∫ t, g t * ((chi t).re / R) ^ n) / ∫ t, g t := by
  have h : (∫ t, g t * ((chi t).re / R) ^ n) =
      (∫ t, g t * (chi t).re ^ n) / R ^ n := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [div_pow, mul_div_assoc]
  rw [h, ← theta_integral]
  field_simp [int_g_pos.ne']

private theorem normalized_integrable (R : ℝ) (hR : 0 < R) (n : ℕ) :
    Integrable (fun t => g t * ((chi t).re / R) ^ n) volume := by
  have hcont : Continuous fun t => g t * ((chi t).re / R) ^ n :=
    g_continuous.mul (((Complex.continuous_re.comp chi_continuous).div_const _).pow _)
  apply (g_integrable.mul_const ((thetaScale / R) ^ n)).mono' hcont.aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g_pos t).le, abs_pow, abs_div, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hR.le)
      (div_le_div_of_nonneg_right (chi_abs_le _) hR.le) n) (g_pos t).le

theorem counter_supercritical (R : ℝ) (hR : thetaScale ≤ R) :
    Tendsto (fun n => theta counterSymbol n / R ^ n) atTop (𝓝 0) := by
  have Rpos := thetaScale_pos.trans_le hR
  let F (n : ℕ) (t : ℝ) := g t * ((chi t).re / R) ^ n
  have hlim : Tendsto (fun n => ∫ t, F n t) atTop (𝓝 0) := by
    have null : ∀ᵐ t : ℝ ∂volume, |Real.cos t| ≠ 1 := by
      refine ((countable_range (fun k : ℤ => (k : ℝ) * Real.pi)).ae_notMem volume).mono
        (fun t ht hcos => ?_)
      exact ht (Real.abs_cos_eq_one_iff.mp hcos)
    have h := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => 0)
      g (fun n => (normalized_integrable R Rpos n).aestronglyMeasurable) g_integrable
      (fun n => Eventually.of_forall fun t => ?_) (null.mono fun t ht => ?_)
    · simpa using h
    · dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g_pos t).le, abs_pow,
        abs_div, abs_of_pos Rpos]
      exact mul_le_of_le_one_right (g_pos t).le
        (pow_le_one₀ (div_nonneg (abs_nonneg _) Rpos.le)
          ((div_le_one Rpos).mpr ((chi_abs_le t).trans hR)))
    · have habs : |(chi t).re / R| < 1 := by
        rw [abs_div, abs_of_pos Rpos, div_lt_one Rpos]
        exact (chi_abs_lt t ht).trans_le hR
      simpa [F] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul (g t)
  simp_rw [normalized_theta_integral R]
  simpa only [zero_div] using hlim.div_const (∫ t, g t)

theorem counter_subcritical (R : ℝ) (hR : 0 < R) (hK : R < thetaScale) :
    Tendsto (fun n => theta counterSymbol (2*n) / R ^ (2*n)) atTop atTop := by
  obtain ⟨Q, hRQ, hQK⟩ := exists_between hK
  have Qpos := hR.trans hRQ
  let U := {t : ℝ | Q < (chi t).re}
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp chi_continuous)
  have hUnonempty : U.Nonempty := ⟨0, by simpa [U, chi_zero] using hQK⟩
  have hu : 0 < ∫ t in U, g t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (fun t => (g_pos t).le)) g_integrable.integrableOn).mpr
    have hsupp : Function.support g = univ := eq_univ_of_forall fun t => (g_pos t).ne'
    rw [hsupp, univ_inter]
    exact hU.measure_pos volume hUnonempty
  have bound (n : ℕ) : ((∫ t in U, g t) / ∫ t, g t) * ((Q / R)^2)^n ≤
      theta counterSymbol (2*n) / R^(2*n) := by
    have hs : (Q / R) ^ (2*n) * (∫ t in U, g t) ≤
        ∫ t, g t * ((chi t).re / R) ^ (2*n) := by
      rw [← integral_const_mul]
      apply le_trans (setIntegral_mono_on
        (g_integrable.const_mul _).integrableOn
        (normalized_integrable R hR (2*n)).integrableOn hU.measurableSet ?_)
      · exact setIntegral_le_integral (normalized_integrable R hR (2*n))
          (Eventually.of_forall fun t => mul_nonneg (g_pos t).le
            (by rw [pow_mul]; positivity))
      · intro t ht
        rw [mul_comm]
        gcongr
        · exact (g_pos t).le
        · exact le_of_lt ht
    rw [normalized_theta_integral, ← pow_mul, mul_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs int_g_pos.le
  have hratio : 1 < (Q / R)^2 := by
    have h1 := (one_lt_div hR).mpr hRQ
    nlinarith
  exact tendsto_atTop_mono bound
    ((tendsto_pow_atTop_atTop_of_one_lt hratio).const_mul_atTop (div_pos hu int_g_pos))

theorem counter_no_positive_finite_limit :
    ¬ ∃ R > (0 : ℝ), ∃ L > (0 : ℝ),
      Tendsto (fun n => theta counterSymbol n / R ^ n) atTop (𝓝 L) := by
  rintro ⟨R, hR, L, hL, hlim⟩
  rcases le_or_gt thetaScale R with h | h
  · exact hL.ne' (tendsto_nhds_unique hlim (counter_supercritical R h))
  · have heven : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
    exact not_tendsto_atTop_of_tendsto_nhds (hlim.comp heven) (counter_subcritical R hR h)

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable def evalLaurent (n : ℕ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] C(UnitAddTorus (Fin n), ℂ) :=
  AddMonoidAlgebra.lift ℂ _ _ {
    toFun := fun k => mFourier k.toAdd
    map_one' := mFourier_zero
    map_mul' := fun a b => by
      apply ContinuousMap.ext
      intro x
      change mFourier (a.toAdd + b.toAdd) x = mFourier a.toAdd x * mFourier b.toAdd x
      exact mFourier_add }

private theorem evalLaurent_single {n : ℕ} (k : Fin n → ℤ) (a : ℂ) (t : UnitAddTorus (Fin n)) :
    evalLaurent n (AddMonoidAlgebra.single k a) t = a * mFourier k t := by
  rw [evalLaurent, AddMonoidAlgebra.lift_single]
  rfl

private theorem integral_character {n : ℕ} (k : Fin n → ℤ) :
    (∫ t, mFourier k t) = if k = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin n))) 0 k
  rw [mFourierLp, mFourierLp, ContinuousMap.inner_toLp, mFourier_zero] at h
  simpa [eq_comm] using h

private theorem integral_laurent {n : ℕ} (p : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    (∫ t, evalLaurent n p t) = p.coeff 0 := by
  classical
  have h := AddMonoidAlgebra.lift_unique (evalLaurent n) p
  rw [h]
  simp only [Finsupp.sum, ContinuousMap.sum_apply]
  rw [integral_finsetSum]
  · have H (k : Fin n → ℤ) : (∫ t, (p.coeff k • evalLaurent n (.single k 1)) t) =
        if k = 0 then p.coeff k else 0 := by
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, evalLaurent_single, one_mul, smul_eq_mul]
      rw [integral_const_mul, integral_character]
      split_ifs <;> simp
    simp only [H]
    by_cases hz : 0 ∈ p.coeff.support
    · rw [Finset.sum_eq_single_of_mem _ hz (by aesop), if_pos rfl]
    · rw [Finsupp.notMem_support_iff.mp hz]
      exact Finset.sum_eq_zero fun i hi => if_neg (by aesop)
  · intro i hi
    exact Continuous.integrable_of_hasCompactSupport (ContinuousMap.continuous _)
      (HasCompactSupport.of_compactSpace _)

private theorem eval_circlePolynomial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ)
    (t : UnitAddTorus (Fin n)) :
    evalLaurent n (circlePolynomial M y) t = circleExponent M y (fun i => fourier 1 (t i)) := by
  classical
  rw [circlePolynomial, circleExponent]
  simp only [map_add, map_neg, map_sum, ContinuousMap.add_apply, ContinuousMap.sum_apply,
    ContinuousMap.neg_apply, evalLaurent_single, mFourier_add, mFourier_neg, mFourier_single]
  have real_sum (z : ℂ) : z + conj z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
      ring
    · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im, add_neg_cancel]
  have he := real_sum (∑ i, fourier 1 (t i) * y i)
  rw [← he, map_sum, ← add_assoc]
  congr 1
  · congr 1
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, mul_comm]

private theorem anglePullback {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    (∫ t, f t) = (((2 * Real.pi : ℝ) ^ n : ℝ) : ℂ)⁻¹ *
      (∫ x in circleBox n, f (fun i => ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle))) := by
  let R : ℝ := 2 * Real.pi
  have hR : 0 < R := by unfold R; positivity
  let S : Set (Fin n → ℝ) := univ.pi (fun _ => Ioc 0 1)
  let F : (Fin n → ℝ) → ℂ := fun x => f (fun i => ((x i / R : ℝ) : UnitAddCircle))
  have hST : R • S = circleBox n := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    change (∀ i ∈ (univ : Set (Fin n)), R⁻¹ * x i ∈ Ioc (0 : ℝ) 1) ↔
      ∀ i ∈ (univ : Set (Fin n)), x i ∈ Ioc (0 : ℝ) R
    simp_rw [← div_eq_inv_mul, mem_Ioc, div_pos_iff_of_pos_right hR, div_le_iff₀ hR, one_mul]
  have hF (x : Fin n → ℝ) : F (R • x) = f (fun i => (x i : UnitAddCircle)) := by
    unfold F
    congr 1
    funext i
    congr 1
    change (R * x i) / R = x i
    field_simp [hR.ne']
  have hchange := Measure.setIntegral_comp_smul_of_pos
    (volume : Measure (Fin n → ℝ)) F S hR
  rw [hST, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Complex.real_smul] at hchange
  rw [UnitAddTorus.integral_preimage f 0]
  simp_rw [hF] at hchange
  have hS : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} = S := by
    ext x
    simp [S]
  simp only [Pi.zero_apply, zero_add]
  rw [hS]
  simpa only [Complex.ofReal_inv] using hchange

theorem circle_formula {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    Summable (fun r => ‖circleTerm M y r‖) ∧
    (∫ x in circleBox n, Complex.exp
      (circleExponent M y (fun i => Complex.exp ((x i : ℂ) * I)))) =
      (((2 * Real.pi) ^ n : ℝ) : ℂ) * ∑' r, circleTerm M y r := by
  classical
  let P := circlePolynomial M y
  let f := evalLaurent n P
  let F (r : ℕ) (t : UnitAddTorus (Fin n)) := f t ^ r / (r.factorial : ℂ)
  have hf (r : ℕ) : Continuous (F r) := (f.continuous.pow _).div_const _
  have hn (r : ℕ) (t : UnitAddTorus (Fin n)) : ‖F r t‖ ≤ ‖f‖ ^ r / (r.factorial : ℝ) := by
    simp only [F, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm t) _)
      (by positivity)
  have hs : Summable (fun r : ℕ => ‖f‖ ^ r / (r.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp ‖f‖).summable
  have hi (r : ℕ) : Integrable (F r) volume :=
    (hf r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hns (r : ℕ) : (∫ t, ‖F r t‖) ≤ ‖f‖ ^ r / (r.factorial : ℝ) := by
    have h := integral_mono_of_nonneg (Eventually.of_forall (fun t => norm_nonneg (F r t)))
      (integrable_const (μ := (volume : Measure (UnitAddTorus (Fin n))))
        (‖f‖ ^ r / (r.factorial : ℝ))) (Eventually.of_forall (hn r))
    simpa using h
  have unit (r : ℕ) : (∫ t, F r t) = circleTerm M y r := by
    have hfun (t : UnitAddTorus (Fin n)) : F r t =
        (evalLaurent n (P ^ r) t) * ((r.factorial : ℂ)⁻¹) := by
      simp [F, f, div_eq_mul_inv]
    simp_rw [hfun]
    rw [integral_mul_const, integral_laurent]
    simp [circleTerm, P, div_eq_mul_inv]
  have hterm : Summable (fun r : ℕ => ∫ t, ‖F r t‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hns hs
  have hsum : ∑' r, circleTerm M y r = ∫ t, Complex.exp (f t) := by
    rw [← funext unit, integral_tsum_of_summable_integral_norm hi hterm]
    apply integral_congr_ae
    filter_upwards [] with t
    simpa [F, Complex.exp_eq_exp_ℂ] using (NormedSpace.expSeries_div_hasSum_exp (f t)).tsum_eq
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hterm, ?_⟩
  · rw [← unit]
    exact norm_integral_le_integral_norm _
  · rw [hsum, anglePullback (n := n) (fun t => Complex.exp (f t))]
    have hR : (((2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    rw [← mul_assoc, mul_inv_cancel₀ hR, one_mul]
    apply setIntegral_congr_fun (by exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))
    intro x hx
    simp only [f, P, eval_circlePolynomial]
    congr 1
    congr 1
    funext i
    rw [fourier_coe_apply]
    congr 1
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp

end OMA.S_mo_234646

open OMA.S_mo_234646 in
theorem OMA.solution : type_of% @OMA.S_mo_234646.main := by
  exact ⟨fun _ h => theta_log_growth h, counter_coercive, counter_supercritical,
    counter_subcritical, counter_no_positive_finite_limit, fun _ M y => circle_formula M y⟩

