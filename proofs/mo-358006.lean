import OMAStatements.S_mo_358006
import Mathlib

open OMA.S_mo_358006 MeasureTheory

lemma vm_term (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n
      = (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ)^(-s) := by
  rcases eq_or_ne n 0 with h | h
  · subst h; simp
  · rw [LSeries.term_of_ne_zero h, Complex.cpow_neg, div_eq_mul_inv]

lemma vm_summable (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ)^(-s)) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  exact Summable.congr h (fun n => vm_term s n)

lemma vm_tsum (s : ℂ) (hs : 1 < s.re) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ)^(-s) = -zetaLogDeriv s := by
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  unfold LSeries at h
  rw [tsum_congr (fun n => vm_term s n)] at h
  rw [h, zetaLogDeriv, neg_div]

lemma vm_real (p : ℝ) (hp : 1 < p) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ)^(-p)) := by
  have h := (vm_summable (p : ℂ) (by simpa using hp)).norm
  refine h.congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp

lemma below (k x a : ℝ) (hx : 1 < x) (hxa : x < a) (h2 : 2 ≤ a + a^k) :
    x + x^k < a + a^k := by
  rcases le_or_gt 0 k with hk | hk
  · have : x^k ≤ a^k := Real.rpow_le_rpow (by linarith) hxa.le hk
    linarith
  · have ha : 1 < a := hx.trans hxa
    have ha0 : 0 < a := by linarith
    have hx0 : 0 < x := by linarith
    have ha1 : 0 < a - 1 := by linarith
    obtain ⟨t, ht⟩ : ∃ t, t = (x - 1) / (a - 1) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) ha1
    have ht1 : t < 1 := by rw [ht, div_lt_one ha1]; linarith
    have hxt : (1 - t) * 1 + t * a = x := by
      have : t * (a - 1) = x - 1 := by rw [ht]; field_simp
      linear_combination this
    have hlog : t * Real.log a ≤ Real.log x := by
      have h := strictConcaveOn_log_Ioi.concaveOn.2
        (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by simp)
        (show a ∈ Set.Ioi (0 : ℝ) from ha0)
        (show (0 : ℝ) ≤ 1 - t by linarith) ht0.le
        (show (1 - t) + t = 1 by ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
      rwa [hxt] at h
    have hne : (0 : ℝ) ≠ k * Real.log a :=
      (ne_of_lt (mul_neg_of_neg_of_pos hk (Real.log_pos ha))).symm
    have hexp := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (k * Real.log a)) hne
      (show (0 : ℝ) < 1 - t by linarith) ht0
      (show (1 - t) + t = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hexp
    have h1 : x^k ≤ Real.exp (t * (k * Real.log a)) := by
      rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp]
      have := mul_le_mul_of_nonpos_left hlog hk.le
      nlinarith
    have h3 : a^k = Real.exp (k * Real.log a) := by
      rw [Real.rpow_def_of_pos ha0, mul_comm]
    rw [← h3] at hexp
    have h4 : x^k < (1 - t) + t * a^k := lt_of_le_of_lt h1 hexp
    have h5 : (1 - t) * 2 ≤ (1 - t) * (a + a^k) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith

lemma root (k : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : ℝ, 1 ≤ a ∧ a + a^k = n ∧ ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a ≤ x) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcont : ContinuousOn (fun x : ℝ => x + x^k) (Set.Icc 1 (n : ℝ)) :=
    continuousOn_id.add (continuousOn_id.rpow_const (fun x hx => Or.inl (by
      have := hx.1
      simp only [id]
      intro h
      linarith)))
  let S : Set ℝ := Set.Icc 1 (n : ℝ) ∩ (fun x : ℝ => x + x^k) ⁻¹' Set.Iic (n : ℝ)
  have hScl : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := by
    refine ⟨1, ⟨le_refl _, by linarith⟩, ?_⟩
    simp only [Set.mem_preimage, Set.mem_Iic, Real.one_rpow]
    linarith
  have hSbd : BddAbove S := ⟨n, fun x hx => hx.1.2⟩
  have hmem : sSup S ∈ S := hScl.csSup_mem hSne hSbd
  obtain ⟨a, ha⟩ : ∃ a, a = sSup S := ⟨_, rfl⟩
  rw [← ha] at hmem
  have ha1 : 1 ≤ a := hmem.1.1
  have han : a ≤ n := hmem.1.2
  have hale : a + a^k ≤ n := hmem.2
  have habove : ∀ x, a < x → (n : ℝ) < x + x^k := by
    intro x hx
    by_contra hc
    have hc' : x + x^k ≤ n := le_of_not_gt hc
    have hx0 : 0 < x := by linarith
    have hpos : 0 < x^k := Real.rpow_pos_of_pos hx0 k
    have hxS : x ∈ S := ⟨⟨by linarith, by linarith⟩, hc'⟩
    have := le_csSup hSbd hxS
    linarith
  have heq : a + a^k = n := by
    have hnpos : 0 < (n : ℝ)^k := Real.rpow_pos_of_pos (by linarith) k
    have hsub : Set.Icc a (n : ℝ) ⊆ Set.Icc 1 (n : ℝ) := Set.Icc_subset_Icc ha1 le_rfl
    have hiv := intermediate_value_Icc han (hcont.mono hsub)
    have hm : (n : ℝ) ∈ Set.Icc (a + a^k) ((n : ℝ) + (n : ℝ)^k) := ⟨hale, by linarith⟩
    obtain ⟨c, hc, hcn⟩ := hiv hm
    have hcn' : c + c^k = n := hcn
    have hcS : c ∈ S := ⟨hsub hc, le_of_eq hcn'⟩
    have h1 := le_csSup hSbd hcS
    rw [← ha] at h1
    have : c = a := le_antisymm h1 hc.1
    rw [← this]; exact hcn'
  refine ⟨a, ha1, heq, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc
    have hc' : x < a := lt_of_not_ge hc
    have := below k x a hx hc' (by rw [heq]; exact hn2)
    linarith
  · rcases eq_or_lt_of_le h with h | h
    · rw [← h, heq]
    · exact (habove x h).le

lemma part1 (k : ℝ) (s : ℂ) (hs : max 1 k < s.re) :
    ∃ a : ℕ → ℝ,
      (∀ n, 1 ≤ a n) ∧
      (∀ n : ℕ, 2 ≤ n → a n + (a n)^k = n ∧
        ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a n ≤ x)) ∧
      Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) ∧
      F s k = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s) := by
  have hex : ∀ n : ℕ, ∃ a : ℝ, 1 ≤ a ∧ (2 ≤ n → a + a^k = n ∧
      ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a ≤ x)) := by
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨a, h1, h2, h3⟩ := root k n hn
      exact ⟨a, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨1, le_rfl, fun h => absurd h hn⟩
  choose a ha1 ha2 using hex
  have hσ1 : 1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hσ0 : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hσ0; simp at hσ0
  have hΛ : ∀ n, 0 ≤ ArithmeticFunction.vonMangoldt n :=
    fun n => ArithmeticFunction.vonMangoldt_nonneg
  have hsmall : ∀ n : ℕ, ¬ 2 ≤ n → ArithmeticFunction.vonMangoldt n = 0 := by
    intro n hn
    have : n = 0 ∨ n = 1 := by omega
    rcases this with h | h <;> subst h <;> simp
  have hapos : ∀ n, 0 < a n := fun n => lt_of_lt_of_le one_pos (ha1 n)
  have hsumR : Summable (fun n => ArithmeticFunction.vonMangoldt n * (a n)^(-s.re)) := by
    obtain ⟨m, hm⟩ : ∃ m, m = max 1 k := ⟨_, rfl⟩
    have hm1 : 1 ≤ m := by rw [hm]; exact le_max_left _ _
    have hmk : k ≤ m := by rw [hm]; exact le_max_right _ _
    have hm0 : 0 < m := by linarith
    obtain ⟨p, hp⟩ : ∃ p, p = s.re / m := ⟨_, rfl⟩
    have hp1 : 1 < p := by
      rw [hp, one_lt_div hm0, hm]; exact hs
    have hmp : m * p = s.re := by rw [hp]; field_simp
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hΛ n) (Real.rpow_nonneg (hapos n).le _)) (fun n => ?_)
      ((vm_real p hp1).mul_left ((2 : ℝ)^p))
    by_cases hn : 2 ≤ n
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have h1 : a n ≤ (a n)^m := by
        have := Real.rpow_le_rpow_of_exponent_le (ha1 n) hm1
        rwa [Real.rpow_one] at this
      have h2 : (a n)^k ≤ (a n)^m := Real.rpow_le_rpow_of_exponent_le (ha1 n) hmk
      have h3 : (n : ℝ) / 2 ≤ (a n)^m := by
        have := (ha2 n hn).1
        linarith
      have h4 : ((n : ℝ) / 2)^p ≤ (a n)^(s.re) := by
        have := Real.rpow_le_rpow (by positivity) h3 (show 0 ≤ p by linarith)
        rwa [← Real.rpow_mul (hapos n).le, hmp] at this
      have h5 : (a n)^(-s.re) ≤ (2 : ℝ)^p * (n : ℝ)^(-p) := by
        rw [Real.rpow_neg (hapos n).le]
        have h6 : 0 < ((n : ℝ) / 2)^p := Real.rpow_pos_of_pos (by positivity) _
        refine (inv_anti₀ h6 h4).trans (le_of_eq ?_)
        rw [Real.div_rpow hn0.le (by norm_num), Real.rpow_neg hn0.le, inv_div, div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_left h5 (hΛ n)
      linarith
    · rw [hsmall n hn]; simp
  have hnorm : ∀ n, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)‖
      = ArithmeticFunction.vonMangoldt n * (a n)^(-s.re) := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hΛ n),
      Complex.norm_cpow_eq_rpow_re_of_pos (hapos n), Complex.neg_re]
  have hsumC : Summable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) :=
    Summable.of_norm (hsumR.congr (fun n => (hnorm n).symm))
  refine ⟨a, ha1, ha2, hsumC, ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ → ℂ, G = fun n => Set.indicator (Set.Ioi (a n))
      (fun x : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ)^(-s-1)) := ⟨_, rfl⟩
  have hre : (-s-1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
  have hint : ∀ n, Integrable (G n) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    intro n
    rw [hG]
    refine Integrable.indicator ?_ measurableSet_Ioi
    exact (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have hset : ∀ n, Set.Ioi (1 : ℝ) ∩ Set.Ioi (a n) = Set.Ioi (a n) := by
    intro n
    exact Set.inter_eq_right.2 (Set.Ioi_subset_Ioi (ha1 n))
  have hval : ∀ n, ∫ x in Set.Ioi (1 : ℝ), G n x
      = (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s) / s := by
    intro n
    simp only [hG]
    rw [setIntegral_indicator measurableSet_Ioi, hset n, integral_const_mul,
      integral_Ioi_cpow_of_lt hre (hapos n), show -s - 1 + 1 = -s by ring, neg_div_neg_eq,
      mul_div_assoc]
  have hnval : ∀ n, ∫ x in Set.Ioi (1 : ℝ), ‖G n x‖
      = ArithmeticFunction.vonMangoldt n * (a n)^(-s.re) / s.re := by
    intro n
    have h1 : (fun x => ‖G n x‖) = Set.indicator (Set.Ioi (a n)) (fun x : ℝ =>
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ)^(-s-1)‖) := by
      funext x
      simp only [hG]
      exact norm_indicator_eq_indicator_norm _ _
    rw [h1, setIntegral_indicator measurableSet_Ioi, hset n]
    have h2 : ∫ x in Set.Ioi (a n), ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ)^(-s-1)‖
        = ∫ x in Set.Ioi (a n), ArithmeticFunction.vonMangoldt n * x^(-s.re-1) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      have hx0 : 0 < x := (hapos n).trans hx
      show ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ)^(-s-1)‖
        = ArithmeticFunction.vonMangoldt n * x^(-s.re-1)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hΛ n),
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.neg_re, Complex.one_re]
    rw [h2, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (hapos n),
      show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq, mul_div_assoc]
  have hswap := integral_tsum_of_summable_integral_norm hint
    ((hsumR.div_const s.re).congr (fun n => (hnval n).symm))
  have hae : ∀ᵐ x : ℝ, ∀ n, x ≠ a n := ae_all_iff.2 (fun n => Measure.ae_ne volume (a n))
  have hcongr : ∫ x in Set.Ioi (1 : ℝ), (psi (x + x^k) : ℂ) * (x : ℂ)^(-s-1)
      = ∫ x in Set.Ioi (1 : ℝ), ∑' n, G n x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hae] with x hx hne
    have hx1 : 1 < x := hx
    have hy : 0 ≤ x + x^k := by
      have := Real.rpow_pos_of_pos (show 0 < x by linarith) k
      linarith
    have hiff : ∀ n : ℕ, 2 ≤ n → (n ∈ Finset.range (Nat.floor (x + x^k) + 1) ↔ a n < x) := by
      intro n hn
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hy, (ha2 n hn).2 x hx1]
      exact ⟨fun h => lt_of_le_of_ne h (Ne.symm (hne n)), le_of_lt⟩
    have h1 : ∑' n, G n x = ∑ n ∈ Finset.range (Nat.floor (x + x^k) + 1), G n x := by
      refine tsum_eq_sum (fun n hn => ?_)
      simp only [hG]
      by_cases h2 : 2 ≤ n
      · rw [Set.indicator_of_notMem]
        exact fun h => hn ((hiff n h2).2 h)
      · simp [hsmall n h2]
    rw [h1, psi, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [hG]
    by_cases h2 : 2 ≤ n
    · have h3 : x ∈ Set.Ioi (a n) := (hiff n h2).1 hn
      rw [Set.indicator_of_mem h3]
    · simp [hsmall n h2]
  rw [F, hcongr, ← hswap, tsum_congr hval, tsum_div_const, mul_div_cancel₀ _ hs0]

lemma binom (s z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun m => binomialWeight s m * z^m) ((1 - z)^(-s)) := by
  have hmem : (-z) ∈ Metric.eball (0 : ℂ) 1 := by
    show edist (-z) 0 < 1
    rw [edist_dist, ENNReal.ofReal_lt_one]
    simpa using hz
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum hmem
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, zero_add,
    smul_eq_mul, ← sub_eq_add_neg] at h
  have key : ∀ m : ℕ, (descPochhammer ℤ m).smeval (-s)
      = (-1)^m * ∏ j ∈ Finset.range m, (s + j) := by
    intro m
    induction m with
    | zero => simp [descPochhammer_zero, Polynomial.smeval_one]
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ, pow_succ]
      simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
      ring
  have hval : (1 - z)^(-s) = (1 + (0 - z))^(-s) := by
    congr 1
    ring
  rw [hval]
  refine h.congr_fun (fun m => ?_)
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-s) m
  rw [key, nsmul_eq_mul] at h1
  have hf : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h2 : Ring.choose (-s) m = (-1)^m * (∏ j ∈ Finset.range m, (s + j)) / (Nat.factorial m : ℂ) := by
    rw [h1]; field_simp
  have h3 : ((-1 : ℂ)^m) * (-1)^m = 1 := by
    rw [← mul_pow]; simp
  rw [h2, neg_pow z, binomialWeight]
  linear_combination (-((∏ j ∈ Finset.range m, (s + j)) / (Nat.factorial m : ℂ) * z^m)) * h3

lemma zero_case (s : ℂ) (hs : 1 < s.re) (a : ℕ → ℝ) (ha : ∀ n : ℕ, 2 ≤ n → a n = (n : ℝ) - 1) :
    Summable (fun m : ℕ => binomialWeight s m * zetaLogDeriv (s + m)) ∧
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)
      = -(∑' m : ℕ, binomialWeight s m * zetaLogDeriv (s + m)) := by
  have hΛ : ∀ n, 0 ≤ ArithmeticFunction.vonMangoldt n :=
    fun n => ArithmeticFunction.vonMangoldt_nonneg
  have hsmall : ∀ n : ℕ, ¬ 2 ≤ n → ArithmeticFunction.vonMangoldt n = 0 := by
    intro n hn
    have : n = 0 ∨ n = 1 := by omega
    rcases this with h | h <;> subst h <;> simp
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, W = fun m =>
      (∏ j ∈ Finset.range m, (‖s‖ + j)) / (Nat.factorial m : ℝ) := ⟨_, rfl⟩
  have hW0 : ∀ m, 0 ≤ W m := by
    intro m
    rw [hW]
    exact div_nonneg (Finset.prod_nonneg (fun j _ => by positivity)) (by positivity)
  have hWs : Summable (fun m => W m * (1/2 : ℝ)^m) := by
    have h := (binom (‖s‖ : ℂ) (1/2) (by norm_num)).summable
    rw [← Complex.summable_ofReal]
    refine h.congr (fun m => ?_)
    simp only [hW, binomialWeight]
    push_cast
    ring
  have hWb : ∀ m, ‖binomialWeight s m‖ ≤ W m := by
    intro m
    simp only [hW, binomialWeight]
    rw [norm_div, norm_prod, Complex.norm_natCast]
    gcongr with j hj
    exact (norm_add_le _ _).trans (by rw [Complex.norm_natCast])
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → ℂ, G = fun m n => binomialWeight s m *
      ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ)^(-(s + m))) := ⟨_, rfl⟩
  have hGs : Summable (Function.uncurry G) := by
    have hprod := Summable.mul_of_nonneg hWs (vm_real s.re hs)
      (fun m => mul_nonneg (hW0 m) (by positivity))
      (fun n => mul_nonneg (hΛ n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    refine Summable.of_norm_bounded hprod (fun p => ?_)
    obtain ⟨m, n⟩ := p
    simp only [Function.uncurry, hG]
    by_cases hn : 2 ≤ n
    · have hn0 : 0 < n := by omega
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hΛ n),
        Complex.norm_natCast_cpow_of_pos hn0]
      have h1 : (n : ℝ)^((-(s + m)).re) = (n : ℝ)^(-s.re) * ((n : ℝ)⁻¹)^m := by
        rw [Complex.neg_re, Complex.add_re, Complex.natCast_re, neg_add,
          Real.rpow_add hnR, Real.rpow_neg hnR.le (m : ℝ), Real.rpow_natCast, inv_pow]
      have h2 : ((n : ℝ)⁻¹)^m ≤ (1/2 : ℝ)^m := by
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [one_div]
        exact inv_anti₀ (by norm_num) hn2
      rw [h1]
      have h3 : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ)^(-s.re) :=
        mul_nonneg (hΛ n) (Real.rpow_nonneg hnR.le _)
      calc ‖binomialWeight s m‖ * (ArithmeticFunction.vonMangoldt n *
              ((n : ℝ)^(-s.re) * ((n : ℝ)⁻¹)^m))
          = (‖binomialWeight s m‖ * ((n : ℝ)⁻¹)^m) *
              (ArithmeticFunction.vonMangoldt n * (n : ℝ)^(-s.re)) := by ring
        _ ≤ (W m * (1/2 : ℝ)^m) * (ArithmeticFunction.vonMangoldt n * (n : ℝ)^(-s.re)) := by
          refine mul_le_mul_of_nonneg_right ?_ h3
          exact mul_le_mul (hWb m) h2 (by positivity) (hW0 m)
    · rw [hsmall n hn]
      simp
  have hm : ∀ m : ℕ, ∑' n, G m n = -(binomialWeight s m * zetaLogDeriv (s + m)) := by
    intro m
    have hre : 1 < (s + m).re := by
      rw [Complex.add_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    simp only [hG]
    rw [tsum_mul_left, vm_tsum _ hre, mul_neg]
  have hn : ∀ n : ℕ, ∑' m, G m n
      = (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s) := by
    intro n
    by_cases h2 : 2 ≤ n
    · have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hinv : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hz : ‖(n : ℂ)⁻¹‖ < 1 := by
        rw [norm_inv, Complex.norm_natCast]; exact hinv
      have h := (binom s _ hz).mul_left
        ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ)^(-s))
      have h' : HasSum (fun m => G m n) ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ)^(-s)
          * (1 - (n : ℂ)⁻¹)^(-s)) := by
        refine h.congr_fun (fun m => ?_)
        simp only [hG]
        rw [neg_add, Complex.cpow_add _ _ hnC, Complex.cpow_neg (n : ℂ) (m : ℂ),
          Complex.cpow_natCast, inv_pow]
        ring
      rw [h'.tsum_eq, mul_assoc]
      congr 1
      have h3 := Complex.mul_cpow_ofReal_nonneg (a := (n : ℝ)) (b := 1 - (n : ℝ)⁻¹)
        hnR.le (by linarith) (-s)
      push_cast at h3
      rw [← h3, ha n h2]
      congr 1
      push_cast
      field_simp
    · simp [hG, hsmall n h2]
  have hrow : Summable (fun m => ∑' n, G m n) := hGs.prod
  have h1 : Summable (fun m : ℕ => binomialWeight s m * zetaLogDeriv (s + m)) :=
    hrow.neg.congr (fun m => by rw [hm m, neg_neg])
  refine ⟨h1, ?_⟩
  rw [← tsum_congr hn, hGs.tsum_comm, tsum_congr hm, tsum_neg]

theorem OMA.solution : type_of% @OMA.S_mo_358006.main := by
  refine ⟨fun k s hs => part1 k s hs, ?_, ?_⟩
  · intro k s hk hs
    have hσ1 : 1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hσk : k < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have hs' : max 1 k⁻¹ < (s / (k : ℂ)).re := by
      rw [Complex.div_ofReal_re, max_lt_iff]
      constructor
      · rwa [one_lt_div hk]
      · rw [inv_eq_one_div]
        exact div_lt_div_of_pos_right hσ1 hk
    obtain ⟨a, ha1, ha2, _, haF⟩ := part1 k s hs
    obtain ⟨b, hb1, hb2, _, hbF⟩ := part1 k⁻¹ (s / k) hs'
    rw [haF, hbF]
    refine tsum_congr (fun n => ?_)
    by_cases hn : 2 ≤ n
    · have ha0 : 0 ≤ a n := le_trans zero_le_one (ha1 n)
      have hb0 : 0 ≤ b n := le_trans zero_le_one (hb1 n)
      have hc0 : 0 ≤ (a n)^k := Real.rpow_nonneg ha0 k
      have e1 := (ha2 n hn).1
      have e2 := (hb2 n hn).1
      have e3 : (a n)^k + ((a n)^k)^(k⁻¹) = n := by
        rw [Real.rpow_rpow_inv ha0 hk.ne', add_comm]; exact e1
      have hmono : ∀ x y : ℝ, 0 ≤ x → x < y → x + x^(k⁻¹) < y + y^(k⁻¹) := by
        intro x y hx hxy
        exact add_lt_add_of_lt_of_le hxy (Real.rpow_le_rpow hx hxy.le (inv_nonneg.2 hk.le))
      have hb : b n = (a n)^k := by
        rcases lt_trichotomy (b n) ((a n)^k) with h | h | h
        · have := hmono _ _ hb0 h
          linarith
        · exact h
        · have := hmono _ _ hc0 h
          linarith
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [hb, ← Complex.cpow_mul_ofReal_nonneg ha0]
      congr 2
      field_simp
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with h | h <;> subst h <;> simp
  · intro s hs
    have hsmall : ∀ n : ℕ, ¬ 2 ≤ n → ArithmeticFunction.vonMangoldt n = 0 := by
      intro n hn
      have : n = 0 ∨ n = 1 := by omega
      rcases this with h | h <;> subst h <;> simp
    obtain ⟨a, _, ha2, _, haF⟩ := part1 1 s (by simpa using hs)
    obtain ⟨b, _, hb2, _, hbF⟩ := part1 0 s (by simpa using hs)
    have hb : ∀ n : ℕ, 2 ≤ n → b n = (n : ℝ) - 1 := by
      intro n hn
      have := (hb2 n hn).1
      rw [Real.rpow_zero] at this
      linarith
    obtain ⟨h1, h2⟩ := zero_case s hs b hb
    refine ⟨?_, h1, ?_⟩
    · have hterm : ∀ n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)
          = (2 : ℂ)^s * ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ)^(-s)) := by
        intro n
        by_cases hn : 2 ≤ n
        · have e := (ha2 n hn).1
          rw [Real.rpow_one] at e
          have e' : a n = (n : ℝ) * 2⁻¹ := by linarith
          have harg : (2 : ℂ).arg ≠ Real.pi := by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
              Complex.arg_ofReal_of_nonneg (by norm_num)]
            exact Real.pi_ne_zero.symm
          have h3 := Complex.mul_cpow_ofReal_nonneg (a := (n : ℝ)) (b := 2⁻¹)
            (Nat.cast_nonneg n) (by norm_num) (-s)
          have h4 : (((2⁻¹ : ℝ)) : ℂ)^(-s) = (2 : ℂ)^s := by
            push_cast
            rw [Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv]
          rw [e', Complex.ofReal_mul, h3, h4, Complex.ofReal_natCast]
          ring
        · simp [hsmall n hn]
      rw [haF, tsum_congr hterm, tsum_mul_left, vm_tsum s hs]
      ring
    · rw [hbF, h2]
