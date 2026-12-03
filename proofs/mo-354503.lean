import OMAStatements.S_mo_354503

namespace OMA.X_mo_354503

open OMA.S_mo_354503

theorem chord_lt (a t : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    1 + ((2 : ℝ) ^ a - 1) * t < (1 + t) ^ a := by
  have := (Real.strictConcaveOn_rpow ha0 ha1).2 (Set.mem_Ici.2 zero_le_one)
    (Set.mem_Ici.2 zero_le_two) (by norm_num : (1 : ℝ) ≠ 2) (by linarith : 0 < 1 - t) ht0
    (by ring)
  simp only [smul_eq_mul, Real.one_rpow] at this
  have e : (1 - t) * 1 + t * 2 = 1 + t := by ring
  rw [e] at this
  linarith

theorem chord_le (a t : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 + ((2 : ℝ) ^ a - 1) * t ≤ (1 + t) ^ a := by
  rcases eq_or_lt_of_le ht1 with h | h
  · subst h; norm_num
  · exact (chord_lt a t ha0 ha1 ht0 h).le

theorem mc_succ (b : ℝ) (n : ℕ) :
    Ring.multichoose b (n + 1) * ((n : ℝ) + 1) = Ring.multichoose b n * (b + n) := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b (n + 1)
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval] at h1
  rw [Polynomial.ascPochhammer_smeval_eq_eval] at h2
  rw [← h2, nsmul_eq_mul, nsmul_eq_mul, Nat.factorial_succ] at h1
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  push_cast at h1
  apply mul_left_cancel₀ hf.ne'
  linear_combination h1

theorem mc_le (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Ring.multichoose ((2 : ℝ) ^ a) n ≤ ((n : ℝ) + 1) ^ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : 1 < (2 : ℝ) ^ a := Real.one_lt_rpow (by norm_num) ha0
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key := chord_le a ((n : ℝ) + 1)⁻¹ ha0 ha1 (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    have e : (1 + ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) := by
      field_simp
    rw [e, Real.div_rpow (by positivity) hn.le] at key
    have r := mc_succ ((2 : ℝ) ^ a) n
    have hpow : (0 : ℝ) < ((n : ℝ) + 1) ^ a := by positivity
    push_cast
    rw [le_div_iff₀ hpow] at key
    have h3 : Ring.multichoose ((2 : ℝ) ^ a) (n + 1) * ((n : ℝ) + 1)
        ≤ ((n : ℝ) + 1) ^ a * ((2 : ℝ) ^ a + n) := by
      rw [r]; exact mul_le_mul_of_nonneg_right ih (by positivity)
    have h4 : ((n : ℝ) + 1) ^ a * ((2 : ℝ) ^ a + n) ≤ ((n : ℝ) + 1 + 1) ^ a * ((n : ℝ) + 1) := by
      have : (1 + ((2 : ℝ) ^ a - 1) * ((n : ℝ) + 1)⁻¹) * ((n : ℝ) + 1) = (2 : ℝ) ^ a + n := by
        field_simp; ring
      rw [← this]
      nlinarith
    exact le_of_mul_le_mul_right (h3.trans h4) hn

theorem mc_nonneg (b : ℝ) (hb : 0 ≤ b) (n : ℕ) : 0 ≤ Ring.multichoose b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have r := mc_succ b n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : 0 ≤ Ring.multichoose b (n + 1) * ((n : ℝ) + 1) := by rw [r]; positivity
    exact nonneg_of_mul_nonneg_left this hn

theorem mc_two_lt (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Ring.multichoose ((2 : ℝ) ^ a) 2 < (3 : ℝ) ^ a := by
  have r := mc_succ ((2 : ℝ) ^ a) 1
  rw [Ring.multichoose_one_right] at r
  have key := chord_lt a (1 / 2) ha0 ha1 (by norm_num) (by norm_num)
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Real.div_rpow (by norm_num) (by norm_num)] at key
  have h2 : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  rw [lt_div_iff₀ h2] at key
  norm_num at r
  nlinarith

theorem lower_hasSum (b x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n => Ring.multichoose b n * x ^ n) ((1 - x) ^ b)⁻¹ := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero b).hasSum
    (y := x) (by
      have : x ∈ Metric.ball (0 : ℝ) 1 := by simp [abs_of_nonneg hx0, hx1]
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]; exact this)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, one_div] at h
  have e : (fun n : ℕ => Ring.multichoose b n * x ^ n) =
      fun n : ℕ => Ring.choose (b + n - 1) n * x ^ n := by
    funext n; rw [Ring.multichoose_eq]
  rw [e]; exact h

theorem F_hasSum (a x : ℝ) (ha1 : a < 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ a * x ^ k) := by
  have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have s0 := summable_geometric_of_lt_one hx0 hx1
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (s1.add s0)
  simp only [pow_one]
  have : ((k : ℝ) + 1) ^ a ≤ (k : ℝ) + 1 := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)] :
      (1 : ℝ) ≤ (k : ℝ) + 1) ha1.le
    simpa using this
  nlinarith [pow_nonneg hx0 k]

theorem factor_bounds (a x : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    1 < (1 - x) ^ ((2 : ℝ) ^ a) * ∑' k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k ∧
    (1 - x) ^ ((2 : ℝ) ^ a) * ∑' k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k ≤ 1 + 8 * x ^ 2 := by
  set b : ℝ := (2 : ℝ) ^ a with hb
  have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) ha0
  have hxl : x < 1 := by linarith
  have hsF := F_hasSum a x ha1 hx0.le hxl
  set F := ∑' k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k with hF
  have hL := lower_hasSum b x hx0.le hxl
  have hpos : 0 < (1 - x) ^ b := Real.rpow_pos_of_pos (by linarith) b
  constructor
  · have hlt : ((1 - x) ^ b)⁻¹ < F := by
      refine hasSum_lt (f := fun n => Ring.multichoose b n * x ^ n) (i := 2) (fun n => ?_) ?_ hL
        hsF.hasSum
      · exact mul_le_mul_of_nonneg_right (mc_le a ha0 ha1 n) (by positivity)
      · have := mc_two_lt a ha0 ha1
        have hx2 : 0 < x ^ 2 := by positivity
        norm_num
        nlinarith
    rw [inv_lt_iff_one_lt_mul₀ hpos] at hlt
    rw [mul_comm]; exact hlt
  · -- (1-x)^b ≤ 1/(1+bx)
    have h2 : 1 + b * x ≤ ((1 - x) ^ b)⁻¹ := by
      have := sum_le_hasSum (Finset.range 2) (fun n _ => mul_nonneg (mc_nonneg b (by linarith) n)
        (pow_nonneg hx0.le n)) hL
      simpa [Finset.sum_range_succ, Ring.multichoose_one_right] using this
    -- F ≤ 1 + b x + 8 x^2
    have hF2 : F ≤ 1 + b * x + 8 * x ^ 2 := by
      have hs := (hasSum_nat_add_iff' 2).mpr hsF.hasSum
      have hg : HasSum (fun n : ℕ => x ^ 2 * ((n : ℝ) * (1 / 2) ^ n + 3 * (1 / 2) ^ n))
          (x ^ 2 * (2 + 3 * 2)) := by
        have g1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
        have g2 := hasSum_geometric_two
        norm_num at g1
        exact (g1.add (g2.mul_left 3)).mul_left (x ^ 2)
      have := hasSum_le (fun n => ?_) hs hg
      · simp [Finset.sum_range_succ] at this
        rw [show (1 : ℝ) + 1 = 2 by norm_num, ← hb] at this
        linarith [hF]
      · have e1 : ((((n + 2 : ℕ) : ℝ) + 1) ^ a) ≤ (n : ℝ) + 3 := by
          have := Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] :
            (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) + 1) ha1.le
          simp at this; push_cast at this ⊢; linarith
        have e2 : x ^ (n + 2) ≤ x ^ 2 * (1 / 2) ^ n := by
          rw [pow_add, mul_comm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx1 n) (by positivity)
        have e3 : 0 ≤ x ^ (n + 2) := by positivity
        have e4 : 0 ≤ (((n + 2 : ℕ) : ℝ) + 1) ^ a := by positivity
        calc (((n + 2 : ℕ) : ℝ) + 1) ^ a * x ^ (n + 2) ≤ ((n : ℝ) + 3) * (x ^ 2 * (1 / 2) ^ n) :=
              mul_le_mul e1 e2 e3 (by positivity)
          _ = x ^ 2 * ((n : ℝ) * (1 / 2) ^ n + 3 * (1 / 2) ^ n) := by ring
    have hbx : 0 < 1 + b * x := by positivity
    have h3 : (1 - x) ^ b ≤ (1 + b * x)⁻¹ := by
      rw [le_inv_comm₀ hpos hbx]; exact h2
    have hFp : 0 ≤ F := tsum_nonneg (fun k => by positivity)
    calc (1 - x) ^ b * F ≤ (1 + b * x)⁻¹ * F := mul_le_mul_of_nonneg_right h3 hFp
      _ ≤ (1 + b * x)⁻¹ * (1 + b * x + 8 * x ^ 2) := mul_le_mul_of_nonneg_left hF2 (by positivity)
      _ = 1 + (1 + b * x)⁻¹ * (8 * x ^ 2) := by field_simp
      _ ≤ 1 + 8 * x ^ 2 := by
        have : (1 + b * x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        nlinarith [sq_nonneg x]

theorem X_main : ∀ (a : ℝ), 0 < a → a < 1 →
    Multipliable (eulerFactor a) ∧ (Real.Gamma ((2 : ℝ) ^ a))⁻¹ < divisorMomentConstant a := by
  intro a ha0 ha1
  have hfac : ∀ p : Nat.Primes, 1 < eulerFactor a p ∧
      eulerFactor a p ≤ 1 + 8 * (((p : ℕ) : ℝ)⁻¹) ^ 2 := by
    intro p
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hx0 : 0 < ((p : ℕ) : ℝ)⁻¹ := by positivity
    have hx1 : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    have e : eulerFactor a p = (1 - ((p : ℕ) : ℝ)⁻¹) ^ ((2 : ℝ) ^ a) *
        ∑' k : ℕ, ((k : ℝ) + 1) ^ a * (((p : ℕ) : ℝ)⁻¹) ^ k := by
      unfold eulerFactor; congr 1; apply tsum_congr; intro k; rw [div_eq_mul_inv, inv_pow]
    rw [e]; exact factor_bounds a _ ha0 ha1 hx0 hx1
  have hpos : ∀ p, 0 < eulerFactor a p := fun p => lt_trans one_pos (hfac p).1
  have hlog0 : ∀ p, 0 ≤ Real.log (eulerFactor a p) := fun p => Real.log_nonneg (hfac p).1.le
  have hsum : Summable (fun p : Nat.Primes => Real.log (eulerFactor a p)) := by
    have s0 : Summable (fun n : ℕ => 8 * (((n : ℝ)) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 8
    have s : Summable (fun p : Nat.Primes => 8 * ((((p : ℕ) : ℝ)) ^ 2)⁻¹) :=
      s0.comp_injective Subtype.val_injective
    refine Summable.of_nonneg_of_le hlog0 (fun p => ?_) s
    have h1 := Real.log_le_sub_one_of_pos (hpos p)
    have h2 := (hfac p).2
    rw [inv_pow] at h2
    linarith
  have hmul : Multipliable (eulerFactor a) := Real.multipliable_of_summable_log hpos hsum
  refine ⟨hmul, ?_⟩
  have hprod : 1 < ∏' p, eulerFactor a p := by
    rw [← Real.rexp_tsum_eq_tprod hpos hsum]
    apply Real.one_lt_exp_iff.mpr
    exact hsum.tsum_pos hlog0 ⟨2, Nat.prime_two⟩ (Real.log_pos (hfac _).1)
  unfold divisorMomentConstant
  have hg : 0 < (Real.Gamma ((2 : ℝ) ^ a))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))
  exact lt_mul_of_one_lt_right hg hprod

end OMA.X_mo_354503

theorem OMA.solution : type_of% @OMA.S_mo_354503.main := OMA.X_mo_354503.X_main
