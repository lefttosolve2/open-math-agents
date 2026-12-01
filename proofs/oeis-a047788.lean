import OMAStatements.S_oeis_a047788

open OMA.S_oeis_a047788 Filter Topology MeasureTheory intervalIntegral

namespace OMA.P_oeis_a047788

private noncomputable def B (t : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ Polynomial.aeval t ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)

private lemma coeff_B (t : ℚ) (n : ℕ) :
    PowerSeries.coeff n (B t) = (1 / (n.factorial : ℚ)) * (Polynomial.bernoulli n).eval t := by
  simp [B, Polynomial.aeval_def, Polynomial.eval₂_id]

private lemma B_gen (t : ℚ) :
    B t * (PowerSeries.exp ℚ - 1) = PowerSeries.X * PowerSeries.rescale t (PowerSeries.exp ℚ) :=
  Polynomial.bernoulli_generating_function t

private lemma exp_sub_one_ne_zero : PowerSeries.exp ℚ - 1 ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp [PowerSeries.coeff_exp] at h1

private lemma B_add (x y : ℚ) :
    B (x + y) = B x * PowerSeries.rescale y (PowerSeries.exp ℚ) := by
  apply mul_right_cancel₀ exp_sub_one_ne_zero
  calc B (x + y) * (PowerSeries.exp ℚ - 1)
      = PowerSeries.X * PowerSeries.rescale (x + y) (PowerSeries.exp ℚ) := B_gen (x + y)
    _ = PowerSeries.X * (PowerSeries.rescale x (PowerSeries.exp ℚ) *
          PowerSeries.rescale y (PowerSeries.exp ℚ)) := by
          rw [PowerSeries.exp_mul_exp_eq_exp_add]
    _ = (PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℚ)) *
          PowerSeries.rescale y (PowerSeries.exp ℚ) := by ring
    _ = (B x * (PowerSeries.exp ℚ - 1)) * PowerSeries.rescale y (PowerSeries.exp ℚ) := by
          rw [B_gen x]
    _ = B x * PowerSeries.rescale y (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by ring

private noncomputable def v (n : ℕ) : ℚ :=
  -(3 : ℚ) ^ (2 * n + 1) * (Polynomial.bernoulli (2 * n + 1)).eval (1 / 3) /
    ((2 * n + 1).factorial : ℚ)

private lemma v_zero : v 0 = 1 / 2 := by
  simp [v, Polynomial.bernoulli_one]
  norm_num

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    abel

private lemma v_succ (n : ℕ) :
    v (n + 1) = -(1 / 3) * ∑ j ∈ Finset.range (n + 1),
      (2 / ((2 * (j + 1)).factorial : ℚ)) * v (n - j) := by
  let F : PowerSeries ℚ :=
    PowerSeries.rescale (1 / 3 : ℚ) (PowerSeries.exp ℚ) + 1 +
      PowerSeries.rescale (-(1 / 3 : ℚ)) (PowerSeries.exp ℚ)
  have hBF : B (1 / 3) * F = B (2 / 3) + B (1 / 3) + B 0 := by
    have h1 : (1 / 3 : ℚ) + 1 / 3 = 2 / 3 := by norm_num
    have h2 : (1 / 3 : ℚ) + -(1 / 3) = 0 := by norm_num
    calc B (1 / 3) * F
        = B (1 / 3) * PowerSeries.rescale (1 / 3 : ℚ) (PowerSeries.exp ℚ) + B (1 / 3) +
            B (1 / 3) * PowerSeries.rescale (-(1 / 3 : ℚ)) (PowerSeries.exp ℚ) := by
            dsimp only [F]; ring
      _ = B (1 / 3 + 1 / 3) + B (1 / 3) + B (1 / 3 + -(1 / 3)) := by
            rw [← B_add, ← B_add]
      _ = B (2 / 3) + B (1 / 3) + B 0 := by rw [h1, h2]
  have hcoeff0 : PowerSeries.coeff (2 * (n + 1) + 1) (B (1 / 3) * F) = 0 := by
    rw [hBF]
    simp only [map_add, coeff_B]
    have h23 : (2 / 3 : ℚ) = 1 - 1 / 3 := by norm_num
    rw [h23, Polynomial.bernoulli_eval_one_sub, Polynomial.bernoulli_eval_zero]
    have hodd : Odd (2 * (n + 1) + 1) := ⟨n + 1, rfl⟩
    rw [hodd.neg_one_pow, bernoulli_eq_zero_of_odd hodd (by omega)]
    ring
  have hF_zero : PowerSeries.coeff 0 F = 3 := by
    dsimp only [F]
    rw [map_add, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_one]
    norm_num
  have hF_odd : ∀ i : ℕ, PowerSeries.coeff (2 * i + 1) F = 0 := by
    intro i
    simp only [F, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, add_zero, map_div₀, map_one, map_natCast]
    have hneg : (-(1 / 3 : ℚ)) ^ (2 * i + 1) = -((1 / 3 : ℚ) ^ (2 * i + 1)) :=
      Odd.neg_pow ⟨i, rfl⟩ _
    rw [hneg]
    ring
  have hF_even : ∀ j : ℕ,
      PowerSeries.coeff (2 * (j + 1)) F =
        2 / (((2 * (j + 1)).factorial : ℚ) * (3 : ℚ) ^ (2 * (j + 1))) := by
    intro j
    simp only [F, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_one, show 2 * (j + 1) ≠ 0 by omega, ↓reduceIte, add_zero,
      map_div₀, map_one, map_natCast]
    have hneg : (-(1 / 3 : ℚ)) ^ (2 * (j + 1)) = (1 / 3 : ℚ) ^ (2 * (j + 1)) :=
      Even.neg_pow ⟨j + 1, by ring⟩ _
    rw [hneg, one_div, inv_pow]
    ring
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff0
  have hswap :
      ∑ k ∈ Finset.range (2 * (n + 1) + 1 + 1),
        PowerSeries.coeff k (B (1 / 3)) * PowerSeries.coeff (2 * (n + 1) + 1 - k) F =
      ∑ k ∈ Finset.range (2 * (n + 2)),
        PowerSeries.coeff (2 * (n + 1) + 1 - k) (B (1 / 3)) * PowerSeries.coeff k F := by
    have hlen : 2 * (n + 1) + 1 + 1 = 2 * (n + 2) := by omega
    rw [hlen]
    refine Finset.sum_bij (fun k _ ↦ 2 * (n + 1) + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_range] at hk₁ hk₂; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨2 * (n + 1) + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hk' : 2 * (n + 1) + 1 - (2 * (n + 1) + 1 - k) = k := by omega
      rw [hk']
  rw [hswap, sum_range_two_mul] at hcoeff0
  simp only [hF_odd, mul_zero, add_zero] at hcoeff0
  rw [Finset.sum_range_succ', mul_zero, Nat.sub_zero, hF_zero] at hcoeff0
  have hmul := congrArg (fun x : ℚ ↦ -(3 : ℚ) ^ (2 * (n + 1) + 1) * x) hcoeff0
  rw [mul_zero, left_distrib, Finset.mul_sum] at hmul
  have hfirst :
      -(3 : ℚ) ^ (2 * (n + 1) + 1) * (PowerSeries.coeff (2 * (n + 1) + 1) (B (1 / 3)) * 3) =
        3 * v (n + 1) := by
    rw [coeff_B, v]
    ring
  have hterms :
      ∑ j ∈ Finset.range (n + 1),
        -(3 : ℚ) ^ (2 * (n + 1) + 1) *
          (PowerSeries.coeff (2 * (n + 1) + 1 - 2 * (j + 1)) (B (1 / 3)) *
            PowerSeries.coeff (2 * (j + 1)) F) =
      ∑ j ∈ Finset.range (n + 1),
        (2 / ((2 * (j + 1)).factorial : ℚ)) * v (n - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hidx : 2 * (n + 1) + 1 - 2 * (j + 1) = 2 * (n - j) + 1 := by omega
    have hexp : 2 * (n + 1) + 1 = (2 * (n - j) + 1) + 2 * (j + 1) := by omega
    rw [hidx, coeff_B, hF_even, v, hexp, pow_add]
    have h3ne : (3 : ℚ) ^ (2 * (j + 1)) ≠ 0 := by positivity
    field_simp [h3ne]
  rw [hfirst, hterms] at hmul
  linarith

private lemma seq_spec (n : ℕ) :
    (S_oeis_a047788.seq n).length = n + 1 ∧ ∀ k ≤ n, (S_oeis_a047788.seq n).getD k 0 = v k := by
  induction n with
  | zero =>
    refine ⟨rfl, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simpa [S_oeis_a047788.seq] using v_zero.symm
  | succ n ih =>
    obtain ⟨hlen, hget⟩ := ih
    refine ⟨by simp [S_oeis_a047788.seq, hlen], fun k hk ↦ ?_⟩
    by_cases hkn : k ≤ n
    · have hklt : k < (S_oeis_a047788.seq n).length := by omega
      simp only [S_oeis_a047788.seq, List.getD_eq_getElem?_getD, List.getElem?_append_left hklt]
      exact hget k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      simp only [S_oeis_a047788.seq, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : (S_oeis_a047788.seq n).length ≤ n + 1),
        hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [v_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← List.getD_eq_getElem?_getD, hget (n - j) (Nat.sub_le n j)]

private lemma I_eq (n : ℕ) :
    I n = (-1) ^ (n + 1) * ((2 * n).factorial : ℚ) * (3 : ℚ) ^ (2 * n + 1) *
      (Polynomial.bernoulli (2 * n + 1)).eval (1 / 3) / ((2 * n + 1).factorial : ℚ) := by
  rw [I, (seq_spec n).2 n le_rfl, v, pow_succ]
  ring

private lemma three_rpow_eq (n : ℕ) :
    (3 : ℝ) ^ ((2 * n : ℝ) + 3 / 2) = (3 : ℝ) ^ (2 * n + 1) * √3 := by
  have hexp : (2 * n : ℝ) + 3 / 2 = ((2 * n + 1 : ℕ) : ℝ) + 1 / 2 := by
    push_cast; ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast, Real.sqrt_eq_rpow]

private lemma chi3_eq_sin (m : ℕ) :
    chi3 m = (2 / √3) * Real.sin (2 * Real.pi * (m : ℝ) * (1 / 3)) := by
  have hdiv : m = m % 3 + 3 * (m / 3) := (Nat.mod_add_div m 3).symm
  have harg :
      2 * Real.pi * (m : ℝ) * (1 / 3) =
        2 * Real.pi * ((m % 3 : ℕ) : ℝ) / 3 + ((m / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hdiv]
    push_cast
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi]
  have hmod : m % 3 < 3 := Nat.mod_lt m (by norm_num)
  have hsq3 : √3 ≠ 0 := by positivity
  interval_cases hr : m % 3
  · simp [chi3, hr]
  · simp only [chi3, hr, ↓reduceIte, Nat.cast_one, mul_one]
    have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three]
    field_simp [hsq3]
  · simp only [chi3, hr, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_ofNat]
    have h43 : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h43, Real.sin_add_pi, Real.sin_pi_div_three]
    field_simp [hsq3]

private lemma int_div_quad {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun t : ℝ ↦ f t / (1 + t + t ^ 2)) volume 0 1 :=
  (hf.div (by fun_prop) fun t ↦ ne_of_gt (by nlinarith : (0 : ℝ) < 1 + t + t ^ 2)).intervalIntegrable
    0 1

private lemma sum_chi3_three_mul (M : ℕ) :
    ∑ k ∈ Finset.range (3 * M), chi3 (k + 1) / (k + 1 : ℝ) =
      ∫ t in (0 : ℝ)..1, (1 - t ^ (3 * M)) / (1 + t + t ^ 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hrange : 3 * (M + 1) = 3 * M + 3 := by omega
    rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hc1 : chi3 (3 * M + 1) = 1 := by simp [chi3, show (3 * M + 1) % 3 = 1 by omega]
    have hc2 : chi3 (3 * M + 2) = -1 := by simp [chi3, show (3 * M + 2) % 3 = 2 by omega]
    have hc3 : chi3 (3 * M + 3) = 0 := by simp [chi3, show (3 * M + 3) % 3 = 0 by omega]
    have hstep :
        ∫ t in (0 : ℝ)..1, (1 - t ^ (3 * M + 3)) / (1 + t + t ^ 2) =
          (∫ t in (0 : ℝ)..1, (1 - t ^ (3 * M)) / (1 + t + t ^ 2)) +
            ∫ t in (0 : ℝ)..1, (t ^ (3 * M) - t ^ (3 * M + 1)) := by
      rw [← intervalIntegral.integral_add (int_div_quad (by fun_prop))
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hpos : (0 : ℝ) < 1 + t + t ^ 2 := by nlinarith
      field_simp [ne_of_gt hpos]
      ring
    rw [hstep, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      integral_pow, integral_pow]
    have h1 : 3 * M + 1 + 1 = 3 * M + 2 := by omega
    have h2 : 3 * M + 2 + 1 = 3 * M + 3 := by omega
    rw [hc1, h1, hc2, h2, hc3]
    push_cast
    ring

private lemma integral_one_div_quad :
    ∫ t in (0 : ℝ)..1, (1 : ℝ) / (1 + t + t ^ 2) = Real.pi / (3 * √3) := by
  let F : ℝ → ℝ := fun t ↦ (2 / √3) * Real.arctan ((2 * t + 1) / √3)
  have hsq3 : √3 ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 / (1 + t + t ^ 2)) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ ↦ (2 * x + 1) / √3) (2 / √3) t :=
      (by simpa using ((hasDerivAt_id t).const_mul 2).add_const 1 :
        HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 t).div_const √3
    have hatan : HasDerivAt (fun x : ℝ ↦ Real.arctan ((2 * x + 1) / √3))
        (1 / (1 + ((2 * t + 1) / √3) ^ 2) * (2 / √3)) t :=
      (Real.hasDerivAt_arctan _).comp t hlin
    have heq : 2 / √3 * (1 / (1 + ((2 * t + 1) / √3) ^ 2) * (2 / √3)) = 1 / (1 + t + t ^ 2) := by
      have hpos : (0 : ℝ) < 1 + t + t ^ 2 := by nlinarith
      have hden : (0 : ℝ) < 1 + ((2 * t + 1) / √3) ^ 2 := by positivity
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [hsq3, ne_of_gt hpos, ne_of_gt hden]
      nlinarith [h3]
    exact heq ▸ hatan.const_mul (2 / √3)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (int_div_quad continuous_const)]
  dsimp only [F]
  have h3div : (2 * (1 : ℝ) + 1) / √3 = √3 := by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hsq3]; linarith [h3]
  have h1div : (2 * (0 : ℝ) + 1) / √3 = (√3)⁻¹ := by ring
  rw [h3div, h1div, Real.arctan_sqrt_three, Real.arctan_inv_of_pos (by positivity),
    Real.arctan_sqrt_three]
  ring

private lemma main_zero :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, chi3 (k + 1) / ((k + 1 : ℝ) ^ 1))
      atTop (𝓝 (Real.pi / (3 * √3))) := by
  simp only [pow_one]
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, chi3 (k + 1) / (k + 1 : ℝ)
  have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (3 * (M : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ (3 * (M : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_add
        tendsto_const_nhds
    exact (h1.inv_tendsto_atTop).congr fun M ↦ (one_div _).symm
  have hrem : Tendsto (fun M : ℕ ↦ ∫ t in (0 : ℝ)..1, t ^ (3 * M) / (1 + t + t ^ 2))
      atTop (𝓝 0) := by
    refine squeeze_zero (g := fun M : ℕ ↦ (1 : ℝ) / (3 * (M : ℝ) + 1)) (fun M ↦ ?_) (fun M ↦ ?_) hinv
    · exact intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ by
        have ht0 : (0 : ℝ) ≤ t := ht.1
        have hpos : (0 : ℝ) < 1 + t + t ^ 2 := by nlinarith
        positivity
    · have hle : ∫ t in (0 : ℝ)..1, t ^ (3 * M) / (1 + t + t ^ 2) ≤
          ∫ t in (0 : ℝ)..1, t ^ (3 * M) := by
        refine intervalIntegral.integral_mono_on (by norm_num) (int_div_quad (by fun_prop))
          (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht ↦ ?_
        exact div_le_self (pow_nonneg ht.1 _) (by nlinarith [ht.1])
      rw [integral_pow] at hle
      simpa using hle
  have hS3 : Tendsto (fun M : ℕ ↦ S (3 * M)) atTop (𝓝 (Real.pi / (3 * √3))) := by
    have heq : ∀ M : ℕ, S (3 * M) =
        Real.pi / (3 * √3) - ∫ t in (0 : ℝ)..1, t ^ (3 * M) / (1 + t + t ^ 2) := by
      intro M
      dsimp only [S]
      rw [sum_chi3_three_mul, ← integral_one_div_quad,
        ← intervalIntegral.integral_sub (int_div_quad continuous_const) (int_div_quad (by fun_prop))]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    simp_rw [heq]
    simpa using tendsto_const_nhds.sub hrem
  have hdiv3 : Tendsto (fun N : ℕ ↦ N / 3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨3 * b, fun N hN ↦ by omega⟩
  have hbase : Tendsto (fun N : ℕ ↦ S (3 * (N / 3))) atTop (𝓝 (Real.pi / (3 * √3))) :=
    hS3.comp hdiv3
  have hdiff : Tendsto (fun N : ℕ ↦ S N - S (3 * (N / 3))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ ↦ (1 : ℝ) / (3 * (N / 3 : ℕ) + 1)) (fun N ↦ ?_)
      (hinv.comp hdiv3)
    set M := N / 3
    have hN : N = 3 * M + N % 3 := (Nat.div_add_mod N 3).symm
    have hmod : N % 3 < 3 := Nat.mod_lt N (by norm_num)
    interval_cases hr : N % 3
    · have hNeq : N = 3 * M := by omega
      rw [hNeq, sub_self, norm_zero]
      positivity
    · have hNeq : N = 3 * M + 1 := by omega
      rw [hNeq]
      dsimp only [S]
      rw [Finset.sum_range_succ, add_sub_cancel_left,
        show chi3 (3 * M + 1) = 1 by simp [chi3, show (3 * M + 1) % 3 = 1 by omega],
        Real.norm_of_nonneg (by positivity)]
      push_cast
      exact le_rfl
    · have hNeq : N = 3 * M + 2 := by omega
      rw [hNeq]
      dsimp only [S]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, add_sub_cancel_left,
        show chi3 (3 * M + 1) = 1 by simp [chi3, show (3 * M + 1) % 3 = 1 by omega],
        show chi3 (3 * M + 1 + 1) = -1 by simp [chi3, show (3 * M + 1 + 1) % 3 = 2 by omega]]
      push_cast
      have hpos1 : (0 : ℝ) < 3 * (M : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < 3 * (M : ℝ) + 1 + 1 := by positivity
      have hge : (0 : ℝ) ≤ 1 / (3 * (M : ℝ) + 1) + -1 / (3 * (M : ℝ) + 1 + 1) := by
        rw [neg_div, ← sub_eq_add_neg, sub_nonneg]
        exact one_div_le_one_div_of_le hpos1 (by linarith)
      rw [Real.norm_of_nonneg hge]
      have hneg : (-1 : ℝ) / (3 * (M : ℝ) + 1 + 1) ≤ 0 := by
        rw [neg_div]; linarith [one_div_pos.mpr hpos2]
      linarith
  simpa [S] using hbase.add hdiff

end OMA.P_oeis_a047788

open OMA.P_oeis_a047788 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047788.main := by
  intro n
  have hab : (a n : ℝ) / (b n : ℝ) = (I n : ℝ) := by simp only [a, b, ← Rat.cast_def]
  rw [hab, three_rpow_eq]
  cases n with
  | zero =>
    have hI0 : (I 0 : ℝ) = 1 / 2 := by
      have : I 0 = 1 / 2 := by rw [I, (seq_spec 0).2 0 le_rfl, v_zero]; norm_num
      rw [this]; norm_num
    rw [hI0]
    have hrhs :
        (1 / 2 : ℝ) * (2 * Real.pi) ^ (2 * 0 + 1) /
            (((2 * 0).factorial : ℝ) * ((3 : ℝ) ^ (2 * 0 + 1) * √3)) =
          Real.pi / (3 * √3) := by
      simp only [mul_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, one_mul]; ring
    rw [hrhs]
    simpa using main_zero
  | succ m =>
    have hsin := hasSum_one_div_nat_pow_mul_sin (k := m + 1) (Nat.succ_ne_zero m)
      (x := (1 : ℝ) / 3) (by norm_num)
    have hmul := hsin.mul_left (2 / √3)
    have hterm :
        (fun k : ℕ ↦
          2 / √3 * (1 / (k : ℝ) ^ (2 * (m + 1) + 1) * Real.sin (2 * Real.pi * (k : ℝ) * (1 / 3)))) =
        (fun k : ℕ ↦ chi3 k / (k : ℝ) ^ (2 * (m + 1) + 1)) := by
      ext k; rw [chi3_eq_sin k]; ring
    rw [hterm] at hmul
    have htend := hmul.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hshift :
        ∀ N : ℕ,
          ∑ k ∈ Finset.range (N + 1), chi3 k / (k : ℝ) ^ (2 * (m + 1) + 1) =
            ∑ k ∈ Finset.range N, chi3 (k + 1) / ((k + 1 : ℝ) ^ (2 * (m + 1) + 1)) := by
      intro N; rw [Finset.sum_range_succ']; simp [chi3]
    simp only [Function.comp_def, hshift] at htend
    convert htend using 2
    have hIcast :
        (I (m + 1) : ℝ) =
          (-1) ^ (m + 1 + 1) * ((2 * (m + 1)).factorial : ℝ) * (3 : ℝ) ^ (2 * (m + 1) + 1) *
            (((Polynomial.bernoulli (2 * (m + 1) + 1)).eval (1 / 3 : ℚ) : ℚ) : ℝ) /
              ((2 * (m + 1) + 1).factorial : ℝ) := by
      rw [I_eq (m + 1)]; push_cast; ring
    have heval :
        Polynomial.eval ((1 : ℝ) / 3)
            (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * (m + 1) + 1))) =
          (((Polynomial.bernoulli (2 * (m + 1) + 1)).eval (1 / 3 : ℚ) : ℚ) : ℝ) := by
      have h13 : ((1 : ℝ) / 3) = algebraMap ℚ ℝ (1 / 3 : ℚ) := by norm_num
      rw [h13, Polynomial.eval_map]
      simpa [Polynomial.eval₂_id] using
        (Polynomial.hom_eval₂ (Polynomial.bernoulli (2 * (m + 1) + 1))
          (RingHom.id ℚ) (algebraMap ℚ ℝ) (1 / 3 : ℚ)).symm
    rw [hIcast, heval]
    have hfac1 : ((2 * (m + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hfac2 : ((2 * (m + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (3 : ℝ) ^ (2 * (m + 1) + 1) ≠ 0 := by positivity
    have hsq3 : √3 ≠ 0 := by positivity
    field_simp [hfac1, hfac2, h3, hsq3]
