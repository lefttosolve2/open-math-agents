import OMAStatements.S_oeis_a348126

/-!
Proof of OEIS A348126: for every positive integer n, the Newton iterates for
exp(-P_n(x)) eventually exceed the harmonic numbers, and the first crossing
index tends to infinity as n tends to infinity.

Part 1 establishes (iterate n s)^n >= s + 1 via a Bernoulli-type lower bound
combined with derivative n x <= n * x^(n - 1), and compares this against the
dyadic upper bound harmonic (2^m) <= m + 1.

Part 2 shows that for each fixed s, iterate n s converges to the limit
sequence y defined by y 0 = 1 and y (s + 1) = y s + exp (-y s), which
satisfies log (s + 2) <= y s < harmonic (s + 1) for all s >= 1.
-/

namespace OMA.S_oeis_a348126

open Filter Finset

private lemma derivative_ge_one {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ derivative n x := by
  unfold derivative
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hle := Finset.single_le_sum (f := fun j => x ^ j / (j.factorial : ℝ))
    (fun j _ => by positivity) h0
  simpa using hle

private lemma derivative_pos {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    0 < derivative n x :=
  lt_of_lt_of_le zero_lt_one (derivative_ge_one hn hx)

private lemma one_le_iterate {n : ℕ} (hn : 0 < n) (s : ℕ) :
    1 ≤ iterate n s := by
  induction s with
  | zero => simp [iterate]
  | succ s ih =>
    simp only [iterate]
    have hpos : 0 < derivative n (iterate n s) := derivative_pos hn (by linarith)
    have hdiv : 0 ≤ 1 / derivative n (iterate n s) := by positivity
    linarith

private lemma derivative_le {n : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    derivative n x ≤ (n : ℝ) * x ^ (n - 1) := by
  unfold derivative
  calc
    ∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)
        ≤ ∑ _j ∈ Finset.range n, x ^ (n - 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjn : j ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
          have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos j
          have h1 : x ^ j / (j.factorial : ℝ) ≤ x ^ j :=
            div_le_self (by positivity) hfac
          have h2 : x ^ j ≤ x ^ (n - 1) := pow_le_pow_right₀ hx hjn
          linarith
    _ = (n : ℝ) * x ^ (n - 1) := by simp

private lemma pow_add_ge (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * a ^ m * b ≤ (a + b) ^ (m + 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hmul : (a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * a ^ m * b) * (a + b) ≤
        (a + b) ^ (m + 1) * (a + b) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * a ^ m * b ^ 2 := by positivity
    calc
      a ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * b
          ≤ a ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * b +
              ((m + 1 : ℕ) : ℝ) * a ^ m * b ^ 2 := by linarith
      _ = (a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * a ^ m * b) * (a + b) := by
          push_cast
          ring
      _ ≤ (a + b) ^ (m + 1) * (a + b) := hmul
      _ = (a + b) ^ (m + 2) := by ring

private lemma iterate_pow_ge {n : ℕ} (hn : 0 < n) (s : ℕ) :
    (s : ℝ) + 1 ≤ (iterate n s) ^ n := by
  cases n with
  | zero => omega
  | succ m =>
    induction s with
    | zero => simp [iterate]
    | succ s ih =>
      simp only [iterate]
      set a := iterate (m + 1) s
      set b := 1 / derivative (m + 1) a
      have ha1 : 1 ≤ a := one_le_iterate (Nat.succ_pos m) s
      have ha0 : 0 ≤ a := by linarith
      have hd_pos : 0 < derivative (m + 1) a := derivative_pos (Nat.succ_pos m) ha0
      have hd_le : derivative (m + 1) a ≤ ((m + 1 : ℕ) : ℝ) * a ^ m := by
        simpa using derivative_le (n := m + 1) ha1
      have hb0 : 0 ≤ b := by positivity
      have hdenom_pos : 0 < ((m + 1 : ℕ) : ℝ) * a ^ m := by positivity
      have hb_ge : 1 / (((m + 1 : ℕ) : ℝ) * a ^ m) ≤ b :=
        one_div_le_one_div_of_le hd_pos hd_le
      have hprod : 1 ≤ ((m + 1 : ℕ) : ℝ) * a ^ m * b := by
        have h1 := mul_le_mul_of_nonneg_left hb_ge hdenom_pos.le
        have h2 : ((m + 1 : ℕ) : ℝ) * a ^ m * (1 / (((m + 1 : ℕ) : ℝ) * a ^ m)) = 1 := by
          field_simp
        linarith
      have hbern := pow_add_ge m ha0 hb0
      push_cast
      linarith

private lemma harmonic_two_pow_le (m : ℕ) :
    (harmonic (2 ^ m) : ℝ) ≤ (m : ℝ) + 1 := by
  induction m with
  | zero =>
    simp [harmonic]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow]
    have hsplit : (harmonic (2 ^ m + 2 ^ m) : ℝ) =
        (harmonic (2 ^ m) : ℝ) +
          ∑ i ∈ Finset.range (2 ^ m), ((2 ^ m + i + 1 : ℕ) : ℝ)⁻¹ := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.sum_range_add]
    have htail : ∑ i ∈ Finset.range (2 ^ m), ((2 ^ m + i + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
      calc
        ∑ i ∈ Finset.range (2 ^ m), ((2 ^ m + i + 1 : ℕ) : ℝ)⁻¹
            ≤ ∑ _i ∈ Finset.range (2 ^ m), ((2 ^ m : ℕ) : ℝ)⁻¹ := by
              apply Finset.sum_le_sum
              intro i _
              have hpos : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
              have hle : ((2 ^ m : ℕ) : ℝ) ≤ ((2 ^ m + i + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_add_right (2 ^ m) (i + 1)
              exact inv_anti₀ hpos hle
        _ = ((2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ)⁻¹ := by simp
        _ = 1 := by
          have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
          exact mul_inv_cancel₀ hne
    push_cast
    linarith

private lemma crossings_nonempty (n : ℕ) (hn : 0 < n) : (crossings n).Nonempty := by
  have htend : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ n / (2 : ℝ) ^ (m + 1)) atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1 : ℝ) < 2)
    exact h0.comp (tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ m : ℕ in atTop, ((m + 1 : ℕ) : ℝ) ^ n / (2 : ℝ) ^ (m + 1) < 1 / 2 :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨m, hm⟩ := hev.exists
  have hlt : ((m : ℝ) + 1) ^ n < (2 : ℝ) ^ m := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    rw [div_lt_iff₀ hpos] at hm
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m := by
      rw [pow_succ]
      ring
    push_cast at hm
    linarith
  refine ⟨2 ^ m, ?_, ?_⟩
  · exact pow_pos (by norm_num) m
  · have hk_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have hharm_nn : 0 ≤ (harmonic (2 ^ m) : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact Finset.sum_nonneg fun i _ => by positivity
    have hiter_nn : 0 ≤ iterate n (2 ^ m - 1) := by
      linarith [one_le_iterate hn (2 ^ m - 1)]
    have hharm_pow : (harmonic (2 ^ m) : ℝ) ^ n ≤ ((m : ℝ) + 1) ^ n :=
      pow_le_pow_left₀ hharm_nn (harmonic_two_pow_le m) n
    have hiter_pow : (2 : ℝ) ^ m ≤ (iterate n (2 ^ m - 1)) ^ n := by
      have hcast : ((2 ^ m - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ m := by
        rw [Nat.cast_sub hk_pos]
        push_cast
        ring
      rw [← hcast]
      exact iterate_pow_ge hn (2 ^ m - 1)
    have hpow_lt : (harmonic (2 ^ m) : ℝ) ^ n < (iterate n (2 ^ m - 1)) ^ n :=
      lt_of_le_of_lt hharm_pow (lt_of_lt_of_le hlt hiter_pow)
    exact lt_of_pow_lt_pow_left₀ n hiter_nn hpow_lt

private noncomputable def limitSeq : ℕ → ℝ
  | 0 => 1
  | s + 1 => limitSeq s + Real.exp (-limitSeq s)

private lemma add_exp_neg_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a + Real.exp (-a) ≤ b + Real.exp (-b) := by
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by
    linarith [Real.add_one_le_exp (-(b - a))]
  have h2 : 0 ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa using this
  have h3 : Real.exp (-a) ≤ 1 := by
    have : Real.exp (-a) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa using this
  have h4 : Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 * (b - a) :=
    mul_le_mul h3 h1 h2 zero_le_one
  have h5 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  linarith

private lemma log_le_limitSeq {s : ℕ} (hs : 1 ≤ s) :
    Real.log ((s : ℝ) + 2) ≤ limitSeq s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp only [limitSeq]
      have h3 : (3 : ℝ) ≤ Real.exp (1 + Real.exp (-1)) := by
        rw [Real.exp_add]
        have h1 : Real.exp (-1) + 1 ≤ Real.exp (Real.exp (-1)) := Real.add_one_le_exp _
        have h2 : Real.exp 1 * (Real.exp (-1) + 1) ≤ Real.exp 1 * Real.exp (Real.exp (-1)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
        have h3' : Real.exp 1 * (Real.exp (-1) + 1) = 1 + Real.exp 1 := by
          rw [mul_add, mul_one, ← Real.exp_add]
          simp
        have h4 : (2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith
      rw [show ((0 + 1 : ℕ) : ℝ) + 2 = 3 by norm_num]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h3
    · have hih := ih hs_pos
      have hlog_nn : 0 ≤ Real.log ((s : ℝ) + 2) :=
        Real.log_nonneg (by linarith)
      have hmono := add_exp_neg_mono hlog_nn hih
      have hexp_log : Real.exp (-Real.log ((s : ℝ) + 2)) = 1 / ((s : ℝ) + 2) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      have hlog_step : Real.log (((s : ℝ) + 3) / ((s : ℝ) + 2)) ≤ 1 / ((s : ℝ) + 2) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((s : ℝ) + 3) / ((s : ℝ) + 2))
        have heq : ((s : ℝ) + 3) / ((s : ℝ) + 2) - 1 = 1 / ((s : ℝ) + 2) := by
          field_simp
          ring
        linarith
      have hlog_add : Real.log ((s : ℝ) + 2) + Real.log (((s : ℝ) + 3) / ((s : ℝ) + 2)) =
          Real.log ((s : ℝ) + 3) := by
        rw [Real.log_div (by positivity) (by positivity)]
        ring
      simp only [limitSeq]
      push_cast
      have : (s : ℝ) + 1 + 2 = (s : ℝ) + 3 := by ring
      rw [this]
      linarith

private lemma limitSeq_lt_harmonic {s : ℕ} (hs : 1 ≤ s) :
    limitSeq s < (harmonic (s + 1) : ℝ) := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp only [limitSeq]
      have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by
        simp [harmonic, Finset.sum_range_succ]
        norm_num
      rw [hh2]
      have he : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.exp_one_gt_d9]
      have hinv : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (by norm_num) he
      linarith
    · have hih := ih hs_pos
      have hlog := log_le_limitSeq hs_pos
      have hexp_le : Real.exp (-limitSeq s) ≤ ((s : ℝ) + 2)⁻¹ := by
        have h1 : Real.exp (-limitSeq s) ≤ Real.exp (-Real.log ((s : ℝ) + 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-Real.log ((s : ℝ) + 2)) = ((s : ℝ) + 2)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
        linarith
      have hharm_succ : (harmonic (s + 2) : ℝ) = (harmonic (s + 1) : ℝ) + ((s : ℝ) + 2)⁻¹ := by
        simp only [harmonic, Finset.sum_range_succ]
        push_cast
        ring_nf
      simp only [limitSeq]
      linarith

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma abs_exp_sub_derivative_le (n : ℕ) {x M : ℝ} (hx : |x| ≤ M) :
    |Real.exp x - derivative n x| ≤ Real.exp M - derivative n M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg x) hx
  have hsum_x := hasSum_exp_real x
  have hsum_M := hasSum_exp_real M
  have htail_x : HasSum (fun j : ℕ => x ^ (j + n) / ((j + n).factorial : ℝ))
      (Real.exp x - derivative n x) := by
    have h := (hasSum_nat_add_iff' n).mpr hsum_x
    simpa [derivative] using h
  have htail_M : HasSum (fun j : ℕ => M ^ (j + n) / ((j + n).factorial : ℝ))
      (Real.exp M - derivative n M) := by
    have h := (hasSum_nat_add_iff' n).mpr hsum_M
    simpa [derivative] using h
  have hbound : ∀ j : ℕ,
      ‖x ^ (j + n) / ((j + n).factorial : ℝ)‖ ≤ M ^ (j + n) / ((j + n).factorial : ℝ) := by
    intro j
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((j + n).factorial : ℝ))]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (j + n)) (by positivity)
  have hsum_norm : Summable (fun j : ℕ => ‖x ^ (j + n) / ((j + n).factorial : ℝ)‖) :=
    htail_M.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have h1 : ‖Real.exp x - derivative n x‖ ≤
      ∑' j, ‖x ^ (j + n) / ((j + n).factorial : ℝ)‖ := by
    rw [← htail_x.tsum_eq]
    exact norm_tsum_le_tsum_norm hsum_norm
  have h2 : ∑' j, ‖x ^ (j + n) / ((j + n).factorial : ℝ)‖ ≤ Real.exp M - derivative n M := by
    rw [← htail_M.tsum_eq]
    exact hsum_norm.tsum_le_tsum hbound htail_M.summable
  have hnorm : ‖Real.exp x - derivative n x‖ ≤ Real.exp M - derivative n M := le_trans h1 h2
  simpa [Real.norm_eq_abs] using hnorm

private lemma tendsto_derivative {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (nhds y)) :
    Tendsto (fun n => derivative n (x n)) atTop (nhds (Real.exp y)) := by
  set M := |y| + 1
  have hball : ∀ᶠ n in atTop, |x n| ≤ M := by
    filter_upwards [hx.eventually (Metric.ball_mem_nhds y zero_lt_one)] with n hn
    rw [Real.dist_eq] at hn
    have : |x n| ≤ |x n - y| + |y| := by
      calc |x n| = |(x n - y) + y| := by ring_nf
        _ ≤ |x n - y| + |y| := abs_add_le _ _
    linarith
  have hM_tend : Tendsto (fun n => Real.exp M - derivative n M) atTop (nhds 0) := by
    have h := (hasSum_exp_real M).tendsto_sum_nat
    have h' : Tendsto (fun n => Real.exp M - derivative n M) atTop (nhds (Real.exp M - Real.exp M)) :=
      tendsto_const_nhds.sub h
    simpa using h'
  have hexp_tend : Tendsto (fun n => |Real.exp (x n) - Real.exp y|) atTop (nhds 0) := by
    have h : Tendsto (fun n => Real.exp (x n) - Real.exp y) atTop (nhds 0) := by
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp hx).sub
        (tendsto_const_nhds (x := Real.exp y))
    simpa using h.abs
  have hsum_tend : Tendsto (fun n => (Real.exp M - derivative n M) + |Real.exp (x n) - Real.exp y|)
      atTop (nhds 0) := by
    simpa using hM_tend.add hexp_tend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum_tend
  filter_upwards [hball] with n hn
  rw [Real.norm_eq_abs]
  calc
    |derivative n (x n) - Real.exp y|
        = |(derivative n (x n) - Real.exp (x n)) + (Real.exp (x n) - Real.exp y)| := by ring_nf
    _ ≤ |derivative n (x n) - Real.exp (x n)| + |Real.exp (x n) - Real.exp y| := abs_add_le _ _
    _ = |Real.exp (x n) - derivative n (x n)| + |Real.exp (x n) - Real.exp y| := by rw [abs_sub_comm]
    _ ≤ (Real.exp M - derivative n M) + |Real.exp (x n) - Real.exp y| := by
      linarith [abs_exp_sub_derivative_le n hn]

private lemma tendsto_iterate (s : ℕ) :
    Tendsto (fun n => iterate n s) atTop (nhds (limitSeq s)) := by
  induction s with
  | zero =>
    simp [iterate, limitSeq]
  | succ s ih =>
    simp only [iterate, limitSeq]
    have hd := tendsto_derivative ih
    have hinv : Tendsto (fun n => 1 / derivative n (iterate n s)) atTop
        (nhds (Real.exp (-limitSeq s))) := by
      simpa [Real.exp_neg, one_div] using hd.inv₀ (Real.exp_ne_zero (limitSeq s))
    exact ih.add hinv

private lemma tendsto_sInf_crossings :
    Tendsto (fun n => sInf (crossings n)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 2 K,
      iterate n (k - 1) < (harmonic k : ℝ) := by
    rw [eventually_all_finset]
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm1 : 1 ≤ k - 1 := by omega
    have hlt : limitSeq (k - 1) < (harmonic k : ℝ) := by
      have := limitSeq_lt_harmonic hkm1
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
    exact (tendsto_iterate (k - 1)).eventually (gt_mem_nhds hlt)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  obtain ⟨N, hN⟩ := (hall.and hpos).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hlt_all, hn_pos⟩ := hN n hn
  apply le_csInf (crossings_nonempty n hn_pos)
  intro k hk
  by_contra hltK
  push Not at hltK
  have hk1 : 1 ≤ k := hk.1
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have h1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
    have h2 : iterate n 0 = 1 := rfl
    linarith [hk.2]
  · have hk_mem : k ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨hk2, le_of_lt hltK⟩
    have hcontra := hlt_all k hk_mem
    linarith [hk.2]

end OMA.S_oeis_a348126

theorem OMA.solution : type_of% @OMA.S_oeis_a348126.main := by
  exact ⟨OMA.S_oeis_a348126.crossings_nonempty, OMA.S_oeis_a348126.tendsto_sInf_crossings⟩
