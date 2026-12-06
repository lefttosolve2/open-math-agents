import OMAStatements.S_oeis_a254311
/- Reduce membership in the array to a comparison of powers of two and three. -/

namespace A254311Gap

def Statement : Prop :=
  ∀ t n : ℕ, 0 < t → 3 ^ t < 2 ^ (n + t) →
    3 ^ t + 2 ^ n ≤ 2 ^ (n + t) + 1

private def firstUpperRow (t : ℕ) : ℕ := Nat.log 2 (3 ^ t) + 1 - t

private theorem checkedSmall : ∀ t : Fin 128,
    3 ^ t.val + 2 ^ firstUpperRow t.val ≤ 2 ^ (firstUpperRow t.val + t.val) + 1 := by
  decide +kernel

theorem gapSmall (t n : ℕ) (ht : t < 128) (hlt : 3 ^ t < 2 ^ (n + t)) :
    3 ^ t + 2 ^ n ≤ 2 ^ (n + t) + 1 := by
  have hrow : firstUpperRow t ≤ n := by
    have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (by positivity : 3 ^ t ≠ 0)).2 hlt
    unfold firstUpperRow
    omega
  have hsmall := checkedSmall ⟨t, ht⟩
  change 3 ^ t + 2 ^ firstUpperRow t ≤ 2 ^ (firstUpperRow t + t) + 1 at hsmall
  rw [pow_add] at hsmall ⊢
  have hpow : 2 ^ firstUpperRow t ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hrow
  have htpos : 1 ≤ (2 : ℕ) ^ t := Nat.one_le_pow t 2 (by decide)
  have hmul := Nat.mul_le_mul_right (2 ^ t - 1) hpow
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one, mul_one] at hmul
  have hbase : (2 : ℕ) ^ firstUpperRow t ≤ 2 ^ firstUpperRow t * 2 ^ t := by
    simpa using Nat.mul_le_mul_left (2 ^ firstUpperRow t) htpos
  have hbig : (2 : ℕ) ^ n ≤ 2 ^ n * 2 ^ t := by
    simpa using Nat.mul_le_mul_left (2 ^ n) htpos
  omega

theorem violation_tiny (t n : ℕ) (ht : 0 < t) (hlt : 3 ^ t < 2 ^ (n + t))
    (h : 2 ^ (n + t) + 1 < 3 ^ t + 2 ^ n) :
    0 < (n : ℝ) * Real.log 2 - (t : ℝ) * Real.log (3 / 2) ∧
      (n : ℝ) * Real.log 2 - (t : ℝ) * Real.log (3 / 2) < 2 / (2 : ℝ) ^ t := by
  have hltR : (3 : ℝ) ^ t < 2 ^ (n + t) := by exact_mod_cast hlt
  have hR : (2 : ℝ) ^ (n + t) + 1 < 3 ^ t + 2 ^ n := by exact_mod_cast h
  have hp : (0 : ℝ) < 2 ^ (n + t) := by positivity
  have hq : (0 : ℝ) < 3 ^ t := by positivity
  let d : ℝ := 1 - 3 ^ t / 2 ^ (n + t)
  have hd0 : 0 < d := sub_pos.mpr ((div_lt_one hp).2 hltR)
  have hd : d < (1 : ℝ) / 2 ^ t := by
    dsimp [d]
    have hrewrite : 1 - (3 : ℝ) ^ t / 2 ^ (n + t) =
        (2 ^ (n + t) - 3 ^ t) / 2 ^ (n + t) := by
      rw [sub_div, div_self hp.ne']
    rw [hrewrite, pow_add, div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [pow_add] at hR
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right (by linarith : (2 : ℝ) ^ n * 2 ^ t - 3 ^ t < 2 ^ n)
      (by positivity)) (by simp)
  have hhalf : (1 : ℝ) / 2 ^ t ≤ 1 / 2 := by
    have hp2 : (2 : ℝ) ^ 1 ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) (by simpa using hp2)
  have hpos : 0 < 1 - d := by linarith
  have hlog_le := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
  have hpowLog : (n + t : ℕ) * Real.log 2 - (t : ℝ) * Real.log 3 =
      Real.log (1 / (1 - d)) := by
    have heq : 1 - d = (3 : ℝ) ^ t / 2 ^ (n + t) := by dsimp [d]; ring
    rw [heq, Real.log_div one_ne_zero (div_ne_zero hq.ne' hp.ne'), Real.log_div hq.ne' hp.ne',
      Real.log_pow, Real.log_pow, Real.log_one, zero_sub, neg_sub]
  have hupper : Real.log (1 / (1 - d)) < 2 / (2 : ℝ) ^ t := by
    refine lt_of_le_of_lt hlog_le ?_
    have hstep : 1 / (1 - d) - 1 ≤ 2 * d := by
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hpos).2
      nlinarith [mul_nonneg hd0.le (show 0 ≤ 1 - 2 * d by linarith)]
    refine lt_of_le_of_lt hstep ?_
    calc
      2 * d < 2 * (1 / (2 : ℝ) ^ t) := mul_lt_mul_of_pos_left hd (by norm_num)
      _ = _ := by rw [mul_one_div]
  have hl' : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have heq : (n : ℝ) * Real.log 2 - (t : ℝ) * Real.log (3 / 2) = Real.log (1 / (1 - d)) := by
    rw [← hpowLog, hl']
    push_cast
    ring
  rw [heq]
  exact ⟨Real.log_pos ((one_lt_div hpos).2 (by linarith)), hupper⟩

end A254311Gap

/- The factorial combination with divisors 2, 3, 5 and 30 bounds the lcm needed for integration. -/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction

namespace A254311Chebyshev

noncomputable def logFac (n : ℕ) : ℝ := Real.log (n.factorial : ℝ)

theorem logFac_succ (n : ℕ) : logFac (n + 1) = logFac n + Real.log (n + 1) := by
  unfold logFac
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

theorem logFac_sum (n R : ℕ) (hR : n ≤ R) :
    logFac n = ∑ d ∈ Ioc 0 R, ((n / d : ℕ) : ℝ) * Λ d := by
  induction n with
  | zero => simp [logFac]
  | succ n ih =>
    rw [logFac_succ, ih (by omega)]
    have hdiv : (Ioc 0 R).filter (fun d => d ∣ n + 1) = (n + 1).divisors := by
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      exact ⟨fun hd => ⟨hd.2, by omega⟩,
        fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), (Nat.le_of_dvd (by omega) hd.1).trans hR⟩,
          hd.1⟩⟩
    have hsum : Real.log ((n + 1 : ℕ) : ℝ) = ∑ d ∈ Ioc 0 R, if d ∣ n + 1 then Λ d else 0 := by
      rw [← Finset.sum_filter, hdiv, vonMangoldt_sum]
    rw [← Nat.cast_one, ← Nat.cast_add, hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [Nat.succ_div]
    split_ifs <;> simp_all [Nat.cast_add, add_mul]

private def weight (k : ℕ) : ℤ := (k : ℤ) - (k / 2 : ℕ) - (k / 3 : ℕ) -
  (k / 5 : ℕ) + (k / 30 : ℕ)

private theorem weight_nonneg (k : ℕ) : 0 ≤ weight k := by
  have heq : weight k = weight (k % 30) := by
    unfold weight
    omega
  rw [heq]
  have hk : k % 30 < 30 := Nat.mod_lt _ (by decide)
  interval_cases (k % 30) <;> decide

private theorem weight_small (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 5) : 1 ≤ weight k := by
  interval_cases k <;> decide

noncomputable def T (n : ℕ) : ℝ :=
  logFac n - logFac (n / 2) - logFac (n / 3) - logFac (n / 5) + logFac (n / 30)

private theorem div_shift (n d k : ℕ) : n / k / d = n / d / k := by
  simp only [Nat.div_div_eq_div_mul, Nat.mul_comm k]

theorem T_sum (n : ℕ) : T n = ∑ d ∈ Ioc 0 n, (weight (n / d) : ℝ) * Λ d := by
  unfold T
  rw [logFac_sum n n le_rfl, logFac_sum (n / 2) n (Nat.div_le_self ..),
    logFac_sum (n / 3) n (Nat.div_le_self ..), logFac_sum (n / 5) n (Nat.div_le_self ..),
    logFac_sum (n / 30) n (Nat.div_le_self ..)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [div_shift n d 2, div_shift n d 3, div_shift n d 5, div_shift n d 30]
  simp only [weight, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

theorem chebyshev_step (n : ℕ) : Chebyshev.psi n ≤ T n + Chebyshev.psi (↑(n / 6) : ℝ) := by
  have hfilter : (Ioc 0 n).filter (fun d : ℕ => d ≤ n / 6) = Ioc 0 (n / 6) := by
    ext d
    have hh := Nat.div_le_self n 6
    simp only [mem_filter, mem_Ioc]
    omega
  rw [T_sum]
  simp only [Chebyshev.psi, Nat.floor_natCast]
  rw [← hfilter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hmem
  have hd := Finset.mem_Ioc.mp hmem
  split_ifs with hcut
  · nlinarith [vonMangoldt_nonneg (n := d), show 0 ≤ (weight (n / d) : ℝ) by exact_mod_cast weight_nonneg (n / d)]
  · have hstart : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd.1).2 (by simpa using hd.2)
    have hend : n / d ≤ 5 := by
      by_contra! h
      have : 6 ≤ n / d := by omega
      have hh := (Nat.le_div_iff_mul_le hd.1).1 this
      omega
    have hb : 1 ≤ (weight (n / d) : ℝ) := by exact_mod_cast weight_small _ hstart hend
    simpa using (mul_le_mul_of_nonneg_right hb (vonMangoldt_nonneg (n := d)))

noncomputable def primitive (x : ℝ) : ℝ := x * Real.log x - x

private theorem primitive_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) * Real.log x ≤ primitive y - primitive x ∧
      primitive y - primitive x ≤ (y - x) * Real.log y := by
  have hu := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hu
  have hu' := mul_le_mul_of_nonneg_left hu hx.le
  rw [show x * (y / x - 1) = y - x by field_simp] at hu'
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hl
  have hl' := mul_le_mul_of_nonneg_left hl hy.le
  rw [show y * (x / y - 1) = x - y by field_simp] at hl'
  unfold primitive
  constructor <;> linarith

theorem logFacBounds (n : ℕ) (hn : 1 ≤ n) :
    primitive n + 1 ≤ logFac n ∧ logFac n ≤ primitive n + 1 + Real.log n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => norm_num [primitive, logFac]
  | succ k ih =>
    have hinc := primitive_diff (show (0 : ℝ) < ((1 + k : ℕ) : ℝ) by positivity)
      (show (0 : ℝ) < ((1 + k + 1 : ℕ) : ℝ) by positivity)
    have heq : ((1 + k + 1 : ℕ) : ℝ) - ((1 + k : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [heq, one_mul, one_mul] at hinc
    rw [← Nat.add_assoc, logFac_succ]
    push_cast at ih hinc ⊢
    constructor <;> linarith [ih.1, ih.2, hinc.1, hinc.2]

private theorem primitive_floor_div (n d : ℕ) (hd : 1 ≤ d) (hnd : d ≤ n) :
    primitive ((n : ℝ) / d) - Real.log n ≤ primitive (↑(n / d) : ℝ) ∧
      primitive (↑(n / d) : ℝ) ≤ primitive ((n : ℝ) / d) := by
  have hq : 1 ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).2 (by simpa using hnd)
  have hqR : (1 : ℝ) ≤ ↑(n / d) := by exact_mod_cast hq
  have hdR : 0 < (d : ℝ) := by positivity
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlow : (↑(n / d) : ℝ) ≤ (n : ℝ) / d := by
    apply (le_div_iff₀ hdR).2
    exact_mod_cast Nat.div_mul_le_self n d
  have hhigh : (n : ℝ) / d < ↑(n / d) + 1 := by
    apply (div_lt_iff₀ hdR).2
    exact_mod_cast (show n < (n / d + 1) * d by
      simpa [mul_comm] using Nat.lt_mul_div_succ n (by omega : 0 < d))
  have hy : 0 < (n : ℝ) / d := div_pos hnR hdR
  have hlog := Real.log_nonneg hqR
  have hlog' := Real.log_nonneg (hqR.trans hlow)
  have hlog'' : Real.log ((n : ℝ) / d) ≤ Real.log n := by
    apply Real.log_le_log hy
    exact div_le_self hnR.le (by exact_mod_cast hd)
  have h := primitive_diff (show (0 : ℝ) < ↑(n / d) by linarith) hy
  constructor
  · nlinarith [mul_nonneg hlog' (show 0 ≤ 1 - ((n : ℝ) / d - ↑(n / d)) by linarith)]
  · nlinarith [mul_nonneg hlog (sub_nonneg.mpr hlow)]

private theorem primitive_div (x d : ℝ) (hx : 0 < x) (hd : 0 < d) :
    primitive (x / d) = primitive x / d - (x / d) * Real.log d := by
  unfold primitive
  rw [Real.log_div hx.ne' hd.ne']
  ring

private theorem log_coefficient :
    Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30 ≤ 37 / 40 := by
  have h2 : Real.log 2 < 694 / 1000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 : Real.log 3 < 11 / 10 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h5 : Real.log 5 < 161 / 100 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  linarith

theorem TBound (n : ℕ) (hn : 30 ≤ n) : T n ≤ (37 / 40 : ℝ) * n + 5 * Real.log n := by
  have hpos : 0 < (n : ℝ) := by positivity
  have hfac (d : ℕ) (hd : 1 ≤ d) (hnd : d ≤ n) :
      primitive ((n : ℝ) / d) + 1 - Real.log n ≤ logFac (n / d) ∧
        logFac (n / d) ≤ primitive ((n : ℝ) / d) + 1 + Real.log n := by
    have hb := primitive_floor_div n d hd hnd
    have hq : 1 ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).2 (by simpa using hnd)
    have hf := logFacBounds _ hq
    have ho : Real.log (↑(n / d) : ℝ) ≤ Real.log n := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.div_le_self n d)
    constructor <;> linarith [hb.1, hb.2, hf.1, hf.2]
  have h2 := hfac 2 (by omega) (by omega)
  have h3 := hfac 3 (by omega) (by omega)
  have h5 := hfac 5 (by omega) (by omega)
  have h30 := hfac 30 (by omega) hn
  have hf := logFacBounds n (by omega)
  have hterm : primitive n - primitive ((n : ℝ) / 2) - primitive ((n : ℝ) / 3) -
      primitive ((n : ℝ) / 5) + primitive ((n : ℝ) / 30) =
      n * (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) := by
    rw [primitive_div _ _ hpos (by norm_num), primitive_div _ _ hpos (by norm_num),
      primitive_div _ _ hpos (by norm_num), primitive_div _ _ hpos (by norm_num)]
    ring
  have hb := mul_le_mul_of_nonneg_left log_coefficient hpos.le
  unfold T
  norm_num at h2 h3 h5 h30
  linarith [h2.1, h3.1, h5.1, h30.2, hf.2]

theorem psiBound (n : ℕ) : Chebyshev.psi n ≤ (111 / 100 : ℝ) * n + 60 * Real.sqrt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hnR : 0 ≤ (n : ℝ) := by positivity
    have hs0 := Real.sqrt_nonneg (n : ℝ)
    have hsq := Real.sq_sqrt hnR
    by_cases hsmall : n < 30
    · have h0 := Chebyshev.psi_le_const_mul_self hnR
      have h2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).2 Real.exp_one_gt_two
      have h4 : Real.log 4 < 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
        linarith
      have hn' : (n : ℝ) < 36 := by exact_mod_cast (show n < 36 by omega)
      have hs6 : Real.sqrt n ≤ 6 := by nlinarith
      nlinarith [mul_nonneg hnR (show 0 ≤ 2 - Real.log 4 by linarith),
        mul_nonneg hs0 (show 0 ≤ 6 - Real.sqrt n by linarith)]
    have hn : 30 ≤ n := by omega
    have hlt : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
    have hih := ih (n / 6) hlt
    have hd : (↑(n / 6) : ℝ) ≤ (n : ℝ) / 6 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).2
      exact_mod_cast Nat.div_mul_le_self n 6
    have hs : Real.sqrt (↑(n / 6) : ℝ) ≤ Real.sqrt n / 2 := by
      have hs' := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ↑(n / 6))
      nlinarith [Real.sqrt_nonneg (↑(n / 6) : ℝ)]
    have hlog : Real.log n ≤ 2 * Real.sqrt n := by
      have hl := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt n by positivity)
      rw [← hsq, Real.log_pow]
      norm_num
      linarith
    linarith [TBound n hn, chebyshev_step n]

theorem lcmBound (n : ℕ) (hn : 16000000 ≤ n) : (n.lcmUpto : ℝ) ≤ (22 / 7 : ℝ) ^ n := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  have hnR : (16000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 4000 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hpsi := psiBound n
  have htran : Chebyshev.psi n ≤ (9 / 8 : ℝ) * n := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (show 0 ≤ Real.sqrt n - 4000 by linarith)]
  rw [Chebyshev.psi_eq_log_lcmUpto] at htran
  have hexp : Real.exp (9 / 8) < 22 / 7 := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by ring, Real.exp_add]
    have h8 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
    have he1 : Real.exp 1 < 11 / 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hh := mul_lt_mul_of_pos_right he1 (Real.exp_pos (1 / 8))
    norm_num at h8
    linarith
  have hlog : (9 / 8 : ℝ) ≤ Real.log (22 / 7) := (Real.le_log_iff_exp_le (by norm_num)).2 hexp.le
  apply (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos n : (0 : ℝ) < n.lcmUpto) (by positivity)).1
  rw [Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ n by positivity)]


end A254311Chebyshev

/- Exact rational intervals for the logarithms certify the intermediate range. -/

namespace A254311Medium

open Finset

private def partialSum (b : ℚ) : ℚ := ∑ i ∈ range 96, b ^ (i + 1) / (i + 1)

private theorem partial_error (b : ℚ) (h₀ : 0 ≤ b) (h₁ : b < 1) :
    |(partialSum b : ℝ) - Real.log ((1 - (b : ℝ))⁻¹)| ≤
      (b : ℝ) ^ 97 / (1 - (b : ℝ)) := by
  have hb₀ : (0 : ℝ) ≤ b := by exact_mod_cast h₀
  have hb₁ : (b : ℝ) < 1 := by exact_mod_cast h₁
  have hh := Real.abs_log_sub_add_sum_range_le (x := (b : ℝ)) (by rwa [abs_of_nonneg hb₀]) 96
  simpa [partialSum, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast,
    Real.log_inv, sub_neg_eq_add, abs_of_nonneg hb₀] using hh

private theorem log_two_interval :
    69314718055994530941723212 / (10 : ℝ) ^ 26 ≤ Real.log 2 ∧
    Real.log 2 ≤ 69314718055994530941723213 / (10 : ℝ) ^ 26 := by
  have h := partial_error (1 / 2) (by norm_num) (by norm_num)
  norm_num at h
  have hlo : (69314718055994530941723212 : ℚ) / 10 ^ 26 + 1 / 10 ^ 28 ≤ partialSum (1 / 2) := by
    decide +kernel
  have hhi : partialSum (1 / 2) ≤ (69314718055994530941723213 : ℚ) / 10 ^ 26 - 1 / 10 ^ 28 := by
    decide +kernel
  have hL : (69314718055994530941723212 : ℝ) / 10 ^ 26 + 1 / 10 ^ 28 ≤ (partialSum (1 / 2) : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).2 hlo
  have hU : (partialSum (1 / 2) : ℝ) ≤ (69314718055994530941723213 : ℝ) / 10 ^ 26 - 1 / 10 ^ 28 := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).2 hhi
  have h' := abs_le.mp h
  constructor <;> linarith [h'.1, h'.2]

private theorem log_three_halves_interval :
    40546510810816438197801311 / (10 : ℝ) ^ 26 ≤ Real.log (3 / 2) ∧
    Real.log (3 / 2) ≤ 40546510810816438197801312 / (10 : ℝ) ^ 26 := by
  have h := partial_error (1 / 3) (by norm_num) (by norm_num)
  norm_num at h
  have hlo : (40546510810816438197801311 : ℚ) / 10 ^ 26 + 1 / 10 ^ 28 ≤ partialSum (1 / 3) := by
    decide +kernel
  have hhi : partialSum (1 / 3) ≤ (40546510810816438197801312 : ℚ) / 10 ^ 26 - 1 / 10 ^ 28 := by
    decide +kernel
  have hL : (40546510810816438197801311 : ℝ) / 10 ^ 26 + 1 / 10 ^ 28 ≤ (partialSum (1 / 3) : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).2 hlo
  have hU : (partialSum (1 / 3) : ℝ) ≤ (40546510810816438197801312 : ℝ) / 10 ^ 26 - 1 / 10 ^ 28 := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).2 hhi
  have h' := abs_le.mp h
  constructor <;> linarith [h'.1, h'.2]

private theorem near : |(440541600217 : ℝ) * Real.log 2 - 753110839881 * Real.log (3 / 2)| ≤ 1 / 2 ^ 34 := by
  apply abs_le.mpr
  rcases log_two_interval with ⟨h2l, h2u⟩
  rcases log_three_halves_interval with ⟨h3l, h3u⟩
  constructor <;> linarith

theorem middle (n t : ℕ) (ht : 128 ≤ t) (htt : t ≤ 2 ^ 32)
    (hlo : 0 < (n : ℝ) * Real.log 2 - (t : ℝ) * Real.log (3 / 2))
    (hhi : (n : ℝ) * Real.log 2 - (t : ℝ) * Real.log (3 / 2) < 2 / (2 : ℝ) ^ t) : False := by
  let p : ℕ := 440541600217
  let q : ℕ := 753110839881
  let z : ℤ := (q : ℤ) * n - (p : ℤ) * t
  have hz : z ≠ 0 := by
    intro h
    have eq : q * n = p * t := by
      change (q : ℤ) * n - (p : ℤ) * t = 0 at h
      have he := sub_eq_zero.mp h
      exact_mod_cast he
    have hd : q ∣ p * t := ⟨n, eq.symm⟩
    have hcop : Nat.Coprime q p := by
      change Nat.Coprime 753110839881 440541600217
      decide +kernel
    have hh : q ∣ t := hcop.dvd_of_dvd_mul_left hd
    have ht0 : 0 < t := (by decide : 0 < 128).trans_le ht
    have hqt : q ≤ t := Nat.le_of_dvd ht0 hh
    have hq : 2 ^ 32 < q := by
      change 2 ^ 32 < 753110839881
      decide +kernel
    exact (not_lt_of_ge (hqt.trans htt)) hq
  let L := (n : ℝ) * Real.log 2 - (t : ℝ) * Real.log (3 / 2)
  let Δ := (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log (3 / 2)
  have hΔ : |Δ| ≤ 1 / 2 ^ 34 := near
  have hX : (z : ℝ) * Real.log 2 = (q : ℝ) * L - (t : ℝ) * Δ := by
    dsimp [L, Δ, z]
    push_cast
    ring
  have hUp : (q : ℝ) * L < 1 / 4 := by
    have hp : (2 : ℝ) ^ 128 ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
    have hr := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ 128) hp
    have hL : L < 2 / (2 : ℝ) ^ 128 := by
      change L < 2 / (2 : ℝ) ^ t at hhi
      have hrr := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
      simp only [mul_one_div] at hrr
      exact hhi.trans_le hrr
    have hq : (0 : ℝ) < q := by dsimp [q]; positivity
    exact (mul_lt_mul_of_pos_left hL hq).trans (by norm_num [q])
  have hUΔ : (t : ℝ) * |Δ| ≤ 1 / 4 := by
    have hT : (t : ℝ) ≤ 2 ^ 32 := by exact_mod_cast htt
    have htR : (0 : ℝ) ≤ t := by positivity
    exact (mul_le_mul hT hΔ (by positivity) (by positivity)).trans (by norm_num)
  have hLow : (1 / 2 : ℝ) < |(z : ℝ) * Real.log 2| := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have habs : (1 : ℝ) ≤ |(z : ℝ)| := by
      have hp : (0 : ℤ) < |z| := abs_pos.mpr hz
      have hi : (1 : ℤ) ≤ |z| := by simpa using Int.add_one_le_iff.mpr hp
      exact_mod_cast hi
    obtain ⟨h2, _⟩ := log_two_interval
    have hlog : (1 / 2 : ℝ) < Real.log 2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr habs) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  rw [hX] at hLow
  have hpos : (0 : ℝ) ≤ (q : ℝ) * L := mul_nonneg (by positivity) hlo.le
  have htri : |(q : ℝ) * L - (t : ℝ) * Δ| ≤ (q : ℝ) * L + (t : ℝ) * |Δ| := by
    calc
      _ = |(q : ℝ) * L + -((t : ℝ) * Δ)| := by rw [sub_eq_add_neg]
      _ ≤ |(q : ℝ) * L| + |-((t : ℝ) * Δ)| := abs_add_le _ _
      _ = _ := by rw [abs_neg, abs_of_nonneg hpos, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t)]
  have hsum := add_lt_add_of_lt_of_le hUp hUΔ
  rw [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num] at hsum
  exact (not_lt_of_ge (htri.trans hsum.le)) hLow


end A254311Medium

/- The integrals on [2, 3] and [3, 4] have the same logarithm coefficient.
Clearing denominators leaves signed errors of controlled size. -/

open Finset Polynomial MeasureTheory
open scoped Interval

namespace A254311Integral

private noncomputable def base : ℤ[X] := (C 2 - X) * (C 3 - X) ^ 2 * (C 4 - X)

private noncomputable def polynomial (m : ℕ) : ℤ[X] := (C 3 - X) * base ^ m

private noncomputable def integrand (m : ℕ) (x : ℝ) : ℝ :=
  (polynomial m).eval₂ (Int.castRingHom ℝ) x / x ^ (2 * m + 1)

private def lcm (m : ℕ) : ℕ := Nat.lcmUpto (2 * m + 1)

private def denominator (m : ℕ) : ℤ := (2 : ℤ) ^ m * (lcm m : ℤ)

private noncomputable def logCoefficient (m : ℕ) : ℤ := denominator m * (polynomial m).coeff (2 * m)

private theorem integrand_eq (m : ℕ) (x : ℝ) (hx : x ≠ 0) :
    integrand m x = (3 - x) / x * (((2 - x) * (3 - x) ^ 2 * (4 - x)) / x ^ 2) ^ m := by
  simp only [integrand, polynomial, base, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_C,
    eval₂_X, pow_add, pow_mul, pow_one, div_pow]
  simp only [map_ofNat]
  field_simp [hx]

private theorem base_bound (x : ℝ) (h2 : 2 ≤ x) (h4 : x ≤ 4) :
    |((2 - x) * (3 - x) ^ 2 * (4 - x)) / x ^ 2| ≤ 1 / 20 := by
  let y : ℝ := |x - 3|
  have hy : y ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy0 : 0 ≤ y := abs_nonneg _
  have hy₂ : y ^ 2 = (x - 3) ^ 2 := sq_abs _
  have hyp : 3 - y ≤ x := by dsimp [y]; linarith [neg_abs_le (x - 3)]
  have hpoly : 20 * y ^ 2 * (1 - y ^ 2) ≤ (3 - y) ^ 2 := by
    let u := y - 3 / 4
    have hu : -3 / 4 ≤ u := by dsimp [u]; linarith
    have hs := mul_nonneg (sq_nonneg u) (show 0 ≤ 60 * u + 45 by linarith)
    have hh := sq_nonneg (u - 3 / 28)
    dsimp [u] at hs hh
    nlinarith [sq_nonneg ((y - 3 / 4) ^ 2)]
  have heq : -((2 - x) * (3 - x) ^ 2 * (4 - x)) = y ^ 2 * (1 - y ^ 2) := by rw [hy₂]; ring
  rw [abs_div, abs_of_nonneg (sq_nonneg x), abs_of_nonpos, heq]
  · apply (div_le_iff₀ (by positivity : 0 < x ^ 2)).2
    have hh : (3 - y) ^ 2 ≤ x ^ 2 := by gcongr; linarith
    linarith
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
      (by linarith)

private theorem integrand_bound (m : ℕ) (x : ℝ) (h2 : 2 ≤ x) (h4 : x ≤ 4) :
    |integrand m x| ≤ (1 / 20 : ℝ) ^ m := by
  have hx : 0 < x := by linarith
  rw [integrand_eq _ _ hx.ne', abs_mul, abs_pow]
  have hl : |(3 - x) / x| ≤ 1 := by
    rw [abs_div, abs_of_pos hx, div_le_one hx, abs_le]
    constructor <;> linarith
  exact (mul_le_mul hl (pow_le_pow_left₀ (abs_nonneg _) (base_bound _ h2 h4) _)
    (by positivity) (by norm_num)).trans_eq (one_mul _)

private theorem baseDenominator (a : ℤ) (ha : a = 2 ∨ a = 3 ∨ a = 4) :
    C (a ^ 2) ∣ C 2 * base.comp (C a * X) := by
  rcases ha with rfl | rfl | rfl
  · refine ⟨C 2 * (1 - X) * (C 3 - C 2 * X) ^ 2 * (2 - X), ?_⟩
    simp [base, mul_comp, pow_comp, sub_comp, ofNat_comp]
    ring
  · refine ⟨C 2 * (C 2 - C 3 * X) * (1 - X) ^ 2 * (C 4 - C 3 * X), ?_⟩
    simp [base, mul_comp, pow_comp, sub_comp, ofNat_comp]
    ring
  · refine ⟨(1 - C 2 * X) * (C 3 - C 4 * X) ^ 2 * (1 - X), ?_⟩
    simp [base, mul_comp, pow_comp, sub_comp, ofNat_comp]
    ring

private theorem endpoint_dvd (m i : ℕ) (a : ℤ) (ha : a = 2 ∨ a = 3 ∨ a = 4) :
    a ^ (2 * m) ∣ (2 : ℤ) ^ m * (polynomial m).coeff i * a ^ i := by
  obtain ⟨p, hp⟩ := baseDenominator a ha
  have heq := congrArg (fun q : ℤ[X] => q ^ m * (C 3 - C a * X)) hp
  have hpoly : (C 2) ^ m * (polynomial m).comp (C a * X) = C (a ^ (2 * m)) *
      (p ^ m * (C 3 - C a * X)) := by
    simp only [mul_pow, ← C_pow, ← pow_mul] at heq
    rw [polynomial, mul_comp, sub_comp, C_comp, X_comp, pow_comp]
    simpa [C_pow, mul_left_comm, mul_comm, mul_assoc] using heq
  refine ⟨(p ^ m * (C 3 - C a * X)).coeff i, ?_⟩
  have h := congrArg (fun q : ℤ[X] => q.coeff i) hpoly
  simp only [← C_pow, coeff_C_mul, comp_C_mul_X_coeff] at h
  simpa [mul_assoc] using h

private theorem degree_bound (m : ℕ) : (polynomial m).natDegree ≤ 4 * m + 1 := by
  have h (a : ℤ) : (C a - X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hbase : base.natDegree ≤ 4 := by
    unfold base
    exact natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add (h 2)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (h 3))))) (h 4))
  unfold polynomial
  exact natDegree_mul_le.trans ((add_le_add (h 3) (natDegree_pow_le.trans
    (Nat.mul_le_mul_left m hbase))).trans (by omega))

private theorem nonneg_coeff_mul {p q : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) :
    ∀ i, 0 ≤ (p * q).coeff i := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun ij _ => mul_nonneg (hp ij.1) (hq ij.2))

private theorem nonneg_coeff_pow {p : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (n : ℕ) :
    ∀ i, 0 ≤ (p ^ n).coeff i := by
  induction n with
  | zero => intro i; simp only [pow_zero, coeff_one]; split_ifs <;> decide
  | succ n ih => rw [pow_succ]; exact nonneg_coeff_mul ih hp

private theorem coeff_bound (m : ℕ) :
    0 ≤ (polynomial m).coeff (2 * m) ∧ (polynomial m).coeff (2 * m) ≤ 4 * 240 ^ m := by
  let q : ℤ[X] := (polynomial m).comp (C (-1) * X)
  have h (a : ℤ) (ha : 0 ≤ a) : ∀ i, 0 ≤ (C a + X).coeff i := by
    intro i
    rw [coeff_add, coeff_C, coeff_X]
    split_ifs <;> omega
  have heq : q = (C 3 + X) * ((C 2 + X) * (C 3 + X) ^ 2 * (C 4 + X)) ^ m := by
    simp only [q, polynomial, base, mul_comp, pow_comp, sub_comp, C_comp, X_comp, C_neg, C_1,
      neg_mul, one_mul, sub_neg_eq_add]
  have hn : ∀ i, 0 ≤ q.coeff i := by
    rw [heq]
    exact nonneg_coeff_mul (h 3 (by decide)) (nonneg_coeff_pow (nonneg_coeff_mul
      (nonneg_coeff_mul (h 2 (by decide)) (nonneg_coeff_pow (h 3 (by decide)) 2)) (h 4 (by decide))) m)
  have hce : q.coeff (2 * m) = (polynomial m).coeff (2 * m) := by
    simp only [q, comp_C_mul_X_coeff, pow_mul, neg_one_sq, one_pow, mul_one]
  have hv : q.eval 1 = 4 * 240 ^ m := by rw [heq]; norm_num
  have hb (i : ℕ) : q.coeff i ≤ q.eval 1 := by
    rw [← eval₂_id, eval₂_eq_sum_range]
    simp only [RingHom.id_apply, one_pow, mul_one]
    by_cases hi : i ∈ range (q.natDegree + 1)
    · exact Finset.single_le_sum (fun j _ => hn j) hi
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi)]
      exact Finset.sum_nonneg (fun j _ => hn j)
  rw [← hce, ← hv]
  exact ⟨hn _, hb _⟩

private theorem positiveOn_uIcc {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.uIcc a b) : 0 < x := by
  rcases Set.mem_uIcc.mp hx with hx | hx
  · exact ha.trans_le hx.1
  · exact hb.trans_le hx.1

private theorem integrable_zpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℤ) :
    IntervalIntegrable (fun x : ℝ => x ^ n) volume a b := by
  exact (continuousOn_id.zpow₀ n (fun _ hx => Or.inl (positiveOn_uIcc ha hb hx).ne')).intervalIntegrable

private theorem zpow_endpoint_integer (m i : ℕ) (a : ℤ) (ha : a = 2 ∨ a = 3 ∨ a = 4) :
    ∃ z : ℤ, (2 : ℝ) ^ m * ((polynomial m).coeff i : ℝ) * (a : ℝ) ^ ((i : ℤ) - 2 * m) = z := by
  obtain ⟨z, hz⟩ := endpoint_dvd m i a ha
  have haR : (a : ℝ) ≠ 0 := by rcases ha with rfl | rfl | rfl <;> norm_num
  refine ⟨z, ?_⟩
  have hh : (2 : ℝ) ^ m * ((polynomial m).coeff i : ℝ) * (a : ℝ) ^ i = (a : ℝ) ^ (2 * m) * z := by
    exact_mod_cast hz
  have hpow : (a : ℝ) ^ ((i : ℤ) - 2 * m) = (a : ℝ) ^ i / (a : ℝ) ^ (2 * m) := by
    rw [zpow_sub₀ haR, zpow_natCast]
    norm_cast
  rw [hpow, ← mul_div_assoc, hh, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ haR)]

private theorem zpow_lcm (m i : ℕ) (hi : i ≤ 4 * m + 1) (h0 : i ≠ 2 * m) :
    (i : ℤ) - 2 * m ∣ (lcm m : ℤ) := by
  let e : ℤ := (i : ℤ) - 2 * m
  have hp : 0 < e.natAbs := by
    apply Int.natAbs_pos.mpr
    dsimp [e]
    omega
  have hbd : e.natAbs ≤ 2 * m + 1 := by dsimp [e]; omega
  have hd : e.natAbs ∣ lcm m := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp, hbd⟩)
  exact Int.natAbs_dvd_natAbs.mp hd

private theorem offDiagonal (m i : ℕ) (hi : i ≤ 4 * m + 1) (h0 : i ≠ 2 * m)
    (a b : ℤ) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : b = 2 ∨ b = 3 ∨ b = 4) :
    ∃ z : ℤ, (denominator m : ℝ) * ((polynomial m).coeff i : ℝ) *
      (∫ x : ℝ in (a : ℝ)..(b : ℝ), x ^ ((i : ℤ) - 2 * m - 1)) = z := by
  let e := (i : ℤ) - 2 * m
  have he : e ≠ 0 := by dsimp [e]; omega
  have haR : 0 < (a : ℝ) := by rcases ha with rfl | rfl | rfl <;> norm_num
  have hbR : 0 < (b : ℝ) := by rcases hb with rfl | rfl | rfl <;> norm_num
  obtain ⟨k, hk⟩ := zpow_lcm m i hi h0
  obtain ⟨u, hu⟩ := zpow_endpoint_integer m i a ha
  obtain ⟨v, hv⟩ := zpow_endpoint_integer m i b hb
  have heq : (∫ x : ℝ in (a : ℝ)..(b : ℝ), x ^ (e - 1)) =
      ((b : ℝ) ^ e - (a : ℝ) ^ e) / (e : ℝ) := by
    have h := integral_zpow (a := (a : ℝ)) (b := (b : ℝ)) (n := e - 1)
      (Or.inr ⟨by omega, fun hx => (lt_irrefl 0) (positiveOn_uIcc haR hbR hx)⟩)
    simpa using h
  have hkR : (lcm m : ℝ) = (e : ℝ) * (k : ℝ) := by
    change (lcm m : ℤ) = e * k at hk
    simpa only [Int.cast_natCast, Int.cast_mul] using congrArg (Int.cast : ℤ → ℝ) hk
  refine ⟨k * (v - u), ?_⟩
  rw [show (i : ℤ) - 2 * m - 1 = e - 1 by rfl, heq]
  push_cast [denominator]
  rw [hkR]
  have hne : (e : ℝ) ≠ 0 := by exact_mod_cast he
  field_simp [hne]
  change (2 : ℝ) ^ m * ((polynomial m).coeff i : ℝ) * (a : ℝ) ^ e = u at hu
  change (2 : ℝ) ^ m * ((polynomial m).coeff i : ℝ) * (b : ℝ) ^ e = v at hv
  linear_combination (k : ℝ) * hv - (k : ℝ) * hu

private theorem approximation_integer (m : ℕ) (a b : ℤ)
    (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : b = 2 ∨ b = 3 ∨ b = 4) :
    ∃ z : ℤ, (logCoefficient m : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) -
      (denominator m : ℝ) * (∫ x : ℝ in (a : ℝ)..(b : ℝ), integrand m x) = z := by
  let P := polynomial m
  let D := (denominator m : ℝ)
  let I := range (4 * m + 2)
  let E (i : ℕ) : ℤ := (i : ℤ) - 2 * m - 1
  let f (i : ℕ) (x : ℝ) := (P.coeff i : ℝ) * x ^ E i
  have haR : 0 < (a : ℝ) := by rcases ha with rfl | rfl | rfl <;> norm_num
  have hbR : 0 < (b : ℝ) := by rcases hb with rfl | rfl | rfl <;> norm_num
  have hfun (x : ℝ) (hx : x ∈ Set.uIcc (a : ℝ) (b : ℝ)) : integrand m x = ∑ i ∈ I, f i x := by
    have hn := (positiveOn_uIcc haR hbR hx).ne'
    have hd : P.natDegree < 4 * m + 2 := Nat.lt_succ_of_le (degree_bound m)
    unfold integrand
    change P.eval₂ (Int.castRingHom ℝ) x / x ^ (2 * m + 1) = _
    rw [eval₂_eq_sum_range' _ hd, sum_div]
    apply sum_congr rfl
    intro i _
    change (P.coeff i : ℝ) * x ^ i / x ^ (2 * m + 1) = (P.coeff i : ℝ) * x ^ E i
    have he : E i = (i : ℤ) - ((2 * m + 1 : ℕ) : ℤ) := by dsimp [E]; ring
    rw [he, zpow_sub₀ hn, zpow_natCast, zpow_natCast, mul_div_assoc]
  have hf : ∀ i ∈ I, IntervalIntegrable (f i) volume (a : ℝ) (b : ℝ) := by
    intro i _
    exact (integrable_zpow haR hbR (E i)).const_mul (P.coeff i : ℝ)
  let term (i : ℕ) := D * (P.coeff i : ℝ) * (∫ x : ℝ in (a : ℝ)..(b : ℝ), x ^ E i)
  have hsum : D * (∫ x : ℝ in (a : ℝ)..(b : ℝ), integrand m x) = ∑ i ∈ I, term i := by
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_finsetSum hf, mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [f, term]
    rw [intervalIntegral.integral_const_mul, mul_assoc]
  have hcenter : term (2 * m) = (logCoefficient m : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) := by
    have he : E (2 * m) = -1 := by dsimp [E]; ring
    dsimp [term]
    rw [he, show (fun x : ℝ => x ^ (-1 : ℤ)) = fun x => x⁻¹ by ext; simp, integral_inv_of_pos haR hbR]
    simp only [logCoefficient, Int.cast_mul, D, P]
  have hc : 2 * m ∈ I := Finset.mem_range.mpr (by omega)
  have hz (i : ℕ) (hi : i ∈ I.erase (2 * m)) : ∃ z : ℤ, term i = z := by
    have ht := Finset.mem_erase.mp hi
    exact offDiagonal m i (by have := Finset.mem_range.mp ht.2; omega) ht.1 a b ha hb
  classical
  let u (i : ℕ) : ℤ := if hi : i ∈ I.erase (2 * m) then Classical.choose (hz i hi) else 0
  have hu : ∑ i ∈ I.erase (2 * m), term i = (∑ i ∈ I.erase (2 * m), u i : ℤ) := by
    push_cast
    apply sum_congr rfl
    intro i hi
    dsimp only [u]
    rw [dif_pos hi]
    exact Classical.choose_spec (hz i hi)
  refine ⟨-∑ i ∈ I.erase (2 * m), u i, ?_⟩
  rw [← sum_erase_add I term hc, hu, hcenter] at hsum
  change (logCoefficient m : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) -
    D * (∫ x in (a : ℝ)..(b : ℝ), integrand m x) = _
  rw [Int.cast_neg]
  linarith

private theorem integrable (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (integrand m) volume a b := by
  unfold integrand
  apply ContinuousOn.intervalIntegrable
  apply ((polynomial m).continuous_eval₂ (Int.castRingHom ℝ)).continuousOn.div
    (continuous_id.pow _).continuousOn
  intro x hx
  exact pow_ne_zero _ (positiveOn_uIcc ha hb hx).ne'

private theorem integral_left_pos (m : ℕ) (hm : Even m) :
    0 < ∫ x : ℝ in (2 : ℝ)..3, integrand m x := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (integrable m (by norm_num) (by norm_num))
    ?_ (by norm_num)
  intro x hx
  have hx2 : 2 < x := hx.1
  have hx3 : x < 3 := hx.2
  have hpos : 0 < x := by linarith
  rw [integrand_eq _ _ hpos.ne']
  apply mul_pos (div_pos (by linarith) hpos)
  apply hm.pow_pos
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith)))
    (by linarith)) (pow_ne_zero _ hpos.ne')

private theorem integral_right_nonpos (m : ℕ) (hm : Even m) :
    (∫ x : ℝ in (3 : ℝ)..4, integrand m x) ≤ 0 := by
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  have hx3 : 3 ≤ x := hx.1
  have hx4 : x ≤ 4 := hx.2
  have hpos : 0 < x := by linarith
  rw [integrand_eq _ _ hpos.ne', neg_nonneg]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)
    (hm.pow_nonneg _)

private theorem integral_bound (m : ℕ) (a : ℝ) (ha2 : 2 ≤ a) (ha3 : a ≤ 3) :
    |∫ x : ℝ in a..(a + 1), integrand m x| ≤ (1 / 20 : ℝ) ^ m := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := (1 / 20 : ℝ) ^ m) (f := integrand m) (fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      rw [Real.norm_eq_abs]
      exact integrand_bound m x (by linarith [hx.1]) (by linarith [hx.2]))
  have heq : a + 1 - a = 1 := by ring
  simpa [Real.norm_eq_abs, heq] using h

theorem approximation (m : ℕ) (hm : Even m)
    (hlcm : (lcm m : ℝ) ≤ (22 / 7 : ℝ) ^ (2 * m + 1)) :
    ∃ C U V : ℤ, 0 ≤ C ∧ (C : ℝ) ≤ 2 ^ (13 * m + 4) ∧
      0 < (C : ℝ) * Real.log (3 / 2) - (U : ℝ) ∧
      (C : ℝ) * Real.log (3 / 2) - (U : ℝ) ≤ (22 / 7 : ℝ) * (242 / 245 : ℝ) ^ m ∧
      0 ≤ (V : ℝ) - (C : ℝ) * Real.log (4 / 3) ∧
      (V : ℝ) - (C : ℝ) * Real.log (4 / 3) ≤ (22 / 7 : ℝ) * (242 / 245 : ℝ) ^ m := by
  obtain ⟨U, hu⟩ := approximation_integer m 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl))
  obtain ⟨V, hv⟩ := approximation_integer m 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  norm_num only [Int.cast_ofNat] at hu hv
  let D : ℝ := denominator m
  have hD : 0 < D := by
    have hL : (0 : ℝ) < (lcm m : ℝ) := by exact_mod_cast Nat.lcmUpto_pos (2 * m + 1)
    dsimp [D, denominator]
    push_cast
    positivity
  have hD' : D ≤ (22 / 7 : ℝ) * (2 * (22 / 7 : ℝ) ^ 2) ^ m := by
    dsimp [D, denominator]
    push_cast
    calc
      _ ≤ (2 : ℝ) ^ m * (22 / 7 : ℝ) ^ (2 * m + 1) := by gcongr
      _ = _ := by rw [pow_add, pow_mul, pow_one, mul_pow]; ring
  have hC0 : 0 ≤ logCoefficient m := by
    unfold logCoefficient
    have hi : 0 ≤ denominator m := by
      have h : (0 : ℝ) ≤ (denominator m : ℝ) := hD.le
      exact_mod_cast h
    exact mul_nonneg hi (coeff_bound m).1
  have hC : (logCoefficient m : ℝ) ≤ 2 ^ (13 * m + 4) := by
    have hc : ((polynomial m).coeff (2 * m) : ℝ) ≤ 4 * 240 ^ m := by exact_mod_cast (coeff_bound m).2
    rw [logCoefficient, Int.cast_mul]
    change D * ((polynomial m).coeff (2 * m) : ℝ) ≤ _
    calc
      _ ≤ ((22 / 7 : ℝ) * (2 * (22 / 7 : ℝ) ^ 2) ^ m) * (4 * 240 ^ m) := by
        exact mul_le_mul hD' hc (by exact_mod_cast (coeff_bound m).1) (by positivity)
      _ = (88 / 7 : ℝ) * ((2 * (22 / 7 : ℝ) ^ 2) ^ m * (240 : ℝ) ^ m) := by ring
      _ = (88 / 7 : ℝ) * (2 * (22 / 7 : ℝ) ^ 2 * 240) ^ m := by rw [← mul_pow]
      _ ≤ (2 : ℝ) ^ 4 * ((2 : ℝ) ^ 13) ^ m := by gcongr <;> norm_num
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hb : D * (1 / 20 : ℝ) ^ m ≤ (22 / 7 : ℝ) * (242 / 245 : ℝ) ^ m := by
    calc
      _ ≤ ((22 / 7 : ℝ) * (2 * (22 / 7 : ℝ) ^ 2) ^ m) * (1 / 20 : ℝ) ^ m := by gcongr
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
  have hl := integral_left_pos m hm
  have hr := integral_right_nonpos m hm
  have hle := integral_bound m 2 (by norm_num) (by norm_num)
  have hre := integral_bound m 3 (by norm_num) (by norm_num)
  norm_num at hle hre
  rw [abs_of_pos hl] at hle
  rw [abs_of_nonpos hr] at hre
  refine ⟨logCoefficient m, U, V, hC0, hC, ?_, ?_, ?_, ?_⟩
  · linarith [mul_pos hD hl]
  · linarith [le_trans (mul_le_mul_of_nonneg_left hle hD.le) hb]
  · linarith [mul_nonpos_of_nonneg_of_nonpos hD.le hr]
  · linarith [le_trans (mul_le_mul_of_nonneg_left hre hD.le) hb]


end A254311Integral

/- For large exponents the assumed gap would force an integer strictly between zero and one. -/

namespace A254311Large

private theorem small_error (t : ℕ) (ht : 2 ^ 32 ≤ t) :
    (22 / 7 : ℝ) * (t : ℝ) * (242 / 245 : ℝ) ^ (2 * (t / 64)) < 1 / 2 := by
  let k := t / 64
  let m := 2 * k
  have hmt : t ≤ 64 * m := by dsimp [m, k]; norm_num at ht; omega
  have hkp : 0 < k := by dsimp [k]; norm_num at ht; omega
  have hm0 : (0 : ℝ) < m := by dsimp [m]; positivity
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hbern := one_add_mul_le_pow (a := (3 / 242 : ℝ)) (by norm_num) k
  have hbase : (m : ℝ) / 242 ≤ (245 / 242 : ℝ) ^ k := by
    norm_num at hbern
    calc
      _ ≤ 1 + (k : ℝ) * (3 / 242 : ℝ) := by
        dsimp [m]
        push_cast
        linarith [show (0 : ℝ) ≤ k by positivity]
      _ ≤ _ := hbern
  have hsquare : ((m : ℝ) / 242) ^ 2 ≤ (245 / 242 : ℝ) ^ m := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ m / 242) hbase 2
    rw [← pow_mul] at h
    simpa [m, mul_comm] using h
  have hratio : (242 / 245 : ℝ) ^ m ≤ (242 / (m : ℝ)) ^ 2 := by
    calc
      _ = 1 / ((245 / 242 : ℝ) ^ m) := by rw [one_div, ← inv_pow]; norm_num
      _ ≤ 1 / (((m : ℝ) / 242) ^ 2) := one_div_le_one_div_of_le (by positivity) hsquare
      _ = _ := by rw [one_div, ← inv_pow, inv_div]
  have hmR : (t : ℝ) ≤ 64 * (m : ℝ) := by exact_mod_cast hmt
  have hratio' : (242 / (m : ℝ)) ^ 2 ≤ (15488 / (t : ℝ)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hm0 ht0]
    linarith
  change (22 / 7 : ℝ) * (t : ℝ) * (242 / 245 : ℝ) ^ m < 1 / 2
  calc
    _ ≤ (22 / 7 : ℝ) * (t : ℝ) * (15488 / (t : ℝ)) ^ 2 := by
      exact mul_le_mul_of_nonneg_left (hratio.trans hratio') (by positivity)
    _ = (22 / 7 : ℝ) * 15488 ^ 2 / (t : ℝ) := by field_simp
    _ < _ := by
      apply (div_lt_iff₀ ht0).2
      have htr : (2 : ℝ) ^ 32 ≤ t := by exact_mod_cast ht
      linarith

theorem large (n t : ℕ) (ht : 2 ^ 32 ≤ t)
    (hlo : 0 < (n : ℝ) * Real.log 2 - (t : ℝ) * Real.log (3 / 2))
    (hhi : (n : ℝ) * Real.log 2 - (t : ℝ) * Real.log (3 / 2) < 2 / (2 : ℝ) ^ t) : False := by
  let m := 2 * (t / 64)
  let L := (n : ℝ) * Real.log 2 - (t : ℝ) * Real.log (3 / 2)
  have hLpos : 0 < L := hlo
  have hn0 : 0 < n := by
    by_contra! h
    have hn : n = 0 := by omega
    subst n
    norm_num at hlo
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2), show (0 : ℝ) ≤ t by positivity]
  have log_parts : Real.log 2 = Real.log (3 / 2) + Real.log (4 / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hL : L = (n : ℝ) * Real.log (4 / 3) - ((t : ℝ) - n) * Real.log (3 / 2) := by
    dsimp [L]
    rw [log_parts]
    ring
  have ht2 : n < t := by
    by_contra! h
    have hnt : (t : ℝ) ≤ n := by exact_mod_cast h
    have hln : (1 / 8 : ℝ) < Real.log (4 / 3) := by
      apply (Real.lt_log_iff_exp_lt (by norm_num)).2
      have hle := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
      exact hle.trans_lt (by norm_num)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have he : (1 / 8 : ℝ) < L := by
      rw [hL]
      nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (by positivity : 0 ≤ Real.log (4 / 3)),
        mul_nonneg (sub_nonneg.mpr hnt) (by positivity : 0 ≤ Real.log (3 / 2))]
    have hp : (2 : ℝ) ^ 4 ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (by norm_num at ht; omega)
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 4) hp
    change L < 2 / (2 : ℝ) ^ t at hhi
    have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
    simp only [mul_one_div] at hh'
    norm_num at hh'
    linarith only [he, hhi, hh']
  have hm : Even m := ⟨t / 64, by dsimp [m]; omega⟩
  have hcut : 16000000 ≤ 2 * m + 1 := by dsimp [m]; norm_num at ht; omega
  obtain ⟨C,U,V,hC0,hC,hU0,hU,hV0,hV⟩ :=
    A254311Integral.approximation m hm (A254311Chebyshev.lcmBound (2 * m + 1) hcut)
  let ε := (22 / 7 : ℝ) * (242 / 245 : ℝ) ^ m
  let Uerr := (C : ℝ) * Real.log (3 / 2) - (U : ℝ)
  let Verr := (V : ℝ) - (C : ℝ) * Real.log (4 / 3)
  have htR : 0 < (t : ℝ) - n := by exact sub_pos.mpr (by exact_mod_cast ht2)
  let J : ℤ := (n : ℤ) * V - ((t : ℤ) - n) * U
  have hJ : (J : ℝ) = (C : ℝ) * L + ((t : ℝ) - n) * Uerr + (n : ℝ) * Verr := by
    dsimp [J, Uerr, Verr]
    push_cast
    rw [hL]
    ring
  have hJC : (C : ℝ) * L ≤ 1 / 4 := by
    have hsmall : 13 * m + 7 ≤ t := by dsimp [m]; norm_num at ht; omega
    have hpow : (2 : ℝ) ^ (13 * m + 7) ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) hsmall
    change L < 2 / (2 : ℝ) ^ t at hhi
    calc
      _ ≤ (2 : ℝ) ^ (13 * m + 4) * (2 / (2 : ℝ) ^ t) :=
        mul_le_mul hC hhi.le hLpos.le (by positivity)
      _ ≤ 1 / 4 := by
        rw [← mul_div_assoc, ← pow_succ, div_le_iff₀ (by positivity)]
        rw [show 13 * m + 7 = (13 * m + 4 + 1) + 2 by omega, pow_add] at hpow
        linarith
  have hJerr : ((t : ℝ) - n) * Uerr + (n : ℝ) * Verr < 1 / 2 := by
    calc
      _ ≤ ((t : ℝ) - n) * ε + (n : ℝ) * ε :=
        add_le_add (mul_le_mul_of_nonneg_left hU htR.le) (mul_le_mul_of_nonneg_left hV (by positivity))
      _ = (22 / 7 : ℝ) * (t : ℝ) * (242 / 245 : ℝ) ^ m := by dsimp [ε]; ring
      _ < _ := small_error t ht
  have hJpos : 0 < (J : ℝ) := by
    rw [hJ]
    have hc : (0 : ℝ) ≤ C := by exact_mod_cast hC0
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg hc hLpos.le) (mul_pos htR hU0))
      (mul_nonneg (by positivity) hV0)
  have hJle : (J : ℝ) < 1 := by rw [hJ]; linarith
  have hpos : (0 : ℤ) < J := by exact_mod_cast hJpos
  have hlt : J < 1 := by exact_mod_cast hJle
  omega


end A254311Large

/- The 2-adic valuation of 3m - 2 determines the row, and the remaining factor determines the column. -/

namespace A254311Proof

open OMA.S_oeis_a254311

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem a_ge_two_mul (n : ℕ) : 2 * n ≤ a n := by
  unfold a
  apply Nat.le_floor
  have hpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hcmp : 2 * Real.log (3 / 2) ≤ Real.log 3 := by
    simpa [Real.log_pow] using
      (Real.log_le_log (show (0 : ℝ) < (3 / 2) ^ 2 by positivity)
        (show ((3 : ℝ) / 2) ^ 2 ≤ 3 by norm_num))
  rw [le_div_iff₀ hpos]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hcmp)]

private noncomputable def threshold (n : ℕ) : ℕ := a n - n + 1

private theorem threshold_add (n : ℕ) (hn : 1 ≤ n) : n - 1 + threshold n = a n := by
  have := a_ge_two_mul n
  unfold threshold
  omega

private theorem threshold_le_iff (n t : ℕ) :
    threshold n ≤ t ↔ 2 ^ (n + t) < (3 : ℕ) ^ t := by
  have ha := a_ge_two_mul n
  have hiff : t + n ≤ a n ↔ (3 : ℕ) ^ t ≤ 2 ^ (n + t) := by
    let l := Real.log ((3 : ℝ) / 2)
    have hl : 0 < l := Real.log_pos (by norm_num)
    have hl' : l = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
    have hnlog : 0 ≤ (n : ℝ) * Real.log 3 / l := by positivity
    change t + n ≤ ⌊(n : ℝ) * Real.log 3 / l⌋₊ ↔ _
    rw [Nat.le_floor_iff hnlog, le_div_iff₀ hl]
    have hlog := Real.log_le_log_iff (by positivity : (0 : ℝ) < 3 ^ t)
      (by positivity : (0 : ℝ) < 2 ^ (n + t))
    rw [Real.log_pow, Real.log_pow] at hlog
    have hreal : (3 : ℝ) ^ t ≤ 2 ^ (n + t) ↔ (3 : ℕ) ^ t ≤ 2 ^ (n + t) := by
      exact_mod_cast (Iff.rfl : (3 : ℕ) ^ t ≤ 2 ^ (n + t) ↔ (3 : ℕ) ^ t ≤ 2 ^ (n + t))
    rw [← hreal, ← hlog, hl']
    push_cast
    constructor <;> intro h <;> linarith
  unfold threshold
  rw [← not_le, ← hiff]
  omega

private noncomputable def correction (n : ℕ) : ℤ :=
  if Even n then 0 else if Even (a n) then 1 else 2

private theorem correction_bounds (n : ℕ) : 0 ≤ correction n ∧ correction n ≤ 2 := by
  unfold correction
  split_ifs <;> norm_num

private theorem padic_odd (u : ℕ) (hu : Odd u) : padicValNat 2 u = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  simp [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff.mp hu]

private theorem rawMod (n : ℕ) (q : ℤ) (hn : 1 ≤ n) :
    3 ∣ (2 : ℤ) ^ a n * q - 2 ^ (n - 1) + 2 ↔ 3 ∣ q + correction n := by
  have hsign := (show (2 : ℤ) ≡ -1 [ZMOD 3] by decide)
  have hmod := (((hsign.pow (a n)).mul_right q).sub (hsign.pow (n - 1))).add_right 2
  have hsign_n : (-1 : ℤ) ^ (n - 1) = -((-1 : ℤ) ^ n) := by
    have heq := (pow_succ (-1 : ℤ) (n - 1))
    rw [show n - 1 + 1 = n by omega] at heq
    linarith
  have hr := Int.modEq_iff_dvd.mp hmod
  rw [hsign_n, neg_one_pow_eq_ite, neg_one_pow_eq_ite] at hr
  unfold correction
  split at hr <;> split at hr <;> simp_all only [if_true, if_false] <;> omega

private theorem arrayIdentity (n k : ℕ) (hn : 1 ≤ n) :
    3 * A n k - 2 = 2 ^ (n - 1) *
      (2 ^ threshold n * (3 * (k : ℤ) - correction n) - 1) := by
  let q : ℤ := 3 * (k : ℤ) - correction n
  have hA : A n k = ((2 : ℤ) ^ a n * q - 2 ^ (n - 1) + 2) / 3 := by
    have hs : (3 - (-1 : ℤ) ^ a n) * (1 - (-1 : ℤ) ^ n) / 2 = 2 * correction n := by
      simp only [neg_one_pow_eq_ite, correction]
      split_ifs <;> norm_num
    have hp : (2 : ℤ) ^ n = 2 ^ (n - 1) * 2 := by
      nth_rw 1 [show n = n - 1 + 1 by omega, pow_succ]
    unfold A
    rw [hs, hp]
    have heq : (2 : ℤ) ^ a n * (6 * (k : ℤ) - 2 * correction n) -
        2 ^ (n - 1) * 2 + 4 = ((2 : ℤ) ^ a n * q - 2 ^ (n - 1) + 2) * 2 := by
      dsimp [q]
      ring
    rw [heq, mul_comm _ 2, show (6 : ℤ) = 2 * 3 by decide,
      Int.mul_ediv_mul_of_pos _ _ (by decide : 0 < (2 : ℤ))]
  have hq : 3 ∣ q + correction n := by dsimp [q]; omega
  have hdvd := (rawMod n q hn).2 hq
  have hmul := Int.ediv_mul_cancel hdvd
  calc
    _ = (2 : ℤ) ^ a n * q - 2 ^ (n - 1) := by rw [hA]; linarith
    _ = _ := by rw [← threshold_add n hn, pow_add]; dsimp [q]; ring

private theorem oddFactor (n k : ℕ) (hk : 1 ≤ k) :
    ∃ u : ℕ, Odd u ∧ 0 < u ∧
      (u : ℤ) = 2 ^ threshold n * (3 * (k : ℤ) - correction n) - 1 := by
  let z : ℤ := 2 ^ threshold n * (3 * (k : ℤ) - correction n) - 1
  have hq : 1 ≤ 3 * (k : ℤ) - correction n := by
    have := correction_bounds n
    omega
  have hpow : (2 : ℤ) ≤ 2 ^ threshold n := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2)
      (show 1 ≤ threshold n by simp [threshold]))
  have hz : 0 < z := by
    dsimp [z]
    nlinarith [mul_nonneg (show 0 ≤ (2 : ℤ) ^ threshold n - 2 by omega)
      (show 0 ≤ 3 * (k : ℤ) - correction n - 1 by omega)]
  have heven : 2 ∣ (2 : ℤ) ^ threshold n :=
    dvd_pow_self _ (by simp [threshold])
  have hm := dvd_mul_of_dvd_left heven (3 * (k : ℤ) - correction n)
  have hcoe : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  refine ⟨z.toNat, ?_, by omega, hcoe⟩
  apply Nat.odd_iff.mpr
  dsimp [z] at hcoe
  omega

theorem array_injective : ∀ p q : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 → 1 ≤ q.1 → 1 ≤ q.2 →
    A p.1 p.2 = A q.1 q.2 → p = q := by
  rintro ⟨n,k⟩ ⟨m,l⟩ hn hk hm hl heq
  obtain ⟨u, huo, hup, hu⟩ := oddFactor n k hk
  obtain ⟨v, hvo, hvp, hv⟩ := oddFactor m l hl
  have hnId := arrayIdentity n k hn
  have hmId := arrayIdentity m l hm
  rw [← hu] at hnId
  rw [← hv] at hmId
  have hab : (2 : ℕ) ^ (n - 1) * u = 2 ^ (m - 1) * v := by
    have hh : (2 : ℤ) ^ (n - 1) * u = 2 ^ (m - 1) * v := hnId.symm.trans (by rw [heq, hmId])
    exact_mod_cast hh
  have hrow := congrArg (padicValNat 2) hab
  rw [padicValNat.mul (by positivity) hup.ne', padicValNat.mul (by positivity) hvp.ne',
    padicValNat.prime_pow, padicValNat.prime_pow, padic_odd u huo, padic_odd v hvo] at hrow
  have hr : n = m := by omega
  subst m
  have he : A n k = A n l := heq
  have hks := arrayIdentity n k hn
  have hls := arrayIdentity n l hn
  rw [he, hls, mul_right_inj' (by positivity : (2 : ℤ) ^ (n - 1) ≠ 0), sub_left_inj,
    mul_right_inj' (by positivity : (2 : ℤ) ^ threshold n ≠ 0)] at hks
  congr
  omega

private theorem quotient_eq (n u : ℕ) (hu : Odd u) (hup : 0 < u) :
    ((2 : ℕ) ^ n * u) / 2 ^ padicValNat 2 (2 ^ n * u) = u := by
  rw [padicValNat.mul (by positivity) hup.ne', padicValNat.prime_pow, padic_odd u hu, add_zero]
  exact Nat.mul_div_cancel_left _ (by positivity)

private theorem isMember (gap : A254311Gap.Statement) (m n u : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hu : Odd u) (hup : 0 < u) (hfactor : 3 * m - 2 = 2 ^ (n - 1) * u) :
    m < S m ↔ threshold n ≤ padicValNat 2 (1 + u) := by
  let t : ℕ := padicValNat 2 (1 + u)
  let z : ℕ := Nat.divMaxPow (1 + u) 2
  have hU : 2 ^ t * z = 1 + u := Nat.pow_padicValNat_mul_divMaxPow 2 (1 + u)
  have hz : 0 < z := by
    by_contra! h
    rw [show z = 0 by omega, mul_zero] at hU
    omega
  have hzo : Odd z := by
    apply Nat.odd_iff.mpr
    have hd := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (by omega : 1 + u ≠ 0)
    change ¬2 ∣ z at hd
    omega
  have ht : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, pow_zero, one_mul] at hU
    have hh := Nat.odd_iff.mp hzo
    have hh' := Nat.odd_iff.mp hu
    omega
  have hword : 3 * (4 * m - 3) + 1 = 2 ^ (n + 1) * u := by
    have hp : (2 : ℕ) ^ (n + 1) = 2 ^ (n - 1) * 4 := by
      rw [show n + 1 = n - 1 + 2 by omega, pow_add]
      norm_num
    rw [hp, mul_right_comm, ← hfactor]
    omega
  have hF : F (4 * m - 3) = u := by
    unfold F
    rw [hword]
    exact quotient_eq (n + 1) u hu hup
  have hzdiv : (1 + u) / 2 ^ t = z := by
    nth_rw 1 [← hU]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hS : S m = (3 + 3 ^ t * z) / 6 := by
    unfold S
    rw [hF]
    change (3 + 3 ^ t * ((1 + u) / 2 ^ t)) / 6 = _
    rw [hzdiv]
  have htwo : 2 ∣ 3 + 3 ^ t * z := by
    have hodd : Odd (3 ^ t * z) := (show Odd (3 : ℕ) by decide).pow.mul hzo
    have hh := Nat.odd_iff.mp hodd
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hthree : 3 ∣ 3 + 3 ^ t * z := by
    exact Nat.dvd_add (dvd_refl 3) (dvd_mul_of_dvd_left (dvd_pow_self 3 ht.ne') z)
  have hdiv : 6 ∣ 3 + 3 ^ t * z := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd htwo hthree
  have hS6 : S m * 6 = 3 + 3 ^ t * z := by rw [hS, Nat.div_mul_cancel hdiv]
  have hp : (2 : ℕ) ^ n = 2 ^ (n - 1) * 2 := by
    nth_rw 1 [show n = n - 1 + 1 by omega, pow_succ]
  have hrel : 6 * m + 2 ^ n = 2 ^ (n + t) * z + 4 := by
    rw [pow_add, mul_assoc, hU, hp, mul_add, mul_one, mul_right_comm _ 2 u, ← hfactor]
    omega
  change m < S m ↔ threshold n ≤ t
  rw [threshold_le_iff]
  constructor
  · intro h
    by_contra! hweak
    have hne : (3 : ℕ) ^ t ≠ 2 ^ (n + t) := by
      have hodd : Odd ((3 : ℕ) ^ t) := (show Odd (3 : ℕ) by decide).pow
      have he : 2 ∣ (2 : ℕ) ^ (n + t) := dvd_pow_self 2 (by omega)
      have hh := Nat.odd_iff.mp hodd
      rw [Nat.dvd_iff_mod_eq_zero] at he
      omega
    have hgap := gap t n ht (lt_of_le_of_ne hweak hne)
    have hp1 : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_pow n 2 (by decide)
    have hgap' : 3 ^ t + (2 ^ n - 1) ≤ 2 ^ (n + t) := by omega
    have hmul := Nat.mul_le_mul_right z hgap'
    rw [add_mul] at hmul
    have htail : (2 : ℕ) ^ n - 1 ≤ (2 ^ n - 1) * z := by
      simpa using Nat.mul_le_mul_left (2 ^ n - 1) (show 1 ≤ z by omega)
    omega
  · intro h
    have hmul := Nat.mul_lt_mul_of_pos_right h hz
    have hpow : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_pow n 2 (by decide)
    omega

theorem array_values (gap : A254311Gap.Statement) :
    {x : ℤ | ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ A n k = x} =
      {x : ℤ | ∃ m : ℕ, P m ∧ x = (m : ℤ)} := by
  ext x
  constructor
  · rintro ⟨n, k, hn, hk, rfl⟩
    obtain ⟨u, huo, hup, hu⟩ := oddFactor n k hk
    have hi := arrayIdentity n k hn
    rw [← hu] at hi
    have hp : 0 < (2 : ℤ) ^ (n - 1) * u := by positivity
    let m : ℕ := (A n k).toNat
    have hm : (m : ℤ) = A n k := Int.toNat_of_nonneg (by omega)
    have hm1 : 1 ≤ m := by omega
    have hfactor : 3 * m - 2 = 2 ^ (n - 1) * u := by
      have hhi : (3 * m - 2 : ℤ) = 2 ^ (n - 1) * u := by rw [hm]; exact hi
      apply Int.ofNat.inj
      change ((3 * m - 2 : ℕ) : ℤ) = ((2 ^ (n - 1) * u : ℕ) : ℤ)
      push_cast [Nat.cast_sub (show 2 ≤ 3 * m by omega)]
      exact hhi
    have htdvd : (2 : ℕ) ^ threshold n ∣ 1 + u := by
      have hq : 0 ≤ 3 * (k : ℤ) - correction n := by
        have := correction_bounds n
        omega
      refine ⟨(3 * (k : ℤ) - correction n).toNat, ?_⟩
      have he : (1 : ℤ) + u = 2 ^ threshold n *
          ((3 * (k : ℤ) - correction n).toNat : ℤ) := by rw [Int.toNat_of_nonneg hq]; omega
      exact_mod_cast he
    exact ⟨m, ⟨hm1, (isMember gap m n u hm1 hn huo hup hfactor).2
      ((padicValNat_dvd_iff_le (by omega : 1 + u ≠ 0)).1 htdvd)⟩, hm.symm⟩
  · rintro ⟨m, ⟨hm, hmem⟩, rfl⟩
    let d : ℕ := 3 * m - 2
    let n : ℕ := padicValNat 2 d + 1
    let u : ℕ := Nat.divMaxPow d 2
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hd : 0 < d := by dsimp [d]; omega
    have hdecomp : 2 ^ (n - 1) * u = d := by
      dsimp [n, u]
      rw [Nat.pow_padicValNat_mul_divMaxPow]
    have hup : 0 < u := by
      by_contra! h
      rw [show u = 0 by omega, mul_zero] at hdecomp
      omega
    have huo : Odd u := by
      apply Nat.odd_iff.mpr
      have hnot : ¬2 ∣ u := Nat.not_dvd_divMaxPow (by decide) hd.ne'
      omega
    have ht := (isMember gap m n u hm hn huo hup hdecomp.symm).1 hmem
    obtain ⟨q, hq⟩ := (padicValNat_dvd_iff_le (by omega : 1 + u ≠ 0)).2 ht
    have hqp : 0 < q := by
      by_contra! h
      rw [show q = 0 by omega, mul_zero] at hq
      omega
    have hrep : (3 : ℤ) * m - 2 = 2 ^ (n - 1) * (2 ^ threshold n * (q : ℤ) - 1) := by
      have hdI : (2 : ℤ) ^ (n - 1) * u = (d : ℤ) := by exact_mod_cast hdecomp
      have he : (u : ℤ) = 2 ^ threshold n * (q : ℤ) - 1 := by
        have hqI : (1 : ℤ) + u = 2 ^ threshold n * (q : ℤ) := by exact_mod_cast hq
        omega
      rw [← he, hdI]
      dsimp [d]
      omega
    have hdvd : 3 ∣ (2 : ℤ) ^ a n * q - 2 ^ (n - 1) + 2 := by
      rw [← threshold_add n hn, pow_add]
      refine ⟨m, ?_⟩
      linear_combination -hrep
    obtain ⟨k, hk⟩ := (rawMod n q hn).1 hdvd
    have hkp : 0 < k := by have := correction_bounds n; omega
    have hkN : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkp.le
    refine ⟨n, k.toNat, hn, by omega, ?_⟩
    have he := arrayIdentity n k.toNat hn
    rw [hkN, ← eq_sub_of_add_eq hk] at he
    omega


end A254311Proof


namespace A254311Gap

theorem verified : Statement := by
  intro t n ht hlt
  by_cases hs : t < 128
  · exact gapSmall t n hs hlt
  by_contra! h
  have ⟨hlow, hhigh⟩ := violation_tiny t n ht hlt h
  by_cases hm : t ≤ 2 ^ 32
  · exact A254311Medium.middle n t (by omega) hm hlow hhigh
  · exact A254311Large.large n t (by omega) hlow hhigh

end A254311Gap

theorem OMA.solution : type_of% @OMA.S_oeis_a254311.main := by
  exact ⟨A254311Proof.array_injective, A254311Proof.array_values A254311Gap.verified⟩
