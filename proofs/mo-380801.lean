import OMAStatements.S_mo_380801
open OMA.S_mo_380801
open MeasureTheory Filter Topology
namespace OMAAux_S_mo_380801
open MeasureTheory Filter Topology
open Finset (range Icc Ioc)

theorem sine_step (x : ℝ) (n : ℕ) :
    2 * Real.sin (x/2) * Real.sin (((n:ℝ)+1) * x) =
      Real.cos (((n:ℝ) + 1/2) * x) - Real.cos ((((n+1 : ℕ):ℝ) + 1/2) * x) := by
  rw [Real.cos_sub_cos]
  have e1 : (((n:ℝ) + 1/2) * x + (((n+1 : ℕ):ℝ) + 1/2) * x) / 2 = ((n:ℝ)+1) * x := by
    push_cast; ring
  have e2 : (((n:ℝ) + 1/2) * x - (((n+1 : ℕ):ℝ) + 1/2) * x) / 2 = -(x/2) := by
    push_cast; ring
  rw [e1, e2, Real.sin_neg]
  ring

theorem sine_bound_pos (x : ℝ) (hx : 0 < x) (hx' : x ≤ Real.pi) (N : ℕ) :
    |∑ k ∈ range N, Real.sin (((k:ℝ)+1) * x) / ((k:ℝ)+1)| ≤ 5 := by
  set M := ⌊Real.pi / x⌋₊ with hM
  have hMx : (M:ℝ) * x ≤ Real.pi := by
    have := Nat.floor_le (div_nonneg Real.pi_pos.le hx.le)
    rw [le_div_iff₀ hx] at this
    exact this
  have hMx' : Real.pi < ((M:ℝ)+1) * x := by
    have := Nat.lt_floor_add_one (Real.pi / x)
    rw [div_lt_iff₀ hx] at this
    exact this
  have hsmall : ∀ n ≤ M, |∑ k ∈ range n, Real.sin (((k:ℝ)+1) * x) / ((k:ℝ)+1)| ≤ Real.pi := by
    intro n hn
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have : ∀ k ∈ range n, |Real.sin (((k:ℝ)+1) * x) / ((k:ℝ)+1)| ≤ x := by
      intro k _
      have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
      rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
      refine le_trans Real.abs_sin_le_abs ?_
      rw [abs_of_pos (mul_pos hk hx), mul_comm]
    refine le_trans (Finset.sum_le_sum this) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hx.le) hMx
  have hpi := Real.pi_lt_d2
  rcases le_or_gt N M with h | h
  · exact le_trans (hsmall N h) (by linarith)
  have hs : 0 < Real.sin (x/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsj : x / Real.pi ≤ Real.sin (x/2) := by
    have := Real.mul_le_sin (show 0 ≤ x/2 by linarith) (show x/2 ≤ Real.pi/2 by linarith)
    have e : 2 / Real.pi * (x/2) = x / Real.pi := by ring
    rwa [e] at this
  set a : ℕ → ℝ := fun k => Real.sin (((k:ℝ)+1) * x) with ha
  set A : ℕ → ℝ := fun n => ∑ k ∈ range n, a k - ∑ k ∈ range M, a k with hA
  have tele : ∀ n, 2 * Real.sin (x/2) * ∑ k ∈ range n, a k =
      Real.cos ((((0:ℕ):ℝ) + 1/2) * x) - Real.cos (((n:ℝ) + 1/2) * x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have := sine_step x n
      simp only [ha]
      rw [this]
      ring
  set B := Real.pi / x with hB
  have hAB : ∀ n, |A n| ≤ B := by
    intro n
    have h1 : 2 * Real.sin (x/2) * A n =
        Real.cos (((M:ℝ) + 1/2) * x) - Real.cos (((n:ℝ) + 1/2) * x) := by
      simp only [hA]
      rw [mul_sub, tele, tele]
      ring
    have h2 : |2 * Real.sin (x/2) * A n| ≤ 2 := by
      rw [h1]
      refine le_trans (abs_sub _ _) ?_
      have := Real.abs_cos_le_one (((M:ℝ) + 1/2) * x)
      have := Real.abs_cos_le_one (((n:ℝ) + 1/2) * x)
      linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sin (x/2))] at h2
    have h3 : x / Real.pi * |A n| ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hsj (abs_nonneg (A n))
      nlinarith
    rw [hB, le_div_iff₀ hx]
    rw [div_mul_eq_mul_div, div_le_one Real.pi_pos] at h3
    linarith
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hAB 0)
  set S : ℕ → ℝ := fun n => ∑ k ∈ range n, a k / ((k:ℝ)+1) with hS
  have inv : ∀ n, M + 1 ≤ n →
      |(S n - S M) - A n / n| ≤ B * (1/((M:ℝ)+1) - 1/(n:ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have e : (S (M+1) - S M) - A (M+1) / ((M+1 : ℕ):ℝ) = 0 := by
        simp only [hS, hA, Finset.sum_range_succ]
        push_cast
        ring
      rw [e]
      push_cast
      simp
    | succ n hn ih =>
      have hn0 : (0:ℝ) < n := by
        have : 0 < n := by omega
        exact_mod_cast this
      have e : (S (n+1) - S M) - A (n+1) / ((n+1 : ℕ):ℝ) =
          ((S n - S M) - A n / n) + A n * (1/(n:ℝ) - 1/((n:ℝ)+1)) := by
        simp only [hS, hA, Finset.sum_range_succ]
        push_cast
        field_simp
        ring
      have hd : 0 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hn0 (by linarith))
      rw [e]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_nonneg hd]
      refine le_trans (add_le_add ih (mul_le_mul_of_nonneg_right (hAB n) hd)) (le_of_eq ?_)
      push_cast
      ring
  have h1 := inv N h
  have hN0 : (0:ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have h2 : |S N - S M| ≤ B / ((M:ℝ)+1) := by
    have h3 : |A N / (N:ℝ)| ≤ B / N := by
      rw [abs_div, abs_of_pos hN0]
      exact div_le_div_of_nonneg_right (hAB N) hN0.le
    have h4 : |S N - S M| ≤ |(S N - S M) - A N / N| + |A N / (N:ℝ)| := by
      have := abs_add_le ((S N - S M) - A N / N) (A N / (N:ℝ))
      rwa [sub_add_cancel] at this
    have e : B * (1/((M:ℝ)+1) - 1/(N:ℝ)) + B / N = B / ((M:ℝ)+1) := by ring
    linarith
  have h5 : B / ((M:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity), hB, div_le_iff₀ hx]
    exact hMx'.le
  have h6 : |S M| ≤ Real.pi := hsmall M le_rfl
  show |S N| ≤ 5
  have h7 := abs_add_le (S N - S M) (S M)
  rw [sub_add_cancel] at h7
  linarith

theorem sine_bound (x : ℝ) (N : ℕ) :
    |∑ k ∈ range N, Real.sin (((k:ℝ)+1) * x) / ((k:ℝ)+1)| ≤ 5 := by
  have hper : ∀ (y : ℝ) (m : ℤ), (∑ k ∈ range N, Real.sin (((k:ℝ)+1) * (y + m * (2 * Real.pi))) / ((k:ℝ)+1))
      = ∑ k ∈ range N, Real.sin (((k:ℝ)+1) * y) / ((k:ℝ)+1) := by
    intro y m
    apply Finset.sum_congr rfl
    intro k _
    have e : ((k:ℝ)+1) * (y + m * (2 * Real.pi)) =
        ((k:ℝ)+1) * y + ((((k:ℤ)+1) * m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [e, Real.sin_add_int_mul_two_pi]
  set m : ℤ := round (x / (2 * Real.pi)) with hm
  set y := x - m * (2 * Real.pi) with hy
  have hxy : x = y + m * (2 * Real.pi) := by rw [hy]; ring
  have hyabs : |y| ≤ Real.pi := by
    have h := abs_sub_round (x / (2 * Real.pi))
    rw [← hm] at h
    have h2 : (0:ℝ) < 2 * Real.pi := by positivity
    have e : y = (x / (2 * Real.pi) - m) * (2 * Real.pi) := by
      rw [hy]; field_simp
    rw [e, abs_mul, abs_of_pos h2]
    have := mul_le_mul_of_nonneg_right h h2.le
    linarith
  rw [hxy, hper]
  rcases lt_trichotomy y 0 with h | h | h
  · have hneg : (∑ k ∈ range N, Real.sin (((k:ℝ)+1) * y) / ((k:ℝ)+1))
        = -∑ k ∈ range N, Real.sin (((k:ℝ)+1) * (-y)) / ((k:ℝ)+1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_neg, Real.sin_neg, neg_div, neg_neg]
    rw [hneg, abs_neg]
    apply sine_bound_pos _ (by linarith)
    rw [abs_of_neg h] at hyabs
    exact hyabs
  · rw [h]
    simp
  · apply sine_bound_pos _ h
    rwa [abs_of_pos h] at hyabs

theorem char_cont (n : ℤ) : Continuous (char n) := by
  unfold char
  fun_prop

theorem char_mul (a b : ℤ) (t : ℝ) : char a t * char b t = char (a+b) t := by
  unfold char
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem char_zero (t : ℝ) : char 0 t = 1 := by
  simp [char]

theorem char_pow (a : ℤ) (k : ℕ) (t : ℝ) : (char a t) ^ k = char (a * k) t := by
  induction k with
  | zero => simp [char_zero]
  | succ k ih =>
    rw [pow_succ, ih, char_mul]
    congr 1
    push_cast
    ring

theorem char_norm (n : ℤ) (t : ℝ) : ‖char n t‖ = 1 := by
  unfold char
  have e : -(2 * (Real.pi:ℂ) * n * t) * Complex.I = ((-(2 * Real.pi * n * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

theorem char_int (n : ℤ) : ∫ t in (0:ℝ)..1, char n t = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [char_zero]
  · have hc : (-(2 * (Real.pi:ℂ) * n) * Complex.I) ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      rw [neg_ne_zero]
      have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hn : (n:ℂ) ≠ 0 := by exact_mod_cast h
      exact mul_ne_zero (mul_ne_zero two_ne_zero hp) hn
    have e : (fun t : ℝ => char n t) =
        fun t : ℝ => Complex.exp ((-(2 * (Real.pi:ℂ) * n) * Complex.I) * t) := by
      funext t
      unfold char
      congr 1
      ring
    rw [e, integral_exp_mul_complex hc]
    have e1 : Complex.exp ((-(2 * (Real.pi:ℂ) * n) * Complex.I) * ((1:ℝ):ℂ)) = 1 := by
      have : (-(2 * (Real.pi:ℂ) * n) * Complex.I) * ((1:ℝ):ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [e1]
    simp

theorem kernel_in (z : ℂ) (hz : ‖z‖ < 1) (n : ℤ) :
    ∫ t in (0:ℝ)..1, char (-n) t / (1 - char 1 t * z) = if 0 ≤ n then z ^ n.toNat else 0 := by
  have hne : ∀ t, 1 - char 1 t * z ≠ 0 := by
    intro t h
    have : ‖char 1 t * z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_mul, char_norm, one_mul] at this
    linarith
  have hden : Continuous (fun t => 1 - char 1 t * z) :=
    continuous_const.sub ((char_cont 1).mul continuous_const)
  set I := ∫ t in (0:ℝ)..1, char (-n) t / (1 - char 1 t * z) with hI
  have step : ∀ K : ℕ, n.toNat < K →
      ‖I - if 0 ≤ n then z ^ n.toNat else 0‖ ≤ ‖z‖ ^ K / (1 - ‖z‖) := by
    intro K hK
    have hdec : ∀ t, char (-n) t / (1 - char 1 t * z) =
        (∑ k ∈ range K, z ^ k * char ((k:ℤ) - n) t) +
        char (-n) t * (char 1 t * z) ^ K / (1 - char 1 t * z) := by
      intro t
      have h1 : (∑ k ∈ range K, z ^ k * char ((k:ℤ) - n) t)
          = char (-n) t * ∑ k ∈ range K, (char 1 t * z) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_pow, char_pow, one_mul, ← mul_assoc, char_mul, mul_comm]
        congr 2
        ring
      rw [h1, eq_comm, ← sub_eq_zero]
      have h2 := geom_sum_mul_neg (char 1 t * z) K
      field_simp [hne t]
      linear_combination (char (-n) t) * h2
    have c1 : Continuous (fun t => ∑ k ∈ range K, z ^ k * char ((k:ℤ) - n) t) :=
      continuous_finset_sum _ (fun k _ => continuous_const.mul (char_cont _))
    have c2 : Continuous (fun t => char (-n) t * (char 1 t * z) ^ K / (1 - char 1 t * z)) :=
      ((char_cont _).mul (((char_cont 1).mul continuous_const).pow K)).div hden hne
    have hmain : ∫ t in (0:ℝ)..1, (∑ k ∈ range K, z ^ k * char ((k:ℤ) - n) t)
        = if 0 ≤ n then z ^ n.toNat else 0 := by
      rw [intervalIntegral.integral_finsetSum (fun (k : ℕ) _ =>
        (show Continuous (fun t => z ^ k * char ((k:ℤ) - n) t) from
          continuous_const.mul (char_cont _)).intervalIntegrable 0 1)]
      simp only [intervalIntegral.integral_const_mul, char_int, mul_ite, mul_one, mul_zero]
      split_ifs with h
      · rw [Finset.sum_eq_single n.toNat]
        · rw [if_pos (by omega)]
        · intro k _ hk
          rw [if_neg (by omega)]
        · intro h'
          exact absurd (Finset.mem_range.mpr hK) h'
      · apply Finset.sum_eq_zero
        intro k _
        rw [if_neg (by omega)]
    have hsplit : I = (if 0 ≤ n then z ^ n.toNat else 0) +
        ∫ t in (0:ℝ)..1, char (-n) t * (char 1 t * z) ^ K / (1 - char 1 t * z) := by
      rw [hI, ← hmain, ← intervalIntegral.integral_add (c1.intervalIntegrable _ _)
        (c2.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr (fun t _ => hdec t)
    rw [hsplit, add_sub_cancel_left]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖z‖ ^ K / (1 - ‖z‖)) (fun t _ => ?_)) (by simp)
    rw [norm_div, norm_mul, norm_pow, norm_mul, char_norm, char_norm, one_mul, one_mul]
    apply div_le_div_of_nonneg_left (by positivity) (by linarith)
    have := norm_sub_norm_le (1:ℂ) (char 1 t * z)
    rwa [norm_one, norm_mul, char_norm, one_mul] at this
  have hlim : Tendsto (fun K : ℕ => ‖z‖ ^ K / (1 - ‖z‖)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).div_const (1 - ‖z‖)
    rwa [zero_div] at this
  have h0 : ‖I - if 0 ≤ n then z ^ n.toNat else 0‖ ≤ 0 :=
    ge_of_tendsto hlim (by
      filter_upwards [eventually_gt_atTop n.toNat] with K hK
      exact step K hK)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

theorem kernel_out (z : ℂ) (hz : 1 < ‖z‖) (n : ℤ) :
    ∫ t in (0:ℝ)..1, char (-n) t / (1 - char 1 t * z) = if n < 0 then -(z⁻¹) ^ (-n).toNat else 0 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    linarith
  have hw : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hch : ∀ t, char 1 t * char (-1) t = 1 := by
    intro t
    rw [char_mul]
    simp [char_zero]
  have hne1 : ∀ t, 1 - char 1 t * z ≠ 0 := by
    intro t h
    have : ‖char 1 t * z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_mul, char_norm, one_mul] at this
    linarith
  have hne2 : ∀ t, 1 - char (-1) t * z⁻¹ ≠ 0 := by
    intro t h
    have : ‖char (-1) t * z⁻¹‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_mul, char_norm, one_mul] at this
    linarith
  have key : ∀ t, char (-n) t / (1 - char 1 t * z) =
      -(z⁻¹) * (char (-n - 1) t / (1 - char (-1) t * z⁻¹)) := by
    intro t
    have e : char (-n - 1) t = char (-n) t * char (-1) t := by
      rw [char_mul]
      congr 1
    rw [e, mul_div_assoc', div_eq_div_iff (hne1 t) (hne2 t)]
    have h1 := hch t
    have h2 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
    linear_combination (-(char (-n) t * (z⁻¹ * z))) * h1 + (-(char (-n) t)) * h2
  have conjk : ∫ t in (0:ℝ)..1, char (-n - 1) t / (1 - char (-1) t * z⁻¹)
      = if n < 0 then (z⁻¹) ^ (-n - 1).toNat else 0 := by
    have hrefl : ∫ t in (0:ℝ)..1, char (-n - 1) t / (1 - char (-1) t * z⁻¹)
        = ∫ t in (0:ℝ)..1, char (-(-n - 1)) t / (1 - char 1 t * z⁻¹) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun t => char (-n - 1) t / (1 - char (-1) t * z⁻¹)) (a := 0) (b := 1) 1
      rw [sub_self, sub_zero] at h
      rw [← h]
      apply intervalIntegral.integral_congr
      intro t _
      have hs : ∀ m : ℤ, char m (1 - t) = char (-m) t := by
        intro m
        unfold char
        have : -(2 * (Real.pi:ℂ) * m * ((1 - t : ℝ):ℂ)) * Complex.I =
            -(2 * (Real.pi:ℂ) * ((-m : ℤ):ℂ) * t) * Complex.I + ((-m : ℤ):ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp only [hs]
      norm_num
    rw [hrefl, kernel_in _ hw]
    by_cases h : n < 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [intervalIntegral.integral_congr (fun t _ => key t), intervalIntegral.integral_const_mul, conjk]
  split_ifs with h
  · have : (-n).toNat = (-n - 1).toNat + 1 := by omega
    rw [this, pow_succ]
    ring
  · rw [mul_zero]
theorem main_aux : ¬ (∀ (ω p : ℝ) (φ : ℕ → ℝ → ℂ) (c : ℤ → ℂ) (f g : ℂ → ℂ),
    0 < ω → 1 < p →
    (∀ m, MemLp (φ m) (ENNReal.ofReal p) (volume.restrict (Set.Ioc (0 : ℝ) 1))) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball 0 1 →
      TendstoUniformlyOn (fun m z => cauchyT ω (φ m) z) f atTop K) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 1 < ‖z‖} →
      TendstoUniformlyOn (fun m z => cauchyT ω (φ m) z) g atTop K) →
    (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖c n - coeff (φ m) n‖ ≤ ε) →
    ∃ (ν : Measure ℝ) (h : ℝ → ℂ), IsFiniteMeasure ν ∧ Integrable h ν ∧
      ∀ n : ℤ, c n = ∫ t, char n t * h t ∂ν) := by
  intro H
  let c : ℤ → ℂ := fun n => (((n.sign : ℝ) / Real.log ((n.natAbs : ℝ) + 2) : ℝ) : ℂ)
  let φ : ℕ → ℝ → ℂ := fun m t => ∑ n ∈ Finset.Icc (-(m:ℤ)) m, c n * char (-n) t
  have hlogpos : ∀ k : ℕ, 0 < Real.log ((k:ℝ) + 2) := by
    intro k
    apply Real.log_pos
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcb : ∀ n : ℤ, ∀ m : ℕ, m ≤ n.natAbs → ‖c n‖ ≤ 1 / Real.log ((m:ℝ) + 2) := by
    intro n m hm
    simp only [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (hlogpos _)]
    have h1 : |((n.sign : ℤ) : ℝ)| ≤ 1 := by
      rcases lt_trichotomy n 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; simp
      · rw [h]; simp
      · rw [Int.sign_eq_one_of_pos h]; simp
    have h2 : Real.log ((m:ℝ)+2) ≤ Real.log ((n.natAbs:ℝ)+2) := by
      apply Real.log_le_log (by positivity)
      have : (m:ℝ) ≤ (n.natAbs:ℝ) := by exact_mod_cast hm
      linarith
    calc _ ≤ 1 / Real.log ((n.natAbs:ℝ)+2) := div_le_div_of_nonneg_right h1 (hlogpos _).le
      _ ≤ 1 / Real.log ((m:ℝ)+2) := one_div_le_one_div_of_le (hlogpos _) h2
  have hcbd : ∀ n, ‖c n‖ ≤ 1 / Real.log 2 := by
    intro n
    have := hcb n 0 (Nat.zero_le _)
    simpa using this
  have φc : ∀ m, Continuous (φ m) := fun m =>
    continuous_finset_sum _ (fun n _ => continuous_const.mul (char_cont _))
  have hmem : ∀ m, MemLp (φ m) (ENNReal.ofReal 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro m
    apply MemLp.of_bound (φc m).aestronglyMeasurable
      (∑ n ∈ Finset.Icc (-(m:ℤ)) m, ‖c n‖)
    apply Filter.Eventually.of_forall
    intro t
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))
    rw [norm_mul, char_norm, mul_one]
  have hcauchy : ∀ (m : ℕ) (z : ℂ), (∀ t, 1 - char 1 t * z ≠ 0) →
      cauchyT 1 (φ m) z = ∑ n ∈ Finset.Icc (-(m:ℤ)) m,
        c n * ∫ t in (0:ℝ)..1, char (-n) t / (1 - char 1 t * z) := by
    intro m z hne
    unfold cauchyT
    have hden : Continuous (fun t => 1 - char 1 t * z) :=
      continuous_const.sub ((char_cont 1).mul continuous_const)
    have e : ∀ t, φ m t / (1 - char 1 t * z) ^ (((1:ℝ)) : ℂ) =
        ∑ n ∈ Finset.Icc (-(m:ℤ)) m, c n * (char (-n) t / (1 - char 1 t * z)) := by
      intro t
      rw [Complex.ofReal_one, Complex.cpow_one]
      simp only [φ]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun n _ => mul_div_assoc _ _ _)
    rw [intervalIntegral.integral_congr (fun t _ => e t),
      intervalIntegral.integral_finsetSum (fun n _ =>
        (show Continuous (fun t => c n * (char (-n) t / (1 - char 1 t * z))) from
          continuous_const.mul ((char_cont _).div hden hne)).intervalIntegrable 0 1)]
    simp only [intervalIntegral.integral_const_mul]
  have hne_of : ∀ z : ℂ, ‖z‖ ≠ 1 → ∀ t, 1 - char 1 t * z ≠ 0 := by
    intro z hz t h
    have : ‖char 1 t * z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_mul, char_norm, one_mul] at this
    exact hz this
  have sumIn : ∀ (m : ℕ) (z : ℂ), ‖z‖ < 1 →
      cauchyT 1 (φ m) z = ∑ k ∈ Finset.range (m+1), c k * z ^ k := by
    intro m z hz
    rw [hcauchy m z (hne_of z (ne_of_lt hz))]
    simp only [kernel_in z hz, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (k : ℕ) _ => (k:ℤ)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro a _ b _ h
      exact_mod_cast h
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      exact ⟨b.toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      simp
  have sumOut : ∀ (m : ℕ) (z : ℂ), 1 < ‖z‖ →
      cauchyT 1 (φ m) z = ∑ k ∈ Finset.range (m+1),
        (if k = 0 then 0 else -(c (-(k:ℤ)) * (z⁻¹) ^ k)) := by
    intro m z hz
    rw [hcauchy m z (hne_of z (ne_of_gt hz))]
    simp only [kernel_out z hz, mul_ite, mul_zero]
    rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero, add_zero, zero_add]
    symm
    refine Finset.sum_bij (fun (k : ℕ) _ => -(k:ℤ)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro a _ b _ h
      omega
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      refine ⟨(-b).toNat, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    · intro k _
      simp
  have unifIn : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball 0 1 →
      TendstoUniformlyOn (fun m z => cauchyT 1 (φ m) z) (fun z => ∑' k : ℕ, c k * z ^ k) atTop K := by
    intro K hK hsub
    obtain ⟨r, hr0, hr1, hKr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
      rcases K.eq_empty_or_nonempty with h | h
      · exact ⟨0, le_rfl, one_pos, by simp [h]⟩
      · obtain ⟨z0, hz0, hmax⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
        refine ⟨‖z0‖, norm_nonneg _, ?_, fun z hz => hmax hz⟩
        simpa using hsub hz0
    have hu : Summable (fun k : ℕ => 1 / Real.log 2 * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have h1 : TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => ∑ k ∈ Finset.range N, c k * z ^ k)
        (fun z => ∑' k : ℕ, c k * z ^ k) atTop K := by
      apply tendstoUniformlyOn_tsum_nat hu
      intro k z hz
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hcbd _) (pow_le_pow_left₀ (norm_nonneg _) (hKr z hz) k) (by positivity)
        (by positivity)
    have h2 : TendstoUniformlyOn (fun (m : ℕ) (z : ℂ) => ∑ k ∈ Finset.range (m+1), c k * z ^ k)
        (fun z => ∑' k : ℕ, c k * z ^ k) atTop K :=
      fun u hu' => (tendsto_add_atTop_nat 1).eventually (h1 u hu')
    apply h2.congr
    apply Filter.Eventually.of_forall
    intro m z hz
    exact (sumIn m z (lt_of_le_of_lt (hKr z hz) hr1)).symm
  have unifOut : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 1 < ‖z‖} →
      TendstoUniformlyOn (fun m z => cauchyT 1 (φ m) z)
        (fun z => ∑' k : ℕ, (if k = 0 then 0 else -(c (-(k:ℤ)) * (z⁻¹) ^ k))) atTop K := by
    intro K hK hsub
    obtain ⟨r, hr0, hr1, hKr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ K, ‖z⁻¹‖ ≤ r := by
      rcases K.eq_empty_or_nonempty with h | h
      · exact ⟨0, le_rfl, one_pos, by simp [h]⟩
      · obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn h continuous_norm.continuousOn
        have h0 : 1 < ‖z0‖ := hsub hz0
        refine ⟨‖z0‖⁻¹, by positivity, inv_lt_one_of_one_lt₀ h0, fun z hz => ?_⟩
        rw [norm_inv]
        exact inv_anti₀ (by linarith) (hmin hz)
    have hu : Summable (fun k : ℕ => 1 / Real.log 2 * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have h1 : TendstoUniformlyOn
        (fun (N : ℕ) (z : ℂ) => ∑ k ∈ Finset.range N, (if k = 0 then 0 else -(c (-(k:ℤ)) * (z⁻¹) ^ k)))
        (fun z => ∑' k : ℕ, (if k = 0 then 0 else -(c (-(k:ℤ)) * (z⁻¹) ^ k))) atTop K := by
      apply tendstoUniformlyOn_tsum_nat hu
      intro k z hz
      split_ifs
      · rw [norm_zero]; positivity
      · rw [norm_neg, norm_mul, norm_pow]
        exact mul_le_mul (hcbd _) (pow_le_pow_left₀ (norm_nonneg _) (hKr z hz) k) (by positivity)
          (by positivity)
    have h2 : TendstoUniformlyOn
        (fun (m : ℕ) (z : ℂ) => ∑ k ∈ Finset.range (m+1), (if k = 0 then 0 else -(c (-(k:ℤ)) * (z⁻¹) ^ k)))
        (fun z => ∑' k : ℕ, (if k = 0 then 0 else -(c (-(k:ℤ)) * (z⁻¹) ^ k))) atTop K :=
      fun u hu' => (tendsto_add_atTop_nat 1).eventually (h1 u hu')
    apply h2.congr
    apply Filter.Eventually.of_forall
    intro m z hz
    exact (sumOut m z (hsub hz)).symm
  have hcoeff : ∀ (m : ℕ) (n : ℤ), coeff (φ m) n = if n ∈ Finset.Icc (-(m:ℤ)) m then c n else 0 := by
    intro m n
    unfold coeff
    have e : ∀ t, char n t * φ m t = ∑ k ∈ Finset.Icc (-(m:ℤ)) m, c k * char (n - k) t := by
      intro t
      simp only [φ]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_left_comm, char_mul, sub_eq_add_neg]
    rw [intervalIntegral.integral_congr (fun t _ => e t),
      intervalIntegral.integral_finsetSum (fun k _ =>
        (show Continuous (fun t => c k * char (n - k) t) from
          continuous_const.mul (char_cont _)).intervalIntegrable 0 1)]
    simp only [intervalIntegral.integral_const_mul, char_int, mul_ite, mul_one, mul_zero, sub_eq_zero]
    exact Finset.sum_ite_eq _ _ _
  have hunifc : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖c n - coeff (φ m) n‖ ≤ ε := by
    intro ε hε
    have ht : Tendsto (fun m : ℕ => 1 / Real.log ((m:ℝ) + 2)) atTop (𝓝 0) := by
      have : Tendsto (fun m : ℕ => Real.log ((m:ℝ) + 2)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp this
    obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually (Iic_mem_nhds hε))
    refine ⟨M, fun m hm n => ?_⟩
    rw [hcoeff]
    split_ifs with h
    · rw [sub_self, norm_zero]; exact hε.le
    · rw [sub_zero]
      rw [Finset.mem_Icc] at h
      exact le_trans (hcb n m (by omega)) (hM m hm)
  obtain ⟨ν, h, hν, hint, hc⟩ := H 1 2 φ c _ _ one_pos one_lt_two hmem unifIn unifOut hunifc
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N, 2 / (((k:ℝ)+1) * Real.log (((k:ℝ)+1) + 2))
      ≤ 10 * ∫ t, ‖h t‖ ∂ν := by
    intro N
    have hI : ∀ n : ℤ, Integrable (fun t => char n t * h t) ν := by
      intro n
      exact hint.bdd_mul (c := 1) (char_cont n).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun t => (char_norm n t).le))
    let D : ℝ → ℂ := fun t => ∑ k ∈ Finset.range N,
      ((((k:ℝ)+1)⁻¹ : ℝ) : ℂ) * (char ((k:ℤ)+1) t - char (-((k:ℤ)+1)) t)
    have e1 : ∫ t, D t * h t ∂ν = ∑ k ∈ Finset.range N,
        ((((k:ℝ)+1)⁻¹ : ℝ) : ℂ) * (c ((k:ℤ)+1) - c (-((k:ℤ)+1))) := by
      have e : ∀ t, D t * h t = ∑ k ∈ Finset.range N, ((((k:ℝ)+1)⁻¹ : ℝ) : ℂ) *
          (char ((k:ℤ)+1) t * h t - char (-((k:ℤ)+1)) t * h t) := by
        intro t
        simp only [D]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      simp only [e]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro k _
        rw [integral_const_mul, integral_sub (hI _) (hI _), ← hc, ← hc]
      · intro k _
        exact ((hI _).sub (hI _)).const_mul _
    have e2 : ∀ k : ℕ, ((((k:ℝ)+1)⁻¹ : ℝ) : ℂ) * (c ((k:ℤ)+1) - c (-((k:ℤ)+1)))
        = ((2 / (((k:ℝ)+1) * Real.log (((k:ℝ)+1) + 2)) : ℝ) : ℂ) := by
      intro k
      have h1 : (((k:ℤ)+1).natAbs : ℝ) = (k:ℝ)+1 := by
        have : ((k:ℤ)+1).natAbs = k + 1 := by omega
        rw [this]; push_cast; ring
      simp only [c, Int.sign_neg, Int.natAbs_neg, h1,
        Int.sign_eq_one_of_pos (show (0:ℤ) < (k:ℤ)+1 by omega)]
      push_cast
      ring_nf
      try rw [← mul_inv]
      try ring_nf
    have hD : ∀ t, ‖D t‖ ≤ 10 := by
      intro t
      have e : D t = (-2 * Complex.I) * ((∑ k ∈ Finset.range N,
          Real.sin (((k:ℝ)+1) * (2 * Real.pi * t)) / ((k:ℝ)+1) : ℝ) : ℂ) := by
        simp only [D]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        have h2 : char ((k:ℤ)+1) t - char (-((k:ℤ)+1)) t =
            -2 * Complex.I * Complex.sin (((k:ℂ)+1) * (2 * (Real.pi:ℂ) * (t:ℂ))) := by
          unfold char Complex.sin
          have a1 : -(2 * (Real.pi:ℂ) * (((k:ℤ)+1 : ℤ) : ℂ) * t) * Complex.I
              = -(((k:ℂ)+1) * (2 * (Real.pi:ℂ) * (t:ℂ))) * Complex.I := by push_cast; ring
          have a2 : -(2 * (Real.pi:ℂ) * ((-((k:ℤ)+1) : ℤ) : ℂ) * t) * Complex.I
              = (((k:ℂ)+1) * (2 * (Real.pi:ℂ) * (t:ℂ))) * Complex.I := by push_cast; ring
          rw [a1, a2]
          linear_combination (Complex.exp (-(((k:ℂ)+1) * (2 * (Real.pi:ℂ) * (t:ℂ))) * Complex.I) -
            Complex.exp ((((k:ℂ)+1) * (2 * (Real.pi:ℂ) * (t:ℂ))) * Complex.I)) * Complex.I_sq
        rw [h2]
        ring
      rw [e, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have := sine_bound (2 * Real.pi * t) N
      have h2 : ‖(2:ℂ)‖ = 2 := by simp
      rw [h2]
      linarith
    have h3 : ‖∫ t, D t * h t ∂ν‖ ≤ 10 * ∫ t, ‖h t‖ ∂ν := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hint.norm.const_mul 10) (Filter.Eventually.of_forall ?_)
      intro t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hD t) (norm_nonneg _)
    rw [e1] at h3
    simp only [e2] at h3
    rw [← Complex.ofReal_sum, Complex.norm_real] at h3
    exact le_trans (Real.le_norm_self _) h3
  have hdiv : ∀ N : ℕ, Real.log (Real.log ((N:ℝ)+3)) - Real.log (Real.log 3)
      ≤ ∑ k ∈ Finset.range N, 2 / (((k:ℝ)+1) * Real.log (((k:ℝ)+1) + 2)) := by
    intro N
    have e := Finset.sum_range_sub (fun k : ℕ => Real.log (Real.log ((k:ℝ)+3))) N
    simp only [Nat.cast_zero, zero_add] at e
    rw [← e]
    apply Finset.sum_le_sum
    intro k _
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have e3 : ((k:ℝ)+1) + 2 = (k:ℝ)+3 := by ring
    have e4 : (((k+1 : ℕ)):ℝ) + 3 = (k:ℝ)+4 := by push_cast; ring
    rw [e3, e4]
    have l3 : 0 < Real.log ((k:ℝ)+3) := Real.log_pos (by linarith)
    have l4 : 0 < Real.log ((k:ℝ)+4) := Real.log_pos (by linarith)
    have s1 : Real.log (Real.log ((k:ℝ)+4)) - Real.log (Real.log ((k:ℝ)+3))
        ≤ (Real.log ((k:ℝ)+4) - Real.log ((k:ℝ)+3)) / Real.log ((k:ℝ)+3) := by
      have := Real.log_le_sub_one_of_pos (div_pos l4 l3)
      rw [Real.log_div l4.ne' l3.ne', div_sub_one l3.ne'] at this
      exact this
    have s2 : Real.log ((k:ℝ)+4) - Real.log ((k:ℝ)+3) ≤ 1 / ((k:ℝ)+3) := by
      have := Real.log_le_sub_one_of_pos (show 0 < ((k:ℝ)+4)/((k:ℝ)+3) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at this
      have e5 : ((k:ℝ)+4)/((k:ℝ)+3) - 1 = 1 / ((k:ℝ)+3) := by field_simp; ring
      rwa [e5] at this
    refine le_trans s1 (le_trans (div_le_div_of_nonneg_right s2 l3.le) ?_)
    rw [div_div]
    have p1 : 0 < ((k:ℝ)+1) * Real.log ((k:ℝ)+3) := mul_pos (by linarith) l3
    have p2 : ((k:ℝ)+1) * Real.log ((k:ℝ)+3) ≤ ((k:ℝ)+3) * Real.log ((k:ℝ)+3) :=
      mul_le_mul_of_nonneg_right (by linarith) l3.le
    calc 1 / (((k:ℝ)+3) * Real.log ((k:ℝ)+3)) ≤ 1 / (((k:ℝ)+1) * Real.log ((k:ℝ)+3)) :=
          one_div_le_one_div_of_le p1 p2
      _ ≤ 2 / (((k:ℝ)+1) * Real.log ((k:ℝ)+3)) :=
          div_le_div_of_nonneg_right (by norm_num) p1.le
  have ht : Tendsto (fun N : ℕ => Real.log (Real.log ((N:ℝ)+3)) - Real.log (Real.log 3)) atTop atTop := by
    apply tendsto_atTop_add_const_right
    exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  obtain ⟨N, hN⟩ := (ht.eventually (eventually_gt_atTop (10 * ∫ t, ‖h t‖ ∂ν))).exists
  exact absurd (le_trans (hdiv N) (hbound N)) (not_le.mpr hN)
end OMAAux_S_mo_380801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380801.main) := by exact @OMAAux_S_mo_380801.main_aux
