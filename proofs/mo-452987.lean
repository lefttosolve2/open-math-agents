import OMAStatements.S_mo_452987
import Mathlib

/-!
With a = |v| + 1 and rho = (1 + |q|) / 2 < 1, all three kinds of terms are bounded, for
|v'| <= a and |q'| <= rho, by u n = 2 (n+1)^2 rho^(n(n+2)) exp(2 (n+1) a), using
|cos z|, |sin z| <= exp |z|. The sequence u is summable by the ratio test. This gives the
three summability claims, and term-by-term differentiation on a ball around v (resp. q)
gives deriv theta = 2 * (sum of the differentiated terms), whence the three identities.
-/

open OMA.S_mo_452987 in
theorem OMA.solution : type_of% @OMA.S_mo_452987.main := by
  intro v q C hq _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖v‖ + 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 + ‖q‖) / 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hva : ‖v‖ ≤ a := by rw [ha]; linarith
  have hqρ : ‖q‖ ≤ ρ := by rw [hρ]; linarith
  have hδ : 0 < ρ - ‖q‖ := by rw [hρ]; linarith
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ n, u n =
      2 * ((n : ℝ) + 1) ^ 2 * ρ ^ (n * (n + 2)) * Real.exp (2 * ((n : ℝ) + 1) * a) :=
    ⟨_, fun _ => rfl⟩
  have hu0 : ∀ n, 0 ≤ u n := by
    intro n
    rw [hu]
    positivity
  have hsum : Summable u := by
    have ht : Filter.Tendsto (fun n : ℕ => ρ ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
    have hE : (0 : ℝ) < Real.exp (2 * a) := Real.exp_pos _
    have h8E : (0 : ℝ) < 8 * Real.exp (2 * a) := by positivity
    have hc : (0 : ℝ) < 1 / (8 * Real.exp (2 * a)) := by positivity
    have hev := (tendsto_order.1 ht).2 _ hc
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [hev] with n hn
    rw [Real.norm_of_nonneg (hu0 _), Real.norm_of_nonneg (hu0 _), hu, hu]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hs : ρ ^ (2 * n + 3) * Real.exp (2 * a) ≤ 1 / 8 := by
      have h1 : ρ ^ (2 * n + 3) ≤ ρ ^ n := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
      have h2 : ρ ^ n * (8 * Real.exp (2 * a)) < 1 := by
        have h3 := mul_lt_mul_of_pos_right hn h8E
        rwa [one_div_mul_cancel h8E.ne'] at h3
      nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
    have key : 2 * ((n : ℝ) + 1 + 1) ^ 2 * (ρ ^ (2 * n + 3) * Real.exp (2 * a)) ≤
        ((n : ℝ) + 1) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg ((n : ℝ) + 1 + 1)) (sub_nonneg.2 hs), mul_nonneg hn0 hn0]
    have hPX : 0 ≤ ρ ^ (n * (n + 2)) * Real.exp (2 * ((n : ℝ) + 1) * a) := by positivity
    have hp : ρ ^ ((n + 1) * (n + 1 + 2)) = ρ ^ (n * (n + 2)) * ρ ^ (2 * n + 3) := by
      rw [← pow_add]
      congr 1
      ring
    have hx : Real.exp (2 * (((n + 1 : ℕ) : ℝ) + 1) * a) =
        Real.exp (2 * ((n : ℝ) + 1) * a) * Real.exp (2 * a) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hp, hx]
    push_cast
    have hfin := mul_le_mul_of_nonneg_right key hPX
    nlinarith [hfin]
  have h2 : ‖(2 : ℂ)‖ = 2 := Complex.norm_two
  have hcos : ∀ z : ℂ, ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
    intro z
    have e1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
      have h := Complex.norm_exp_le_exp_norm (z * Complex.I)
      rwa [norm_mul, Complex.norm_I, mul_one] at h
    have e2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
      have h := Complex.norm_exp_le_exp_norm (-z * Complex.I)
      rwa [norm_mul, Complex.norm_I, mul_one, norm_neg] at h
    have h : Complex.cos z =
        (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := rfl
    rw [h, norm_div, h2]
    have h3 := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
    linarith
  have hsin : ∀ z : ℂ, ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
    intro z
    have e1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
      have h := Complex.norm_exp_le_exp_norm (z * Complex.I)
      rwa [norm_mul, Complex.norm_I, mul_one] at h
    have e2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
      have h := Complex.norm_exp_le_exp_norm (-z * Complex.I)
      rwa [norm_mul, Complex.norm_I, mul_one, norm_neg] at h
    have h : Complex.sin z =
        (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 := rfl
    rw [h, norm_div, norm_mul, Complex.norm_I, mul_one, h2]
    have h3 := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
    linarith
  have hR : ∀ (N P X A B : ℝ), 1 ≤ N → 0 ≤ P → 0 ≤ X → 0 ≤ A → A ≤ P → 0 ≤ B → B ≤ X →
      (A * B ≤ 2 * N ^ 2 * P * X ∧ 2 * N * A * B ≤ 2 * N ^ 2 * P * X ∧
        N ^ 2 * A * B ≤ 2 * N ^ 2 * P * X) := by
    intro N P X A B hN hP hX hA hAP hB hBX
    have hAB : A * B ≤ P * X := mul_le_mul hAP hBX hB hP
    have hs : 0 ≤ P * X := mul_nonneg hP hX
    have hN0 : 0 ≤ N := by linarith
    have hN2 : 0 ≤ N ^ 2 - 1 := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hN2 hs]
    · nlinarith [mul_le_mul_of_nonneg_left hAB hN0,
        mul_nonneg (mul_nonneg (sub_nonneg.2 hN) hN0) hs]
    · nlinarith [mul_le_mul_of_nonneg_left hAB (sq_nonneg N), mul_nonneg (sq_nonneg N) hs]
  have hexp : ∀ n, exponent n = n * (n + 2) + 1 := by
    intro n
    unfold exponent
    ring
  have hB : ∀ (v' q' : ℂ) (n : ℕ), ‖v'‖ ≤ a → ‖q'‖ ≤ ρ →
      ‖thetaTerm v' q' n‖ ≤ u n ∧ ‖vTerm v' q' n‖ ≤ u n ∧ ‖qTerm v' q' n‖ ≤ u n := by
    intro v' q' n hv' hq'
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hang : ‖angle v' n‖ ≤ 2 * ((n : ℝ) + 1) * a := by
      unfold angle
      rw [norm_mul, norm_mul, h2, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left hv' (by positivity)
    have hX : Real.exp ‖angle v' n‖ ≤ Real.exp (2 * ((n : ℝ) + 1) * a) :=
      Real.exp_le_exp.2 hang
    have hc := (hcos (angle v' n)).trans hX
    have hs := (hsin (angle v' n)).trans hX
    have hP0 : 0 ≤ ρ ^ (n * (n + 2)) := by positivity
    have hX0 : 0 ≤ Real.exp (2 * ((n : ℝ) + 1) * a) := (Real.exp_pos _).le
    have hP1 : ‖q'‖ ^ (n * (n + 2)) ≤ ρ ^ (n * (n + 2)) :=
      pow_le_pow_left₀ (norm_nonneg q') hq' _
    have hP2 : ‖q'‖ ^ (n * (n + 2) + 1) ≤ ρ ^ (n * (n + 2)) := by
      rw [pow_succ]
      calc ‖q'‖ ^ (n * (n + 2)) * ‖q'‖ ≤ ρ ^ (n * (n + 2)) * 1 :=
            mul_le_mul hP1 (hq'.trans hρ1.le) (norm_nonneg _) hP0
        _ = ρ ^ (n * (n + 2)) := mul_one _
    refine ⟨?_, ?_, ?_⟩
    · unfold thetaTerm
      rw [norm_mul, norm_pow, hexp, hu]
      exact (hR _ _ _ _ _ hN hP0 hX0 (by positivity) hP2 (norm_nonneg _) hc).1
    · unfold vTerm
      rw [norm_mul, norm_mul, norm_neg, norm_mul, h2, Complex.norm_natCast, Nat.cast_add,
        Nat.cast_one, norm_pow, hexp, hu]
      exact (hR _ _ _ _ _ hN hP0 hX0 (by positivity) hP2 (norm_nonneg _) hs).2.1
    · unfold qTerm
      have hc2 : ((n * (n + 2) + 1 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 := by
        push_cast
        ring
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hexp, Nat.add_sub_cancel, hc2, hu]
      exact (hR _ _ _ _ _ hN hP0 hX0 (by positivity) hP1 (norm_nonneg _) hc).2.2
  have hs1 : Summable (fun n => ‖thetaTerm v q n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (hB v q n hva hqρ).1) hsum
  have hs2 : Summable (fun n => ‖vTerm v q n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (hB v q n hva hqρ).2.1) hsum
  have hs3 : Summable (fun n => ‖qTerm v q n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (hB v q n hva hqρ).2.2) hsum
  have hd1 : HasDerivAt (fun w => ∑' n, thetaTerm w q n) (∑' n, vTerm v q n) v := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n w => thetaTerm w q n)
      (g' := fun n w => vTerm w q n) hsum Metric.isOpen_ball
      (convex_ball v 1).isPreconnected ?_ ?_ (Metric.mem_ball_self one_pos) hs1.of_norm
      (Metric.mem_ball_self one_pos)
    · intro n w _
      have h := ((hasDerivAt_const_mul (x := w) (2 * ((n + 1 : ℕ) : ℂ))).ccos).const_mul
        (q ^ exponent n)
      exact h.congr_deriv (by simp only [vTerm, angle]; ring)
    · intro n w hw
      have h1 : ‖w - v‖ < 1 := by
        rw [← dist_eq_norm]
        exact hw
      have h3 := norm_sub_norm_le w v
      exact (hB w q n (by linarith) hqρ).2.1
  have hd2 : HasDerivAt (fun q' => ∑' n, thetaTerm v q' n) (∑' n, qTerm v q n) q := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n q' => thetaTerm v q' n)
      (g' := fun n q' => qTerm v q' n) hsum Metric.isOpen_ball
      (convex_ball q (ρ - ‖q‖)).isPreconnected ?_ ?_ (Metric.mem_ball_self hδ) hs1.of_norm
      (Metric.mem_ball_self hδ)
    · intro n w _
      exact (hasDerivAt_pow (exponent n) w).mul_const (Complex.cos (angle v n))
    · intro n w hw
      have h1 : ‖w - q‖ < ρ - ‖q‖ := by
        rw [← dist_eq_norm]
        exact hw
      have h3 := norm_sub_norm_le w q
      exact (hB v w n hva (by linarith)).2.2
  have e1 : deriv (fun w => theta w q) v = 2 * ∑' n, vTerm v q n :=
    ((hd1.const_mul 2).const_add 1).deriv
  have e2 : deriv (theta v) q = 2 * ∑' n, qTerm v q n :=
    ((hd2.const_mul 2).const_add 1).deriv
  refine ⟨hs1, hs2, hs3, ?_, ?_, ?_⟩
  · rw [e1]
  · rw [e2]
  · rw [e1, e2]
