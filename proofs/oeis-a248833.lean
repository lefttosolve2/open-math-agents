import OMAStatements.S_oeis_a248833


namespace OMA.Helpers

open OMA.S_oeis_a248833

noncomputable def q0 : ℕ → ℝ
  | 0 => 10
  | 1 => 25
  | (n + 2) => 8 * q0 (n + 1) - q0 n - 30

theorem q1 (n : ℕ) :
    q0 (n + 2) = 8 * q0 (n + 1) - q0 n - 30 := rfl

theorem q2 (n : ℕ) :
    10 ≤ q0 n ∧ q0 n < q0 (n + 1) ∧ 25 ≤ q0 (n + 1) ∧
      q0 n ^ 2 + q0 (n + 1) ^ 2 - 8 * q0 n * q0 (n + 1) +
        30 * (q0 n + q0 (n + 1)) + 225 = 0 := by
  induction n with
  | zero => norm_num [q0]
  | succ n ih =>
    obtain ⟨h1, h2, h0, h3⟩ := ih
    rw [q1]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    linear_combination h3

theorem q3 {x y r : ℝ} (h : Inscribed x y r) : x ^ 2 = 2 / 75 - 4 / 15 * r := by
  obtain ⟨-, rfl, -, -, h⟩ := h
  linear_combination h

theorem q7 {x y r x' y' r' : ℝ} (h : Inscribed x y r) (h' : Inscribed x' y' r')
    (ht : Touch x y r x' y' r') : (x' - x) ^ 2 = 4 * r * r' := by
  have e := q3 h
  have e' := q3 h'
  obtain ⟨-, hy, -⟩ := h
  obtain ⟨-, hy', -⟩ := h'
  obtain ⟨hne, hd | hd⟩ := ht
  · rw [hy, hy'] at hd
    linear_combination hd
  · rw [hy, hy'] at hd
    have hx : (x' - x) ^ 2 = 0 := by linear_combination hd
    have hx' : x' = x := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx
      linarith
    have hr : r' = r := by
      rw [hx'] at e'
      linarith
    exact absurd (by rw [hx', hy, hy', hr]) hne

theorem q8 {x r x' r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (e : x ^ 2 = 2 / 75 - 4 / 15 * r) (e' : x' ^ 2 = 2 / 75 - 4 / 15 * r')
    (h : (x' - x) ^ 2 = 4 * r * r') :
    (1 / r) ^ 2 + (1 / r') ^ 2 - 8 * (1 / r) * (1 / r') + 30 * (1 / r + 1 / r') + 225 = 0 := by
  have h3 : ((x' - x) ^ 2 - 4 * r' * r) * ((x' + x) ^ 2 - 4 * r' * r) = 0 := by
    rw [h]; ring
  have h4 : (x ^ 2 + x' ^ 2 - 4 * r * r') ^ 2 - 4 * x ^ 2 * x' ^ 2 = 0 := by
    linear_combination h3
  rw [e, e'] at h4
  have key : r' ^ 2 + r ^ 2 - 8 * r * r' + 30 * r * r' * (r + r') + 225 * r ^ 2 * r' ^ 2 = 0 := by
    linear_combination (225 / 16) * h4
  have hrr : r ^ 2 * r' ^ 2 ≠ 0 := by positivity
  have hid : (1 / r) ^ 2 + (1 / r') ^ 2 - 8 * (1 / r) * (1 / r') + 30 * (1 / r + 1 / r') + 225 =
      (r' ^ 2 + r ^ 2 - 8 * r * r' + 30 * r * r' * (r + r') + 225 * r ^ 2 * r' ^ 2) /
        (r ^ 2 * r' ^ 2) := by
    field_simp
    ring
  rw [hid, key, zero_div]

theorem q6 {u v R : ℕ → ℝ} (hc : IsChain u v R) (n : ℕ) :
    1 / R n = q0 n := by
  obtain ⟨hI, h0, hT, hN⟩ := hc
  have hpos : ∀ n, 0 < R n := fun n => (hI n).1
  have hv : ∀ n, v n = R n := fun n => (hI n).2.1
  have hsq : ∀ n, u n ^ 2 = 2 / 75 - 4 / 15 * R n := fun n => q3 (hI n)
  have hext : ∀ n, (u (n + 1) - u n) ^ 2 = 4 * R n * R (n + 1) :=
    fun n => q7 (hI n) (hI (n + 1)) (hT n)
  have hq : ∀ n, (1 / R n) ^ 2 + (1 / R (n + 1)) ^ 2 - 8 * (1 / R n) * (1 / R (n + 1)) +
      30 * (1 / R n + 1 / R (n + 1)) + 225 = 0 :=
    fun n => q8 (hpos n) (hpos (n + 1)) (hsq n) (hsq (n + 1)) (hext n)
  have two : ∀ n, 1 / R n = q0 n ∧ 1 / R (n + 1) = q0 (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h1 := hq 0
      rw [h0] at h1
      have h2 : (1 / R 1 - 25) ^ 2 = 0 := by linear_combination h1
      have h3 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h2
      refine ⟨by rw [h0]; norm_num [q0], ?_⟩
      have h4 : q0 1 = 25 := rfl
      rw [h4]
      linarith
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      obtain ⟨c1, c2, c0, c3⟩ := q2 n
      have hq1 : (1 / R (n + 1)) ^ 2 + (1 / R (n + 2)) ^ 2 -
          8 * (1 / R (n + 1)) * (1 / R (n + 2)) + 30 * (1 / R (n + 1) + 1 / R (n + 2)) + 225 = 0 :=
        hq (n + 1)
      rw [ih2] at hq1
      have hfac : (1 / R (n + 2) - q0 n) * (1 / R (n + 2) - q0 (n + 2)) = 0 := by
        rw [q1]
        linear_combination hq1 - c3
      rcases mul_eq_zero.1 hfac with h | h
      · exfalso
        have hR : R (n + 2) = R n := by
          have e : 1 / R (n + 2) = 1 / R n := by rw [ih1]; linarith
          exact inv_inj.1 (by simpa only [one_div] using e)
        have hsq2 : u (n + 2) ^ 2 = u n ^ 2 := by rw [hsq (n + 2), hsq n, hR]
        have e1 : (u (n + 1) - u n) ^ 2 = 4 * R n * R (n + 1) := hext n
        have e2 : (u (n + 2) - u (n + 1)) ^ 2 = 4 * R (n + 1) * R (n + 2) := hext (n + 1)
        rw [hR] at e2
        have hfac2 : (u (n + 2) - u n) * (u (n + 2) - 2 * u (n + 1) + u n) = 0 := by
          linear_combination e2 - e1
        rcases mul_eq_zero.1 hfac2 with h' | h'
        · apply hN n
          rw [hv (n + 2), hv n, hR, show u (n + 2) = u n by linarith]
        · have hu2 : u (n + 2) = 2 * u (n + 1) - u n := by linarith
          rw [hu2] at hsq2
          have hfac3 : u (n + 1) * (u (n + 1) - u n) = 0 := by linear_combination hsq2 / 4
          rcases mul_eq_zero.1 hfac3 with h'' | h''
          · have hR1 : R (n + 1) = 1 / 10 := by
              have := hsq (n + 1)
              rw [h''] at this
              linarith
            rw [hR1] at ih2
            norm_num at ih2
            linarith
          · have hu1 : u (n + 1) = u n := by linarith
            rw [hu1, sub_self] at e1
            have := mul_pos (hpos n) (hpos (n + 1))
            nlinarith
      · linarith
  exact (two n).1

theorem q4 (n : ℕ) (hn : 3 ≤ n) :
    q0 n = 9 * q0 (n - 1) - 9 * q0 (n - 2) + q0 (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega]
  have h1 : q0 (m + 3) = 8 * q0 (m + 2) - q0 (m + 1) - 30 :=
    q1 (m + 1)
  have h2 : q0 (m + 2) = 8 * q0 (m + 1) - q0 m - 30 :=
    q1 m
  linear_combination h1 - h2

open PowerSeries in

theorem q5 :
    PowerSeries.mk q0 * ((X - 1) * (X ^ 2 - 8 * X + 1)) =
      -5 * (5 * X ^ 2 - 13 * X + 2) := by
  have key : PowerSeries.mk q0 * ((X - 1) * (X ^ 2 - 8 * X + 1)) =
      C 1 * (PowerSeries.mk q0 * X ^ 3) - C 9 * (PowerSeries.mk q0 * X ^ 2) +
        C 9 * (PowerSeries.mk q0 * X ^ 1) -
        C 1 * (PowerSeries.mk q0 * X ^ 0) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (-5 * (5 * X ^ 2 - 13 * X + 2) : PowerSeries ℝ) =
      C 65 * X ^ 1 - C 25 * X ^ 2 - C 10 * X ^ 0 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 3
  · interval_cases k <;> norm_num [q0]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hr := q4 (j + 3) (by omega)
    simp only [show 0 ≤ j + 3 by omega, show 1 ≤ j + 3 by omega, show 2 ≤ j + 3 by omega,
      show 3 ≤ j + 3 by omega, show j + 3 - 0 = j + 3 by omega,
      show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega,
      show j + 3 - 3 = j by omega, show ¬ (j + 3 = 0) by omega, show ¬ (j + 3 = 1) by omega,
      show ¬ (j + 3 = 2) by omega, if_true, if_false] at hr ⊢
    linear_combination (-1 : ℝ) * hr

open PowerSeries in
theorem forallPartA248833 (u v R : ℕ → ℝ) (hc : IsChain u v R) :
    (∀ n, 3 ≤ n → 1 / R n = 9 * (1 / R (n - 1)) - 9 * (1 / R (n - 2)) + 1 / R (n - 3)) ∧
      PowerSeries.mk (fun n => 1 / R n) * ((X - 1) * (X ^ 2 - 8 * X + 1)) =
        -5 * (5 * X ^ 2 - 13 * X + 2) := by
  have h := q6 hc
  refine ⟨fun n hn => ?_, ?_⟩
  · simp only [h]
    exact q4 n hn
  · have e : (fun n => 1 / R n) = q0 := funext h
    rw [e]
    exact q5

theorem existsChainA248833 : ∃ u v R : ℕ → ℝ, IsChain u v R := by
  refine ⟨fun n => Real.sqrt (2 / 75 - 4 / 15 * (1 / q0 n)), fun n => 1 / q0 n,
    fun n => 1 / q0 n, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨c1, -, -, -⟩ := q2 n
    have hpos : 0 < q0 n := by linarith
    have hr : 0 < 1 / q0 n := by positivity
    have hr1 : 1 / q0 n ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) c1
    have hs0 : 0 ≤ 2 / 75 - 4 / 15 * (1 / q0 n) := by linarith
    have hsq := Real.sq_sqrt hs0
    refine ⟨hr, rfl, by rw [hsq]; linarith, by linarith, ?_⟩
    linear_combination hsq
  · show 1 / q0 0 = 1 / 10
    norm_num [q0]
  · intro n
    obtain ⟨c1, c2, c0, c3⟩ := q2 n
    have hpos : 0 < q0 n := by linarith
    have hpos' : 0 < q0 (n + 1) := by linarith
    have hs0 : 0 ≤ 2 / 75 - 4 / 15 * (1 / q0 n) := by
      have : 1 / q0 n ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) c1
      linarith
    have hs0' : 0 ≤ 2 / 75 - 4 / 15 * (1 / q0 (n + 1)) := by
      have : 1 / q0 (n + 1) ≤ 1 / 10 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hsq := Real.sq_sqrt hs0
    have hsq' := Real.sq_sqrt hs0'
    have hid : (((2 / 75 - 4 / 15 * (1 / q0 n)) +
        (2 / 75 - 4 / 15 * (1 / q0 (n + 1))) -
        4 * (1 / q0 n) * (1 / q0 (n + 1))) / 2) ^ 2 -
        (2 / 75 - 4 / 15 * (1 / q0 n)) * (2 / 75 - 4 / 15 * (1 / q0 (n + 1))) =
        4 * (q0 n ^ 2 + q0 (n + 1) ^ 2 -
          8 * q0 n * q0 (n + 1) +
          30 * (q0 n + q0 (n + 1)) + 225) /
          (225 * q0 n ^ 2 * q0 (n + 1) ^ 2) := by
      field_simp
      ring
    rw [c3, mul_zero, zero_div] at hid
    have hnum : ((2 / 75 - 4 / 15 * (1 / q0 n)) +
        (2 / 75 - 4 / 15 * (1 / q0 (n + 1))) -
        4 * (1 / q0 n) * (1 / q0 (n + 1))) / 2 =
        2 * (q0 n * q0 (n + 1) - 5 * q0 n -
          5 * q0 (n + 1) - 75) / (75 * q0 n * q0 (n + 1)) := by
      field_simp
      ring
    have hnn : 0 ≤ ((2 / 75 - 4 / 15 * (1 / q0 n)) +
        (2 / 75 - 4 / 15 * (1 / q0 (n + 1))) -
        4 * (1 / q0 n) * (1 / q0 (n + 1))) / 2 := by
      rw [hnum]
      apply div_nonneg _ (by positivity)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ q0 n - 10 by linarith)
        (show (0 : ℝ) ≤ q0 (n + 1) - 25 by linarith)]
    have hss : Real.sqrt (2 / 75 - 4 / 15 * (1 / q0 n)) *
        Real.sqrt (2 / 75 - 4 / 15 * (1 / q0 (n + 1))) =
        ((2 / 75 - 4 / 15 * (1 / q0 n)) +
          (2 / 75 - 4 / 15 * (1 / q0 (n + 1))) -
          4 * (1 / q0 n) * (1 / q0 (n + 1))) / 2 := by
      rw [← Real.sqrt_mul hs0, Real.sqrt_eq_iff_eq_sq (mul_nonneg hs0 hs0') hnn]
      linarith
    refine ⟨?_, Or.inl ?_⟩
    · intro h
      have e : 1 / q0 (n + 1) = 1 / q0 n := congrArg (fun p => p.2.2) h
      have := inv_inj.1 (by simpa only [one_div] using e)
      linarith
    · show (Real.sqrt (2 / 75 - 4 / 15 * (1 / q0 (n + 1))) -
          Real.sqrt (2 / 75 - 4 / 15 * (1 / q0 n))) ^ 2 +
          (1 / q0 (n + 1) - 1 / q0 n) ^ 2 =
          (1 / q0 n + 1 / q0 (n + 1)) ^ 2
      linear_combination hsq' + hsq - 2 * hss
  · intro n h
    obtain ⟨c1, c2, -, -⟩ := q2 n
    obtain ⟨-, d2, -, -⟩ := q2 (n + 1)
    have e : 1 / q0 (n + 2) = 1 / q0 n := congrArg (fun p => p.2.2) h
    have := inv_inj.1 (by simpa only [one_div] using e)
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a248833.main :=
  ⟨OMA.Helpers.existsChainA248833, OMA.Helpers.forallPartA248833⟩
