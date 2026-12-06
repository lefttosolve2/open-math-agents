import OMAStatements.S_mo_164803

/-!
# Counterexample to the O(x^(-1/4)) error term in Cojocaru-Murty's lemma application

We disprove `OMA.S_mo_164803.main`: taking `A₁ = 1`, `A₂ = 1`, and
`S t = log t + 1 + t^(-1/4)`, every hypothesis holds (with `C = 1`), yet
`I S x - claimed 1 1 x = ∫_3^x t^(-1/4) / (t * (1 + log x - log t)) dt`
is bounded below for `x ≥ 4` by the integral over `[3, 4]`, which is at least
`(4^(-1/4) / 4) / (1 + log x)`. Evaluating along `x = exp (4 * n)` contradicts
`O(x^(-1/4))` because `c * exp n` dominates `C * (1 + 4 * n)`.
-/

open OMA.S_mo_164803 Filter Asymptotics MeasureTheory

namespace OMA.P_mo_164803

private noncomputable def S0 (t : ℝ) : ℝ :=
  Real.log t + 1 + t ^ (-(1 / 4 : ℝ))

private lemma continuousOn_rpow (x : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (Set.Icc 3 x) :=
  continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (by change 0 < t; linarith [ht.1]))

private lemma continuousOn_log_Icc (x : ℝ) :
    ContinuousOn Real.log (Set.Icc 3 x) :=
  Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])

private lemma S0_intervalIntegrable (x : ℝ) (hx : 3 ≤ x) :
    IntervalIntegrable S0 volume 3 x := by
  refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
  exact ((continuousOn_log_Icc x).add continuousOn_const).add (continuousOn_rpow x)

private lemma S0_err :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → |S0 t - (1 * Real.log t + 1)| ≤ C * t ^ (-(1 / 4 : ℝ)) := by
  refine ⟨1, fun t ht => ?_⟩
  have hrpow : 0 ≤ t ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hdiff : S0 t - (1 * Real.log t + 1) = t ^ (-(1 / 4 : ℝ)) := by
    dsimp [S0]
    ring
  rw [hdiff, abs_of_nonneg hrpow, one_mul]

private lemma denom_pos {x t : ℝ} (ht3 : 3 ≤ t) (htx : t ≤ x) :
    0 < t * (1 + Real.log x - Real.log t) := by
  have ht0 : 0 < t := by linarith
  have hlog : Real.log t ≤ Real.log x := Real.log_le_log ht0 htx
  have hfac : 0 < 1 + Real.log x - Real.log t := by linarith
  exact mul_pos ht0 hfac

private lemma continuousOn_denom (x : ℝ) :
    ContinuousOn (fun t : ℝ => t * (1 + Real.log x - Real.log t)) (Set.Icc 3 x) :=
  continuousOn_id.mul (continuousOn_const.sub (continuousOn_log_Icc x))

private lemma diff_integrable (x : ℝ) (hx : 3 ≤ x) :
    IntervalIntegrable (fun t => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)))
      volume 3 x := by
  refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
  exact (continuousOn_rpow x).div (continuousOn_denom x) fun t ht =>
    ne_of_gt (denom_pos ht.1 ht.2)

private lemma inv_integrable (x : ℝ) (hx : 3 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / t) volume 3 x := by
  refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
  exact continuousOn_const.div continuousOn_id fun t ht => ne_of_gt (by linarith [ht.1])

private lemma kernel_integrable (x : ℝ) (hx : 3 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / (t * (1 + Real.log x - Real.log t))) volume 3 x := by
  refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
  exact continuousOn_const.div (continuousOn_denom x) fun t ht => ne_of_gt (denom_pos ht.1 ht.2)

private lemma I_S0_integrable (x : ℝ) (hx : 3 ≤ x) :
    IntervalIntegrable (fun t : ℝ => S0 t / (t * (1 + Real.log x - Real.log t))) volume 3 x := by
  refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
  have hS : ContinuousOn S0 (Set.Icc 3 x) :=
    ((continuousOn_log_Icc x).add continuousOn_const).add (continuousOn_rpow x)
  exact hS.div (continuousOn_denom x) fun t ht => ne_of_gt (denom_pos ht.1 ht.2)

private lemma diff_eq_integral (x : ℝ) (hx : 3 ≤ x) :
    I S0 x - claimed 1 1 x =
      ∫ t in (3 : ℝ)..x, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
  unfold I claimed
  have h1 := intervalIntegral.integral_const_mul (-1 : ℝ) (fun t : ℝ => 1 / t)
    (a := (3 : ℝ)) (b := x) (μ := volume)
  have h2 := intervalIntegral.integral_const_mul (1 * Real.log x + 1 + 1)
    (fun t : ℝ => 1 / (t * (1 + Real.log x - Real.log t))) (a := (3 : ℝ)) (b := x) (μ := volume)
  rw [← h1, ← h2]
  have hint1 : IntervalIntegrable (fun t : ℝ => -1 * (1 / t)) volume 3 x :=
    (inv_integrable x hx).const_mul (-1)
  have hint2 : IntervalIntegrable
      (fun t : ℝ => (1 * Real.log x + 1 + 1) * (1 / (t * (1 + Real.log x - Real.log t))))
      volume 3 x :=
    (kernel_integrable x hx).const_mul _
  rw [← intervalIntegral.integral_add hint1 hint2]
  rw [← intervalIntegral.integral_sub (I_S0_integrable x hx) (hint1.add hint2)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hx] at ht
  have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
  have hden0 : 1 + Real.log x - Real.log t ≠ 0 := by
    have hlog := Real.log_le_log (by linarith [ht.1]) ht.2
    linarith
  dsimp [S0]
  field_simp [ht0, hden0]
  ring

private lemma diff_lower_bound (x : ℝ) (hx : 4 ≤ x) :
    ((4 : ℝ) ^ (-(1 / 4 : ℝ)) / 4) / (1 + Real.log x) ≤ I S0 x - claimed 1 1 x := by
  have hx3 : 3 ≤ x := by linarith
  rw [diff_eq_integral x hx3]
  have hf34 : IntervalIntegrable
      (fun t : ℝ => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) volume 3 4 :=
    (diff_integrable x hx3).mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le hx3]; exact ⟨le_rfl, hx3⟩)
      (by rw [Set.uIcc_of_le hx3]; exact ⟨by norm_num, hx⟩))
  have hf4x : IntervalIntegrable
      (fun t : ℝ => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) volume 4 x :=
    (diff_integrable x hx3).mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le hx3]; exact ⟨by norm_num, hx⟩)
      (by rw [Set.uIcc_of_le hx3]; exact ⟨hx3, le_rfl⟩))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hf34 hf4x
  have hnonneg4x : 0 ≤ ∫ t in (4 : ℝ)..x,
      t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    refine intervalIntegral.integral_nonneg hx fun t ht => ?_
    exact div_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)
      (denom_pos (by linarith [ht.1]) ht.2).le
  have hc_le_34 : ((4 : ℝ) ^ (-(1 / 4 : ℝ)) / 4) / (1 + Real.log x) ≤
      ∫ t in (3 : ℝ)..4, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    let c : ℝ := ((4 : ℝ) ^ (-(1 / 4 : ℝ)) / 4) / (1 + Real.log x)
    have hint_c : IntervalIntegrable (fun _ : ℝ => c) volume 3 4 :=
      intervalIntegrable_const
    have hc_int : ∫ _ in (3 : ℝ)..4, c = c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    change c ≤ _
    rw [← hc_int]
    refine intervalIntegral.integral_mono_on (by norm_num) hint_c hf34 fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hpow : (4 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ t ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by norm_num)
    have hden_pos : 0 < t * (1 + Real.log x - Real.log t) :=
      denom_pos ht.1 (by linarith [ht.2])
    have hden_le : t * (1 + Real.log x - Real.log t) ≤ 4 * (1 + Real.log x) := by
      have h1 : 1 + Real.log x - Real.log t ≤ 1 + Real.log x := by linarith
      have h2 : 0 ≤ 1 + Real.log x - Real.log t := by
        have := Real.log_le_log ht0 (by linarith [ht.2] : t ≤ x)
        linarith
      nlinarith [ht.2]
    have hnum_nonneg : 0 ≤ (4 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    have hdiv1 : (4 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * (1 + Real.log x)) ≤
        t ^ (-(1 / 4 : ℝ)) / (4 * (1 + Real.log x)) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    have hdiv2 : t ^ (-(1 / 4 : ℝ)) / (4 * (1 + Real.log x)) ≤
        t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg ht0.le _) hden_pos hden_le
    have hc_eq : c = (4 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * (1 + Real.log x)) := by
      dsimp [c]; rw [div_div]
    linarith [hc_eq ▸ hdiv1.trans hdiv2]
  linarith

end OMA.P_mo_164803

/-- Disproof of `OMA.S_mo_164803.main`: the error in Lemma 10.2.3 integrates on `[3, 4]`
to `Θ(1 / log x)`, which is not `O(x^(-1/4))`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164803.main) := by
  intro hmain
  have hO := hmain 1 1 zero_lt_one zero_lt_one OMA.P_mo_164803.S0
    OMA.P_mo_164803.S0_intervalIntegrable OMA.P_mo_164803.S0_err
  obtain ⟨C, hC_pos, hC_ev⟩ := hO.exists_pos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hC_ev.bound
  let c : ℝ := (4 : ℝ) ^ (-(1 / 4 : ℝ)) / 4
  have hc_pos : 0 < c := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max X 4) (8 * C / c + 4))
  have hn1 : (1 : ℝ) ≤ n := by
    have : (4 : ℝ) < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    linarith
  let x : ℝ := Real.exp (4 * (n : ℝ))
  have hx_ge_X : X ≤ x := by
    have h1 : X < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have h2 : (n : ℝ) < Real.exp (4 * (n : ℝ)) := by
      have := Real.add_one_lt_exp (by positivity : (4 * (n : ℝ)) ≠ 0)
      linarith
    linarith
  have hx_ge_4 : 4 ≤ x := by
    have h1 : (4 : ℝ) < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have h2 : (n : ℝ) < Real.exp (4 * (n : ℝ)) := by
      have := Real.add_one_lt_exp (by positivity : (4 * (n : ℝ)) ≠ 0)
      linarith
    linarith
  have hbound := hX x hx_ge_X
  have hlow := OMA.P_mo_164803.diff_lower_bound x hx_ge_4
  have hlogx : Real.log x = 4 * (n : ℝ) := Real.log_exp _
  have hpowx : x ^ (-(1 / 4 : ℝ)) = Real.exp (-(n : ℝ)) := by
    dsimp [x]
    rw [← Real.exp_mul]
    congr 1
    ring
  have hnorm_low : c / (1 + 4 * (n : ℝ)) ≤ ‖I OMA.P_mo_164803.S0 x - claimed 1 1 x‖ := by
    have hle : c / (1 + Real.log x) ≤ |I OMA.P_mo_164803.S0 x - claimed 1 1 x| :=
      le_trans hlow (le_abs_self _)
    rw [Real.norm_eq_abs, ← hlogx]
    exact hle
  have hnorm_rhs : ‖x ^ (-(1 / 4 : ℝ))‖ = Real.exp (-(n : ℝ)) := by
    rw [hpowx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hnorm_rhs] at hbound
  have hineq : c / (1 + 4 * (n : ℝ)) ≤ C * Real.exp (-(n : ℝ)) := hnorm_low.trans hbound
  have hexp_pos : 0 < Real.exp (n : ℝ) := Real.exp_pos _
  have h1n_pos : 0 < 1 + 4 * (n : ℝ) := by positivity
  have hmul : c * Real.exp (n : ℝ) ≤ C * (1 + 4 * (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hineq (mul_pos h1n_pos hexp_pos).le
    rw [← mul_assoc, div_mul_cancel₀ _ h1n_pos.ne'] at h1
    have h2 : Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith [show C * Real.exp (-(n : ℝ)) * ((1 + 4 * (n : ℝ)) * Real.exp (n : ℝ)) =
      C * (1 + 4 * (n : ℝ)) from by
        calc
          C * Real.exp (-(n : ℝ)) * ((1 + 4 * (n : ℝ)) * Real.exp (n : ℝ))
            = C * (1 + 4 * (n : ℝ)) * (Real.exp (-(n : ℝ)) * Real.exp (n : ℝ)) := by ring
          _ = C * (1 + 4 * (n : ℝ)) := by rw [h2, mul_one]]
  have hexp_quad : (n : ℝ) ^ 2 / 2 ≤ Real.exp (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (n : ℝ) by positivity) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat] at hsum
    linarith
  have hn_gt : 8 * C / c + 4 < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hc_quad : C * (1 + 4 * (n : ℝ)) < c * ((n : ℝ) ^ 2 / 2) := by
    have hn_mul : 8 * C + 4 * c < c * n := by
      have := mul_lt_mul_of_pos_right hn_gt hc_pos
      rw [add_mul, div_mul_cancel₀ _ hc_pos.ne'] at this
      linarith
    nlinarith
  nlinarith
