import OMAStatements.S_mo_296708

namespace OMA.P_mo_296708

open OMA.S_mo_296708 ArithmeticFunction

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hdiff : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hnorm : ∀ t : ℝ, ‖Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ 1 := fun t => by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
    (f' := fun x : ℝ => Complex.I * Complex.exp (Complex.I * (x : ℂ)))
    (s := Set.univ) (C := 1)
    (fun t _ => (hdiff t).hasDerivWithinAt) (fun t _ => hnorm t) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hbound

private lemma expSum_lip (X : ℕ) (t s : ℝ) :
    |‖expSum X t‖ - ‖expSum X s‖| ≤ slopeBound X * |t - s| := by
  calc |‖expSum X t‖ - ‖expSum X s‖|
      ≤ ‖expSum X t - expSum X s‖ := abs_norm_sub_norm_le _ _
    _ = ‖∑ n ∈ Finset.range (X + 1), (↑(vonMangoldt n) : ℂ) *
          (Complex.exp (Complex.I * ((2 * Real.pi * n * t : ℝ) : ℂ)) -
           Complex.exp (Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ)))‖ := by
        unfold expSum
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ ∑ n ∈ Finset.range (X + 1),
          ‖(↑(vonMangoldt n) : ℂ) *
            (Complex.exp (Complex.I * ((2 * Real.pi * n * t : ℝ) : ℂ)) -
             Complex.exp (Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (X + 1),
          |vonMangoldt n| * (2 * Real.pi * n) * |t - s| := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := norm_exp_I_sub_le (2 * Real.pi * n * t) (2 * Real.pi * n * s)
        have h2 : |2 * Real.pi * n * t - 2 * Real.pi * n * s| =
            (2 * Real.pi * n) * |t - s| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (vonMangoldt n))
        linarith
    _ = slopeBound X * |t - s| := by
        unfold slopeBound
        rw [← Finset.sum_mul]

private lemma stdAddChar_natCast {N : ℕ} [NeZero N] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod N) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  congr 1
  push_cast
  ring

theorem solution : type_of% @OMA.S_mo_296708.main := by
  intro X N _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  constructor
  · intro j
    rw [ZMod.dft_apply]
    simp_rw [mul_neg, neg_neg, smul_eq_mul, coefficients, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold expSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single (n : ZMod N)]
    · rw [if_pos rfl, mul_comm]
      congr 1
      have hmul : (n : ZMod N) * (j : ZMod N) = ((n * j : ℕ) : ZMod N) := by push_cast; rfl
      rw [hmul, stdAddChar_natCast]
      congr 1
      push_cast
      ring
    · intro a _ ha
      rw [if_neg (Ne.symm ha), mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · -- Split ∫_0^1 into N subintervals [j/N, (j+1)/N]
    have hcont : Continuous (fun t : ℝ => ‖expSum X t‖) := by
      unfold expSum
      refine Continuous.norm (continuous_finsetSum _ fun n _ => ?_)
      exact continuous_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id))))
    let f : ℕ → ℝ := fun j => (j : ℝ) / (N : ℝ)
    have hsplit : ∫ t in (0 : ℝ)..1, ‖expSum X t‖ =
        ∑ j ∈ Finset.range N, ∫ t in f j..f (j + 1), ‖expSum X t‖ := by
      have h0 : f 0 = 0 := by simp [f]
      have h1 : f N = 1 := by simp [f]
      rw [← h0, ← h1]
      exact (intervalIntegral.sum_integral_adjacent_intervals (fun j _ =>
        hcont.intervalIntegrable _ _)).symm
    have hgrid : (∑ j ∈ Finset.range N, ‖expSum X (f j)‖) / (N : ℝ) =
        ∑ j ∈ Finset.range N, ∫ _t in f j..f (j + 1), ‖expSum X (f j)‖ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : f (j + 1) - f j = 1 / (N : ℝ) := by
        dsimp only [f]
        push_cast
        ring
      rw [hlen]
      ring
    have hdiff : (∫ t in (0 : ℝ)..1, ‖expSum X t‖) -
        (∑ j ∈ Finset.range N, ‖expSum X ((j : ℝ) / (N : ℝ))‖) / (N : ℝ) =
        ∑ j ∈ Finset.range N, ∫ t in f j..f (j + 1), (‖expSum X t‖ - ‖expSum X (f j)‖) := by
      rw [hsplit, hgrid, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
    rw [hdiff]
    calc |∑ j ∈ Finset.range N, ∫ t in f j..f (j + 1), (‖expSum X t‖ - ‖expSum X (f j)‖)|
        ≤ ∑ j ∈ Finset.range N, |∫ t in f j..f (j + 1), (‖expSum X t‖ - ‖expSum X (f j)‖)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range N, (slopeBound X / (N : ℝ)) * (1 / (N : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hle : f j ≤ f (j + 1) := by
            dsimp only [f]
            exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hNpos.le
          have hbound : ∀ t ∈ Set.uIoc (f j) (f (j + 1)),
              ‖‖expSum X t‖ - ‖expSum X (f j)‖‖ ≤ slopeBound X / (N : ℝ) := by
            intro t ht
            rw [Set.uIoc_of_le hle] at ht
            rw [Real.norm_eq_abs]
            have hlip := expSum_lip X t (f j)
            have hsb_nn : 0 ≤ slopeBound X :=
              Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (by positivity)
            have hdist : |t - f j| ≤ 1 / (N : ℝ) := by
              rw [abs_of_nonneg (by linarith [ht.1])]
              have hlen : f (j + 1) - f j = 1 / (N : ℝ) := by dsimp only [f]; push_cast; ring
              linarith [ht.2]
            calc |‖expSum X t‖ - ‖expSum X (f j)‖|
                ≤ slopeBound X * |t - f j| := hlip
              _ ≤ slopeBound X * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist hsb_nn
              _ = slopeBound X / (N : ℝ) := by ring
          have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
          rw [Real.norm_eq_abs] at hint
          have hlen : |f (j + 1) - f j| = 1 / (N : ℝ) := by
            have : f (j + 1) - f j = 1 / (N : ℝ) := by dsimp only [f]; push_cast; ring
            rw [this, abs_of_pos (by positivity)]
          rwa [hlen] at hint
      _ = slopeBound X / (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hNne]

end OMA.P_mo_296708

theorem OMA.solution : type_of% @OMA.S_mo_296708.main :=
  OMA.P_mo_296708.solution
