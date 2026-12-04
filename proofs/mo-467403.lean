import OMAStatements.S_mo_467403

namespace OMA.P_mo_467403

open OMA.S_mo_467403 Set Filter
open scoped Topology

private lemma eval_append (L₁ L₂ : ExpSum) (t : ℝ) :
    eval (L₁ ++ L₂) t = eval L₁ t + eval L₂ t := by
  simp [eval]

private lemma eval_scale (c : ℝ) (L : ExpSum) (t : ℝ) :
    eval (scale c L) t = c * eval L t := by
  induction L with
  | nil => simp [eval, scale]
  | cons p L ih =>
    simp only [scale, List.map_cons, eval, List.sum_cons] at ih ⊢
    rw [ih]; ring

private lemma eval_mul_cons (p : ℝ × ℝ) (R : ExpSum) (t : ℝ) :
    (List.map ((fun q : ℝ × ℝ => q.1 * Real.exp (q.2 * t)) ∘
      fun q : ℝ × ℝ => (p.1 * q.1, p.2 + q.2)) R).sum =
      (p.1 * Real.exp (p.2 * t)) * (List.map (fun q : ℝ × ℝ => q.1 * Real.exp (q.2 * t)) R).sum := by
  induction R with
  | nil => simp
  | cons q R' ihR =>
    simp only [List.map_cons, Function.comp_apply, List.sum_cons] at ihR ⊢
    rw [ihR, add_mul, Real.exp_add]
    ring

private lemma eval_mul (L R : ExpSum) (t : ℝ) :
    eval (mul L R) t = eval L t * eval R t := by
  induction L with
  | nil => simp [eval, mul]
  | cons p L ih =>
    change eval (List.map (fun q => (p.1 * q.1, p.2 + q.2)) R ++ mul L R) t = eval (p :: L) t * eval R t
    rw [eval_append, ih]
    simp only [eval, List.map_cons, List.sum_cons, List.map_map]
    rw [eval_mul_cons p R t]
    ring

private lemma eval_powers (L : ExpSum) (k : ℕ) (t : ℝ) :
    eval (powers L k) t = (eval L t) ^ k := by
  induction k with
  | zero => simp [powers, eval]
  | succ k ih =>
    rw [powers, eval_mul, ih, pow_succ]

private lemma continuous_eval (L : ExpSum) : Continuous (eval L) := by
  induction L with
  | nil =>
    have h : eval [] = fun _ => 0 := funext fun _ => by simp [eval]
    rw [h]
    exact continuous_const
  | cons p L ih =>
    have h : eval (p :: L) = fun t => p.1 * Real.exp (p.2 * t) + eval L t :=
      funext fun t => by simp [eval]
    rw [h]
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add ih

private lemma integral_eval (L : ExpSum) (a b : ℝ) :
    (∫ t in a..b, eval L t) = (L.map (integralTerm a b)).sum := by
  induction L with
  | nil => simp [eval]
  | cons p L ih =>
    have h : eval (p :: L) = fun t => p.1 * Real.exp (p.2 * t) + eval L t :=
      funext fun t => by simp [eval]
    rw [h]
    simp only [List.map_cons, List.sum_cons]
    have hcont_p : Continuous (fun t => p.1 * Real.exp (p.2 * t)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_add (hcont_p.intervalIntegrable a b)
      ((continuous_eval L).intervalIntegrable a b), ih]
    congr 1
    rw [intervalIntegral.integral_const_mul]
    dsimp only [integralTerm]
    congr 1
    by_cases hp2 : p.2 = 0
    · rw [if_pos hp2]
      simp [hp2]
    · rw [if_neg hp2]
      have hderiv : ∀ t ∈ uIcc a b,
          HasDerivAt (fun x => Real.exp (p.2 * x) / p.2) (Real.exp (p.2 * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x => p.2 * x) p.2 t := by
          simpa using (hasDerivAt_id t).const_mul p.2
        have h2 := (h1.exp).div_const p.2
        rwa [mul_div_cancel_right₀ _ hp2] at h2
      have hcont : IntervalIntegrable (fun t => Real.exp (p.2 * t)) MeasureTheory.volume a b :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont, sub_div]

theorem solution : type_of% @OMA.S_mo_467403.main := by
  intro A B a b hab hB_ne
  have hB_cont : Continuous (eval B) := continuous_eval B
  have hA_cont : Continuous (eval A) := continuous_eval A
  have hne_icc : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn hne_icc (hB_cont.pow 2).continuousOn
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn hne_icc (hB_cont.pow 2).continuousOn
  have hm_pos : 0 < (eval B t_min) ^ 2 := sq_pos_of_ne_zero (hB_ne t_min ht_min_mem)
  let M : ℝ := (eval B t_max) ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, ?_⟩
  let q : ℝ := 1 - (eval B t_min) ^ 2 / M
  have hq0 : 0 ≤ q := by
    have hle : (eval B t_min) ^ 2 ≤ (eval B t_max) ^ 2 := ht_max ht_min_mem
    have hdiv : (eval B t_min) ^ 2 / M ≤ 1 := by
      rw [div_le_one hM_pos]; dsimp only [M]; linarith
    dsimp only [q]; linarith
  have hq1 : q < 1 := by
    have hpos : 0 < (eval B t_min) ^ 2 / M := div_pos hm_pos hM_pos
    dsimp only [q]; linarith
  let f : ℕ → ℝ → ℝ := fun k t =>
    (M⁻¹ * (eval A t * eval B t)) * (1 - M⁻¹ * (eval B t) ^ 2) ^ k
  have hterms : ∀ k : ℕ, terms A B M a b k = ∫ t in a..b, f k t := by
    intro k
    dsimp only [terms]
    rw [← integral_eval]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [eval_mul, eval_scale, eval_mul, eval_powers]
    have h1 : eval ((1, 0) :: scale (-M⁻¹) (mul B B)) t = 1 - M⁻¹ * (eval B t) ^ 2 := by
      change 1 * Real.exp (0 * t) + eval (scale (-M⁻¹) (mul B B)) t = 1 - M⁻¹ * (eval B t) ^ 2
      rw [zero_mul, Real.exp_zero, mul_one, eval_scale, eval_mul]
      ring
    rw [h1]
  -- Show uniform bound |f k t| ≤ C * q ^ k on Icc a b
  obtain ⟨t_A, _, ht_A⟩ := isCompact_Icc.exists_isMaxOn hne_icc
    ((hA_cont.mul hB_cont).abs).continuousOn
  let C : ℝ := M⁻¹ * |eval A t_A * eval B t_A|
  have hC_nn : 0 ≤ C := by positivity
  have hbound : ∀ k : ℕ, ∀ t ∈ Icc a b, ‖f k t‖ ≤ C * q ^ k := by
    intro k t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos), abs_pow]
    have hA_le : |eval A t * eval B t| ≤ |eval A t_A * eval B t_A| := ht_A ht
    have hbase_nn : 0 ≤ 1 - M⁻¹ * (eval B t) ^ 2 := by
      have hle : (eval B t) ^ 2 ≤ (eval B t_max) ^ 2 := ht_max ht
      have hdiv : M⁻¹ * (eval B t) ^ 2 ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one hM_pos]; dsimp only [M]; linarith
      linarith
    have hbase_le : 1 - M⁻¹ * (eval B t) ^ 2 ≤ q := by
      have hge : (eval B t_min) ^ 2 ≤ (eval B t) ^ 2 := ht_min ht
      have hdiv : (eval B t_min) ^ 2 / M ≤ M⁻¹ * (eval B t) ^ 2 := by
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hge hM_pos.le
      dsimp only [q]; linarith
    rw [abs_of_nonneg hbase_nn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA_le (inv_pos.mpr hM_pos).le)
      (pow_le_pow_left₀ hbase_nn hbase_le k) (pow_nonneg hbase_nn k) hC_nn
  -- Prove HasSum via partial sums converging to ∫_a^b eval A t / eval B t
  have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N, terms A B M a b k) =
      (∫ t in a..b, eval A t / eval B t) -
        ∫ t in a..b, (eval A t / eval B t) * (1 - M⁻¹ * (eval B t) ^ 2) ^ N := by
    intro N
    simp_rw [hterms]
    have hf_int : ∀ k ∈ Finset.range N, IntervalIntegrable (f k) MeasureTheory.volume a b := fun k _ => by
      have hcont_k : Continuous (f k) :=
        (continuous_const.mul (hA_cont.mul hB_cont)).mul
          ((continuous_const.sub (continuous_const.mul (hB_cont.pow 2))).pow k)
      exact hcont_k.intervalIntegrable a b
    rw [← intervalIntegral.integral_finsetSum hf_int]
    have hAB_cont : ContinuousOn (fun t => eval A t / eval B t) (uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hA_cont.continuousOn.div hB_cont.continuousOn fun t ht => hB_ne t ht
    have hAB_int : IntervalIntegrable (fun t => eval A t / eval B t) MeasureTheory.volume a b :=
      hAB_cont.intervalIntegrable
    have hrem_int : IntervalIntegrable (fun t => (eval A t / eval B t) * (1 - M⁻¹ * (eval B t) ^ 2) ^ N)
        MeasureTheory.volume a b :=
      (hAB_cont.mul ((continuous_const.sub (continuous_const.mul (hB_cont.pow 2))).pow N).continuousOn).intervalIntegrable
    rw [← intervalIntegral.integral_sub hAB_int hrem_int]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have hBt : eval B t ≠ 0 := hB_ne t ht
    let r : ℝ := 1 - M⁻¹ * (eval B t) ^ 2
    have h1mr : 1 - r = M⁻¹ * (eval B t) ^ 2 := by dsimp only [r]; ring
    have h1mr_ne : 1 - r ≠ 0 := by rw [h1mr]; positivity
    have hgeom : (∑ k ∈ Finset.range N, r ^ k) = (1 - r ^ N) / (1 - r) := by
      have := geom_sum_mul_neg r N
      field_simp [h1mr_ne]
      linarith
    have hsum_f : (∑ k ∈ Finset.range N, f k t) = (M⁻¹ * (eval A t * eval B t)) * ∑ k ∈ Finset.range N, r ^ k := by
      rw [Finset.mul_sum]
    rw [hsum_f, hgeom, h1mr]
    dsimp only [r]
    field_simp [hM_pos.ne', hBt]
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · simp_rw [hpart]
    have hrem_tend : Tendsto
        (fun N : ℕ => ∫ t in a..b, (eval A t / eval B t) * (1 - M⁻¹ * (eval B t) ^ 2) ^ N)
        atTop (𝓝 0) := by
      have hAB_cont : ContinuousOn (fun t => |eval A t / eval B t|) (Icc a b) :=
        (hA_cont.continuousOn.div hB_cont.continuousOn fun t ht => hB_ne t ht).abs
      obtain ⟨t_D, _, ht_D⟩ := isCompact_Icc.exists_isMaxOn hne_icc hAB_cont
      let D : ℝ := |eval A t_D / eval B t_D|
      have hD_nn : 0 ≤ D := abs_nonneg _
      have hnorm_le : ∀ N : ℕ,
          ‖∫ t in a..b, (eval A t / eval B t) * (1 - M⁻¹ * (eval B t) ^ 2) ^ N‖ ≤
            (D * (b - a)) * q ^ N := by
        intro N
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
          (C := D * q ^ N) (f := fun t => (eval A t / eval B t) * (1 - M⁻¹ * (eval B t) ^ 2) ^ N)
          fun t ht => by
            rw [Set.uIoc_of_le hab] at ht
            have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            have hbase_nn : 0 ≤ 1 - M⁻¹ * (eval B t) ^ 2 := by
              have hle' : (eval B t) ^ 2 ≤ (eval B t_max) ^ 2 := ht_max ht'
              have hdiv : M⁻¹ * (eval B t) ^ 2 ≤ 1 := by
                rw [inv_mul_eq_div, div_le_one hM_pos]; dsimp only [M]; linarith
              linarith
            have hbase_le : 1 - M⁻¹ * (eval B t) ^ 2 ≤ q := by
              have hge : (eval B t_min) ^ 2 ≤ (eval B t) ^ 2 := ht_min ht'
              have hdiv : (eval B t_min) ^ 2 / M ≤ M⁻¹ * (eval B t) ^ 2 := by
                rw [inv_mul_eq_div]
                exact div_le_div_of_nonneg_right hge hM_pos.le
              dsimp only [q]; linarith
            rw [abs_of_nonneg hbase_nn]
            exact mul_le_mul (ht_D ht') (pow_le_pow_left₀ hbase_nn hbase_le N) (pow_nonneg hbase_nn N) hD_nn
        rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
        linarith
      have hupper : Tendsto (fun N : ℕ => (D * (b - a)) * q ^ N) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := D * (b - a))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
        rwa [mul_zero] at h
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
          (fun _ => norm_nonneg _) hnorm_le)
    have hlim := (tendsto_const_nhds (x := ∫ t in a..b, eval A t / eval B t)).sub hrem_tend
    rwa [sub_zero] at hlim
  · -- Summable (fun k => ‖terms A B M a b k‖)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (C * (b - a)))
    rw [hterms k]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := C * q ^ k) (f := f k) fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        exact hbound k t (Ioc_subset_Icc_self ht)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    linarith

end OMA.P_mo_467403

theorem OMA.solution : type_of% @OMA.S_mo_467403.main :=
  OMA.P_mo_467403.solution
