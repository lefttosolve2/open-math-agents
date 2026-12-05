import OMAStatements.S_mo_467403

/-!
# Proof for MathOverflow 467403

Proves `OMA.S_mo_467403.main`: on `[a, b]` where `eval B` is nowhere zero, `(eval B)^2` has
strictly positive minimum `m` and maximum `S`. Taking `M = S + 1` ensures
`0 ≤ 1 - (eval B t)^2 / M ≤ 1 - m / M < 1` uniformly on `[a, b]`, so the geometric series
`(M⁻¹ * eval A t * eval B t) * ∑_{k ≥ 0} (1 - M⁻¹ * (eval B t)^2)^k` converges uniformly to
`eval A t / eval B t`. Evaluating each exponential-sum integral termwise via `integralTerm` and
interchanging sum and integral by `intervalIntegral.hasSum_integral_of_dominated_convergence` yields
the result.
-/

namespace OMA.P_mo_467403

open MeasureTheory Filter Set
open OMA.S_mo_467403

private lemma eval_nil (t : ℝ) : eval [] t = 0 := by simp [eval]

private lemma eval_cons (p : ℝ × ℝ) (L : ExpSum) (t : ℝ) :
    eval (p :: L) t = p.1 * Real.exp (p.2 * t) + eval L t := by
  simp [eval]

private lemma eval_append (L R : ExpSum) (t : ℝ) :
    eval (L ++ R) t = eval L t + eval R t := by
  simp [eval, List.map_append, List.sum_append]

private lemma continuous_eval (L : ExpSum) : Continuous (eval L) := by
  induction L with
  | nil =>
    have h : eval [] = fun _ => (0 : ℝ) := funext eval_nil
    rw [h]
    exact continuous_const
  | cons p L ih =>
    have h : eval (p :: L) = fun t => p.1 * Real.exp (p.2 * t) + eval L t :=
      funext (eval_cons p L)
    rw [h]
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      ih

private lemma eval_scale (c : ℝ) (L : ExpSum) (t : ℝ) :
    eval (scale c L) t = c * eval L t := by
  induction L with
  | nil => simp [scale, eval]
  | cons p L ih =>
    simp [scale, eval_cons] at ih ⊢
    linarith

private lemma eval_map_mul (p : ℝ × ℝ) (R : ExpSum) (t : ℝ) :
    eval (R.map fun q => (p.1 * q.1, p.2 + q.2)) t = p.1 * Real.exp (p.2 * t) * eval R t := by
  induction R with
  | nil => simp [eval]
  | cons q R ih =>
    rw [List.map_cons, eval_cons, eval_cons, ih, add_mul, Real.exp_add]
    ring

private lemma eval_mul (L R : ExpSum) (t : ℝ) :
    eval (mul L R) t = eval L t * eval R t := by
  induction L with
  | nil => simp [mul, eval]
  | cons p L ih =>
    rw [mul, List.flatMap_cons, eval_append, eval_map_mul, eval_cons, add_mul]
    have hL : eval (L.flatMap fun p => R.map fun q => (p.1 * q.1, p.2 + q.2)) t =
        eval (mul L R) t := rfl
    rw [hL, ih]

private lemma eval_powers (L : ExpSum) (k : ℕ) (t : ℝ) :
    eval (powers L k) t = (eval L t) ^ k := by
  induction k with
  | zero => simp [powers, eval]
  | succ k ih => rw [powers, eval_mul, ih, pow_succ]

private lemma integralTerm_eq (a b : ℝ) (p : ℝ × ℝ) :
    integralTerm a b p = ∫ t in a..b, p.1 * Real.exp (p.2 * t) := by
  rcases p with ⟨c, d⟩
  by_cases hd : d = 0
  · subst hd
    simp [integralTerm, intervalIntegral.integral_const, mul_comm]
  · simp only [integralTerm, hd, ↓reduceIte]
    have hder : ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => (c / d) * Real.exp (d * x)) (c * Real.exp (d * t)) t := by
      intro t _
      have h1 := (((hasDerivAt_id t).const_mul d).exp).const_mul (c / d)
      rw [show c * Real.exp (d * t) = (c / d) * (Real.exp (d * t) * (d * 1)) by
        rw [mul_one, mul_comm (Real.exp (d * t)) d, ← mul_assoc, div_mul_cancel₀ _ hd]]
      exact h1
    have hcont : Continuous fun x : ℝ => c * Real.exp (d * x) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable a b)]
    field_simp [hd]

private lemma sum_integralTerm_eq (L : ExpSum) (a b : ℝ) :
    (L.map (integralTerm a b)).sum = ∫ t in a..b, eval L t := by
  induction L with
  | nil => simp [eval]
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, integralTerm_eq, ih]
    have hcont1 : IntervalIntegrable (fun t => p.1 * Real.exp (p.2 * t)) volume a b :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable a b
    have hcont2 : IntervalIntegrable (eval L) volume a b :=
      (continuous_eval L).intervalIntegrable a b
    rw [← intervalIntegral.integral_add hcont1 hcont2]
    exact intervalIntegral.integral_congr fun t _ => (eval_cons p L t).symm

end OMA.P_mo_467403

/-- Proves `OMA.S_mo_467403.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_467403.main := by
  intro A B a b hab hB_ne
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hB2_cont : Continuous (fun t => (OMA.S_mo_467403.eval B t) ^ 2) :=
    (OMA.P_mo_467403.continuous_eval B).pow 2
  obtain ⟨tmin, htmin_mem, htmin⟩ := isCompact_Icc.exists_isMinOn hne hB2_cont.continuousOn
  obtain ⟨tmax, _, htmax⟩ := isCompact_Icc.exists_isMaxOn hne hB2_cont.continuousOn
  set m := (OMA.S_mo_467403.eval B tmin) ^ 2
  set S := (OMA.S_mo_467403.eval B tmax) ^ 2
  have hm_pos : 0 < m := sq_pos_of_ne_zero (hB_ne tmin htmin_mem)
  have hS_nonneg : 0 ≤ S := sq_nonneg _
  set M := S + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, ?_⟩
  let Q : OMA.S_mo_467403.ExpSum :=
    (1, 0) :: OMA.S_mo_467403.scale (-M⁻¹) (OMA.S_mo_467403.mul B B)
  let P (k : ℕ) : OMA.S_mo_467403.ExpSum :=
    OMA.S_mo_467403.mul (OMA.S_mo_467403.scale M⁻¹ (OMA.S_mo_467403.mul A B))
      (OMA.S_mo_467403.powers Q k)
  have hterms : ∀ k, OMA.S_mo_467403.terms A B M a b k =
      ∫ t in a..b, OMA.S_mo_467403.eval (P k) t := fun k =>
    OMA.P_mo_467403.sum_integralTerm_eq (P k) a b
  rw [show OMA.S_mo_467403.terms A B M a b =
      fun k => ∫ t in a..b, OMA.S_mo_467403.eval (P k) t from funext hterms]
  let g (t : ℝ) := M⁻¹ * OMA.S_mo_467403.eval A t * OMA.S_mo_467403.eval B t
  let q (t : ℝ) := 1 - M⁻¹ * (OMA.S_mo_467403.eval B t) ^ 2
  have hQ_eval : ∀ t, OMA.S_mo_467403.eval Q t = q t := by
    intro t
    change OMA.S_mo_467403.eval ((1, 0) :: OMA.S_mo_467403.scale (-M⁻¹) (OMA.S_mo_467403.mul B B)) t =
      q t
    rw [OMA.P_mo_467403.eval_cons, OMA.P_mo_467403.eval_scale, OMA.P_mo_467403.eval_mul]
    dsimp [q]
    rw [zero_mul, Real.exp_zero, mul_one]
    ring
  have hP_eval : ∀ k t, OMA.S_mo_467403.eval (P k) t = g t * q t ^ k := by
    intro k t
    change OMA.S_mo_467403.eval
      (OMA.S_mo_467403.mul (OMA.S_mo_467403.scale M⁻¹ (OMA.S_mo_467403.mul A B))
        (OMA.S_mo_467403.powers Q k)) t = g t * q t ^ k
    rw [OMA.P_mo_467403.eval_mul, OMA.P_mo_467403.eval_scale, OMA.P_mo_467403.eval_mul,
      OMA.P_mo_467403.eval_powers, hQ_eval]
    dsimp [g]
    ring
  have hg_cont : Continuous fun t => |g t| :=
    ((continuous_const.mul (OMA.P_mo_467403.continuous_eval A)).mul
      (OMA.P_mo_467403.continuous_eval B)).abs
  obtain ⟨tC, _, htC⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont.continuousOn
  set C := |g tC|
  set r := 1 - m / M
  have hm_le_M : m < M := by
    have hm_le_S : m ≤ S := htmax htmin_mem
    linarith
  have hr_nonneg : 0 ≤ r := by
    have hdiv : m / M ≤ 1 := (div_le_one hM_pos).mpr hm_le_M.le
    linarith
  have hr_lt : r < 1 := by
    have hpos : 0 < m / M := div_pos hm_pos hM_pos
    linarith
  have hq_bounds : ∀ t ∈ Set.Icc a b, 0 ≤ q t ∧ q t ≤ r := by
    intro t ht
    have hlow : m ≤ (OMA.S_mo_467403.eval B t) ^ 2 := htmin ht
    have hhigh : (OMA.S_mo_467403.eval B t) ^ 2 ≤ S := htmax ht
    have hM_ge : (OMA.S_mo_467403.eval B t) ^ 2 ≤ M := by linarith
    have h1 : M⁻¹ * (OMA.S_mo_467403.eval B t) ^ 2 ≤ 1 := by
      rw [inv_mul_le_one₀ hM_pos]
      exact hM_ge
    have h2 : m / M ≤ M⁻¹ * (OMA.S_mo_467403.eval B t) ^ 2 := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hM_pos.le)
    refine ⟨by linarith, by linarith⟩
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ => C * r ^ k)
  · intro k
    exact (OMA.P_mo_467403.continuous_eval (P k)).aestronglyMeasurable
  · intro k
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht_icc : t ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at ht
      exact Set.Ioc_subset_Icc_self ht
    rw [hP_eval k t, Real.norm_eq_abs, abs_mul, abs_pow]
    obtain ⟨hq0, hqr⟩ := hq_bounds t ht_icc
    have hqabs : |q t| ≤ r := by
      rwa [abs_of_nonneg hq0]
    have hC : |g t| ≤ C := htC ht_icc
    have hrpow : |q t| ^ k ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg _) hqabs k
    exact mul_le_mul hC hrpow (pow_nonneg (abs_nonneg _) k) (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun _ _ => ?_
    exact (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left C
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t ht => ?_
    have ht_icc : t ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at ht
      exact Set.Ioc_subset_Icc_self ht
    obtain ⟨hq0, hqr⟩ := hq_bounds t ht_icc
    have hq_lt : q t < 1 := lt_of_le_of_lt hqr hr_lt
    have hs := (hasSum_geometric_of_lt_one hq0 hq_lt).mul_left (g t)
    have hsum_eq : g t * (1 - q t)⁻¹ = OMA.S_mo_467403.eval A t / OMA.S_mo_467403.eval B t := by
      have hBt : OMA.S_mo_467403.eval B t ≠ 0 := hB_ne t ht_icc
      dsimp [g, q]
      field_simp [hM_pos.ne', hBt]
      ring
    simp_rw [hP_eval _ t]
    rwa [hsum_eq] at hs
