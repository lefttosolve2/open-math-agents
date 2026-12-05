import OMAStatements.S_mo_467403

open Set Filter MeasureTheory OMA.S_mo_467403
open scoped Topology

private theorem evalCons (p : ℝ × ℝ) (L : ExpSum) (t : ℝ) :
    eval (p :: L) t = p.1 * Real.exp (p.2 * t) + eval L t := rfl

private theorem evalScale (c : ℝ) (L : ExpSum) (t : ℝ) :
    eval (scale c L) t = c * eval L t := by
  simp only [eval, scale, List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left]

private theorem evalMul (L R : ExpSum) (t : ℝ) :
    eval (mul L R) t = eval L t * eval R t := by
  induction L with
  | nil => simp [mul, eval]
  | cons p L ih =>
    have h : eval (R.map (fun q => (p.1 * q.1, p.2 + q.2))) t =
        (p.1 * Real.exp (p.2 * t)) * eval R t := by
      simp only [eval, List.map_map, Function.comp_def, add_mul, Real.exp_add,
        ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro q _
      ring
    change eval ((R.map fun q => (p.1 * q.1, p.2 + q.2)) ++ mul L R) t = _
    rw [show ∀ X Y : ExpSum, eval (X ++ Y) t = eval X t + eval Y t from
      fun X Y => by simp [eval], h, ih, evalCons, add_mul]

private theorem evalPowers (L : ExpSum) (k : ℕ) (t : ℝ) :
    eval (powers L k) t = eval L t ^ k := by
  induction k with
  | zero => simp [powers, eval]
  | succ k ih => rw [powers, evalMul, ih, pow_succ]

private theorem evalContinuous (L : ExpSum) : Continuous (eval L) := by
  induction L with
  | nil => exact continuous_const
  | cons p L ih =>
    simp only [funext (evalCons p L)]
    exact (continuous_const.mul ((continuous_const.mul continuous_id).rexp)).add ih

private theorem integralEval (L : ExpSum) (a b : ℝ) :
    (∫ t in a..b, eval L t) = (L.map (integralTerm a b)).sum := by
  induction L with
  | nil => simp [eval]
  | cons p L ih =>
    have hc : Continuous (fun t : ℝ => p.1 * Real.exp (p.2 * t)) :=
      continuous_const.mul ((continuous_const.mul continuous_id).rexp)
    have hp : (∫ t in a..b, p.1 * Real.exp (p.2 * t)) = integralTerm a b p := by
      by_cases hz : p.2 = 0
      · simp [integralTerm, hz, mul_comm]
      · rw [intervalIntegral.integral_const_mul, integralTerm, if_neg hz]
        congr 1
        rw [intervalIntegral.integral_comp_mul_left Real.exp hz, integral_exp]
        simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
    simp only [evalCons, List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((evalContinuous L).intervalIntegrable _ _), hp, ih]

theorem OMA.solution : type_of% @OMA.S_mo_467403.main := by
  intro A B a b hab hB
  let W (t : ℝ) := eval B t ^ 2
  have hW : Continuous W := (evalContinuous B).pow 2
  have hn : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨t₁, ht₁, hlo⟩ := isCompact_Icc.exists_isMinOn hn hW.continuousOn
  obtain ⟨t₂, ht₂, hhi⟩ := isCompact_Icc.exists_isMaxOn hn hW.continuousOn
  let M := W t₂
  have hM : 0 < M := sq_pos_of_ne_zero (hB t₂ ht₂)
  let q := 1 - W t₁ / M
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hM).mpr (hhi ht₁))
  have hq1 : q < 1 := sub_lt_self _ (div_pos (sq_pos_of_ne_zero (hB t₁ ht₁)) hM)
  let G (t : ℝ) := M⁻¹ * (eval A t * eval B t)
  let R (t : ℝ) := 1 - W t / M
  let f (k : ℕ) (t : ℝ) := G t * R t ^ k
  have hG : Continuous G := continuous_const.mul ((evalContinuous A).mul (evalContinuous B))
  have hR : Continuous R := continuous_const.sub (hW.div_const _)
  obtain ⟨t₃, ht₃, hC⟩ := isCompact_Icc.exists_isMaxOn hn hG.norm.continuousOn
  let C := ‖G t₃‖
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ R t ∧ R t ≤ q :=
    ⟨sub_nonneg.mpr ((div_le_one hM).mpr (hhi ht)),
      sub_le_sub_left (div_le_div_of_nonneg_right (hlo ht) hM.le) 1⟩
  have hgeom : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0])).mul_left C
  have hsum : HasSum (fun k => ∫ t in a..b, f k t) (∫ t in a..b, eval A t / eval B t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => C * q ^ k)
    · exact fun k => (hG.mul (hR.pow k)).aestronglyMeasurable
    · intro k
      exact ae_of_all _ fun t ht => by
        have ht' : t ∈ Icc a b := by
          rw [uIoc_of_le hab] at ht
          exact ⟨ht.1.le, ht.2⟩
        rw [show f k t = G t * R t ^ k from rfl, norm_mul, norm_pow,
          Real.norm_of_nonneg (hbound t ht').1]
        exact mul_le_mul (hC ht') (pow_le_pow_left₀ (hbound t ht').1 (hbound t ht').2 k)
          (pow_nonneg (hbound t ht').1 _) (norm_nonneg _)
    · exact ae_of_all _ fun _ _ => hgeom
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun t ht => by
        have ht' : t ∈ Icc a b := by
          rw [uIoc_of_le hab] at ht
          exact ⟨ht.1.le, ht.2⟩
        have hlt : ‖R t‖ < 1 := by
          rw [Real.norm_of_nonneg (hbound t ht').1]
          exact (hbound t ht').2.trans_lt hq1
        have heq : G t * (1 - R t)⁻¹ = eval A t / eval B t := by
          dsimp [G, R, W]
          field_simp [hM.ne', hB t ht']
          ring
        rw [← heq]
        exact (hasSum_geometric_of_norm_lt_one hlt).mul_left (G t)
  refine ⟨M, hM, ?_⟩
  have heq : terms A B M a b = fun k => ∫ t in a..b, f k t := by
    funext k
    unfold terms
    rw [← integralEval]
    congr 1
    funext t
    simp only [evalMul, evalScale, evalPowers, evalCons, zero_mul, Real.exp_zero, mul_one]
    dsimp [f, G, R, W]
    ring
  rwa [heq]
