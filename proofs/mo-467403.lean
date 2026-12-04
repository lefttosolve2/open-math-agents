import OMAStatements.S_mo_467403

namespace OMA.X_mo_467403

open OMA.S_mo_467403 Set MeasureTheory Filter
open scoped Interval

private theorem eval_cons (p : ℝ × ℝ) (L : ExpSum) (t : ℝ) :
    eval (p :: L) t = p.1 * Real.exp (p.2*t) + eval L t := rfl

private theorem eval_mul (L R : ExpSum) (t : ℝ) : eval (mul L R) t = eval L t * eval R t := by
  induction L with
  | nil => simp [mul, eval]
  | cons p L ih =>
    have hf : (fun q : ℝ × ℝ ↦ (p.1*q.1)*Real.exp ((p.2+q.2)*t)) =
        fun q ↦ (p.1*Real.exp (p.2*t))*(q.1*Real.exp (q.2*t)) := by
      funext q
      rw [add_mul, Real.exp_add]
      ring
    rw [eval_cons, add_mul, ← ih]
    simp only [mul, eval, List.flatMap_cons, List.map_append, List.sum_append, List.map_map]
    change (List.map (fun q : ℝ × ℝ ↦ (p.1*q.1)*Real.exp ((p.2+q.2)*t)) R).sum + _ = _
    rw [hf, List.sum_map_mul_left]

private theorem eval_scale (c t : ℝ) (L : ExpSum) : eval (scale c L) t = c * eval L t := by
  simp only [scale, eval, List.map_map]
  change (List.map (fun p : ℝ × ℝ ↦ (c*p.1)*Real.exp (p.2*t)) L).sum = _
  simpa only [mul_assoc] using List.sum_map_mul_left L (fun p ↦ p.1 * Real.exp (p.2*t)) c

private theorem eval_powers (L : ExpSum) (t : ℝ) (n : ℕ) :
    eval (powers L n) t = (eval L t)^n := by
  induction n with
  | zero => norm_num [powers, eval]
  | succ n ih => rw [powers, eval_mul, ih, pow_succ]

private theorem eval_continuous (L : ExpSum) : Continuous (eval L) := by
  induction L with
  | nil =>
    change Continuous (fun _ : ℝ ↦ (0 : ℝ))
    exact continuous_const
  | cons p L ih =>
    have hp : Continuous (fun t : ℝ ↦ p.1 * Real.exp (p.2*t)) := by fun_prop
    exact hp.add ih

private theorem integral_single (a b : ℝ) (p : ℝ × ℝ) :
    (∫ t in a..b, p.1 * Real.exp (p.2*t)) = integralTerm a b p := by
  by_cases hp : p.2 = 0
  · simp [integralTerm, hp, intervalIntegral.integral_const, mul_comm]
  · let F (t : ℝ) := p.1 * (Real.exp (p.2*t) / p.2)
    have hf (t : ℝ) : HasDerivAt F (p.1 * Real.exp (p.2*t)) t := by
      have h := (((hasDerivAt_id t).const_mul p.2).exp.div_const p.2).const_mul p.1
      simpa [F, hp, mul_div_assoc, mul_comm (Real.exp _) p.2] using h
    have hc : Continuous (fun t : ℝ ↦ p.1 * Real.exp (p.2*t)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t) (hc.intervalIntegrable a b)]
    simp only [F, integralTerm, if_neg hp]
    ring

private theorem integral_eval (a b : ℝ) (L : ExpSum) :
    (∫ t in a..b, eval L t) = (L.map (integralTerm a b)).sum := by
  induction L with
  | nil => simp [eval]
  | cons p L ih =>
    simp only [eval_cons, List.map_cons, List.sum_cons]
    have hc : Continuous (fun t : ℝ ↦ p.1 * Real.exp (p.2*t)) := by fun_prop
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((eval_continuous L).intervalIntegrable _ _), ih, integral_single]

theorem result : type_of% @OMA.S_mo_467403.main := by
  intro A B a b hab hB
  let K := Icc a b
  let B2 (t : ℝ) := (eval B t)^2
  have hc : Continuous B2 := (eval_continuous B).pow 2
  have hK : K.Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn hK hc.continuousOn
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn hK hc.continuousOn
  let m := B2 u
  let M := B2 v + 1
  have hm : 0 < m := sq_pos_of_ne_zero (hB u hu)
  have hM : 0 < M := by dsimp [M,B2]; positivity
  have hMmax (t : ℝ) (ht : t ∈ K) : B2 t < M := by
    have h : B2 t ≤ B2 v := hmax ht
    dsimp [M]
    linarith
  let q := 1 - m/M
  have hq₀ : 0 ≤ q := sub_nonneg.2 ((div_le_one hM).2 (hMmax u hu).le)
  have hq₁ : q < 1 := sub_lt_self _ (div_pos hm hM)
  let E (t : ℝ) := M⁻¹ * (eval A t * eval B t)
  let r (t : ℝ) := 1 - B2 t / M
  have hE : Continuous E := continuous_const.mul ((eval_continuous A).mul (eval_continuous B))
  have hr : Continuous r := continuous_const.sub (hc.div_const _)
  obtain ⟨w, hw, hW⟩ := isCompact_Icc.exists_isMaxOn hK hE.norm.continuousOn
  let C := ‖E w‖
  let F (n : ℕ) (t : ℝ) := E t * r t ^ n
  have hfun (n : ℕ) : Continuous (F n) := hE.mul (hr.pow n)
  have h0 (t : ℝ) (ht : t ∈ K) : 0 ≤ r t :=
    sub_nonneg.2 ((div_le_one hM).2 (hMmax t ht).le)
  have hq (t : ℝ) (ht : t ∈ K) : r t ≤ q :=
    sub_le_sub_left (div_le_div_of_nonneg_right (hmin ht) hM.le) 1
  have htK {t : ℝ} (ht : t ∈ Ι a b) : t ∈ K := by
    rw [uIoc_of_le hab] at ht
    exact ⟨ht.1.le, ht.2⟩
  have hsum : HasSum (fun n ↦ ∫ t in a..b, F n t) (∫ t in a..b, eval A t / eval B t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ C * q^n)
    · exact fun n ↦ (hfun n).aestronglyMeasurable
    · intro n
      exact ae_of_all _ fun t ht ↦ by
        have he : ‖E t‖ ≤ C := hW (htK ht)
        change ‖E t * r t ^ n‖ ≤ C * q ^ n
        rw [norm_mul, norm_pow, Real.norm_of_nonneg (h0 t (htK ht))]
        exact mul_le_mul he (pow_le_pow_left₀ (h0 t (htK ht)) (hq t (htK ht)) n)
          (pow_nonneg (h0 t (htK ht)) _) (norm_nonneg _)
    · exact ae_of_all _ fun _ _ ↦ ((hasSum_geometric_of_lt_one hq₀ hq₁).mul_left C).summable
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun t ht ↦ by
        have hz := hB t (htK ht)
        have he := (hasSum_geometric_of_lt_one (h0 t (htK ht))
          ((hq t (htK ht)).trans_lt hq₁)).mul_left (E t)
        have hh : E t * (1-r t)⁻¹ = eval A t / eval B t := by
          have hd : 1-r t = B2 t / M := by dsimp [r]; ring
          rw [hd]
          dsimp [E,B2]
          field_simp [hM.ne', hz]
        rwa [hh] at he
  refine ⟨M,hM,?_⟩
  have he (n : ℕ) : terms A B M a b n = ∫ t in a..b, F n t := by
    rw [terms, ← integral_eval]
    congr 1
    funext t
    simp [eval_mul, eval_scale, eval_powers, eval_cons, F, E, r, B2,
      sq, div_eq_mul_inv, mul_comm, sub_eq_add_neg]
  rw [show terms A B M a b = (fun n ↦ ∫ t in a..b, F n t) from funext he]
  exact hsum

end OMA.X_mo_467403

theorem OMA.solution : type_of% @OMA.S_mo_467403.main := OMA.X_mo_467403.result
