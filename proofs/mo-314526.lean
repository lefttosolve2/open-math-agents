import OMAStatements.S_mo_314526

open OMA.S_mo_314526
open scoped BigOperators

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_314526.main := by
  intro Ω _ μ _ X v C D hX hv hC hD mean Y h
  have hm (n : ℕ) : Measurable (Y n) := by
    dsimp [Y]
    fun_prop
  have hs (n : ℕ) (r : ℝ) : MeasurableSet {ω | r ≤ |Y n ω|} :=
    measurableSet_le measurable_const (hm n).abs
  constructor
  · intro ε hε
    let R := Real.sqrt (C / ε + 1)
    have hpos : 0 < C / ε + 1 := by positivity
    have hRs : R ^ 2 = C / ε + 1 := Real.sq_sqrt hpos.le
    refine ⟨R, Real.sqrt_pos.2 hpos, fun n => ?_⟩
    let A := {ω | R ≤ |Y n ω|}
    have hi : Integrable (A.indicator fun _ => R ^ 2) μ :=
      (integrable_const _).indicator (hs n R)
    have hle : (∫ ω, A.indicator (fun _ => R ^ 2) ω ∂μ) ≤ ∫ ω, Y n ω ^ 2 ∂μ := by
      apply integral_mono hi (h n).1
      intro ω
      by_cases hw : ω ∈ A
      · rw [indicator_of_mem hw]
        have hR0 : 0 ≤ R := Real.sqrt_nonneg _
        have hsq := pow_le_pow_left₀ hR0 (show R ≤ |Y n ω| from hw) 2
        simpa [sq_abs] using hsq
      · rw [indicator_of_notMem hw]
        exact sq_nonneg _
    rw [integral_indicator (hs n R), setIntegral_const, smul_eq_mul, mul_comm] at hle
    have hbound := hle.trans (h n).2.2.2.1
    have hRε : C < ε * R ^ 2 := by
      rw [hRs, mul_add, mul_comm ε (C / ε), div_mul_cancel₀ _ hε.ne']
      linarith
    by_contra! bad
    exact (not_lt_of_ge hbound) ((mul_comm ε (R ^ 2) ▸ hRε).trans_le
      (mul_le_mul_of_nonneg_left bad.le (sq_nonneg R)))
  · let r := Real.sqrt (v / 2)
    let B := 4 * D / v + 1
    have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hrs : r ^ 2 = v / 2 := Real.sq_sqrt (by positivity)
    have hB : 0 < B := by dsimp [B]; positivity
    have hDB : D / B < v / 4 := by
      apply (div_lt_iff₀ hB).2
      dsimp [B]
      field_simp
      nlinarith
    refine ⟨r, v / (4 * B), hr, by positivity, fun n => ?_⟩
    let A := {ω | r ≤ |Y n ω|}
    have hi : Integrable (A.indicator fun _ => B) μ :=
      (integrable_const _).indicator (hs n r)
    have hj : Integrable (fun ω => Y n ω ^ 4 / B) μ :=
      (h n).2.1.div_const B
    have hle : (∫ ω, Y n ω ^ 2 ∂μ) ≤
        ∫ ω, r ^ 2 + A.indicator (fun _ => B) ω + Y n ω ^ 4 / B ∂μ := by
      apply integral_mono (h n).1 (((integrable_const _).add hi).add hj)
      change ∀ ω, Y n ω ^ 2 ≤ r ^ 2 + A.indicator (fun _ => B) ω + Y n ω ^ 4 / B
      intro ω
      by_cases ha : ω ∈ A
      · rw [indicator_of_mem ha]
        by_cases hb : Y n ω ^ 2 ≤ B
        · linarith [sq_nonneg r, div_nonneg (by positivity : 0 ≤ Y n ω ^ 4) hB.le]
        · have hh : Y n ω ^ 2 ≤ Y n ω ^ 4 / B := by
            apply (le_div_iff₀ hB).2
            nlinarith [mul_nonneg (sq_nonneg (Y n ω)) (sub_nonneg.mpr (le_of_not_ge hb))]
          linarith [sq_nonneg r]
      · rw [indicator_of_notMem ha]
        have hsq := pow_le_pow_left₀ (abs_nonneg (Y n ω))
          (le_of_lt (lt_of_not_ge (show ¬ r ≤ |Y n ω| from ha))) 2
        rw [sq_abs] at hsq
        linarith [div_nonneg (by positivity : 0 ≤ Y n ω ^ 4) hB.le]
    have hconst : Integrable (fun _ : Ω => r ^ 2) μ := integrable_const _
    have hsum : (∫ ω, r ^ 2 + A.indicator (fun _ => B) ω + Y n ω ^ 4 / B ∂μ) =
        (∫ ω, r ^ 2 + A.indicator (fun _ => B) ω ∂μ) + (∫ ω, Y n ω ^ 4 / B ∂μ) :=
      integral_add (hconst.add hi) hj
    have hsum' : (∫ ω, r ^ 2 + A.indicator (fun _ => B) ω ∂μ) =
        (∫ _ : Ω, r ^ 2 ∂μ) + (∫ ω, A.indicator (fun _ => B) ω ∂μ) :=
      integral_add hconst hi
    rw [hsum, hsum', integral_indicator (hs n r), integral_div, setIntegral_const, integral_const,
      probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, hrs] at hle
    have h4 := div_le_div_of_nonneg_right (h n).2.2.2.2 hB.le
    have h2 := (h n).2.2.1
    apply (div_le_iff₀ (by positivity : 0 < 4 * B)).2
    linarith
