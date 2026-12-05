import OMAStatements.S_mo_411866

open Finset OMA.S_mo_411866

private theorem weight_nonneg (p : ℕ × ℕ) : 0 ≤ weight p := by
  unfold weight
  positivity

private theorem weight_summable : Summable weight := by
  let b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
  have hb : Summable b := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  have hbpos (n : ℕ) : 0 ≤ b n := by unfold b; positivity
  have hp : Summable (fun p : ℕ × ℕ => b p.1 * b p.2) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hbpos p.1) (hbpos p.2))).mpr
    refine ⟨fun n => hb.mul_left (b n), ?_⟩
    simp only [hb.tsum_mul_left]
    exact hb.mul_right _
  apply hp.of_nonneg_of_le weight_nonneg
  intro p
  let x : ℝ := (p.1 : ℝ) + 1
  let y : ℝ := (p.2 : ℝ) + 1
  change 1 / (x ^ 2 * y ^ 2 * max x y) ≤ 1 / x ^ 2 * (1 / y ^ 2)
  rw [div_mul_div_comm, one_mul]
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) p.1]
  exact one_div_le_one_div_of_le (by dsimp [x,y]; positivity)
    (le_mul_of_one_le_right (by positivity) (hx.trans (le_max_left _ _)))

theorem OMA.solution : type_of% @OMA.S_mo_411866.main := by
  constructor
  · intro a ha
    have hs : Summable (fun p => a p * weight p) :=
      weight_summable.of_norm_bounded fun p => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p)]
        exact mul_le_of_le_one_left (weight_nonneg p) (ha p)
    refine ⟨hs, ?_⟩
    intro U
    let s : Set (ℕ × ℕ) := {p | p ∉ U}
    have hsum : Summable (fun p : s => a p * weight p) := hs.subtype s
    have hw : Summable (fun p : s => weight p) := weight_summable.subtype s
    unfold tail
    simp only [one_mul]
    rw [abs_le]
    constructor
    · rw [← tsum_neg]
      exact hw.neg.tsum_le_tsum (fun p => by
        rw [← neg_one_mul (weight p)]
        exact mul_le_mul_of_nonneg_right (abs_le.mp (ha p)).1 (weight_nonneg p)) hsum
    · exact hsum.tsum_le_tsum (fun p =>
        mul_le_of_le_one_left (weight_nonneg p) (abs_le.mp (ha p)).2) hw
  · constructor
    · intro U c hc hU V hcard
      classical
      have hdiff : (V \ U).card ≤ (U \ V).card := card_sdiff_le_card_sdiff_iff.mpr hcard
      have hsum : ∑ p ∈ V \ U, weight p ≤ ∑ p ∈ U \ V, weight p := calc
        _ ≤ ∑ _p ∈ V \ U, c := sum_le_sum fun p hp =>
          le_of_not_ge fun h => (mem_sdiff.mp hp).2 ((hU p).mpr h)
        _ ≤ ∑ _p ∈ U \ V, c := by
          simpa only [sum_const, nsmul_eq_mul] using
            mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff : ((V \ U).card : ℝ) ≤ (U \ V).card) hc
        _ ≤ _ := sum_le_sum fun p hp => (hU p).mp (mem_sdiff.mp hp).1
      have hVs := sum_sdiff (f := weight) (inter_subset_left (s₁ := V) (s₂ := U))
      have hUs := sum_sdiff (f := weight) (inter_subset_left (s₁ := U) (s₂ := V))
      rw [sdiff_inter_self_left] at hVs hUs
      rw [inter_comm V U] at hVs
      have hkeep : ∑ p ∈ V, weight p ≤ ∑ p ∈ U, weight p := by linarith
      rw [tail, tail]
      simp only [one_mul]
      have hVt := weight_summable.sum_add_tsum_subtype_compl V
      have hUt := weight_summable.sum_add_tsum_subtype_compl U
      linarith
    · intro c hc
      classical
      have h : {p | c ≤ weight p}.Finite := by
        have he := weight_summable.tendsto_cofinite_zero.eventually_lt_const hc
        simpa only [Set.compl_ofPred, not_lt] using (Filter.mem_cofinite.mp he)
      exact ⟨h.toFinset, fun p => h.mem_toFinset⟩
