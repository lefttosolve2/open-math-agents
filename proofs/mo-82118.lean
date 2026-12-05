import OMAStatements.S_mo_82118

namespace OMA.P_mo_82118

open OMA.S_mo_82118 MeasureTheory
open scoped NNReal

private lemma response_bounds (second : Bool) (r γ : ℝ) (hr : 0 < r) (hγ : 0 < γ) (m : ℕ) :
    0 ≤ response second r γ m ∧ response second r γ m ≤ 1 := by
  unfold response
  split_ifs with hm hsec
  · exact ⟨le_rfl, zero_le_one⟩
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hexp_pos : 0 < ((m : ℝ) + 1) / (m : ℝ) * r := by positivity
    have h2_gt : (1 : ℝ) < (2 : ℝ) ^ (((m : ℝ) + 1) / (m : ℝ) * r) :=
      Real.one_lt_rpow (by norm_num) hexp_pos
    let z : ℝ := Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / (m : ℝ) * r) - 1) / γ)
    have hz_pos : 0 < z := Real.exp_pos _
    have hz_lt : z < 1 := by
      dsimp only [z]
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by linarith) hγ
    have hw_nn : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
    have hw_le : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hpow_le : z ^ m ≤ z ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)).symm
      conv_lhs => rw [hm1, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hz_pos.le _) hz_lt.le
    have hpow_le1 : z ^ (m - 1) ≤ 1 := pow_le_one₀ hz_pos.le hz_lt.le
    have hdiff_nn : 0 ≤ z ^ (m - 1) - z ^ m := sub_nonneg.mpr hpow_le
    have hdiff_le : z ^ (m - 1) - z ^ m ≤ 1 := by
      have : 0 ≤ z ^ m := pow_nonneg hz_pos.le _
      linarith
    exact ⟨mul_nonneg hw_nn hdiff_nn, by nlinarith⟩
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hexp_pos : 0 < ((m : ℝ) + 1) / (m : ℝ) * r := by positivity
    have h2_gt : (1 : ℝ) < (2 : ℝ) ^ (((m : ℝ) + 1) / (m : ℝ) * r) :=
      Real.one_lt_rpow (by norm_num) hexp_pos
    let z : ℝ := Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / (m : ℝ) * r) - 1) / γ)
    have hz_pos : 0 < z := Real.exp_pos _
    have hz_lt : z < 1 := by
      dsimp only [z]
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by linarith) hγ
    have hw_nn : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
    have hw_le : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact ⟨mul_nonneg hw_nn hz_pos.le, by nlinarith⟩

theorem solution : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ hr hγ second A
  have hgoal : ∀ {P Q : Prop}, P → (P → Q) → P ∧ Q := fun hp' hq' => ⟨hp', hq' hp'⟩
  apply hgoal
  · rw [integral_fintype]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m), smul_eq_mul]
      rfl
    · exact Integrable.of_finite
  · intro hE
    rw [hE]
    have hsplit : ∑ m : Fin (n + 1), weight n p hp m * response second r γ m =
        (∑ m ∈ A, weight n p hp m * response second r γ m) +
        (∑ m ∈ Aᶜ, weight n p hp m * response second r γ m) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit, add_sub_cancel_left]
    calc |∑ m ∈ Aᶜ, weight n p hp m * response second r γ m|
        ≤ ∑ m ∈ Aᶜ, |weight n p hp m * response second r γ m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Aᶜ, weight n p hp m := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hw : 0 ≤ weight n p hp m := ENNReal.toReal_nonneg
          obtain ⟨hr0, hr1⟩ := response_bounds second r γ hr hγ m
          rw [abs_of_nonneg (mul_nonneg hw hr0)]
          exact mul_le_of_le_one_right hw hr1

end OMA.P_mo_82118

theorem OMA.solution : type_of% @OMA.S_mo_82118.main := OMA.P_mo_82118.solution
