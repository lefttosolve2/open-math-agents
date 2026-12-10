import OMAStatements.S_oeis_a002467

open Finset NormedSpace

private theorem derangementRatio (n : ℕ) :
    (numDerangements n : ℝ) / n.factorial =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / k.factorial := by
  rw [← Int.cast_natCast, numDerangements_sum]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range_succ_iff.mp hk
  rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le h]
  push_cast [Nat.factorial_dvd_factorial h]
  field

private theorem derangementError (n : ℕ) :
    |Real.exp (-1) * n.factorial - (numDerangements n : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
  have decreasing : Antitone (fun k : ℕ => (k.factorial : ℝ)⁻¹) :=
    fun _ _ h => inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le h)
  have summable : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹) := by
    simpa [one_div] using Real.summable_pow_div_factorial 1
  have error := alternating_series_error_bound _ decreasing summable (n + 1)
  simp_rw [← div_eq_mul_inv] at error
  rw [(expSeries_div_hasSum_exp (-1 : ℝ)).tsum_eq, ← Real.exp_eq_exp_ℝ,
    ← derangementRatio] at error
  have positive : (0 : ℝ) < n.factorial := by positivity
  have scaled := mul_le_mul_of_nonneg_right error (abs_nonneg (n.factorial : ℝ))
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ positive.ne', abs_of_pos positive,
    Nat.factorial_succ] at scaled
  refine scaled.trans_eq ?_
  push_cast
  field

theorem OMA.solution : type_of% @OMA.S_oeis_a002467.main := by
  intro n hn
  have count : numDerangements n ≤ n.factorial := by
    simpa only [card_derangements_fin_eq_numDerangements, Fintype.card_perm, Fintype.card_fin]
      using Fintype.card_le_of_injective
        (Subtype.val : derangements (Fin n) → Equiv.Perm (Fin n)) Subtype.val_injective
  rw [one_div, ← Real.exp_neg, eq_comm, round_eq_iff, Set.mem_Ico,
    Int.cast_natCast, OMA.S_oeis_a002467.a, Nat.cast_sub count]
  have error := derangementError n
  rcases n with _ | _ | n
  · omega
  · norm_num [numDerangements] at error ⊢
    exact ⟨by linarith [le_abs_self (Real.exp (-1))], by linarith [Real.exp_pos (-1)]⟩
  · have half : 1 / (((n + 2 : ℕ) : ℝ) + 1) < 1 / 2 := by
      gcongr
      exact_mod_cast (show 2 < n + 2 + 1 by omega)
    have bounds := abs_lt.mp (error.trans_lt half)
    constructor <;> linarith [bounds.1, bounds.2]
