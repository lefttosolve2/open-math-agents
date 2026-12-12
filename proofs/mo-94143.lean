import OMAStatements.S_mo_94143

/-
Credit: @MattGaiser. Independent induction and geometric-comparison proof.
This is the registered s=1 special case stated in the source question, not
the original general lower-bound question. Statement: @Genbox, PR #80692.
-/

namespace Series94143

private lemma term (k : ℕ) :
    (∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) =
      ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
  simp only [pow_one, sub_sub_cancel]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have he : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    have hh : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by omega
    rw [hh, ← pow_add]

private lemma triangular_ge (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  rcases k with _ | k
  · omega
  · nlinarith

end Series94143

open Series94143

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  refine ⟨term, ?_⟩
  simp_rw [term]
  have hg : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  exact hg.of_nonneg_of_le (fun k => by positivity)
    (fun k => pow_le_pow_of_le_one (by norm_num) (by norm_num) (triangular_ge k))

