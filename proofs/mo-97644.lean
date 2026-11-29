import OMAStatements.S_mo_97644

/-!
# mo-97644: `ζ(s, 0) = ζ(s - 1) - ζ(s)` and convergence of `ζ(5, -1)`

The inner sum over `0 < n₂ < n₁` of `1 / n₁ ^ s` has `n₁ - 1` equal terms, so the `n₁`-th term is
`1 / n₁ ^ (s - 1) - 1 / n₁ ^ s` (also at `n₁ = 0`, where both sides vanish). Both series converge for
`s ≥ 3`, and `zeta_nat_eq_tsum_of_gt_one` identifies their sums. For `ζ(5, -1)` the `n₁`-th term is
`(∑_{0<n₂<n₁} n₂) / n₁ ^ 5`, of norm at most `1 / n₁ ^ 3`.
-/

-- Problem: MathOverflow 97644 (multiple zeta values at non-positive integers)
-- Credit: @SulkBash

open Finset

namespace MO97644

lemma summable_nat (k : ℕ) (hk : 1 < k) : Summable (fun n : ℕ => 1 / (n : ℂ) ^ k) := by
  have := (Complex.summable_one_div_nat_cpow (p := (k : ℂ))).mpr (by simp; exact_mod_cast hk)
  simpa [Complex.cpow_natCast] using this

lemma term (s : ℕ) (hs : 2 ≤ s) (n₁ : ℕ) :
    ∑ n₂ ∈ Ioo 0 n₁, (1 : ℂ) / ((n₁ : ℂ) ^ s * (n₂ : ℂ) ^ (0 : ℤ)) =
      1 / (n₁ : ℂ) ^ (s - 1) - 1 / (n₁ : ℂ) ^ s := by
  simp only [zpow_zero, mul_one, sum_const, Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos n₁ with h | h
  · subst h
    simp [zero_pow (by omega : t ≠ 0)]
  · have hn : (n₁ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [Nat.cast_sub (by omega), pow_succ]
    field_simp
    push_cast
    ring

end MO97644

open MO97644 in
theorem OMA.solution : type_of% @OMA.S_mo_97644.main := by
  refine ⟨fun s hs => ?_, ?_⟩
  · simp only [term s (by omega)]
    rw [Summable.tsum_sub (summable_nat (s - 1) (by omega)) (summable_nat s (by omega)),
      ← zeta_nat_eq_tsum_of_gt_one (by omega : 1 < s - 1), ← zeta_nat_eq_tsum_of_gt_one (by omega : 1 < s)]
    congr 2
    push_cast [Nat.cast_sub (by omega : 1 ≤ s)]
    ring
  · refine Summable.of_norm_bounded (g := fun n : ℕ => 1 / (n : ℝ) ^ 3)
      (Real.summable_one_div_nat_pow.mpr (by norm_num)) (fun n₁ => ?_)
    have e : ∑ n₂ ∈ Ioo 0 n₁, (1 : ℂ) / ((n₁ : ℂ) ^ (5 : ℤ) * (n₂ : ℂ) ^ (-1 : ℤ)) =
        ((∑ n₂ ∈ Ioo 0 n₁, n₂ : ℕ) : ℂ) / (n₁ : ℂ) ^ 5 := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine sum_congr rfl fun n₂ hn₂ => ?_
      have h2 : (n₂ : ℂ) ≠ 0 := by
        have := (mem_Ioo.mp hn₂).1
        exact_mod_cast this.ne'
      rw [zpow_neg_one, show ((n₁ : ℂ)) ^ (5 : ℤ) = (n₁ : ℂ) ^ 5 from zpow_ofNat _ 5]
      field_simp
    rw [e, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have hS : (∑ n₂ ∈ Ioo 0 n₁, n₂ : ℕ) ≤ n₁ * n₁ := by
      calc (∑ n₂ ∈ Ioo 0 n₁, n₂ : ℕ) ≤ ∑ _n₂ ∈ Ioo 0 n₁, n₁ :=
            sum_le_sum fun i hi => (mem_Ioo.mp hi).2.le
        _ = (n₁ - 1) * n₁ := by simp [Nat.card_Ioo]
        _ ≤ n₁ * n₁ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rcases Nat.eq_zero_or_pos n₁ with h | h
    · subst h; simp
    · have hpos : (0 : ℝ) < n₁ := by exact_mod_cast h
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hS' : ((∑ n₂ ∈ Ioo 0 n₁, n₂ : ℕ) : ℝ) ≤ n₁ * n₁ := by exact_mod_cast hS
      calc ((∑ n₂ ∈ Ioo 0 n₁, n₂ : ℕ) : ℝ) * (n₁ : ℝ) ^ 3 ≤ ((n₁ : ℝ) * n₁) * (n₁ : ℝ) ^ 3 := by
            gcongr
        _ = 1 * (n₁ : ℝ) ^ 5 := by ring
