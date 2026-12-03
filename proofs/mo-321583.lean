import OMAStatements.S_mo_321583

open OMA.S_mo_321583 Filter

namespace OMA.X_mo_321583

lemma subunit_formula (a : ℕ) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Summable (fun n : ℕ+ => (n : ℝ)^a * q^(n : ℕ) / (1 - q^(n : ℕ))) ∧
    (∑' n : ℕ+, (n : ℝ)^a * q^(n : ℕ) / (1 - q^(n : ℕ))) =
      ∑' n : ℕ+, (ArithmeticFunction.sigma a n : ℝ) * q^(n : ℕ) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  exact ⟨(summable_norm_pow_mul_geometric_div_one_sub a hq).subtype (fun n : ℕ => 0 < n),
    tsum_pow_div_one_sub_eq_tsum_sigma hq a⟩

end OMA.X_mo_321583

open OMA.X_mo_321583

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  constructor
  · intro hq
    have hq₀ : 0 < q := zero_lt_one.trans hq
    have hinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    obtain ⟨hs, ht⟩ := subunit_formula a (inv_pos.mpr hq₀) hinv
    have h (n : ℕ+) :
        (n : ℝ)^a / (1 - q^(n : ℕ)) =
          -((n : ℝ)^a * (q⁻¹)^(n : ℕ) / (1 - (q⁻¹)^(n : ℕ))) := by
      rw [inv_pow]
      have hn : q^(n : ℕ) ≠ 0 := pow_ne_zero _ hq₀.ne'
      have hp : 1 < q^(n : ℕ) := one_lt_pow₀ hq n.ne_zero
      have he : 1 - (q^(n : ℕ))⁻¹ = (q^(n : ℕ) - 1) / q^(n : ℕ) := by
        field_simp
      rw [he, div_div_eq_mul_div, mul_assoc, inv_mul_cancel₀ hn, mul_one, ← div_neg, neg_sub]
    simp_rw [h]
    exact ⟨hs.neg, tsum_neg.trans (congrArg Neg.neg ht)⟩
  · intro hq₀ hq₁
    obtain ⟨hs, ht⟩ := subunit_formula a hq₀ hq₁
    have hn (n : ℕ+) : 0 < 1 - q^(n : ℕ) :=
      sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ n.ne_zero)
    refine ⟨?_, ?_, hs, ht⟩
    · intro hsum
      have hlim := hsum.tendsto_cofinite_zero
      have hge (n : ℕ+) : 1 ≤ (n : ℝ)^a / (1 - q^(n : ℕ)) := by
        rw [le_div_iff₀ (hn n), one_mul]
        have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
        linarith [one_le_pow₀ (n := a) hn₁, pow_nonneg hq₀.le (n : ℕ)]
      exact (not_le_of_gt zero_lt_one)
        (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge))
    · intro N
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn'
      have hp : 0 < 1 - q^n :=
        sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by
          have := (Finset.mem_Icc.mp hn').1
          omega))
      field_simp
      ring
