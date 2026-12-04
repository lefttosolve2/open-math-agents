import OMAReductions.R_Erdos773_erdos_773_R1_H2_R1

/-!
# From the integer moment bound to the `1 − ε` density bound

The reduction `Erdos773.erdos_773.R1.H2.R1` leaves the analytic bridge `H1`: if at every
level `m ≥ 2` the dyadic interval `[1, 2 ^ k]` eventually supports a square-sum Sidon set
whose cardinality has `m`-th power at least `(2 ^ k) ^ (m − 1)`, then for every `ε > 0`
the same sets eventually have cardinality at least `(2 ^ k) ^ (1 − ε)`.

The proof chooses `m ≥ 2` with `1 / m ≤ ε`, casts the integer inequality to `ℝ`, and
takes the `(1 / m)`-th power.  The left side becomes
`(2 ^ k) ^ (1 − 1 / m)`, and monotonicity of `x ↦ x ^ t` in the exponent for
`x ≥ 1` lowers the exponent to `1 − ε`.  The finite-set, interval, and Sidon
hypotheses are transported unchanged.
-/

open Filter

namespace OMA.Erdos773R1H2R1H1

/-- For every positive `ε` there is an integer `m ≥ 2` with `1 / m ≤ ε`. -/
lemma exists_nat_ge_two_one_div_le {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 2 ≤ m ∧ 1 / (m : ℝ) ≤ ε := by
  refine ⟨⌈ε⁻¹⌉₊ + 2, by omega, ?_⟩
  have hmpos : (0 : ℝ) < ((⌈ε⁻¹⌉₊ + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < ⌈ε⁻¹⌉₊ + 2 by omega)
  have hceil : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ + 2 : ℕ) : ℝ) := by
    have h₁ : ε⁻¹ ≤ (⌈ε⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have h₂ : (⌈ε⁻¹⌉₊ : ℝ) ≤ ((⌈ε⁻¹⌉₊ + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈ε⁻¹⌉₊ ≤ ⌈ε⁻¹⌉₊ + 2 by omega)
    linarith
  rw [div_le_iff₀ hmpos]
  have hmul := mul_le_mul_of_nonneg_left hceil hε.le
  rwa [mul_inv_cancel₀ hε.ne'] at hmul

/-- Taking the `m`-th root of `N ^ (m − 1) ≤ A ^ m` over `ℝ` gives
`N ^ (1 − 1 / m) ≤ A`. -/
lemma rpow_one_sub_inv_le_of_pow_bound {N A m : ℕ} (hm : 1 ≤ m)
    (h : N ^ (m - 1) ≤ A ^ m) :
    (N : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ (A : ℝ) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hcast : (N : ℝ) ^ (m - 1) ≤ (A : ℝ) ^ m := by exact_mod_cast h
  have hroot :
      ((N : ℝ) ^ ((m - 1 : ℕ) : ℝ)) ^ (1 / (m : ℝ)) ≤
        ((A : ℝ) ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    simpa only [Real.rpow_natCast] using hcast
  have hleft :
      ((N : ℝ) ^ ((m - 1 : ℕ) : ℝ)) ^ (1 / (m : ℝ)) =
        (N : ℝ) ^ (1 - 1 / (m : ℝ)) := by
    rw [← Real.rpow_mul hN0]
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm]
      norm_num
    rw [hsub, show ((m : ℝ) - 1) * (1 / (m : ℝ)) = 1 - 1 / (m : ℝ) by
      field_simp [ne_of_gt hmpos]]
  have hright : ((A : ℝ) ^ (m : ℝ)) ^ (1 / (m : ℝ)) = (A : ℝ) := by
    rw [← Real.rpow_mul hA0]
    have hm1 : (m : ℝ) * (1 / (m : ℝ)) = 1 := by
      field_simp [ne_of_gt hmpos]
    rw [hm1, Real.rpow_one]
  exact hleft ▸ hroot.trans_eq hright

end OMA.Erdos773R1H2R1H1

open OMA.Erdos773R1H2R1H1 in
theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm2, hmε⟩ := exists_nat_ge_two_one_div_le hε
  obtain ⟨K, hK⟩ := h m hm2
  refine Filter.eventually_atTop.2 ⟨K, ?_⟩
  intro k hk
  obtain ⟨A, hAsub, hcard, hsid⟩ := hK k hk
  have hm1 : 1 ≤ m := by omega
  have hbase : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_pow k 2 (by norm_num : 0 < 2))
  have hroot : ((2 ^ k : ℕ) : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ (A.card : ℝ) :=
    rpow_one_sub_inv_le_of_pow_bound hm1 hcard
  have hexp : 1 - ε ≤ 1 - 1 / (m : ℝ) := by linarith
  exact ⟨A, hAsub, (Real.rpow_le_rpow_of_exponent_le hbase hexp).trans hroot, hsid⟩
