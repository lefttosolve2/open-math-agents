import OMAReductions.R_ABC_abc_variants_quality_R2

-- Proof of ABC.abc.variants.quality.R2.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `ABC.abc.variants.quality.R2.H1`

Proves for all positive `a, b, c` with `a + b = c` and `ε > 0`:
1. `2 ≤ ABC.radical (a * b * c)` (since `c ≥ 2` forces `a * b * c ≥ 2`, which has a prime factor `p ≥ 2`).
2. `ABC.quality a b c > 1 + ε ↔ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)` via
   strict monotonicity of `Real.log` on `(0, ∞)` and positivity of `Real.log (ABC.radical (a * b * c))`.
-/

namespace OMA.P_ABC_abc_variants_quality_R2_H1

lemma two_le_radical_of_two_le (n : ℕ) (hn : 2 ≤ n) : 2 ≤ ABC.radical n := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
  have hpos : ∀ q ∈ n.primeFactors, 0 < q := fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hp_dvd_rad : p ∣ ABC.radical n := by
    unfold ABC.radical
    exact Finset.dvd_prod_of_mem id hmem
  have hrad_pos : 0 < ABC.radical n := by
    unfold ABC.radical
    exact Finset.prod_pos hpos
  exact hp.two_le.trans (Nat.le_of_dvd hrad_pos hp_dvd_rad)

lemma two_le_radical_abc (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) :
    2 ≤ ABC.radical (a * b * c) := by
  have hc2 : 2 ≤ c := by omega
  have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hprod2 : 2 ≤ a * b * c := by nlinarith
  exact two_le_radical_of_two_le (a * b * c) hprod2

lemma quality_gt_iff (a b c : ℕ) (ε : ℝ) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (_ : 0 < ε) :
    ABC.quality a b c > 1 + ε ↔ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ) := by
  unfold ABC.quality
  have hrad2 : 2 ≤ ABC.radical (a * b * c) := two_le_radical_abc a b c ha hb habc
  have hrad_gt1 : (1 : ℝ) < (ABC.radical (a * b * c) : ℝ) := by exact_mod_cast (by omega : 1 < ABC.radical (a * b * c))
  have hrad_pos : (0 : ℝ) < (ABC.radical (a * b * c) : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (ABC.radical (a * b * c) : ℝ) := Real.log_pos hrad_gt1
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  rw [gt_iff_lt, lt_div_iff₀ hlog_pos]
  have hrpow_log : (1 + ε) * Real.log (ABC.radical (a * b * c) : ℝ) =
      Real.log ((ABC.radical (a * b * c) : ℝ) ^ (1 + ε)) := by
    rw [Real.log_rpow hrad_pos]
  rw [hrpow_log]
  exact Real.log_lt_log_iff (Real.rpow_pos_of_pos hrad_pos _) hc_pos

end OMA.P_ABC_abc_variants_quality_R2_H1

theorem OMA.solution : OMA.R_ABC_abc_variants_quality_R2.H1 :=
  ⟨OMA.P_ABC_abc_variants_quality_R2_H1.two_le_radical_abc,
   OMA.P_ABC_abc_variants_quality_R2_H1.quality_gt_iff⟩
