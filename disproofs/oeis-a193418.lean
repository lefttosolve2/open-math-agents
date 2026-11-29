import OMAStatements.S_oeis_a193418

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped NNReal
open Polynomial OMA.S_oeis_a193418

namespace OMA_a193418_proof

private lemma eval_mono_nnreal (p : Polynomial ℝ≥0) {x y : ℝ≥0} (hxy : x ≤ y) :
    p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  gcongr

private lemma coeff_mul_pow_le_eval (p : Polynomial ℝ≥0) (n : ℕ) (x : ℝ≥0) :
    p.coeff n * x ^ n ≤ p.eval x := by
  by_cases hn : n ∈ p.support
  · rw [Polynomial.eval_eq_sum]
    exact Finset.single_le_sum (f := fun i => p.coeff i * x ^ i) (fun _ _ => zero_le) hn
  · rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
    exact zero_le

private noncomputable def r0 : ℝ≥0 := 10 / 37

private lemma planted_eval_r0_cube (h : ℕ) : (planted h).eval (r0 ^ 3) ≤ 21 / 20 := by
  induction h with
  | zero =>
    simp only [planted, eval_one]
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  | succ h ih =>
    have hpow : (r0 ^ 3) ^ 3 ≤ r0 ^ 3 := by
      rw [← NNReal.coe_le_coe]; simp only [r0]; push_cast; norm_num
    have hcomp : (planted h).eval ((r0 ^ 3) ^ 3) ≤ 21 / 20 :=
      (eval_mono_nnreal (planted h) hpow).trans ih
    calc (planted (h + 1)).eval (r0 ^ 3)
        = 1 + (1 / 3 : ℝ≥0) * r0 ^ 3 *
            (((planted h).eval (r0 ^ 3)) ^ 3 + 2 * (planted h).eval ((r0 ^ 3) ^ 3)) := by
          simp [planted, Polynomial.eval_comp]
      _ ≤ 1 + (1 / 3 : ℝ≥0) * r0 ^ 3 * ((21 / 20 : ℝ≥0) ^ 3 + 2 * (21 / 20)) := by gcongr
      _ ≤ 21 / 20 := by
          rw [← NNReal.coe_le_coe]; simp only [r0]; push_cast; norm_num

private lemma planted_eval_r0 (h : ℕ) : (planted h).eval r0 ≤ 3 / 2 := by
  induction h with
  | zero =>
    simp only [planted, eval_one]
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  | succ h ih =>
    have hc := planted_eval_r0_cube h
    calc (planted (h + 1)).eval r0
        = 1 + (1 / 3 : ℝ≥0) * r0 *
            (((planted h).eval r0) ^ 3 + 2 * (planted h).eval (r0 ^ 3)) := by
          simp [planted, Polynomial.eval_comp]
      _ ≤ 1 + (1 / 3 : ℝ≥0) * r0 * ((3 / 2 : ℝ≥0) ^ 3 + 2 * (21 / 20)) := by gcongr
      _ ≤ 3 / 2 := by
          rw [← NNReal.coe_le_coe]; simp only [r0]; push_cast; norm_num

private lemma spine_eval_r0 (h : ℕ) : (spine h).eval r0 ≤ 3 := by
  induction h with
  | zero =>
    simp [spine]
  | succ h ih =>
    have hp := planted_eval_r0 h
    calc (spine (h + 1)).eval r0
        = 1 + r0 * ((planted h).eval r0) ^ 2 * (spine h).eval r0 := by
          simp [spine]
      _ ≤ 1 + r0 * (3 / 2 : ℝ≥0) ^ 2 * 3 := by gcongr
      _ ≤ 3 := by
          rw [← NNReal.coe_le_coe]; simp only [r0]; push_cast; norm_num

private lemma chemical_le (n : ℕ) : chemical n ≤ 3 * (37 / 10 : ℝ) ^ n := by
  have h1 : (spine n).coeff n * r0 ^ n ≤ 3 :=
    (coeff_mul_pow_le_eval (spine n) n r0).trans (spine_eval_r0 n)
  have h2 : chemical n * (10 / 37 : ℝ) ^ n ≤ 3 := by
    have h1' : (((spine n).coeff n * r0 ^ n : ℝ≥0) : ℝ) ≤ (3 : ℝ) := by exact_mod_cast h1
    simpa [chemical, r0] using h1'
  have hpos : (0 : ℝ) < (37 / 10 : ℝ) ^ n := by positivity
  calc chemical n
      = chemical n * (10 / 37 : ℝ) ^ n * (37 / 10 : ℝ) ^ n := by
        rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ 3 * (37 / 10 : ℝ) ^ n := by nlinarith

private lemma sum_three_pow_le (k : ℕ) : ∑ m ∈ Finset.range k, 3 ^ m ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma comparison_le (n : ℕ) : (comparison n : ℝ) ≤ 9 * (37 / 10 : ℝ) ^ n := by
  have hnat : comparison n ≤ 3 ^ (n + 2) := by
    calc comparison n
        = ∑ m ∈ Finset.range (n + 2), (3 ^ m / 8 - 3 ^ m / 16) := rfl
      _ ≤ ∑ m ∈ Finset.range (n + 2), 3 ^ m := by
          apply Finset.sum_le_sum
          intro m _
          exact (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
      _ ≤ 3 ^ (n + 2) := sum_three_pow_le (n + 2)
  have hreal : (comparison n : ℝ) ≤ (3 : ℝ) ^ (n + 2) := by exact_mod_cast hnat
  have h3 : (3 : ℝ) ^ n ≤ (37 / 10 : ℝ) ^ n := by gcongr; norm_num
  calc (comparison n : ℝ)
      ≤ (3 : ℝ) ^ (n + 2) := hreal
    _ = 9 * (3 : ℝ) ^ n := by ring
    _ ≤ 9 * (37 / 10 : ℝ) ^ n := by linarith

private lemma log_diff_le (n : ℕ) :
    Real.log (chemical n - (comparison n : ℝ)) ≤ Real.log 9 + (n : ℝ) * Real.log (37 / 10) := by
  have hchem_nonneg : 0 ≤ chemical n := NNReal.coe_nonneg _
  have hcomp_nonneg : (0 : ℝ) ≤ (comparison n : ℝ) := Nat.cast_nonneg _
  have hchem_le : chemical n ≤ 3 * (37 / 10 : ℝ) ^ n := chemical_le n
  have hcomp_le : (comparison n : ℝ) ≤ 9 * (37 / 10 : ℝ) ^ n := comparison_le n
  have hpow_ge1 : (1 : ℝ) ≤ (37 / 10 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hM_ge1 : (1 : ℝ) ≤ 9 * (37 / 10 : ℝ) ^ n := by linarith
  have habs : |chemical n - (comparison n : ℝ)| ≤ 9 * (37 / 10 : ℝ) ^ n :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hlog : Real.log (chemical n - (comparison n : ℝ)) ≤ Real.log (9 * (37 / 10 : ℝ) ^ n) := by
    by_cases hz : chemical n - (comparison n : ℝ) = 0
    · rw [hz, Real.log_zero]
      exact Real.log_nonneg hM_ge1
    · rw [← Real.log_abs]
      exact Real.log_le_log (abs_pos.mpr hz) habs
  have hlog_eq : Real.log (9 * (37 / 10 : ℝ) ^ n) = Real.log 9 + (n : ℝ) * Real.log (37 / 10) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  linarith

end OMA_a193418_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a193418.main) := by
  intro hmain
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (37 / 10) < 2 * Real.log 2 := by
    have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      have : Real.log (2 ^ 2 : ℝ) = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
      norm_num at this
      linarith
    rw [h4]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  set L : ℝ := Real.log (37 / 10) / (2 * Real.log 2)
  have hL_lt : L < 1 := (div_lt_one (by linarith)).mpr hlog_lt
  set c : ℝ := (L + 1) / 2
  have hc_lt : c < 1 := by dsimp [c]; linarith
  have hδ_pos : 0 < 2 * c * Real.log 2 - Real.log (37 / 10) := by
    have h2c : 2 * c * Real.log 2 = (Real.log (37 / 10) + 2 * Real.log 2) / 2 := by
      simp only [c, L]
      field_simp [hlog2_pos.ne']
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 6 ((Real.log 9 + 11 * c * Real.log 2) /
    (2 * c * Real.log 2 - Real.log (37 / 10))))
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (chemical n - (comparison n : ℝ)) / (Real.log 2 * (2 * (n : ℝ) - 11)) ≤ c := by
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hn_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hn6 : (6 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN hn_ge)
    have hden_pos : 0 < Real.log 2 * (2 * (n : ℝ) - 11) := by nlinarith
    have hnum_bound : (Real.log 9 + 11 * c * Real.log 2) /
        (2 * c * Real.log 2 - Real.log (37 / 10)) < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN hn_ge)
    have hlin : Real.log 9 + 11 * c * Real.log 2 <
        (n : ℝ) * (2 * c * Real.log 2 - Real.log (37 / 10)) :=
      (div_lt_iff₀ hδ_pos).mp hnum_bound
    rw [div_le_iff₀ hden_pos]
    have hlog := OMA_a193418_proof.log_diff_le n
    have hring : c * (Real.log 2 * (2 * (n : ℝ) - 11)) =
        (n : ℝ) * (2 * c * Real.log 2) - 11 * c * Real.log 2 := by ring
    linarith
  have h1c : (1 : ℝ) ≤ c := le_of_tendsto hmain hev
  linarith
