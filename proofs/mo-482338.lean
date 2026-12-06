import OMAStatements.S_mo_482338

/-!
# Proof of MathOverflow 482338 (Convergence of an inverted Fourier series)

For `term x n = 1 / ((n : ℝ) ^ 3 * Real.sin (n * Real.pi * x))`:

1. If `x` is badly approximable (`∃ c > 0, ∀ q > 0, ∀ a : ℤ, c ≤ q^2 * |x - a/q|`), then for
   every `n ≥ 1`, rounding `n * x` to `a = round (n * x)` puts `(n * x - a) * π` in
   `[-π/2, π/2]`. By `Real.sin_add_int_mul_pi` and Jordan's inequality (`Real.mul_le_sin`),
   `|sin (n * π * x)| ≥ 2 * |n * x - a| ≥ 2 * c / n > 0`, hence
   `|term x n| ≤ (2 * c)⁻¹ * (1 / n^2)`, which is summable.
2. If `Liouville x`, then `x` is irrational, so `sin (q * π * x) ≠ 0` for all `q > 0`. Choosing `m`
   large enough forces any Liouville approximation `(a, q)` of exponent `m + 4` to have `q > N`,
   and `|sin (q * π * x)| ≤ π * q * |x - a/q| < π / q^3` yields `1 / π < |term x q|`,
   contradicting `term x → 0`.
-/

namespace OMA.P_mo_482338

open OMA.S_mo_482338 Filter
open scoped Topology

private lemma abs_sub_round_le (y : ℝ) (a : ℤ) : |y - (round y : ℝ)| ≤ |y - (a : ℝ)| := by
  have hr : |y - (round y : ℝ)| ≤ 1 / 2 := abs_sub_round y
  by_cases ha : a = round y
  · subst ha
    exact le_rfl
  · have hne : (round y - a : ℤ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    have h1 : (1 : ℝ) ≤ |(round y : ℝ) - (a : ℝ)| := by
      have hInt : (1 : ℤ) ≤ |round y - a| := Int.one_le_abs hne
      exact_mod_cast hInt
    have heq : ((round y : ℝ) - a) - ((round y : ℝ) - y) = y - a := by ring
    have hsymm : |(round y : ℝ) - y| = |y - (round y : ℝ)| := abs_sub_comm _ _
    have htri' : |(round y : ℝ) - a| - |y - (round y : ℝ)| ≤ |y - a| := by
      have h := abs_sub_abs_le_abs_sub ((round y : ℝ) - a) ((round y : ℝ) - y)
      rw [heq, hsymm] at h
      linarith
    linarith

private lemma abs_sin_ge_of_badApprox {x c : ℝ} (_hc : 0 < c)
    (hbad : ∀ (q : ℕ), 0 < q → ∀ a : ℤ, c ≤ (q : ℝ) ^ 2 * |x - (a : ℝ) / q|)
    {n : ℕ} (hn : 0 < n) :
    2 * c / (n : ℝ) ≤ |Real.sin ((n : ℝ) * Real.pi * x)| := by
  let a : ℤ := round ((n : ℝ) * x)
  let d : ℝ := (n : ℝ) * x - (a : ℝ)
  let θ : ℝ := d * Real.pi
  have hsin_eq : |Real.sin ((n : ℝ) * Real.pi * x)| = |Real.sin θ| := by
    have harg : (n : ℝ) * Real.pi * x = θ + (a : ℝ) * Real.pi := by
      dsimp [θ, d]
      ring
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin_eq]
  have hd_bound : |d| ≤ 1 / 2 := abs_sub_round ((n : ℝ) * x)
  have hθ_bound : |θ| ≤ Real.pi / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [show θ = d * Real.pi from rfl, abs_mul, abs_of_pos hpi]
    nlinarith
  have hjordan : 2 / Real.pi * |θ| ≤ |Real.sin θ| := by
    have h1 := Real.mul_le_sin (abs_nonneg θ) hθ_bound
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0] at h1 ⊢
      exact le_trans h1 (le_abs_self _)
    · rw [abs_of_nonpos h0] at h1 ⊢
      rw [Real.sin_neg] at h1
      exact le_trans h1 (neg_le_abs _)
  have hθ_abs : |θ| = |d| * Real.pi := by
    rw [show θ = d * Real.pi from rfl, abs_mul, abs_of_pos Real.pi_pos]
  have h2d : 2 * |d| ≤ |Real.sin θ| := by
    rw [hθ_abs] at hjordan
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : 2 / Real.pi * (|d| * Real.pi) = 2 * |d| := by
      field_simp
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbad_n := hbad n hn a
  have hd_eq : |d| = (n : ℝ) * |x - (a : ℝ) / n| := by
    have hmul : d = (n : ℝ) * (x - (a : ℝ) / n) := by
      dsimp [d]
      field_simp
    rw [hmul, abs_mul, abs_of_pos hn_pos]
  have hc_div : c / (n : ℝ) ≤ |d| := by
    rw [hd_eq, div_le_iff₀ hn_pos]
    have hsq : |x - (a : ℝ) / n| * (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 * |x - (a : ℝ) / n| := by ring
    linarith
  have h2c : 2 * c / (n : ℝ) ≤ 2 * |d| := by
    rw [show 2 * c / (n : ℝ) = 2 * (c / (n : ℝ)) by ring]
    linarith
  exact le_trans h2c h2d

private lemma summable_of_badApprox (x : ℝ)
    (hbad : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ a : ℤ, c ≤ (q : ℝ) ^ 2 * |x - (a : ℝ) / q|) :
    Summable (fun n => |term x n|) := by
  obtain ⟨c, hc, hbad⟩ := hbad
  have hmaj : Summable (fun n : ℕ => (2 * c)⁻¹ * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * c)⁻¹
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hmaj
  by_cases hn : n = 0
  · subst hn
    simp only [term, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, div_zero, abs_zero]
    positivity
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsin := abs_sin_ge_of_badApprox hc hbad hn_pos
    have hlow : 2 * c * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 * |Real.sin ((n : ℝ) * Real.pi * x)| := by
      have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ (n : ℝ) ^ 3)
      have hL : (n : ℝ) ^ 3 * (2 * c / (n : ℝ)) = 2 * c * (n : ℝ) ^ 2 := by
        field_simp
      linarith
    have hpos_low : 0 < 2 * c * (n : ℝ) ^ 2 := by positivity
    have hdiv : 1 / ((n : ℝ) ^ 3 * |Real.sin ((n : ℝ) * Real.pi * x)|) ≤
        1 / (2 * c * (n : ℝ) ^ 2) :=
      one_div_le_one_div_of_le hpos_low hlow
    have habs : |term x n| = 1 / ((n : ℝ) ^ 3 * |Real.sin ((n : ℝ) * Real.pi * x)|) := by
      rw [term, abs_div, abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3)]
    have hR : 1 / (2 * c * (n : ℝ) ^ 2) = (2 * c)⁻¹ * (1 / (n : ℝ) ^ 2) := by
      field_simp
    linarith

private lemma not_summable_of_liouville (x : ℝ) (hL : Liouville x) :
    ¬ Summable (term x) := by
  intro hs
  have htend : Tendsto (term x) atTop (𝓝 0) := hs.tendsto_atTop_zero
  have hpi_pos : 0 < 1 / Real.pi := div_pos one_pos Real.pi_pos
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend (1 / Real.pi) hpi_pos
  let N : ℕ := max N0 2
  let S : Finset ℕ := Finset.Icc 2 N
  have hS_ne : S.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  let f : ℕ → ℝ := fun k => |x - (round ((k : ℝ) * x) : ℝ) / k|
  let δ : ℝ := S.inf' hS_ne f
  have hirr : Irrational x := hL.irrational
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [f]
    rw [abs_pos, sub_ne_zero]
    intro heq
    have hq : x = (((round ((k : ℝ) * x) : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact heq
    exact hirr.ne_rat ((round ((k : ℝ) * x) : ℚ) / (k : ℚ)) hq
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (2⁻¹ : ℝ) < 1)
  obtain ⟨a, b, hb, hne, hlt⟩ := hL (m + 4)
  let q : ℕ := b.toNat
  have hbq : (q : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hbR : (b : ℝ) = (q : ℝ) := by exact_mod_cast hbq.symm
  have hq2 : 2 ≤ q := by omega
  have hqR_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_gt_N : N < q := by
    by_contra hle
    have hq_le : q ≤ N := Nat.le_of_not_lt hle
    have hmem : q ∈ S := Finset.mem_Icc.mpr ⟨hq2, hq_le⟩
    have hδ_le : δ ≤ f q := Finset.inf'_le f hmem
    have hfq_le : f q ≤ |x - (a : ℝ) / q| := by
      have hround := abs_sub_round_le ((q : ℝ) * x) a
      have h1 : f q * (q : ℝ) = |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| := by
        dsimp [f]
        have hmul : (q : ℝ) * x - (round ((q : ℝ) * x) : ℝ) =
            (x - (round ((q : ℝ) * x) : ℝ) / q) * q := by field_simp
        rw [hmul, abs_mul, abs_of_pos hq_pos]
      have h2 : |x - (a : ℝ) / q| * (q : ℝ) = |(q : ℝ) * x - (a : ℝ)| := by
        have hmul : (q : ℝ) * x - (a : ℝ) = (x - (a : ℝ) / q) * q := by field_simp
        rw [hmul, abs_mul, abs_of_pos hq_pos]
      rw [← h1, ← h2] at hround
      exact le_of_mul_le_mul_right hround hq_pos
    have hpow_le : 1 / (q : ℝ) ^ (m + 4) ≤ (2⁻¹ : ℝ) ^ m := by
      have hq_pow : (2 : ℝ) ^ m ≤ (q : ℝ) ^ (m + 4) := by
        have h1 : (2 : ℝ) ^ m ≤ (q : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hqR_ge2 m
        have h2 : (q : ℝ) ^ m ≤ (q : ℝ) ^ (m + 4) :=
          pow_le_pow_right₀ (by linarith) (Nat.le_add_right m 4)
        exact le_trans h1 h2
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) hq_pow
    rw [hbR] at hlt
    linarith
  have hlt4 : |x - (a : ℝ) / q| < 1 / (q : ℝ) ^ 4 := by
    rw [hbR] at hlt
    have hq_pow : (q : ℝ) ^ 4 ≤ (q : ℝ) ^ (m + 4) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_add_left 4 m)
    have hdiv_le : 1 / (q : ℝ) ^ (m + 4) ≤ 1 / (q : ℝ) ^ 4 :=
      one_div_le_one_div_of_le (by positivity) hq_pow
    exact lt_of_lt_of_le hlt hdiv_le
  have hsin_ne : Real.sin ((q : ℝ) * Real.pi * x) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hq0 : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hxrat : x = (((k : ℚ) / (q : ℚ) : ℚ) : ℝ) := by
      push_cast
      have hk' : (q : ℝ) * x = (k : ℝ) := by
        have : (q : ℝ) * x * Real.pi = (k : ℝ) * Real.pi := by linarith
        exact mul_right_cancel₀ hpi0 this
      field_simp
      linarith
    exact hirr.ne_rat ((k : ℚ) / (q : ℚ)) hxrat
  have hsin_pos : 0 < |Real.sin ((q : ℝ) * Real.pi * x)| := abs_pos.mpr hsin_ne
  have hsin_lt : |Real.sin ((q : ℝ) * Real.pi * x)| < Real.pi / (q : ℝ) ^ 3 := by
    let θ : ℝ := (q : ℝ) * Real.pi * (x - (a : ℝ) / q)
    have hsin_eq : |Real.sin ((q : ℝ) * Real.pi * x)| = |Real.sin θ| := by
      have harg : (q : ℝ) * Real.pi * x = θ + (a : ℝ) * Real.pi := by
        dsimp [θ]
        field_simp
        ring
      rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [hsin_eq]
    have hsin_le : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
    have hθ_abs : |θ| = (q : ℝ) * Real.pi * |x - (a : ℝ) / q| := by
      dsimp [θ]
      rw [abs_mul, abs_of_pos (mul_pos hq_pos Real.pi_pos)]
    have hθ_lt : |θ| < Real.pi / (q : ℝ) ^ 3 := by
      rw [hθ_abs]
      have hmul := mul_lt_mul_of_pos_left hlt4 (mul_pos hq_pos Real.pi_pos)
      have hR : (q : ℝ) * Real.pi * (1 / (q : ℝ) ^ 4) = Real.pi / (q : ℝ) ^ 3 := by
        field_simp
      linarith
    exact lt_of_le_of_lt hsin_le hθ_lt
  have hden_lt : (q : ℝ) ^ 3 * |Real.sin ((q : ℝ) * Real.pi * x)| < Real.pi := by
    have hmul := mul_lt_mul_of_pos_left hsin_lt (by positivity : 0 < (q : ℝ) ^ 3)
    have hR : (q : ℝ) ^ 3 * (Real.pi / (q : ℝ) ^ 3) = Real.pi := by field_simp
    linarith
  have hden_pos : 0 < (q : ℝ) ^ 3 * |Real.sin ((q : ℝ) * Real.pi * x)| := by positivity
  have hterm_gt : 1 / Real.pi < |term x q| := by
    have habs : |term x q| = 1 / ((q : ℝ) ^ 3 * |Real.sin ((q : ℝ) * Real.pi * x)|) := by
      rw [term, abs_div, abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) ^ 3)]
    rw [habs]
    exact one_div_lt_one_div_of_lt hden_pos hden_lt
  have hN0_le : N0 ≤ q := le_trans (le_max_left N0 2) hq_gt_N.le
  have hdist := hN0 q hN0_le
  rw [Real.dist_eq, sub_zero] at hdist
  linarith

end OMA.P_mo_482338

theorem OMA.solution : type_of% @OMA.S_mo_482338.main := fun x =>
  ⟨OMA.P_mo_482338.summable_of_badApprox x, OMA.P_mo_482338.not_summable_of_liouville x⟩
