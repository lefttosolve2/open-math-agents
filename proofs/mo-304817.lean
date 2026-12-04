import OMAStatements.S_mo_304817

-- Credit: @Oceanswave

/-!
# Counterexample to ray-rounding optimality (MathOverflow 304817)

Take `n = 3`, `r = √3`, and the unit vector `x₀ = (9, 12, 28) / √1009`.
Any admissible lattice point `y` satisfies `1 ≤ y₀² + y₁² + y₂² ≤ 3`, so each
coordinate lies in `{-1, 0, 1}`. Comparing `score x₀ y` against `score x₀ (1, 1, 1)`
forces `y = (1, 1, 1)` uniquely (since `3 * 28² = 2352 < 2401 = 49²` and
`3 * 40² = 4800 < 4802 = 2 * 49²`). However, no `t ≥ 0` satisfies both
`|t * (9 / √1009) - 1| ≤ 1/2` and `|t * (28 / √1009) - 1| ≤ 1/2`, because these
imply `9 * (t / √1009) ≥ 1/2` and `28 * (t / √1009) ≤ 3/2`, which are inconsistent
since `28 / 9 * (1 / 2) = 14 / 9 > 3 / 2`.
-/

namespace OMA.P_mo_304817

open OMA.S_mo_304817

private noncomputable def L : ℝ := Real.sqrt 1009

private noncomputable def x₀ : Fin 3 → ℝ := fun i =>
  match i.val with
  | 0 => 9 / L
  | 1 => 12 / L
  | 2 => 28 / L
  | _ => 0

private noncomputable def r₀ : ℝ := Real.sqrt 3

private def ones : Fin 3 → ℤ := fun _ => 1

private lemma L_pos : 0 < L := Real.sqrt_pos.mpr (by norm_num)

private lemma L_sq : L ^ 2 = 1009 := Real.sq_sqrt (by norm_num)

private lemma r₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by norm_num)

private lemma r₀_sq : r₀ ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma x₀_unit : (∑ i : Fin 3, x₀ i ^ 2) = 1 := by
  rw [Fin.sum_univ_three]
  change (9 / L) ^ 2 + (12 / L) ^ 2 + (28 / L) ^ 2 = 1
  rw [div_pow, div_pow, div_pow, L_sq]
  norm_num

private lemma normSq_ones : normSq ones = 3 := by
  rw [normSq, Fin.sum_univ_three]
  norm_num [ones]

private lemma ones_adm : admissible r₀ ones := by
  refine ⟨by rw [normSq_ones]; norm_num, ?_⟩
  rw [normSq_ones, r₀_sq]
  norm_num

private lemma score_ones : score x₀ ones = (49 / L) / r₀ := by
  rw [score, Fin.sum_univ_three, normSq_ones]
  change (9 / L * ((1 : ℤ) : ℝ) + 12 / L * ((1 : ℤ) : ℝ) + 28 / L * ((1 : ℤ) : ℝ)) /
    Real.sqrt ((3 : ℤ) : ℝ) = (49 / L) / r₀
  push_cast
  change (9 / L * 1 + 12 / L * 1 + 28 / L * 1) / r₀ = (49 / L) / r₀
  ring

private lemma int_le_sq_of_abs_le_one {a : ℤ} (h1 : -1 ≤ a) (h2 : a ≤ 1) : a ≤ a ^ 2 := by
  have h : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases h with rfl | rfl | rfl <;> norm_num

private lemma unique_max (y : Fin 3 → ℤ) (hadm : admissible r₀ y)
    (hmax : score x₀ ones ≤ score x₀ y) :
    y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 := by
  have hns_def : normSq y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [normSq, Fin.sum_univ_three]
  have hns_pos : 0 < normSq y := hadm.1
  have hns_le_real : (normSq y : ℝ) ≤ 3 := by
    have := hadm.2
    rwa [r₀_sq] at this
  have hns_le : normSq y ≤ 3 := by exact_mod_cast hns_le_real
  have hb0 : -1 ≤ y 0 ∧ y 0 ≤ 1 := by
    have hsq : y 0 ^ 2 ≤ 3 := by nlinarith only [hns_def, hns_le, sq_nonneg (y 1), sq_nonneg (y 2)]
    exact ⟨by by_contra h; nlinarith only [hsq, show y 0 ≤ -2 by omega],
           by by_contra h; nlinarith only [hsq, show 2 ≤ y 0 by omega]⟩
  have hb1 : -1 ≤ y 1 ∧ y 1 ≤ 1 := by
    have hsq : y 1 ^ 2 ≤ 3 := by nlinarith only [hns_def, hns_le, sq_nonneg (y 0), sq_nonneg (y 2)]
    exact ⟨by by_contra h; nlinarith only [hsq, show y 1 ≤ -2 by omega],
           by by_contra h; nlinarith only [hsq, show 2 ≤ y 1 by omega]⟩
  have hb2 : -1 ≤ y 2 ∧ y 2 ≤ 1 := by
    have hsq : y 2 ^ 2 ≤ 3 := by nlinarith only [hns_def, hns_le, sq_nonneg (y 0), sq_nonneg (y 1)]
    exact ⟨by by_contra h; nlinarith only [hsq, show y 2 ≤ -2 by omega],
           by by_contra h; nlinarith only [hsq, show 2 ≤ y 2 by omega]⟩
  set Dz : ℤ := 9 * y 0 + 12 * y 1 + 28 * y 2 with hDz_def
  have hsy_pos : 0 < Real.sqrt (normSq y : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hns_pos)
  have hscore_y : score x₀ y = ((Dz : ℝ) / L) / Real.sqrt (normSq y : ℝ) := by
    rw [score, Fin.sum_univ_three]
    change (9 / L * (y 0 : ℝ) + 12 / L * (y 1 : ℝ) + 28 / L * (y 2 : ℝ)) /
      Real.sqrt (normSq y : ℝ) = ((Dz : ℝ) / L) / Real.sqrt (normSq y : ℝ)
    rw [hDz_def]
    push_cast
    ring
  rw [score_ones, hscore_y, div_le_div_iff₀ r₀_pos hsy_pos] at hmax
  have hcross : 49 * Real.sqrt (normSq y : ℝ) ≤ (Dz : ℝ) * r₀ := by
    have h1 := mul_le_mul_of_nonneg_right hmax L_pos.le
    rw [mul_right_comm, div_mul_cancel₀ _ L_pos.ne',
        mul_right_comm, div_mul_cancel₀ _ L_pos.ne'] at h1
    exact h1
  have hDz_pos_real : (0 : ℝ) < (Dz : ℝ) := by
    have hprod : (0 : ℝ) < (Dz : ℝ) * r₀ := by nlinarith only [hcross, hsy_pos]
    exact pos_of_mul_pos_left hprod r₀_pos.le
  have hDz_pos : 0 < Dz := by exact_mod_cast hDz_pos_real
  have hsq_real : (49 * Real.sqrt (normSq y : ℝ)) ^ 2 ≤ ((Dz : ℝ) * r₀) ^ 2 := by
    nlinarith only [hcross, hsy_pos, hDz_pos_real, r₀_pos]
  have hns_nonneg_real : (0 : ℝ) ≤ (normSq y : ℝ) := by exact_mod_cast hns_pos.le
  rw [mul_pow, mul_pow, Real.sq_sqrt hns_nonneg_real, r₀_sq] at hsq_real
  have hineq : 2401 * normSq y ≤ 3 * Dz ^ 2 := by
    have hcast : ((2401 * normSq y : ℤ) : ℝ) ≤ ((3 * Dz ^ 2 : ℤ) : ℝ) := by
      push_cast
      linarith only [hsq_real]
    exact_mod_cast hcast
  have hle0 : y 0 ≤ y 0 ^ 2 := int_le_sq_of_abs_le_one hb0.1 hb0.2
  have hle1 : y 1 ≤ y 1 ^ 2 := int_le_sq_of_abs_le_one hb1.1 hb1.2
  have hle2 : y 2 ≤ y 2 ^ 2 := int_le_sq_of_abs_le_one hb2.1 hb2.2
  have hsq2 : y 2 ^ 2 ≤ 1 := by nlinarith only [hb2.1, hb2.2]
  have hcases : normSq y = 1 ∨ normSq y = 2 ∨ normSq y = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · have hDz_le : Dz ≤ 28 := by
      linarith only [hDz_def, hns_def, h1, hle0, hle1, hle2, sq_nonneg (y 0), sq_nonneg (y 1)]
    have hDz_sq : Dz ^ 2 ≤ 28 ^ 2 := by nlinarith only [hDz_pos, hDz_le]
    linarith only [hineq, h1, hDz_sq]
  · have h0' : 9 * y 0 ≤ 12 * y 0 ^ 2 := by linarith only [hle0, sq_nonneg (y 0)]
    have hDz_le : Dz ≤ 40 := by
      linarith only [hDz_def, hns_def, h2, h0', hle1, hle2, hsq2]
    have hDz_sq : Dz ^ 2 ≤ 40 ^ 2 := by nlinarith only [hDz_pos, hDz_le]
    linarith only [hineq, h2, hDz_sq]
  · have hDz_ge : 49 ≤ Dz := by
      by_contra h
      have hDz_sq : Dz ^ 2 ≤ 48 ^ 2 := by nlinarith only [hDz_pos, show Dz ≤ 48 by omega]
      linarith only [hineq, h3, hDz_sq]
    exact ⟨by omega, by omega, by omega⟩

end OMA.P_mo_304817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro h
  obtain ⟨y, hy_adm, hy_max, t, _, hbox⟩ :=
    h 3 OMA.P_mo_304817.x₀ OMA.P_mo_304817.r₀ OMA.P_mo_304817.x₀_unit
      OMA.P_mo_304817.r₀_pos ⟨OMA.P_mo_304817.ones, OMA.P_mo_304817.ones_adm⟩
  have ⟨hy0, _, hy2⟩ := OMA.P_mo_304817.unique_max y hy_adm (hy_max _ OMA.P_mo_304817.ones_adm)
  have h0 := hbox 0
  have h2 := hbox 2
  rw [hy0] at h0
  rw [hy2] at h2
  change |t * (9 / OMA.P_mo_304817.L) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 at h0
  change |t * (28 / OMA.P_mo_304817.L) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 at h2
  rw [Int.cast_one, abs_le] at h0 h2
  have h9 : t * (9 / OMA.P_mo_304817.L) = 9 * (t / OMA.P_mo_304817.L) := by ring
  have h28 : t * (28 / OMA.P_mo_304817.L) = 28 * (t / OMA.P_mo_304817.L) := by ring
  linarith
