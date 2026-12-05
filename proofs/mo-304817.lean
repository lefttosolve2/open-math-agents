import OMAStatements.S_mo_304817

/-!
Disproof of `OMA.S_mo_304817.main`:
Take `n = 3`, `x = ![3 / 23, 14 / 23, 18 / 23]` (unit vector since `3^2 + 14^2 + 18^2 = 529 = 23^2`),
and `r = 5`. On `S_5 = {z ∈ ℤ^3 | 0 < ‖z‖^2 ≤ 25}`, the unique maximizer of `score x z` is
`y = ![0, 3, 4]` with `score x y = 114 / (23 * 5)`. However, no `t ≥ 0` satisfies
`|t * x i - y i| ≤ 1 / 2` for all `i : Fin 3`, since `i = 0` forces `t ≤ 23 / 6` while `i = 2`
forces `t ≥ 161 / 36`.
-/

namespace OMA.Proof_mo_304817

open OMA.S_mo_304817

private theorem small_cases_check :
    ∀ (a : Fin 2) (b : Fin 4) (c : Fin 5),
      let az : ℤ := a.val
      let bz : ℤ := b.val + 1
      let cz : ℤ := c.val + 1
      0 < az ^ 2 + bz ^ 2 + cz ^ 2 →
      az ^ 2 + bz ^ 2 + cz ^ 2 ≤ 25 →
      0 < 3 * az + 14 * bz + 18 * cz →
      12996 * (az ^ 2 + bz ^ 2 + cz ^ 2) ≤ 25 * (3 * az + 14 * bz + 18 * cz) ^ 2 →
      az = 0 ∧ bz = 3 ∧ cz = 4 := by
  decide

private theorem unique_max_int (a b c : ℤ)
    (hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2)
    (hle : a ^ 2 + b ^ 2 + c ^ 2 ≤ 25)
    (hdot : 0 < 3 * a + 14 * b + 18 * c)
    (hineq : 12996 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 25 * (3 * a + 14 * b + 18 * c) ^ 2) :
    a = 0 ∧ b = 3 ∧ c = 4 := by
  by_cases hb : b ≤ 0
  · have h318 : 3 * a + 14 * b + 18 * c ≤ 3 * a + 18 * c := by linarith
    have hid : 333 * (a ^ 2 + c ^ 2) - (3 * a + 18 * c) ^ 2 = (18 * a - 3 * c) ^ 2 := by ring
    have hnn : 0 ≤ (18 * a - 3 * c) ^ 2 := sq_nonneg _
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg _
    have hsq : (3 * a + 14 * b + 18 * c) ^ 2 ≤ (3 * a + 18 * c) ^ 2 := by
      nlinarith only [hdot, h318]
    linarith only [hpos, hineq, hid, hnn, hb2, hsq]
  · have hbpos : 1 ≤ b := by omega
    by_cases hc : c ≤ 0
    · have h314 : 3 * a + 14 * b + 18 * c ≤ 3 * a + 14 * b := by linarith
      have hid : 205 * (a ^ 2 + b ^ 2) - (3 * a + 14 * b) ^ 2 = (14 * a - 3 * b) ^ 2 := by ring
      have hnn : 0 ≤ (14 * a - 3 * b) ^ 2 := sq_nonneg _
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg _
      have hsq : (3 * a + 14 * b + 18 * c) ^ 2 ≤ (3 * a + 14 * b) ^ 2 := by
        nlinarith only [hdot, h314]
      linarith only [hpos, hineq, hid, hnn, hc2, hsq]
    · have hcpos : 1 ≤ c := by omega
      by_cases ha_neg : a ≤ -1
      · have ha2 : 1 ≤ a ^ 2 := by nlinarith only [ha_neg]
        have hbc : b ^ 2 + c ^ 2 ≤ 24 := by linarith only [hle, ha2]
        have h1418 : 3 * a + 14 * b + 18 * c ≤ 14 * b + 18 * c := by linarith only [ha_neg]
        have hid : 520 * (b ^ 2 + c ^ 2) - (14 * b + 18 * c) ^ 2 = (18 * b - 14 * c) ^ 2 := by
          ring
        have hnn : 0 ≤ (18 * b - 14 * c) ^ 2 := sq_nonneg _
        have hsq : (3 * a + 14 * b + 18 * c) ^ 2 ≤ (14 * b + 18 * c) ^ 2 := by
          nlinarith only [hdot, h1418]
        linarith only [hineq, hid, hnn, hsq, ha2, hbc]
      · by_cases ha_big : 2 ≤ a
        · have ha2 : 4 ≤ a ^ 2 := by nlinarith only [ha_big]
          have hc2 : 0 ≤ c ^ 2 := sq_nonneg _
          have hb2_le : b ^ 2 ≤ 21 := by linarith only [hle, ha2, hc2]
          have hb_le : b ≤ 4 := by nlinarith only [hb2_le]
          have hid : 529 * (a ^ 2 + b ^ 2 + c ^ 2) - (3 * a + 14 * b + 18 * c) ^ 2 =
              (14 * a - 3 * b) ^ 2 + (18 * a - 3 * c) ^ 2 + (18 * b - 14 * c) ^ 2 := by
            ring
          have hgap : 16 ≤ 14 * a - 3 * b := by omega
          have hgap2 : 256 ≤ (14 * a - 3 * b) ^ 2 := by nlinarith only [hgap]
          have hnn1 : 0 ≤ (18 * a - 3 * c) ^ 2 := sq_nonneg _
          have hnn2 : 0 ≤ (18 * b - 14 * c) ^ 2 := sq_nonneg _
          linarith only [hle, hineq, hid, hgap2, hnn1, hnn2]
        · have ha01 : a = 0 ∨ a = 1 := by omega
          have ha2_ge : 0 ≤ a ^ 2 := sq_nonneg _
          have hc2_ge : 0 ≤ c ^ 2 := sq_nonneg _
          have hb2_ge : 0 ≤ b ^ 2 := sq_nonneg _
          have hb2_le : b ^ 2 ≤ 25 := by linarith only [hle, ha2_ge, hc2_ge]
          have hc2_le : c ^ 2 ≤ 25 := by linarith only [hle, ha2_ge, hb2_ge]
          have hb4 : b ≤ 5 := by nlinarith only [hb2_le]
          have hc5 : c ≤ 5 := by nlinarith only [hc2_le]
          have hb4' : b ≤ 4 := by
            by_contra hb5
            have : b = 5 := by omega
            subst this
            nlinarith only [hle, ha2_ge, hcpos]
          let fa : Fin 2 := ⟨a.toNat, by omega⟩
          let fb : Fin 4 := ⟨(b - 1).toNat, by omega⟩
          let fc : Fin 5 := ⟨(c - 1).toNat, by omega⟩
          have ha_eq : (fa.val : ℤ) = a := by dsimp [fa]; omega
          have hb_eq : (fb.val : ℤ) + 1 = b := by dsimp [fb]; omega
          have hc_eq : (fc.val : ℤ) + 1 = c := by dsimp [fc]; omega
          have hcheck := small_cases_check fa fb fc
          rw [ha_eq, hb_eq, hc_eq] at hcheck
          exact hcheck hpos hle hdot hineq

end OMA.Proof_mo_304817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro hmain
  let x : Fin 3 → ℝ := ![3 / 23, 14 / 23, 18 / 23]
  have hx : (∑ i : Fin 3, x i ^ 2) = 1 := by
    simp [Fin.sum_univ_three, x]
    norm_num
  have hr : (0 : ℝ) < 5 := by norm_num
  let y₀ : Fin 3 → ℤ := ![0, 3, 4]
  have hy₀_normSq : OMA.S_mo_304817.normSq y₀ = 25 := by
    simp [OMA.S_mo_304817.normSq, Fin.sum_univ_three, y₀]
  have hadm₀ : OMA.S_mo_304817.admissible 5 y₀ := by
    refine ⟨?_, ?_⟩
    · rw [hy₀_normSq]; norm_num
    · rw [hy₀_normSq]; norm_num
  obtain ⟨y, hadm, hmax, t, _, ht⟩ := hmain 3 x 5 hx hr ⟨y₀, hadm₀⟩
  have hscore_le : OMA.S_mo_304817.score x y₀ ≤ OMA.S_mo_304817.score x y := hmax y₀ hadm₀
  have hscore0 : OMA.S_mo_304817.score x y₀ = 114 / 115 := by
    rw [OMA.S_mo_304817.score, hy₀_normSq]
    simp [Fin.sum_univ_three, x, y₀]
    norm_num
  have hy_pos : 0 < OMA.S_mo_304817.normSq y := hadm.1
  have hy_le : OMA.S_mo_304817.normSq y ≤ 25 := by
    have hleR : (OMA.S_mo_304817.normSq y : ℝ) ≤ (25 : ℝ) := by
      have := hadm.2
      norm_num at this
      exact this
    exact_mod_cast hleR
  have hsqrt_pos : 0 < Real.sqrt (OMA.S_mo_304817.normSq y : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hy_pos)
  have hscore_y : OMA.S_mo_304817.score x y =
      ((3 * y 0 + 14 * y 1 + 18 * y 2 : ℤ) : ℝ) /
        (23 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) := by
    rw [OMA.S_mo_304817.score]
    simp [Fin.sum_univ_three, x]
    ring
  rw [hscore0, hscore_y] at hscore_le
  have hcross : 114 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ) ≤
      5 * ((3 * y 0 + 14 * y 1 + 18 * y 2 : ℤ) : ℝ) := by
    have h1 : 114 / (115 : ℝ) ≤ ((3 * y 0 + 14 * y 1 + 18 * y 2 : ℤ) : ℝ) /
        (23 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) := hscore_le
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at h1
    linarith
  have hdot_posR : (0 : ℝ) < ((3 * y 0 + 14 * y 1 + 18 * y 2 : ℤ) : ℝ) := by
    nlinarith
  have hdot_pos : 0 < 3 * y 0 + 14 * y 1 + 18 * y 2 := by exact_mod_cast hdot_posR
  have hsqR : 12996 * (OMA.S_mo_304817.normSq y : ℝ) ≤
      25 * ((3 * y 0 + 14 * y 1 + 18 * y 2 : ℤ) : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ 114 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ) := by positivity
    have hsq : (114 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) ^ 2 ≤
        (5 * ((3 * y 0 + 14 * y 1 + 18 * y 2 : ℤ) : ℝ)) ^ 2 := by
      nlinarith
    have hns : (Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) ^ 2 =
        (OMA.S_mo_304817.normSq y : ℝ) :=
      Real.sq_sqrt (by exact_mod_cast (le_of_lt hy_pos))
    nlinarith
  have hsqZ : 12996 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ≤
      25 * (3 * y 0 + 14 * y 1 + 18 * y 2) ^ 2 := by
    have hnsZ : OMA.S_mo_304817.normSq y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      simp [OMA.S_mo_304817.normSq, Fin.sum_univ_three]
    rw [← hnsZ]
    exact_mod_cast hsqR
  have hnsZ : OMA.S_mo_304817.normSq y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [OMA.S_mo_304817.normSq, Fin.sum_univ_three]
  rw [hnsZ] at hy_pos hy_le
  obtain ⟨hy0, _, hy2⟩ :=
    OMA.Proof_mo_304817.unique_max_int (y 0) (y 1) (y 2) hy_pos hy_le hdot_pos hsqZ
  have h0 := ht 0
  have h2 := ht 2
  have hx0 : x 0 = 3 / 23 := rfl
  have hx2 : x 2 = 18 / 23 := rfl
  rw [hx0, hy0] at h0
  rw [hx2, hy2] at h2
  rw [abs_le] at h0 h2
  norm_num at h0 h2
  linarith
