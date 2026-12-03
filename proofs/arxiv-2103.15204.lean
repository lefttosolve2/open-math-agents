import OMAStatements.S_arxiv_2103_15204

namespace OMA.X_arxiv_2103_15204
open Real

theorem ct_gt_one {T : ℝ} (hT : 0 < T) : 1 < cosh T / sinh T := by
  have hs := sinh_pos_iff.mpr hT
  rw [one_lt_div hs]
  have := cosh_sub_sinh T
  have := exp_pos (-T)
  linarith

theorem ct_anti {T1 T2 : ℝ} (h1 : 0 < T1) (h12 : T1 ≤ T2) :
    cosh T2 / sinh T2 ≤ cosh T1 / sinh T1 := by
  have hs1 := sinh_pos_iff.mpr h1
  have hs2 := sinh_pos_iff.mpr (by linarith : 0 < T2)
  rw [div_le_div_iff₀ hs2 hs1]
  have e := sinh_sub T2 T1
  have h0 : 0 ≤ sinh (T2 - T1) := sinh_nonneg_iff.mpr (by linarith)
  nlinarith

theorem ct_le_two {T : ℝ} (hT : 1 ≤ T) : cosh T / sinh T ≤ 2 := by
  have hs := sinh_pos_iff.mpr (by linarith : 0 < T)
  rw [div_le_iff₀ hs, cosh_eq, sinh_eq, exp_neg]
  have hE := add_one_le_exp T
  have hEpos := exp_pos T
  have h3 : 3 * (exp T)⁻¹ ≤ exp T := by
    rw [← div_eq_mul_inv, div_le_iff₀ hEpos]; nlinarith
  linarith

theorem key_lt (A1 A2 c : ℝ) (hA2 : 2 ≤ A2) (h12 : A2 < A1) (hc : 1 ≤ c) :
    A2 * (c + √(c ^ 2 - 2 / A2)) < A1 * (c + √(c ^ 2 - 2 / A1)) := by
  have hA1 : 0 < A1 := by linarith
  have hA2' : 0 < A2 := by linarith
  have hk1 : 2 / A1 ≤ 1 := by rw [div_le_one hA1]; linarith
  have hk2 : 2 / A2 ≤ 1 := by rw [div_le_one hA2']; linarith
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  have hs1 := sq_sqrt (show 0 ≤ c ^ 2 - 2 / A1 by linarith)
  have hs2 := sq_sqrt (show 0 ≤ c ^ 2 - 2 / A2 by linarith)
  have hn1 := sqrt_nonneg (c ^ 2 - 2 / A1)
  have hn2 := sqrt_nonneg (c ^ 2 - 2 / A2)
  have e1 : (A1 * √(c ^ 2 - 2 / A1)) ^ 2 = A1 ^ 2 * c ^ 2 - 2 * A1 := by
    rw [mul_pow, hs1]; field_simp
  have e2 : (A2 * √(c ^ 2 - 2 / A2)) ^ 2 = A2 ^ 2 * c ^ 2 - 2 * A2 := by
    rw [mul_pow, hs2]; field_simp
  have hsq : (A2 * √(c ^ 2 - 2 / A2)) ^ 2 ≤ (A1 * √(c ^ 2 - 2 / A1)) ^ 2 := by
    rw [e1, e2]
    have h := mul_nonneg (sub_nonneg.mpr h12.le) (show 0 ≤ (A1 + A2) * c ^ 2 - 2 by nlinarith)
    nlinarith [h]
  have hle : A2 * √(c ^ 2 - 2 / A2) ≤ A1 * √(c ^ 2 - 2 / A1) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  nlinarith

theorem mono (A1 A2 T1 T2 : ℝ) (hA2 : 2 ≤ A2) (h12 : A2 < A1) (hT1 : 0 < T1) (hT2 : 0 < T2)
    (e1 : T1 = A1 * (cosh T1 / sinh T1 + √((cosh T1 / sinh T1) ^ 2 - 2 / A1)))
    (e2 : T2 = A2 * (cosh T2 / sinh T2 + √((cosh T2 / sinh T2) ^ 2 - 2 / A2))) :
    T2 < T1 := by
  by_contra hle'
  have hle : T1 ≤ T2 := not_lt.mp hle'
  have hc := ct_anti hT1 hle
  have hc2 := ct_gt_one hT2
  have m1 : A1 * (cosh T2 / sinh T2 + √((cosh T2 / sinh T2) ^ 2 - 2 / A1)) ≤
      A1 * (cosh T1 / sinh T1 + √((cosh T1 / sinh T1) ^ 2 - 2 / A1)) :=
    mul_le_mul_of_nonneg_left (add_le_add hc (Real.sqrt_le_sqrt (by nlinarith))) (by linarith)
  have m2 := key_lt A1 A2 (cosh T2 / sinh T2) hA2 h12 hc2.le
  linarith

theorem exists_sol (A : ℝ) (hA : 2 ≤ A) :
    ∃ T : ℝ, 0 < T ∧ T = A * (cosh T / sinh T + √((cosh T / sinh T) ^ 2 - 2 / A)) := by
  set g : ℝ → ℝ := fun T => T - A * (cosh T / sinh T + √((cosh T / sinh T) ^ 2 - 2 / A))
  have hcont : ContinuousOn g (Set.Icc 1 (4 * A + 1)) := by
    have hct : ContinuousOn (fun T => cosh T / sinh T) (Set.Icc 1 (4 * A + 1)) :=
      continuous_cosh.continuousOn.div continuous_sinh.continuousOn
        (fun x hx => (sinh_pos_iff.mpr (by linarith [hx.1])).ne')
    exact continuousOn_id.sub (continuousOn_const.mul (hct.add
      (continuous_sqrt.comp_continuousOn ((hct.pow 2).sub continuousOn_const))))
  have g1 : g 1 ≤ 0 := by
    simp only [g]
    have := ct_gt_one (zero_lt_one' ℝ)
    have := sqrt_nonneg ((cosh 1 / sinh 1) ^ 2 - 2 / A)
    nlinarith
  have g2 : 0 ≤ g (4 * A + 1) := by
    simp only [g]
    have hb : 1 ≤ 4 * A + 1 := by linarith
    have h2 := ct_le_two hb
    have h1 := ct_gt_one (by linarith : (0:ℝ) < 4 * A + 1)
    have hs : √((cosh (4 * A + 1) / sinh (4 * A + 1)) ^ 2 - 2 / A) ≤
        cosh (4 * A + 1) / sinh (4 * A + 1) := by
      rw [Real.sqrt_le_left (by linarith)]
      have : 0 < 2 / A := by positivity
      linarith
    nlinarith
  obtain ⟨T, hT, hgT⟩ := intermediate_value_Icc (by linarith) hcont ⟨g1, g2⟩
  refine ⟨T, by linarith [hT.1], ?_⟩
  simp only [g] at hgT
  linarith

theorem bounds (A T : ℝ) (hA : 2 ≤ A) (hT : 0 < T)
    (e : T = A * (cosh T / sinh T + √((cosh T / sinh T) ^ 2 - 2 / A))) :
    A < A * (cosh T / sinh T) ∧ A * (cosh T / sinh T) < T ∧ T < 2 * A ∧ 2 * A - 2 < T := by
  set c := cosh T / sinh T with hcdef
  have hc := ct_gt_one hT
  have hApos : 0 < A := by linarith
  have hk : 2 / A ≤ 1 := by rw [div_le_one hApos]; linarith
  have hk0 : 0 < 2 / A := by positivity
  have hpos : 0 < c ^ 2 - 2 / A := by nlinarith
  set s := √(c ^ 2 - 2 / A) with hsdef
  have hs2 : s ^ 2 = c ^ 2 - 2 / A := sq_sqrt hpos.le
  have hs0 : 0 < s := sqrt_pos.mpr hpos
  have i1 : A < A * c := by nlinarith
  have i2 : A * c < T := by rw [e]; nlinarith
  refine ⟨i1, i2, ?_, ?_⟩
  · -- c - 1 < 1 / (2A)
    have hTA : A < T := by linarith
    have hsh := sinh_pos_iff.mpr hT
    have hcm : c - 1 = exp (-T) / sinh T := by
      rw [hcdef, ← cosh_sub_sinh]; field_simp
    have hexp : 4 * A + 1 < exp T * exp T := by
      have := add_one_le_exp T
      nlinarith
    have hsinh : sinh T = (exp T - (exp T)⁻¹) / 2 := by rw [sinh_eq, exp_neg]
    have hEpos := exp_pos T
    have hc1 : c - 1 < 1 / (2 * A) := by
      rw [hcm, exp_neg, hsinh, div_lt_div_iff₀ (by rw [← hsinh]; exact hsh) (by positivity)]
      field_simp
      nlinarith
    have hlt : s < 2 - c := by
      have h2c : 0 < 2 - c := by
        have : 1 / (2 * A) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hsq : s ^ 2 < (2 - c) ^ 2 := by
        rw [hs2]
        have : 4 * (c - 1) < 2 / A := by
          have : 4 * (1 / (2 * A)) = 2 / A := by field_simp; ring
          linarith
        nlinarith
      exact (pow_lt_pow_iff_left₀ hs0.le h2c.le two_ne_zero).mp hsq
    rw [e]; nlinarith
  · have hlt : 1 - 2 / A < s := by
      have h0 : 0 ≤ 1 - 2 / A := by linarith
      have hsq : (1 - 2 / A) ^ 2 < s ^ 2 := by
        rw [hs2]; nlinarith
      exact (pow_lt_pow_iff_left₀ h0 hs0.le two_ne_zero).mp hsq
    have : A * (1 - 2 / A) = A - 2 := by field_simp
    rw [e]; nlinarith

theorem Aq (q : ℝ) (hq : 0 < q) : 2 ≤ (1 + q) ^ 2 / (2 * q) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 - q)]

theorem kq (q : ℝ) (hq : 0 < q) : 4 * q / (1 + q) ^ 2 = 2 / ((1 + q) ^ 2 / (2 * q)) := by
  field_simp; ring

end OMA.X_arxiv_2103_15204

open Real OMA.X_arxiv_2103_15204 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15204.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨T, hT, e⟩ := exists_sol _ (Aq q hq)
    refine ⟨T, hT, ?_⟩
    rw [kq q hq]; exact e
  · intro q₁ q₂ T₁ T₂ hq₁ h12 hT₁ hT₂ e1 e2
    rw [kq q₁ hq₁] at e1
    rw [kq q₂ (by linarith)] at e2
    have hq₂ : 0 < q₂ := by linarith
    refine ⟨fun h2 => ?_, fun h1 => ?_⟩
    · have hA : (1 + q₂) ^ 2 / (2 * q₂) < (1 + q₁) ^ 2 / (2 * q₁) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have : q₁ * q₂ < 1 := by nlinarith
        nlinarith
      exact mono _ _ _ _ (Aq q₂ hq₂) hA hT₁ hT₂ e1 e2
    · have hA : (1 + q₁) ^ 2 / (2 * q₁) < (1 + q₂) ^ 2 / (2 * q₂) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have : 1 < q₁ * q₂ := by nlinarith
        nlinarith
      exact mono _ _ _ _ (Aq q₁ hq₁) hA hT₂ hT₁ e2 e1
  · intro q T hq hT e
    rw [kq q hq] at e
    obtain ⟨i1, i2, i3, i4⟩ := bounds _ T (Aq q hq) hT e
    have h2A : 2 * ((1 + q) ^ 2 / (2 * q)) = (1 + q) ^ 2 / q := by field_simp
    have h2A2 : 2 * ((1 + q) ^ 2 / (2 * q)) - 2 = q + 1 / q := by field_simp; ring
    refine ⟨i1, i2, by rw [← h2A]; exact i3, by rw [← h2A2]; exact i4⟩
