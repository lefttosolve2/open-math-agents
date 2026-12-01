import OMAStatements.S_mo_507483

namespace OMA.Aux_mo507483

lemma r4 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ 2*u^8+2*u^7+2*u^6+2*u^5+2*u^4+2*u^3-7*u^2-7*u+7 := by
  have h3 := pow_nonneg h0 3
  have h4 := pow_nonneg h0 4
  have h5 := pow_nonneg h0 5
  have h6 := pow_nonneg h0 6
  have h7 := pow_nonneg h0 7
  have h8 := pow_nonneg h0 8
  nlinarith [sq_nonneg (u-1/2), sq_nonneg (u^2-1/2), sq_nonneg (u^3-1/2), sq_nonneg (u^4-1/2), sq_nonneg (u-3/4), sq_nonneg (u^2-1/2*u), mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg h3 (sub_nonneg.2 h1), mul_nonneg h4 (sub_nonneg.2 h1)]

lemma p4_hi (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : 1 + 20*u^12 - 90*u^6 + 140*u^4 - 70*u^3 ≤ 1 := by
  have := mul_nonneg (mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1)) (r4 u h0 h1)
  nlinarith [this]

lemma p4_lo (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : -1 ≤ 1 + 20*u^12 - 90*u^6 + 140*u^4 - 70*u^3 := by
  have h3 := pow_nonneg h0 3
  have h4 := pow_nonneg h0 4
  have h6 := pow_nonneg h0 6
  have h12 := pow_nonneg h0 12
  have h1' := sub_nonneg.2 h1
  -- drop u^12 term (>=0): need 2 - 90u^6 + 140u^4 - 70u^3 >= 0 ?
  have key : 0 ≤ 2 - 90*u^6 + 140*u^4 - 70*u^3 + 20*u^12 := by
    rcases le_total u (1/4) with ha | ha
    · nlinarith [pow_nonneg h0 2, mul_nonneg h4 (sub_nonneg.2 ha), mul_nonneg h3 (sub_nonneg.2 ha), mul_nonneg h6 (sub_nonneg.2 ha)]
    rcases le_total u (1/2) with hb | hb
    · nlinarith [pow_nonneg h0 2, mul_nonneg h4 (sub_nonneg.2 hb), mul_nonneg h3 (sub_nonneg.2 hb), mul_nonneg h6 (sub_nonneg.2 hb), mul_nonneg h3 (sub_nonneg.2 ha), mul_nonneg h4 (sub_nonneg.2 ha)]
    rcases le_total u (3/4) with hc | hc
    · nlinarith [pow_nonneg h0 2, mul_nonneg h4 (sub_nonneg.2 hc), mul_nonneg h3 (sub_nonneg.2 hc), mul_nonneg h6 (sub_nonneg.2 hc), mul_nonneg h3 (sub_nonneg.2 hb), mul_nonneg h4 (sub_nonneg.2 hb)]
    · have ht : 0 ≤ 4*u - 3 := by linarith
      have hs : 0 ≤ 4 - 4*u := by linarith
      nlinarith [mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 12), mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 11), mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 10), mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 9), mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 8), mul_nonneg (pow_nonneg ht 5) (pow_nonneg hs 7), mul_nonneg (pow_nonneg ht 6) (pow_nonneg hs 6), mul_nonneg (pow_nonneg ht 7) (pow_nonneg hs 5), mul_nonneg (pow_nonneg ht 8) (pow_nonneg hs 4), mul_nonneg (pow_nonneg ht 9) (pow_nonneg hs 3), mul_nonneg (pow_nonneg ht 10) (pow_nonneg hs 2), mul_nonneg (pow_nonneg ht 11) (pow_nonneg hs 1), mul_nonneg (pow_nonneg ht 12) (pow_nonneg hs 0)]
  linarith

lemma p3_lo (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : -1 ≤ 1 - 12*v^6 + 30*v^3 - 20*v^2 := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, sq_nonneg (v^2-v), sq_nonneg (v^3-v), sq_nonneg (v-1/2), sq_nonneg (v^3 - v^2)]

lemma p3_hi (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : 1 - 12*v^6 + 30*v^3 - 20*v^2 ≤ 1 := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, sq_nonneg (v^2-v), sq_nonneg (v^3-v), sq_nonneg (v-1/2), mul_nonneg (pow_nonneg h0 2) (sub_nonneg.2 h1)]

lemma roots (x : ℝ) (hx : 0 ≤ x) :
    x = (x ^ ((1:ℝ)/12)) ^ 12 ∧ x ^ ((2:ℝ)⁻¹) = (x ^ ((1:ℝ)/12)) ^ 6 ∧
    x ^ ((3:ℝ)⁻¹) = (x ^ ((1:ℝ)/12)) ^ 4 ∧ x ^ ((4:ℝ)⁻¹) = (x ^ ((1:ℝ)/12)) ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  all_goals
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

end OMA.Aux_mo507483

theorem OMA.solution : type_of% @OMA.S_mo_507483.main := by
  intro n hn x hx0 hx1
  obtain ⟨r1, r2, r3, r4⟩ := OMA.Aux_mo507483.roots x hx0
  have hu0 : 0 ≤ x ^ ((1:ℝ)/12) := Real.rpow_nonneg hx0 _
  have hu1 : x ^ ((1:ℝ)/12) ≤ 1 := Real.rpow_le_one hx0 hx1 (by norm_num)
  generalize x ^ ((1:ℝ)/12) = u at *
  interval_cases n
  · simp [OMA.S_mo_507483.f]
  · simp [OMA.S_mo_507483.f, OMA.S_mo_507483.k, Finset.sum_Icc_succ_top]
    rw [r1]
    rw [abs_le]; constructor <;> nlinarith [pow_nonneg hu0 12, pow_le_one₀ (n := 12) hu0 hu1]
  · simp [OMA.S_mo_507483.f, OMA.S_mo_507483.k, Finset.sum_Icc_succ_top, Nat.choose]
    rw [r2, r1]
    have hs0 : 0 ≤ u^6 := pow_nonneg hu0 6
    have hs1 : u^6 ≤ 1 := pow_le_one₀ hu0 hu1
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1), sq_nonneg (u^6-1/2)]
  · simp [OMA.S_mo_507483.f, OMA.S_mo_507483.k, Finset.sum_Icc_succ_top, Nat.choose]
    rw [r3, r2, r1]
    have hv0 : 0 ≤ u^2 := pow_nonneg hu0 2
    have hv1 : u^2 ≤ 1 := pow_le_one₀ hu0 hu1
    have a1 := OMA.Aux_mo507483.p3_lo (u^2) hv0 hv1
    have a2 := OMA.Aux_mo507483.p3_hi (u^2) hv0 hv1
    rw [abs_le]; constructor <;> nlinarith
  · simp [OMA.S_mo_507483.f, OMA.S_mo_507483.k, Finset.sum_Icc_succ_top, Nat.choose]
    rw [r4, r3, r2, r1]
    have a1 := OMA.Aux_mo507483.p4_lo u hu0 hu1
    have a2 := OMA.Aux_mo507483.p4_hi u hu0 hu1
    rw [abs_le]; constructor <;> nlinarith
