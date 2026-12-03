import OMAStatements.S_arxiv_2103_15204
import Mathlib

namespace Ax210315204

noncomputable def cth (T : ℝ) : ℝ := Real.cosh T / Real.sinh T

theorem alg1 (E : ℝ) (hE : 1 < E) :
    (E + E⁻¹) / 2 / ((E - E⁻¹) / 2) = 1 + 2 / (E ^ 2 - 1) := by
  have h0 : E ≠ 0 := by linarith
  have h1 : E ^ 2 - 1 ≠ 0 := by nlinarith
  have h1' : E ^ 2 ≠ 1 := fun h => h1 (by linarith)
  have h2 : E - E⁻¹ ≠ 0 := by
    have h3 : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE
    linarith
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [div_eq_iff h2]
  have h4 : (1 + 2 / (E ^ 2 - 1)) * (E - E⁻¹) = (E ^ 2 + 1) / (E ^ 2 - 1) * ((E ^ 2 - 1) / E) := by
    field_simp
    ring
  rw [h4, div_mul_div_cancel₀ h1]
  field_simp

theorem cth_cf (T : ℝ) (hT : 0 < T) : cth T = 1 + 2 / (Real.exp (2 * T) - 1) := by
  unfold cth
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  have h2 : Real.exp (2 * T) = Real.exp T ^ 2 := by
    have h3 := Real.exp_nat_mul T 2
    norm_num at h3
    exact h3
  rw [h2]
  have h4 := Real.add_one_lt_exp hT.ne'
  exact alg1 (Real.exp T) (by linarith)

theorem exp_gt (T : ℝ) (hT : 0 < T) : 2 * T + 1 < Real.exp (2 * T) :=
  Real.add_one_lt_exp (by positivity)

theorem cth_gt_one (T : ℝ) (hT : 0 < T) : 1 < cth T := by
  rw [cth_cf T hT]
  have h := exp_gt T hT
  have h2 : 0 < 2 / (Real.exp (2 * T) - 1) := div_pos two_pos (by linarith)
  linarith

theorem cth_bound (T : ℝ) (hT : 0 < T) : T * (cth T - 1) < 1 := by
  rw [cth_cf T hT]
  have h := exp_gt T hT
  have hpos : 0 < Real.exp (2 * T) - 1 := by linarith
  have e : T * (1 + 2 / (Real.exp (2 * T) - 1) - 1) = 2 * T / (Real.exp (2 * T) - 1) := by
    ring
  rw [e, div_lt_one hpos]
  linarith

theorem cth_anti (T₁ T₂ : ℝ) (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    T₂ * (cth T₂ - 1) ≤ T₁ * (cth T₁ - 1) := by
  have h2 : 0 < T₂ := lt_of_lt_of_le h1 h12
  rw [cth_cf T₁ h1, cth_cf T₂ h2]
  have g1 := exp_gt T₁ h1
  have g2 := exp_gt T₂ h2
  have p1 : 0 < Real.exp (2 * T₁) - 1 := by linarith
  have p2 : 0 < Real.exp (2 * T₂) - 1 := by linarith
  have hsec := convexOn_exp.secant_mono (a := 0) (x := 2 * T₁) (y := 2 * T₂)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (by positivity) (by positivity) (by linarith)
  rw [Real.exp_zero, sub_zero, sub_zero, div_le_div_iff₀ (by positivity) (by positivity)] at hsec
  have e1 : T₂ * (1 + 2 / (Real.exp (2 * T₂) - 1) - 1) = 2 * T₂ / (Real.exp (2 * T₂) - 1) := by
    ring
  have e2 : T₁ * (1 + 2 / (Real.exp (2 * T₁) - 1) - 1) = 2 * T₁ / (Real.exp (2 * T₁) - 1) := by
    ring
  rw [e1, e2, div_le_div_iff₀ p2 p1]
  linarith

theorem a_ge (q : ℝ) (hq : 0 < q) : 2 ≤ (1 + q) ^ 2 / (2 * q) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - q)]

theorem four_q (q : ℝ) (hq : 0 < q) : 4 * q / (1 + q) ^ 2 = 2 / ((1 + q) ^ 2 / (2 * q)) := by
  have h1 : (1 + q) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem red1 (a T : ℝ) (ha : 2 ≤ a) (hT : 0 < T)
    (h : T = a * (cth T + √(cth T ^ 2 - 2 / a))) :
    T ^ 2 + 2 * a = 2 * a * T * cth T ∧ a * cth T < T := by
  have hC := cth_gt_one T hT
  obtain ⟨C, hCdef⟩ : ∃ C, C = cth T := ⟨_, rfl⟩
  rw [← hCdef] at h hC ⊢
  have ha0 : 0 < a := by linarith
  have h2a : 2 / a ≤ 1 := (div_le_one ha0).mpr ha
  have hpos : 0 < C ^ 2 - 2 / a := by nlinarith
  have hs : 0 < √(C ^ 2 - 2 / a) := Real.sqrt_pos.mpr hpos
  have hs2 : √(C ^ 2 - 2 / a) ^ 2 = C ^ 2 - 2 / a := Real.sq_sqrt hpos.le
  obtain ⟨s, hsdef⟩ : ∃ s, s = √(C ^ 2 - 2 / a) := ⟨_, rfl⟩
  rw [← hsdef] at h hs hs2
  have h5 : a ^ 2 * s ^ 2 = a ^ 2 * C ^ 2 - 2 * a := by
    rw [hs2]
    field_simp
  have h6 : (T - a * C) ^ 2 = a ^ 2 * s ^ 2 := by
    have h7 : T - a * C = a * s := by linarith
    rw [h7]
    ring
  constructor
  · linear_combination h6 + h5
  · nlinarith [mul_pos ha0 hs]

theorem red2 (a T : ℝ) (ha : 2 ≤ a) (hT : 0 < T)
    (h1 : T ^ 2 + 2 * a = 2 * a * T * cth T) (h2 : a * cth T ≤ T) :
    T = a * (cth T + √(cth T ^ 2 - 2 / a)) := by
  obtain ⟨C, hCdef⟩ : ∃ C, C = cth T := ⟨_, rfl⟩
  rw [← hCdef] at h1 h2 ⊢
  have ha0 : 0 < a := by linarith
  have hs : 0 ≤ T / a - C := by
    rw [sub_nonneg, le_div_iff₀ ha0]
    linarith
  have h3 : C ^ 2 - 2 / a = (T / a - C) ^ 2 := by
    have h4 : (T / a - C) ^ 2 = (T ^ 2 - 2 * a * T * C + a ^ 2 * C ^ 2) / a ^ 2 := by
      field_simp
      ring
    have h5 : C ^ 2 - 2 / a = (a ^ 2 * C ^ 2 - 2 * a) / a ^ 2 := by
      field_simp
    rw [h4, h5]
    congr 1
    linarith
  rw [h3, Real.sqrt_sq hs]
  field_simp
  ring

theorem part1 (q : ℝ) (hq : 0 < q) : ∃ T : ℝ, 0 < T ∧
    T = (1 + q) ^ 2 / (2 * q) * (Real.cosh T / Real.sinh T +
      √((Real.cosh T / Real.sinh T) ^ 2 - 4 * q / (1 + q) ^ 2)) := by
  have ha := a_ge q hq
  obtain ⟨a, hadef⟩ : ∃ a, a = (1 + q) ^ 2 / (2 * q) := ⟨_, rfl⟩
  rw [four_q q hq]
  rw [← hadef] at ha ⊢
  have ha0 : 0 < a := by linarith
  have hcth : ContinuousOn cth (Set.Icc a (2 * a)) := by
    unfold cth
    apply ContinuousOn.div Real.continuous_cosh.continuousOn Real.continuous_sinh.continuousOn
    intro x hx
    exact (Real.sinh_pos_iff.mpr (by linarith [hx.1])).ne'
  have hc : ContinuousOn (fun T : ℝ => T ^ 2 + 2 * a - 2 * a * T * cth T) (Set.Icc a (2 * a)) := by
    apply ContinuousOn.sub
    · exact ((continuous_id.pow 2).add continuous_const).continuousOn
    · exact ((continuous_const.mul continuous_id).continuousOn).mul hcth
  have hFa : a ^ 2 + 2 * a - 2 * a * a * cth a < 0 := by
    have h1 := cth_gt_one a ha0
    nlinarith [mul_pos (mul_pos ha0 ha0) (sub_pos.mpr h1)]
  have hFb : 0 < (2 * a) ^ 2 + 2 * a - 2 * a * (2 * a) * cth (2 * a) := by
    have h1 := cth_bound (2 * a) (by linarith)
    nlinarith
  have hivt := intermediate_value_Icc (by linarith : a ≤ 2 * a) hc
  obtain ⟨T, hTmem, hT0⟩ := hivt ⟨hFa.le, hFb.le⟩
  have hT0' : T ^ 2 + 2 * a - 2 * a * T * cth T = 0 := hT0
  have hTa : a < T := by
    rcases eq_or_lt_of_le hTmem.1 with h | h
    · exfalso
      rw [← h] at hT0'
      linarith
    · exact h
  have hTpos : 0 < T := by linarith
  refine ⟨T, hTpos, ?_⟩
  have h1 : T ^ 2 + 2 * a = 2 * a * T * cth T := by linarith
  have h2 : a * cth T ≤ T := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos hTpos (sub_pos.mpr hcon), mul_pos ha0 ha0]
  exact red2 a T ha hTpos h1 h2

theorem part3 (q T : ℝ) (hq : 0 < q) (hT : 0 < T)
    (h : T = (1 + q) ^ 2 / (2 * q) * (Real.cosh T / Real.sinh T +
      √((Real.cosh T / Real.sinh T) ^ 2 - 4 * q / (1 + q) ^ 2))) :
    (1 + q) ^ 2 / (2 * q) < (1 + q) ^ 2 / (2 * q) * (Real.cosh T / Real.sinh T) ∧
    (1 + q) ^ 2 / (2 * q) * (Real.cosh T / Real.sinh T) < T ∧
    T < (1 + q) ^ 2 / q ∧ q + 1 / q < T := by
  have ha := a_ge q hq
  have e1 : (1 + q) ^ 2 / q = 2 * ((1 + q) ^ 2 / (2 * q)) := by
    field_simp
  have e2 : q + 1 / q = 2 * ((1 + q) ^ 2 / (2 * q)) - 2 := by
    field_simp
    ring
  rw [e1, e2]
  rw [four_q q hq] at h
  obtain ⟨a, hadef⟩ : ∃ a, a = (1 + q) ^ 2 / (2 * q) := ⟨_, rfl⟩
  rw [← hadef] at h ha ⊢
  have ha0 : 0 < a := by linarith
  have h' : T = a * (cth T + √(cth T ^ 2 - 2 / a)) := h
  obtain ⟨hi, hii⟩ := red1 a T ha hT h'
  have hC := cth_gt_one T hT
  have hB := cth_bound T hT
  show a < a * cth T ∧ a * cth T < T ∧ T < 2 * a ∧ 2 * a - 2 < T
  have h3a : a < a * cth T := lt_mul_of_one_lt_right ha0 hC
  have hTa : a < T := lt_trans h3a hii
  refine ⟨h3a, hii, ?_, ?_⟩
  · by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_pos ha0 hT]
  · by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_pos ha0 hT, mul_pos (mul_pos ha0 hT) (sub_pos.mpr hC),
      mul_nonneg (sub_nonneg.mpr hcon) (sub_pos.mpr hTa).le]

theorem mono_core (a₁ a₂ T₁ T₂ : ℝ) (h2 : 2 ≤ a₂) (h12 : a₂ < a₁) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (e₁ : T₁ ^ 2 + 2 * a₁ = 2 * a₁ * T₁ * cth T₁) (e₂ : T₂ ^ 2 + 2 * a₂ = 2 * a₂ * T₂ * cth T₂)
    (g₁ : a₁ < T₁) : T₂ < T₁ := by
  by_contra hcon
  rw [not_lt] at hcon
  have hanti := cth_anti T₁ T₂ hT₁ hcon
  have ha₂ : 0 < a₂ := by linarith
  have ha₁ : 0 < a₁ := by linarith
  have hm : 0 < 2 * a₁ * a₂ := by positivity
  have h3 := mul_le_mul_of_nonneg_left hanti hm.le
  have h4 : 2 * a₁ * a₂ * (T₂ * (cth T₂ - 1)) = a₁ * (T₂ ^ 2 + 2 * a₂) - 2 * a₁ * a₂ * T₂ := by
    rw [e₂]
    ring
  have h5 : 2 * a₁ * a₂ * (T₁ * (cth T₁ - 1)) = a₂ * (T₁ ^ 2 + 2 * a₁) - 2 * a₁ * a₂ * T₁ := by
    rw [e₁]
    ring
  rw [h4, h5] at h3
  have h6 : 0 < (a₁ - a₂) * T₂ ^ 2 := mul_pos (sub_pos.mpr h12) (by positivity)
  have h7 : 0 ≤ a₂ * ((T₂ - T₁) * (T₂ + T₁ - 2 * a₁)) :=
    mul_nonneg ha₂.le (mul_nonneg (sub_nonneg.mpr hcon) (by linarith))
  nlinarith

theorem a_order1 (q₁ q₂ : ℝ) (h1 : 0 < q₁) (h12 : q₁ < q₂) (h2 : q₂ ≤ 1) :
    (1 + q₂) ^ 2 / (2 * q₂) < (1 + q₁) ^ 2 / (2 * q₁) := by
  have hq2 : 0 < q₂ := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h3 : q₁ * q₂ < 1 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr h12) (sub_pos.mpr h3)]

theorem a_order2 (q₁ q₂ : ℝ) (h1 : 1 ≤ q₁) (h12 : q₁ < q₂) :
    (1 + q₁) ^ 2 / (2 * q₁) < (1 + q₂) ^ 2 / (2 * q₂) := by
  have hq1 : 0 < q₁ := by linarith
  have hq2 : 0 < q₂ := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h3 : 1 < q₁ * q₂ := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr h12) (sub_pos.mpr h3)]

theorem sol_data (q T : ℝ) (hq : 0 < q) (hT : 0 < T)
    (h : T = (1 + q) ^ 2 / (2 * q) * (Real.cosh T / Real.sinh T +
      √((Real.cosh T / Real.sinh T) ^ 2 - 4 * q / (1 + q) ^ 2))) :
    T ^ 2 + 2 * ((1 + q) ^ 2 / (2 * q)) = 2 * ((1 + q) ^ 2 / (2 * q)) * T * cth T ∧
      (1 + q) ^ 2 / (2 * q) < T := by
  have ha := a_ge q hq
  rw [four_q q hq] at h
  have h' : T = (1 + q) ^ 2 / (2 * q) * (cth T + √(cth T ^ 2 - 2 / ((1 + q) ^ 2 / (2 * q)))) := h
  obtain ⟨hi, hii⟩ := red1 _ T ha hT h'
  refine ⟨hi, lt_trans ?_ hii⟩
  exact lt_mul_of_one_lt_right (by linarith) (cth_gt_one T hT)

theorem part2 (q₁ q₂ T₁ T₂ : ℝ) (hq₁ : 0 < q₁) (h12 : q₁ < q₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (e₁ : T₁ = (1 + q₁) ^ 2 / (2 * q₁) * (Real.cosh T₁ / Real.sinh T₁ +
      √((Real.cosh T₁ / Real.sinh T₁) ^ 2 - 4 * q₁ / (1 + q₁) ^ 2)))
    (e₂ : T₂ = (1 + q₂) ^ 2 / (2 * q₂) * (Real.cosh T₂ / Real.sinh T₂ +
      √((Real.cosh T₂ / Real.sinh T₂) ^ 2 - 4 * q₂ / (1 + q₂) ^ 2))) :
    (q₂ ≤ 1 → T₂ < T₁) ∧ (1 ≤ q₁ → T₁ < T₂) := by
  have hq₂ : 0 < q₂ := by linarith
  obtain ⟨d₁, g₁⟩ := sol_data q₁ T₁ hq₁ hT₁ e₁
  obtain ⟨d₂, g₂⟩ := sol_data q₂ T₂ hq₂ hT₂ e₂
  constructor
  · intro hq2
    exact mono_core _ _ T₁ T₂ (a_ge q₂ hq₂) (a_order1 q₁ q₂ hq₁ h12 hq2) hT₁ hT₂ d₁ d₂ g₁
  · intro hq1
    exact mono_core _ _ T₂ T₁ (a_ge q₁ hq₁) (a_order2 q₁ q₂ hq1 h12) hT₂ hT₁ d₂ d₁ g₂

end Ax210315204

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15204.main := ⟨fun q hq => Ax210315204.part1 q hq,
  fun q₁ q₂ T₁ T₂ hq₁ h12 hT₁ hT₂ e₁ e₂ => Ax210315204.part2 q₁ q₂ T₁ T₂ hq₁ h12 hT₁ hT₂ e₁ e₂,
  fun q T hq hT h => Ax210315204.part3 q T hq hT h⟩
