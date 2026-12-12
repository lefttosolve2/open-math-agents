import OMAStatements.S_mo_315834
import Mathlib

namespace MO315834

noncomputable def F (x : ℝ) : ℝ := 1 - Real.cos x + Real.log (1 + x ^ 2) / 100
noncomputable def F1 (x : ℝ) : ℝ := Real.sin x + (2 * x / (1 + x ^ 2)) / 100
noncomputable def F2 (x : ℝ) : ℝ :=
  Real.cos x + ((2 * (1 + x ^ 2) - 2 * x * (2 * x)) / (1 + x ^ 2) ^ 2) / 100

theorem hpos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

theorem hq (x : ℝ) : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
  have := (hasDerivAt_pow 2 x).const_add 1
  simpa using this

theorem hF (x : ℝ) : HasDerivAt F (F1 x) x := by
  have h2 := (hq x).log (hpos x).ne'
  have h3 := (Real.hasDerivAt_cos x).const_sub 1
  exact (h3.add (h2.div_const 100)).congr_deriv (by simp [F1])

theorem hF1 (x : ℝ) : HasDerivAt F1 (F2 x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h2 := h1.div (hq x) (hpos x).ne'
  exact ((Real.hasDerivAt_sin x).add (h2.div_const 100)).congr_deriv (by simp [F2])

theorem hderiv : deriv F = F1 := funext fun x => (hF x).deriv

theorem hcont : Continuous F := by
  have hd : Differentiable ℝ F := fun x => (hF x).differentiableAt
  exact hd.continuous

theorem bound1 (x : ℝ) : |F1 x| ≤ 2 := by
  unfold F1
  have hs := Real.abs_sin_le_one x
  have hb : |2 * x / (1 + x ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (hpos x), div_le_one (hpos x)]
    rw [abs_mul, abs_two]
    nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  have := abs_add_le (Real.sin x) (2 * x / (1 + x ^ 2) / 100)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 100)] at this
  linarith

theorem bound2 (x : ℝ) : |F2 x| ≤ 2 := by
  unfold F2
  have hs := Real.abs_cos_le_one x
  have hp := hpos x
  have hb : |(2 * (1 + x ^ 2) - 2 * x * (2 * x)) / (1 + x ^ 2) ^ 2| ≤ 2 := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < (1 + x ^ 2) ^ 2 by positivity),
      div_le_iff₀ (show (0:ℝ) < (1 + x ^ 2) ^ 2 by positivity)]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have := abs_add_le (Real.cos x) ((2 * (1 + x ^ 2) - 2 * x * (2 * x)) / (1 + x ^ 2) ^ 2 / 100)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 100)] at this
  linarith

theorem F_zero : F 0 = 0 := by simp [F]

theorem F_two_pi : F (2 * Real.pi) < 1 := by
  unfold F
  rw [Real.cos_two_pi]
  have hl := Real.log_le_sub_one_of_pos (hpos (2 * Real.pi))
  have := Real.pi_lt_four
  have := Real.pi_pos
  nlinarith

theorem F_ge_two (x : ℝ) (hx : Real.cos x = -1) : 2 ≤ F x := by
  unfold F
  rw [hx]
  have : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg x])
  linarith

theorem local_min_in (a b : ℝ) (hab : a < b) (ha : Real.cos a = -1) (hb : Real.cos b = -1)
    (c : ℝ) (hc : c ∈ Set.Icc a b) (hFc : F c < 1) : ∃ x ∈ Set.Ioo a b, IsLocalMin F x := by
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab.le) hcont.continuousOn
  have hle : F x0 ≤ F c := hmin hc
  have hna : x0 ≠ a := by
    rintro rfl
    have := F_ge_two _ ha
    linarith
  have hnb : x0 ≠ b := by
    rintro rfl
    have := F_ge_two _ hb
    linarith
  have hx0' : x0 ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hx0.1 (Ne.symm hna), lt_of_le_of_ne hx0.2 hnb⟩
  exact ⟨x0, hx0', hmin.isLocalMin (Icc_mem_nhds hx0'.1 hx0'.2)⟩

end MO315834

open MO315834 in
theorem OMA.solution : type_of% @OMA.S_mo_315834.main := by
  have hpi := Real.pi_pos
  refine ⟨F, fun x => (hF x).differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hderiv]
    exact fun x => (hF1 x).differentiableAt
  · intro h
    have := h.2 (Set.mem_univ 0) (Set.mem_univ (2 * Real.pi)) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : 1 / 2 * (0 : ℝ) + 1 / 2 * (2 * Real.pi) = Real.pi := by ring
    rw [e, F_zero] at this
    have h1 := F_ge_two Real.pi Real.cos_pi
    have h2 := F_two_pi
    linarith
  · intro x hx
    rw [F_zero]
    unfold F
    have h1 := Real.cos_le_one x
    have h2 : 0 < Real.log (1 + x ^ 2) := Real.log_pos (by have := sq_pos_of_ne_zero hx; linarith)
    linarith
  · have c3 : Real.cos (3 * Real.pi) = -1 := by
      rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    have cm3 : Real.cos (-(3 * Real.pi)) = -1 := by rw [Real.cos_neg, c3]
    have cm1 : Real.cos (-Real.pi) = -1 := by rw [Real.cos_neg, Real.cos_pi]
    have Fm : F (-(2 * Real.pi)) < 1 := by
      have : F (-(2 * Real.pi)) = F (2 * Real.pi) := by simp [F]
      rw [this]; exact F_two_pi
    obtain ⟨x, hx, hxm⟩ := local_min_in Real.pi (3 * Real.pi) (by linarith) Real.cos_pi c3
      (2 * Real.pi) ⟨by linarith, by linarith⟩ F_two_pi
    obtain ⟨y, hy, hym⟩ := local_min_in (-(3 * Real.pi)) (-Real.pi) (by linarith) cm3 cm1
      (-(2 * Real.pi)) ⟨by linarith, by linarith⟩ Fm
    refine ⟨x, y, ?_, ?_, ?_, hxm, hym⟩
    · intro h; rw [h] at hx; linarith [hx.1, hy.2]
    · intro h; rw [h] at hx; linarith [hx.1]
    · intro h; rw [h] at hy; linarith [hy.2]
  · refine ⟨2, fun x => ?_⟩
    rw [hderiv, Real.norm_eq_abs]
    exact bound1 x
  · refine ⟨2, ?_⟩
    rw [hderiv]
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hF1 x).differentiableAt)
    intro x
    rw [(hF1 x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact bound2 x
