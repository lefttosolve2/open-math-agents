import OMAStatements.S_arxiv_2104_12382
import Mathlib

open Set OMA.S_arxiv_2104_12382

namespace CE

noncomputable def gam : ℝ → Point := fun t => ![Real.cos t, Real.sin t, 0]

noncomputable def rr (a b : ℝ) : ℝ → Point :=
  fun t => ![a * Real.cos t, a * Real.sin t, b]

theorem dgam (t : ℝ) : deriv gam t = ![-Real.sin t, Real.cos t, 0] := by
  apply HasDerivAt.deriv
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t (0 : ℝ)

theorem drr (a b t : ℝ) :
    deriv (rr a b) t = ![a * -Real.sin t, a * Real.cos t, 0] := by
  apply HasDerivAt.deriv
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact (Real.hasDerivAt_cos t).const_mul a
  · exact (Real.hasDerivAt_sin t).const_mul a
  · exact hasDerivAt_const t b

theorem cgam : ContDiff ℝ ⊤ gam := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

theorem crr (a b : ℝ) : ContDiff ℝ ⊤ (rr a b) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const

theorem dot3 (v w : Point) : dot v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 :=
  Fin.sum_univ_three _

theorem par0 (a b t s : ℝ) :
    parametrization gam (rr a b) (t, s) 0 = (1 + s * a) * Real.cos t := by
  show Real.cos t + s * (a * Real.cos t) = _
  ring

theorem par1 (a b t s : ℝ) :
    parametrization gam (rr a b) (t, s) 1 = (1 + s * a) * Real.sin t := by
  show Real.sin t + s * (a * Real.sin t) = _
  ring

theorem par2 (a b t s : ℝ) :
    parametrization gam (rr a b) (t, s) 2 = s * b := by
  show (0 : ℝ) + s * b = _
  ring

theorem dotTr (a b t : ℝ) : dot (deriv gam t) (rr a b t) = 0 := by
  rw [dot3, dgam]
  show -Real.sin t * (a * Real.cos t) + Real.cos t * (a * Real.sin t) + 0 * b = 0
  ring

theorem dotrr (a b t : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : dot (rr a b t) (rr a b t) = 1 := by
  rw [dot3]
  show a * Real.cos t * (a * Real.cos t) + a * Real.sin t * (a * Real.sin t) + b * b = 1
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq t + hab

theorem span1 (a b t : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    spanSq (deriv gam t) (rr a b t) = 1 := by
  unfold spanSq
  rw [dotrr a b t hab, dotTr]
  simp

theorem ribbon (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : b ≠ 0)
    (hab : a ^ 2 + b ^ 2 = 1) : IsRibbon 1 1 gam (rr a b) := by
  have hsc : ∀ t : ℝ, Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq
  have hpos : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → 0 < 1 + s * a := by
    intro s hs
    nlinarith [mul_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ s + 1) ha0]
  refine ⟨crr a b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- embedded
    rintro ⟨t, s⟩ ⟨ht, hs⟩ ⟨t', s'⟩ ⟨ht', hs'⟩ h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    rw [par0, par0] at h0
    rw [par2, par2] at h2
    have e2 : s = s' := mul_right_cancel₀ hb h2
    subst e2
    have e0 : Real.cos t = Real.cos t' := mul_left_cancel₀ (hpos s hs).ne' h0
    have e1 : t = t' :=
      Real.injOn_cos ⟨ht.1, ht.2.trans (by linarith [Real.pi_gt_three])⟩
        ⟨ht'.1, ht'.2.trans (by linarith [Real.pi_gt_three])⟩ e0
    rw [e1]
  · -- compact
    have hc : Continuous (parametrization gam (rr a b)) :=
      (cgam.continuous.comp continuous_fst).add
        (continuous_snd.smul ((crr a b).continuous.comp continuous_fst))
    exact (isCompact_Icc.prod isCompact_Icc).image hc
  · -- regular
    rintro t - s hs ⟨c, hc⟩
    rw [dgam, drr] at hc
    have h0 : -Real.sin t + s * (a * -Real.sin t) = c * (a * Real.cos t) := congrFun hc 0
    have h1 : Real.cos t + s * (a * Real.cos t) = c * (a * Real.sin t) := congrFun hc 1
    have h2 : (0 : ℝ) + s * 0 = c * b := congrFun hc 2
    have hc0 : c = 0 := by
      have h3 : c * b = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h hb
    subst hc0
    have hs0 : (1 + s * a) * Real.sin t = 0 := by linear_combination -h0
    have hc1 : (1 + s * a) * Real.cos t = 0 := by linear_combination h1
    have hs0' : Real.sin t = 0 := by
      rcases mul_eq_zero.1 hs0 with h | h
      · exact absurd h (hpos s hs).ne'
      · exact h
    have hc1' : Real.cos t = 0 := by
      rcases mul_eq_zero.1 hc1 with h | h
      · exact absurd h (hpos s hs).ne'
      · exact h
    have h4 := hsc t
    rw [hs0', hc1'] at h4
    norm_num at h4
  · -- transverse
    intro t _
    rw [span1 a b t hab]
    exact one_pos
  · -- constant width
    intro t _
    rw [span1 a b t hab]
    norm_num
  · -- flat
    intro t _
    rw [dgam, drr]
    show -Real.sin t * (a * Real.sin t * 0 - b * (a * Real.cos t)) -
        Real.cos t * (a * Real.cos t * 0 - b * (a * -Real.sin t)) +
        0 * (a * Real.cos t * (a * Real.cos t) - a * Real.sin t * (a * -Real.sin t)) = 0
    ring
  · -- nonplanar
    intro J K hJo hJne _ hKo hKne _ n c hall
    obtain ⟨t0, ht0⟩ := hJne
    obtain ⟨s0, hs0⟩ := hKne
    obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJo t0 ht0
    obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 hKo s0 hs0
    have hval : ∀ t s : ℝ, dot n (parametrization gam (rr a b) (t, s)) =
        (1 + s * a) * (n 0 * Real.cos t + n 1 * Real.sin t) + n 2 * b * s := by
      intro t s
      rw [dot3, par0, par1, par2]
      ring
    have hs1 : s0 + δ / 2 ∈ K := by
      apply hδK
      rw [Metric.mem_ball, Real.dist_eq, show s0 + δ / 2 - s0 = δ / 2 by ring,
        abs_of_pos (by linarith)]
      linarith
    have hu : ∀ t ∈ J, n 0 * Real.cos t + n 1 * Real.sin t = c ∧ a * c + n 2 * b = 0 := by
      intro t ht
      have e1 := hall t ht s0 hs0
      have e2 := hall t ht (s0 + δ / 2) hs1
      rw [hval] at e1 e2
      have e3 : a * (n 0 * Real.cos t + n 1 * Real.sin t) + n 2 * b = 0 := by
        have h5 : (δ / 2) * (a * (n 0 * Real.cos t + n 1 * Real.sin t) + n 2 * b) = 0 := by
          linear_combination e2 - e1
        rcases mul_eq_zero.1 h5 with h | h
        · linarith
        · exact h
      have e4 : n 0 * Real.cos t + n 1 * Real.sin t = c := by
        linear_combination e1 - s0 * e3
      refine ⟨e4, ?_⟩
      rw [← e4]
      exact e3
    have hh : 0 < min ε 1 / 2 := by positivity
    have hhε : min ε 1 / 2 < ε := by
      have := min_le_left ε 1
      linarith
    have hh1 : min ε 1 / 2 < Real.pi := by
      have := min_le_right ε 1
      linarith [Real.pi_gt_three]
    have hp : t0 + min ε 1 / 2 ∈ J := by
      apply hεJ
      rw [Metric.mem_ball, Real.dist_eq, show t0 + min ε 1 / 2 - t0 = min ε 1 / 2 by ring,
        abs_of_pos hh]
      exact hhε
    have hm : t0 - min ε 1 / 2 ∈ J := by
      apply hεJ
      rw [Metric.mem_ball, Real.dist_eq, show t0 - min ε 1 / 2 - t0 = -(min ε 1 / 2) by ring,
        abs_neg, abs_of_pos hh]
      exact hhε
    have ep := (hu _ hp).1
    have em := (hu _ hm).1
    have e0 := (hu _ ht0).1
    rw [Real.cos_add, Real.sin_add] at ep
    rw [Real.cos_sub, Real.sin_sub] at em
    have hsin : 0 < Real.sin (min ε 1 / 2) := Real.sin_pos_of_pos_of_lt_pi hh hh1
    have hcos : Real.cos (min ε 1 / 2) ≠ 1 := by
      intro hc1
      have h6 := hsc (min ε 1 / 2)
      rw [hc1] at h6
      nlinarith [hsin]
    have hc0 : c = 0 := by
      have h7 : c * (Real.cos (min ε 1 / 2) - 1) = 0 := by
        linear_combination (1 / 2 : ℝ) * ep + (1 / 2 : ℝ) * em - Real.cos (min ε 1 / 2) * e0
      rcases mul_eq_zero.1 h7 with h | h
      · exact h
      · exact absurd (by linarith) hcos
    have hv : -n 0 * Real.sin t0 + n 1 * Real.cos t0 = 0 := by
      have h8 : Real.sin (min ε 1 / 2) * (-n 0 * Real.sin t0 + n 1 * Real.cos t0) = 0 := by
        linear_combination (1 / 2 : ℝ) * ep - (1 / 2 : ℝ) * em
      rcases mul_eq_zero.1 h8 with h | h
      · exact absurd h hsin.ne'
      · exact h
    rw [hc0] at e0
    have hn0 : n 0 = 0 := by
      linear_combination Real.cos t0 * e0 - Real.sin t0 * hv - n 0 * hsc t0
    have hn1 : n 1 = 0 := by
      linear_combination Real.sin t0 * e0 + Real.cos t0 * hv - n 1 * hsc t0
    have hn2 : n 2 = 0 := by
      have h9 := (hu _ ht0).2
      rw [hc0] at h9
      have h10 : n 2 * b = 0 := by linarith
      rcases mul_eq_zero.1 h10 with h | h
      · exact h
      · exact absurd h hb
    funext i
    fin_cases i
    · exact hn0
    · exact hn1
    · exact hn2

end CE

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_12382.main) := by
  intro h
  have hR0 : IsRibbon 1 1 CE.gam (CE.rr 0 1) :=
    CE.ribbon 0 1 le_rfl one_pos one_ne_zero (by norm_num)
  have hR1 : IsRibbon 1 1 CE.gam (CE.rr (3 / 5) (4 / 5)) :=
    CE.ribbon (3 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hang : ∀ a b : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      rulingAngle (deriv CE.gam t) (CE.rr a b t) = Real.pi / 2 := by
    intro a b t _
    unfold rulingAngle
    rw [CE.dotTr]
    simp
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv CE.gam t ≠ 0 := by
    intro t _ h0
    rw [CE.dgam] at h0
    have h1 : -Real.sin t = 0 := congrFun h0 0
    have h2 : Real.cos t = 0 := congrFun h0 1
    have h3 := Real.sin_sq_add_cos_sq t
    rw [h2] at h3
    nlinarith
  have key := h 1 1 one_pos one_pos CE.gam (fun _ => Real.pi / 2) CE.cgam hd
    (fun t _ => ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩)
    (CE.rr 0 1) (CE.rr (3 / 5) (4 / 5)) hR0 hR1 (hang 0 1) (hang (3 / 5) (4 / 5))
  have hmem : parametrization CE.gam (CE.rr 0 1) (0, 1) ∈ surface 1 CE.gam (CE.rr 0 1) :=
    ⟨(0, 1), Set.mk_mem_prod ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, le_rfl⟩, rfl⟩
  rw [key] at hmem
  obtain ⟨⟨t, s⟩, ⟨_, hs⟩, hts⟩ := hmem
  have h2 := congrFun hts 2
  rw [CE.par2, CE.par2] at h2
  linarith [hs.2]
