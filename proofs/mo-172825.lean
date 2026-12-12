import OMAStatements.S_mo_172825
import Mathlib

namespace OMA.P_mo_172825
open Set Filter

lemma tail_mono {f d : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ≥ a, HasDerivAt f (d x) x)
    (hp : ∀ x ≥ a, 0 ≤ d x) : MonotoneOn f (Ici a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici a)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : a ≤ x := le_of_lt (by simpa only [interior_Ici, mem_Ioi] using hx)
    exact (hd x hx').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : a ≤ x := le_of_lt (by simpa only [interior_Ici, mem_Ioi] using hx)
    rw [(hd x hx').deriv]
    exact hp x hx'

lemma barrier {s sd : ℝ → ℝ} {a : ℝ} (ha : 1 ≤ s a)
    (hd : ∀ x ≥ a, HasDerivAt s (sd x) x)
    (hb : ∀ x ≥ a, s x = 1 → 0 < sd x) : ∀ x ≥ a, 1 ≤ s x := by
  intro x hx
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun t => -s t) (f' := fun t => -sd t) (a := a) (b := x)
    (B := fun _ => -1) (B' := fun _ => 0)
  have hc : ContinuousOn (fun t => -s t) (Icc a x) := by
    intro t ht
    exact ((hd t ht.1).neg.continuousAt).continuousWithinAt
  have hf : ∀ t ∈ Ico a x, HasDerivWithinAt (fun t => -s t) (-sd t) (Ici t) t := by
    intro t ht
    exact ((hd t ht.1).neg).hasDerivWithinAt
  have hh := h hc hf (by linarith) (fun t => hasDerivAt_const t (-1)) (by
    intro t ht he
    have he' : s t = 1 := by linarith
    have hp := hb t ht.1 he'
    linarith) ⟨hx, le_refl x⟩
  linarith

set_option maxHeartbeats 1000000 in
lemma scalar_blowup (h s sd z zd : ℝ → ℝ) (a C : ℝ) (hC : 0 ≤ C)
    (hh : ∀ t ≥ a, HasDerivAt h (s t) t)
    (hs : ∀ t ≥ a, HasDerivAt s (sd t) t)
    (hz : ∀ t ≥ a, HasDerivAt z (zd t) t)
    (h1 : ∀ t ≥ a, s t ^ 2 - C ≤ zd t)
    (h2 : ∀ t ≥ a, s t * z t - C ≤ sd t)
    (hgrowth : ∀ t ≥ a, t ^ 2 / 2 ≤ h t) : False := by
  let Q : ℝ → ℝ := fun t => z t - 2 * h t + (C+1)*t
  have hQ : MonotoneOn Q (Ici a) := by
    apply tail_mono (d := fun t => zd t - 2*s t + (C+1))
    · intro t ht
      have hder := ((hz t ht).fun_sub ((hasDerivAt_const t (2:ℝ)).fun_mul (hh t ht))).fun_add ((hasDerivAt_const t (C+1)).fun_mul (hasDerivAt_id t))
      simpa [Q] using hder
    · intro t ht
      have := h1 t ht
      have := sq_nonneg (s t - 1)
      nlinarith
  let T := max a (2*(C+1)+2*|Q a|+2*C+10)
  have hTa : a ≤ T := le_max_left _ _
  have hT : 2*(C+1)+2*|Q a|+2*C+10 ≤ T := le_max_right _ _
  have hTpos : 1 ≤ T := by have := abs_nonneg (Q a); linarith
  have htail : ∀ t ≥ T, 2*C+2 ≤ h t ∧ h t ≤ z t := by
    intro t ht
    have hta : a ≤ t := le_trans hTa ht
    have hq := hQ (show a ∈ Ici a from by simp) (show t ∈ Ici a from hta) hta
    have hq' : Q a ≤ Q t := hq
    have hgr := hgrowth t hta
    have hQa : -|Q a| ≤ Q a := neg_abs_le _
    have htpos : 1 ≤ t := le_trans hTpos ht
    have htbound : 2*(C+1)+2*|Q a|+2*C+10 ≤ t := le_trans hT ht
    have ht2 : 0 ≤ t * (t - (2*(C+1)+2*|Q a|+2*C+10)) := mul_nonneg (by linarith) (by linarith)
    change Q a ≤ z t - 2*h t + (C+1)*t at hq'
    have habsnonneg := abs_nonneg (Q a)
    constructor <;> nlinarith
  let B := max (T+1) (2*(|h T|+|T|+2)+4)
  have hBT : T+1 ≤ B := le_max_left _ _
  have hBbig : 2*(|h T|+|T|+2)+4 ≤ B := le_max_right _ _
  have hTB : T < B := by linarith
  have hBa : a ≤ B := le_trans hTa (le_of_lt hTB)
  have hBpos : 4 ≤ B := by have := abs_nonneg (h T); have := abs_nonneg T; linarith
  have hgB := hgrowth B hBa
  have hBd : 0 ≤ B*(B-4) := mul_nonneg (by linarith) (by linarith)
  have hslope : 1 < (h B - h T) / (B-T) := by
    apply (lt_div_iff₀ (by linarith : 0 < B-T)).2
    have := le_abs_self (h T)
    have := neg_abs_le T
    nlinarith
  have hc : ContinuousOn h (Icc T B) := by
    intro t ht
    exact (hh t (le_trans hTa ht.1)).continuousAt.continuousWithinAt
  obtain ⟨b, hb, hbeq⟩ := exists_hasDerivAt_eq_slope h s hTB hc (by
    intro t ht
    exact hh t (le_trans hTa (le_of_lt ht.1)))
  have hsb : 1 ≤ s b := by rw [hbeq]; linarith
  have hba : a ≤ b := le_trans hTa (le_of_lt hb.1)
  have hbs : ∀ t ≥ b, 1 ≤ s t := by
    apply barrier hsb
    · intro t ht
      exact hs t (le_trans hba ht)
    · intro t ht he
      have htT : T ≤ t := le_trans (le_of_lt hb.1) ht
      have hzbound := (htail t htT).2
      have hhbound := (htail t htT).1
      have hsd := h2 t (le_trans hba ht)
      rw [he] at hsd
      nlinarith
  let Q2 : ℝ → ℝ := fun t => s t - (h t)^2/4
  have hQ2 : MonotoneOn Q2 (Ici b) := by
    apply tail_mono (d := fun t => sd t - (h t * s t)/2)
    · intro t ht
      have hta : a ≤ t := le_trans hba ht
      have hder := (hs t hta).fun_sub (((hh t hta).fun_pow 2).fun_div (hasDerivAt_const t (4:ℝ)) (by norm_num))
      change HasDerivAt (fun i => s i - (h i)^2/4) _ t
      convert hder using 1
      all_goals try rfl
      all_goals norm_num <;> ring
    · intro t ht
      have hta : a ≤ t := le_trans hba ht
      have htT : T ≤ t := le_trans (le_of_lt hb.1) ht
      have hhpos := (htail t htT).1
      have hzpos := (htail t htT).2
      have hspos := hbs t ht
      have hsd := h2 t hta
      have hp : 0 ≤ s t * (z t - h t) := mul_nonneg (by linarith) (by linarith)
      have hp2 : 0 ≤ (s t - 1) * (h t - 2*C) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  let R := max b (8*(|Q2 b|+1)+4)
  have hRb : b ≤ R := le_max_left _ _
  have hRbig : 8*(|Q2 b|+1)+4 ≤ R := le_max_right _ _
  have hRt : T ≤ R := le_trans (le_of_lt hb.1) hRb
  have hRpos : 1 ≤ R := by have := abs_nonneg (Q2 b); linarith
  have hquad : ∀ t ≥ R, (h t)^2 / 8 ≤ s t := by
    intro t ht
    have htb : b ≤ t := le_trans hRb ht
    have hta : a ≤ t := le_trans hba htb
    have htpos : 1 ≤ t := le_trans hRpos ht
    have htbig : 8*(|Q2 b|+1)+4 ≤ t := le_trans hRbig ht
    have hg := hgrowth t hta
    have hqp := hQ2 (show b ∈ Ici b from by simp) (show t ∈ Ici b from htb) htb
    have habs := neg_abs_le (Q2 b)
    have ht2 : 0 ≤ t*(t-1) := mul_nonneg (by linarith) (by linarith)
    have hhpos : 0 ≤ h t := by nlinarith
    have hlarge : 8*|Q2 b| ≤ (h t)^2 := by
      have hqt : 0 ≤ (h t - t/2)*(h t + t/2) := mul_nonneg (by nlinarith) (by nlinarith)
      nlinarith
    change Q2 b ≤ s t - (h t)^2/4 at hqp
    nlinarith
  let J : ℝ → ℝ := fun t => -(1 / h t + t/8)
  have hJ : MonotoneOn J (Ici R) := by
    apply tail_mono (d := fun t => s t/(h t)^2 - 1/8)
    · intro t ht
      have hta : a ≤ t := le_trans hba (le_trans hRb ht)
      have hp : h t ≠ 0 := by have := (htail t (le_trans hRt ht)).1; linarith
      have hder := (((hasDerivAt_const t 1).fun_div (hh t hta) hp).fun_add ((hasDerivAt_id t).fun_div (hasDerivAt_const t (8:ℝ)) (by norm_num))).fun_neg
      change HasDerivAt (fun i => -(1 / h i + i/8)) _ t
      convert hder using 1
      all_goals try rfl
      all_goals norm_num <;> ring
    · intro t ht
      have hta : a ≤ t := le_trans hba (le_trans hRb ht)
      have hp : 0 < h t := by have := (htail t (le_trans hRt ht)).1; linarith
      have hsquared : 0 < (h t)^2 := sq_pos_of_pos hp
      have hq := hquad t ht
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hsquared).2
      linarith
  let U := R + 16 / h R + 1
  have hpR : 0 < h R := by have := (htail R hRt).1; linarith
  have hRU : R ≤ U := by
    have hpos : 0 ≤ 16 / h R := by positivity
    dsimp [U]
    linarith
  have hUpos : 0 < h U := by have := (htail U (le_trans hRt hRU)).1; linarith
  have hj := hJ (show R ∈ Ici R from by simp) (show U ∈ Ici R from hRU) hRU
  change -(1 / h R + R/8) ≤ -(1 / h U + U/8) at hj
  have hpos : 0 < 1 / h U := one_div_pos.mpr hUpos
  have hposR : 0 < 1 / h R := one_div_pos.mpr hpR
  dsimp [U] at hj hpos
  have h16 : 16 / h R = 16 * (1 / h R) := by ring
  rw [h16] at hj hpos
  linarith

open Asymptotics
lemma gaussian_growth (u : ℝ → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (hO : u =O[atTop] (fun t : ℝ => Real.exp (-(t ^ (2+ε)))))
    (hne : ∀ᶠ t in atTop, u t ≠ 0) :
    ∃ a : ℝ, ∀ t ≥ a, t ^ 2 / 2 ≤ -Real.log (u t) := by
  obtain ⟨M, hM⟩ := hO.bound
  let A := max M 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hMA : M ≤ A := le_max_left _ _
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hM.and hne)
  let a := max R (2*|Real.log A|+2)
  refine ⟨a, ?_⟩
  intro t ht
  have hta : R ≤ t := le_trans (le_max_left _ _) ht
  have htbig : 2*|Real.log A|+2 ≤ t := le_trans (le_max_right _ _) ht
  have htp : 1 ≤ t := by have := abs_nonneg (Real.log A); linarith
  have hb := (hR t hta).1
  have hun := (hR t hta).2
  have hexp : 0 < Real.exp (-(t ^ (2+ε))) := Real.exp_pos _
  have hbound : |u t| ≤ A * Real.exp (-(t ^ (2+ε))) := by
    have : ‖u t‖ ≤ M * ‖Real.exp (-(t ^ (2+ε)))‖ := hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hexp] at this
    exact le_trans this (mul_le_mul_of_nonneg_right hMA (le_of_lt hexp))
  have hl := Real.log_le_log (abs_pos.mpr hun) hbound
  rw [Real.log_mul (ne_of_gt hA) (ne_of_gt hexp), Real.log_exp, Real.log_abs] at hl
  have hpow := Real.rpow_le_rpow_of_exponent_le htp (show (2:ℝ) ≤ 2+ε by linarith)
  rw [Real.rpow_two] at hpow
  have hsq : 0 ≤ t * (t - (2*|Real.log A|+2)) := mul_nonneg (by linarith) (by linarith)
  have habs := le_abs_self (Real.log A)
  have habsnonneg := abs_nonneg (Real.log A)
  nlinarith

set_option maxHeartbeats 1000000 in
lemma original_impossible (u w : ℝ → ℝ) (ε C R : ℝ) (he : 0 ≤ ε)
    (hu : ∀ t > R, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t)
    (hw : ∀ t > R, DifferentiableAt ℝ w t ∧ DifferentiableAt ℝ (deriv w) t)
    (hne : ∀ t > R, u t ≠ 0)
    (hi1 : ∀ t > R, - (deriv (deriv u) t) / u t + deriv (deriv w) t ≥ -C)
    (hi2 : ∀ t > R, - (deriv (deriv u) t) / u t + (deriv u t / u t) * deriv w t ≥ -C)
    (hO : u =O[atTop] (fun t : ℝ => Real.exp (-(t ^ (2+ε))))) : False := by
  have hne' : ∀ᶠ t in atTop, u t ≠ 0 := by
    filter_upwards [eventually_gt_atTop R] with t ht
    exact hne t ht
  obtain ⟨G, hG⟩ := gaussian_growth u ε he hO hne'
  let a := max G (R+1)
  let C' := max C 0
  have haG : G ≤ a := le_max_left _ _
  have haR : R+1 ≤ a := le_max_right _ _
  have hC : 0 ≤ C' := le_max_right _ _
  have hCC : C ≤ C' := le_max_left _ _
  let h : ℝ → ℝ := fun t => -Real.log (u t)
  let s : ℝ → ℝ := fun t => -(deriv u t / u t)
  let sd : ℝ → ℝ := fun t => -((deriv (deriv u) t * u t - deriv u t * deriv u t) / (u t)^2)
  let z : ℝ → ℝ := fun t => deriv w t + s t
  let zd : ℝ → ℝ := fun t => deriv (deriv w) t + sd t
  have hdata : ∀ t ≥ a,
      HasDerivAt h (s t) t ∧ HasDerivAt s (sd t) t ∧ HasDerivAt z (zd t) t := by
    intro t ht
    have htR : R < t := by linarith
    have hnu : u t ≠ 0 := hne t htR
    have hu1 : HasDerivAt u (deriv u t) t := (hu t htR).1.hasDerivAt
    have hw2 : HasDerivAt (deriv w) (deriv (deriv w) t) t := (hw t htR).2.hasDerivAt
    have hu2 : HasDerivAt (deriv u) (deriv (deriv u) t) t := (hu t htR).2.hasDerivAt
    have hs : HasDerivAt s (sd t) t := by
      exact (hu2.fun_div hu1 hnu).fun_neg
    refine ⟨?_, hs, ?_⟩
    · exact (hu1.log hnu).fun_neg
    · exact hw2.fun_add hs
  apply scalar_blowup h s sd z zd a C' hC
  · intro t ht; exact (hdata t ht).1
  · intro t ht; exact (hdata t ht).2.1
  · intro t ht; exact (hdata t ht).2.2
  · intro t ht
    have htR : R < t := by linarith
    have hnu := hne t htR
    have eqs : sd t = -(deriv (deriv u) t / u t) + (s t)^2 := by
      dsimp [sd, s]
      field_simp
      ring
    have hineq := hi1 t htR
    simp only [neg_div] at hineq
    change (s t)^2 - C' ≤ deriv (deriv w) t + sd t
    rw [eqs]
    linarith
  · intro t ht
    have htR : R < t := by linarith
    have hnu := hne t htR
    have eqs : sd t = -(deriv (deriv u) t / u t) + (s t)^2 := by
      dsimp [sd, s]
      field_simp
      ring
    have hineq := hi2 t htR
    simp only [neg_div] at hineq
    change s t * (deriv w t + s t) - C' ≤ sd t
    rw [eqs]
    have heq : deriv u t / u t = -s t := by dsimp [s]; ring
    rw [heq] at hineq
    nlinarith
  · intro t ht
    exact hG t (le_trans haG ht)

end OMA.P_mo_172825

theorem OMA.solution : type_of% @OMA.S_mo_172825.main := by
  intro ε δ hε hδ h
  obtain ⟨u, w, C, R, hu, hw, hn, h1, h2, hO, hg⟩ := h
  exact OMA.P_mo_172825.original_impossible u w ε C R (le_of_lt hε) hu hw hn h1 h2 hO
