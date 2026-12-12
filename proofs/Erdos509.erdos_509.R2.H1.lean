import OMAReductions.R_Erdos509_erdos_509_R2
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

-- Step Erdos509.erdos_509.R2.H1: hypothesis H1 of reduction Erdos509.erdos_509.R2
-- Credit: @Qwert-ly

/-!
# Quartic Lemniscate Disc Covers

Proves `OMA.R_Erdos509_erdos_509_R2.H1`: every monic quartic complex polynomial lemniscate
`{z : ℂ | ‖f.eval z‖ ≤ 1}` admits a cover by closed discs of total radius at most `2`.
-/

noncomputable section

namespace QuarticErdos509

open Polynomial Complex
open OMA.R_Erdos509_erdos_509_R2 (finite_cover)

lemma lt_of_lt_of_eq' {x y z : ℝ} (h : x < y) (heq : y = z) : x < z := heq ▸ h

lemma affine1_pos {a1 b1 L U t : ℝ} (hL : 0 < a1 * L + b1) (hU : 0 < a1 * U + b1)
    (htL : L ≤ t) (htU : t ≤ U) : 0 < a1 * t + b1 := by
  rcases eq_or_lt_of_le (htL.trans htU) with hLU | hLU
  · have ht : t = L := by linarith only [htL, htU, hLU]
    rw [ht]; exact hL
  · set θ1 := (U - t) / (U - L)
    set θ2 := (t - L) / (U - L)
    have hθ1 : 0 ≤ θ1 := div_nonneg (by linarith only [htU]) (by linarith only [hLU])
    have hθ2 : 0 ≤ θ2 := div_nonneg (by linarith only [htL]) (by linarith only [hLU])
    have hne : U - L ≠ 0 := by linarith only [hLU]
    have heq : a1 * t + b1 = θ1 * (a1 * L + b1) + θ2 * (a1 * U + b1) := by
      dsimp [θ1, θ2]; field_simp [hne]; ring
    have hsum : θ1 + θ2 = 1 := by
      dsimp [θ1, θ2]; field_simp [hne]; ring
    rw [heq]
    rcases eq_or_lt_of_le hθ1 with h0 | h0
    · have h2_eq : θ2 = 1 := by linarith only [h0, hsum]
      rw [← h0, h2_eq]; linarith only [hU]
    · have hp1 := mul_pos h0 hL
      have hp2 := mul_nonneg hθ2 hU.le
      linarith only [hp1, hp2]

lemma log_affine_concave {a1 b1 L U t : ℝ} (hLU : L < U)
    (hL : 0 < a1 * L + b1) (hU : 0 < a1 * U + b1) (htL : L ≤ t) (htU : t ≤ U) :
    ((U - t) / (U - L)) * Real.log (a1 * L + b1) + ((t - L) / (U - L)) * Real.log (a1 * U + b1) ≤
      Real.log (a1 * t + b1) := by
  set θ1 := (U - t) / (U - L)
  set θ2 := (t - L) / (U - L)
  have hne : U - L ≠ 0 := by linarith only [hLU]
  have hθ1 : 0 ≤ θ1 := div_nonneg (by linarith only [htU]) (by linarith only [hLU])
  have hθ2 : 0 ≤ θ2 := div_nonneg (by linarith only [htL]) (by linarith only [hLU])
  have hsum : θ1 + θ2 = 1 := by dsimp [θ1, θ2]; field_simp [hne]; ring
  have hcomb : θ1 * (a1 * L + b1) + θ2 * (a1 * U + b1) = a1 * t + b1 := by
    dsimp [θ1, θ2]; field_simp [hne]; ring
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hL) (Set.mem_Ioi.mpr hU) hθ1 hθ2 hsum
  simp only [smul_eq_mul] at hc
  rwa [hcomb] at hc

lemma affine4_ge_min
    {a1 b1 a2 b2 a3 b3 a4 b4 L U t : ℝ}
    (htL : L ≤ t) (htU : t ≤ U)
    (h1L : 0 < a1 * L + b1) (h2L : 0 < a2 * L + b2) (h3L : 0 < a3 * L + b3) (h4L : 0 < a4 * L + b4)
    (h1U : 0 < a1 * U + b1) (h2U : 0 < a2 * U + b2) (h3U : 0 < a3 * U + b3) (h4U : 0 < a4 * U + b4) :
    min ((a1 * L + b1) * (a2 * L + b2) * (a3 * L + b3) * (a4 * L + b4))
        ((a1 * U + b1) * (a2 * U + b2) * (a3 * U + b3) * (a4 * U + b4)) ≤
      (a1 * t + b1) * (a2 * t + b2) * (a3 * t + b3) * (a4 * t + b4) := by
  rcases eq_or_lt_of_le (htL.trans htU) with hLU | hLU
  · have ht : t = L := by linarith only [htL, htU, hLU]
    rw [ht]; exact min_le_left _ _
  · have h1t := affine1_pos h1L h1U htL htU
    have h2t := affine1_pos h2L h2U htL htU
    have h3t := affine1_pos h3L h3U htL htU
    have h4t := affine1_pos h4L h4U htL htU
    have c1 := log_affine_concave hLU h1L h1U htL htU
    have c2 := log_affine_concave hLU h2L h2U htL htU
    have c3 := log_affine_concave hLU h3L h3U htL htU
    have c4 := log_affine_concave hLU h4L h4U htL htU
    set PL := (a1 * L + b1) * (a2 * L + b2) * (a3 * L + b3) * (a4 * L + b4)
    set PU := (a1 * U + b1) * (a2 * U + b2) * (a3 * U + b3) * (a4 * U + b4)
    set Pt := (a1 * t + b1) * (a2 * t + b2) * (a3 * t + b3) * (a4 * t + b4)
    have hPL : 0 < PL := by positivity
    have hPU : 0 < PU := by positivity
    have hPt : 0 < Pt := by positivity
    have hlogL : Real.log PL = Real.log (a1 * L + b1) + Real.log (a2 * L + b2) + Real.log (a3 * L + b3) + Real.log (a4 * L + b4) := by
      dsimp [PL]
      rw [Real.log_mul (by positivity) h4L.ne', Real.log_mul (by positivity) h3L.ne', Real.log_mul h1L.ne' h2L.ne']
    have hlogU : Real.log PU = Real.log (a1 * U + b1) + Real.log (a2 * U + b2) + Real.log (a3 * U + b3) + Real.log (a4 * U + b4) := by
      dsimp [PU]
      rw [Real.log_mul (by positivity) h4U.ne', Real.log_mul (by positivity) h3U.ne', Real.log_mul h1U.ne' h2U.ne']
    have hlogt : Real.log Pt = Real.log (a1 * t + b1) + Real.log (a2 * t + b2) + Real.log (a3 * t + b3) + Real.log (a4 * t + b4) := by
      dsimp [Pt]
      rw [Real.log_mul (by positivity) h4t.ne', Real.log_mul (by positivity) h3t.ne', Real.log_mul h1t.ne' h2t.ne']
    have hθ1 : 0 ≤ (U - t) / (U - L) := div_nonneg (by linarith only [htU]) (by linarith only [hLU])
    have hθ2 : 0 ≤ (t - L) / (U - L) := div_nonneg (by linarith only [htL]) (by linarith only [hLU])
    have hsum : ((U - t) / (U - L)) + ((t - L) / (U - L)) = 1 := by
      have hne : U - L ≠ 0 := by linarith only [hLU]
      field_simp [hne]; ring
    have hcomb_eq : ((U - t) / (U - L)) * Real.log PL + ((t - L) / (U - L)) * Real.log PU =
        (((U - t) / (U - L)) * Real.log (a1 * L + b1) + ((t - L) / (U - L)) * Real.log (a1 * U + b1)) +
        (((U - t) / (U - L)) * Real.log (a2 * L + b2) + ((t - L) / (U - L)) * Real.log (a2 * U + b2)) +
        (((U - t) / (U - L)) * Real.log (a3 * L + b3) + ((t - L) / (U - L)) * Real.log (a3 * U + b3)) +
        (((U - t) / (U - L)) * Real.log (a4 * L + b4) + ((t - L) / (U - L)) * Real.log (a4 * U + b4)) := by
      rw [hlogL, hlogU]; ring
    have hcomb_log : ((U - t) / (U - L)) * Real.log PL + ((t - L) / (U - L)) * Real.log PU ≤ Real.log Pt := by
      rw [hcomb_eq, hlogt]
      linarith only [c1, c2, c3, c4]
    rcases le_total PL PU with hle | hle
    · have hl : Real.log PL ≤ Real.log PU := Real.log_le_log hPL hle
      have h1 : Real.log PL = ((U - t) / (U - L)) * Real.log PL + ((t - L) / (U - L)) * Real.log PL := by
        linear_combination -Real.log PL * hsum
      have h2 := mul_le_mul_of_nonneg_left hl hθ2
      have hlog : Real.log PL ≤ Real.log Pt := by linarith only [h1, h2, hcomb_log]
      rw [min_eq_left hle]
      exact (Real.log_le_log_iff hPL hPt).mp hlog
    · have hl : Real.log PU ≤ Real.log PL := Real.log_le_log hPU hle
      have h1 : Real.log PU = ((U - t) / (U - L)) * Real.log PU + ((t - L) / (U - L)) * Real.log PU := by
        linear_combination -Real.log PU * hsum
      have h2 := mul_le_mul_of_nonneg_left hl hθ1
      have hlog : Real.log PU ≤ Real.log Pt := by linarith only [h1, h2, hcomb_log]
      rw [min_eq_right hle]
      exact (Real.log_le_log_iff hPU hPt).mp hlog

lemma adjacent_breakpoints (bps : List ℝ) {A B u : ℝ}
    (hA : A ∈ bps) (hB : B ∈ bps) (hAu : A ≤ u) (huB : u ≤ B) :
    ∃ a ∈ bps, ∃ b ∈ bps, A ≤ a ∧ a ≤ u ∧ u ≤ b ∧ b ≤ B ∧ ∀ p ∈ bps, p ≤ a ∨ b ≤ p := by
  classical
  let F : Finset ℝ := bps.toFinset
  let Fle : Finset ℝ := F.filter (fun p => p ≤ u)
  let Fge : Finset ℝ := F.filter (fun p => u ≤ p)
  have hAne : Fle.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hA, hAu⟩⟩
  have hBne : Fge.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hB, huB⟩⟩
  let a := Fle.max' hAne
  let b := Fge.min' hBne
  have ha_mem := Finset.mem_filter.mp (Finset.max'_mem Fle hAne)
  have hb_mem := Finset.mem_filter.mp (Finset.min'_mem Fge hBne)
  refine ⟨a, List.mem_toFinset.mp ha_mem.1, b, List.mem_toFinset.mp hb_mem.1, ?_, ha_mem.2, hb_mem.2, ?_, ?_⟩
  · exact Finset.le_max' Fle A (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hA, hAu⟩)
  · exact Finset.min'_le Fge B (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hB, huB⟩)
  · intro p hp
    rcases le_total p u with hpu | hup
    · left; exact Finset.le_max' Fle p (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hpu⟩)
    · right; exact Finset.min'_le Fge p (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hup⟩)

/- ## Pair and Triple Lower Bounds -/

lemma pair_est (a b w : ℂ) {d : ℝ} (hd : ‖a - b‖ / 2 ≤ d) :
    ‖w - (a + b) / 2‖ ^ 2 - d ^ 2 ≤ ‖w - a‖ * ‖w - b‖ := by
  have he : (w - (a + b) / 2) ^ 2 - ((a - b) / 2) ^ 2 = (w - a) * (w - b) := by ring
  have hh : ‖(a - b) / 2‖ ≤ d := by
    rw [norm_div, Complex.norm_ofNat]
    exact hd
  have hh2 : ‖(a - b) / 2‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
  calc
    ‖w - (a + b) / 2‖ ^ 2 - d ^ 2 ≤ ‖(w - (a + b) / 2) ^ 2‖ - ‖((a - b) / 2) ^ 2‖ := by
      rw [norm_pow, norm_pow]; linarith only [hh2]
    _ ≤ ‖(w - (a + b) / 2) ^ 2 - ((a - b) / 2) ^ 2‖ := norm_sub_norm_le _ _
    _ = ‖w - a‖ * ‖w - b‖ := by rw [he, norm_mul]

lemma triple_real {u ρ x y z : ℝ} (hρ0 : 0 ≤ ρ) (hu : ρ ≤ u)
    (hx : |x| ≤ ρ) (hy : |y| ≤ ρ) (hz : |z| ≤ ρ) (hs : x + y + z = 0) :
    u * (u ^ 2 - ρ ^ 2) ≤ (u - x) * (u - y) * (u - z) := by
  have hpair (p q t : ℝ) (ht : |t| ≤ ρ) (hsum : p + q + t = 0) (hpq : 0 ≤ p * q) :
      u * (u ^ 2 - ρ ^ 2) ≤ (u - p) * (u - q) * (u - t) := by
    have htu := (le_abs_self t).trans (ht.trans hu)
    have hut : 0 ≤ u - t := by linarith only [htu]
    have ht2 : t ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hu0 : 0 ≤ u := hρ0.trans hu
    have he : (u - p) * (u - q) = u * (u + t) + p * q := by
      have hpq_eq : p + q = -t := by linarith only [hsum]
      linear_combination -u * hpq_eq
    calc
      u * (u ^ 2 - ρ ^ 2) ≤ u * (u ^ 2 - t ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [ht2]) hu0
      _ = (u * (u + t)) * (u - t) := by ring
      _ ≤ (u - p) * (u - q) * (u - t) :=
        mul_le_mul_of_nonneg_right (by rw [he]; linarith only [hpq]) hut
  by_cases hxy : 0 ≤ x * y
  · exact hpair x y z hz hs hxy
  by_cases hxz : 0 ≤ x * z
  · simpa only [mul_right_comm] using hpair x z y hy (by linarith only [hs]) hxz
  have hyz : 0 ≤ y * z := by
    rcases le_or_gt 0 x with hx0 | hx0
    · have hy0 : y ≤ 0 := le_of_not_gt fun hy0 => hxy (mul_nonneg hx0 hy0.le)
      have hz0 : z ≤ 0 := le_of_not_gt fun hz0 => hxz (mul_nonneg hx0 hz0.le)
      exact mul_nonneg_of_nonpos_of_nonpos hy0 hz0
    · have hy0 : 0 ≤ y := le_of_not_gt fun hy0 => hxy (mul_nonneg_of_nonpos_of_nonpos hx0.le hy0.le)
      have hz0 : 0 ≤ z := le_of_not_gt fun hz0 => hxz (mul_nonneg_of_nonpos_of_nonpos hx0.le hz0.le)
      exact mul_nonneg hy0 hz0
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hpair y z x hx (by linarith only [hs]) hyz

lemma triple_est (x y z w : ℂ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hx : ‖x - (x + y + z) / 3‖ ≤ ρ)
    (hy : ‖y - (x + y + z) / 3‖ ≤ ρ)
    (hz : ‖z - (x + y + z) / 3‖ ≤ ρ)
    (hu : ρ < ‖w - (x + y + z) / 3‖) :
    ‖w - (x + y + z) / 3‖ * (‖w - (x + y + z) / 3‖ ^ 2 - ρ ^ 2) ≤
      ‖w - x‖ * ‖w - y‖ * ‖w - z‖ := by
  set g : ℂ := (x + y + z) / 3
  set u : ℝ := ‖w - g‖
  have hup : 0 < u := hρ0.trans_lt hu
  let v : ℂ := (w - g) / (u : ℂ)
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖(w - g) / (u : ℂ)‖ by rfl, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hup.le, ← show u = ‖w - g‖ by rfl, div_self hup.ne']
  have hv0 : v ≠ 0 := by
    intro hv0; rw [hv0, norm_zero] at hv; norm_num at hv
  have hwg : w - g = (u : ℂ) * v := by
    dsimp [v]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hup.ne')).symm
  let pr (p : ℂ) := ((p - g) / v).re
  have hpr (p : ℂ) : |pr p| ≤ ‖p - g‖ := calc
    |pr p| ≤ ‖(p - g) / v‖ := Complex.abs_re_le_norm _
    _ = ‖p - g‖ := by rw [norm_div, hv, div_one]
  have hpoint (p : ℂ) : u - pr p ≤ ‖w - p‖ := by
    have he : w - p = v * ((u : ℂ) - (p - g) / v) := by
      rw [mul_sub, mul_comm v (u : ℂ), ← hwg, mul_div_cancel₀ _ hv0]; ring
    rw [he, norm_mul, hv, one_mul]
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm ((u : ℂ) - (p - g) / v)
  have hsum : pr x + pr y + pr z = 0 := by
    have he : (x - g) / v + (y - g) / v + (z - g) / v = 0 := by
      rw [← add_div, ← add_div]
      have hzero : (x - g) + (y - g) + (z - g) = 0 := by dsimp [g]; ring
      rw [hzero, zero_div]
    simpa only [Complex.add_re, Complex.zero_re] using congrArg Complex.re he
  have hxn := (hpr x).trans hx
  have hyn := (hpr y).trans hy
  have hzn := (hpr z).trans hz
  have htr := triple_real hρ0 hu.le hxn hyn hzn hsum
  refine htr.trans ?_
  have hnx : 0 ≤ u - pr x := by linarith only [le_abs_self (pr x), hxn, hu]
  have hny : 0 ≤ u - pr y := by linarith only [le_abs_self (pr y), hyn, hu]
  have hnz : 0 ≤ u - pr z := by linarith only [le_abs_self (pr z), hzn, hu]
  exact mul_le_mul (mul_le_mul (hpoint x) (hpoint y) hny (norm_nonneg _))
    (hpoint z) hnz (by positivity)

/- ## Family 1: Single Centroid Disc `B(g, 2)` -/

lemma quartic_ordered_real {y0 y1 y2 y3 wM wS : ℝ}
    (hwM0 : 0 ≤ wM) (hwM2 : wM < 2) (hwS0 : 0 ≤ wS)
    (hy0 : -wM ≤ y0) (h01 : y0 ≤ y1) (h12 : y1 ≤ y2) (h23 : y2 ≤ y3) (hy3 : y3 ≤ wM)
    (hsum : y0 + y1 + y2 + y3 = 0)
    (hsq : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ wS ^ 2)
    (hu2 : max 0 (min (2 * wM) wS - wM) < 2)
    (hc1 : 1 < 4 * (4 - wM ^ 2))
    (hc2 : 1 < (4 - wM ^ 2) * (4 - (max 0 (min (2 * wM) wS - wM)) ^ 2)) :
    1 < (2 - y0) * (2 - y1) * (2 - y2) * (2 - y3) := by
  by_cases hy20 : y2 ≤ 0
  · have hy10 : y1 ≤ 0 := h12.trans hy20
    have hy00 : y0 ≤ 0 := h01.trans hy10
    have hy30 : 0 ≤ y3 := by linarith only [hy00, hy10, hy20, hsum]
    have h3fac : 4 * (2 + y3) ≤ (2 - y0) * (2 - y1) * (2 - y2) := by
      have hp1 : 0 ≤ y0 * y1 := mul_nonneg_of_nonpos_of_nonpos hy00 hy10
      have hp2 : 0 ≤ y0 * y2 := mul_nonneg_of_nonpos_of_nonpos hy00 hy20
      have hp3 : 0 ≤ y1 * y2 := mul_nonneg_of_nonpos_of_nonpos hy10 hy20
      have hp4 : 0 ≤ -(y0 * y1 * y2) := by
        have := mul_nonpos_of_nonneg_of_nonpos hp1 hy20; linarith only [this]
      nlinarith only [hsum, hp1, hp2, hp3, hp4]
    have hy3_pos : 0 ≤ 2 - y3 := by linarith only [hy3, hwM2]
    have hy3_sq : y3 ^ 2 ≤ wM ^ 2 := pow_le_pow_left₀ hy30 hy3 2
    have hstep := mul_le_mul_of_nonneg_right h3fac hy3_pos
    nlinarith only [hc1, hy3_sq, hstep]
  · by_cases hy10 : 0 ≤ y1
    · have hy20' : 0 ≤ y2 := hy10.trans h12
      have hy30 : 0 ≤ y3 := hy20'.trans h23
      have hy00 : y0 ≤ 0 := by linarith only [hy10, hy20', hy30, hsum]
      have h3fac : 4 * (2 + y0) ≤ (2 - y1) * (2 - y2) * (2 - y3) := by
        have hp1 : 0 ≤ y1 * y2 * (2 - y3) := by
          apply mul_nonneg (mul_nonneg hy10 hy20') (by linarith only [hy3, hwM2])
        have hp2 : 0 ≤ y1 * y3 := mul_nonneg hy10 hy30
        have hp3 : 0 ≤ y2 * y3 := mul_nonneg hy20' hy30
        nlinarith only [hsum, hp1, hp2, hp3]
      have hy0_pos : 0 ≤ 2 - y0 := by linarith only [hy00]
      have hy0_sq : y0 ^ 2 ≤ wM ^ 2 := by nlinarith only [hy0, hy00]
      have hstep := mul_le_mul_of_nonneg_left h3fac hy0_pos
      nlinarith only [hc1, hy0_sq, hstep]
    · have hy20' : 0 < y2 := lt_of_not_ge hy20
      have hy10' : y1 < 0 := lt_of_not_ge hy10
      have hy00 : y0 ≤ 0 := h01.trans hy10'.le
      have hy30 : 0 ≤ y3 := hy20'.le.trans h23
      set S := y2 + y3
      have hS0 : 0 ≤ S := by dsimp [S]; linarith only [hy20', hy30]
      have hS_neg : y0 + y1 = -S := by dsimp [S]; linarith only [hsum]
      rcases le_or_gt S wM with hSwM | hSwM
      · have hf1 : 2 * (2 + S) ≤ (2 - y0) * (2 - y1) := by
          have hp : 0 ≤ y0 * y1 := mul_nonneg_of_nonpos_of_nonpos hy00 hy10'.le
          nlinarith only [hS_neg, hp]
        have hf2 : 2 * (2 - S) ≤ (2 - y2) * (2 - y3) := by
          have hp : 0 ≤ y2 * y3 := mul_nonneg hy20'.le hy30
          have hs2 : y2 + y3 = S := rfl
          nlinarith only [hs2, hp]
        have hp1 : 0 ≤ 2 * (2 - S) := by linarith only [hSwM, hwM2]
        have hp2 : 0 ≤ (2 - y0) * (2 - y1) := by linarith only [hf1, hS0]
        have hmul := mul_le_mul hf1 hf2 hp1 hp2
        have hS2 : S ^ 2 ≤ wM ^ 2 := pow_le_pow_left₀ hS0 hSwM 2
        have hassoc : (2 - y0) * (2 - y1) * ((2 - y2) * (2 - y3)) =
            (2 - y0) * (2 - y1) * (2 - y2) * (2 - y3) := by ring
        rw [hassoc] at hmul
        nlinarith only [hc1, hS2, hmul]
      · set u := S - wM
        have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hSwM]
        have hS_2wM : S ≤ 2 * wM := by dsimp [S]; linarith only [h23, hy3]
        have h4S2 : 4 * S ^ 2 ≤ 4 * wS ^ 2 := by
          have hsum4 : -y0 - y1 + y2 + y3 = 2 * S := by dsimp [S]; linarith only [hS_neg]
          have hcs : 4 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) - (2 * S) ^ 2 =
              (-y0 - (-y1)) ^ 2 + (-y0 - y2) ^ 2 + (-y0 - y3) ^ 2 +
              (-y1 - y2) ^ 2 + (-y1 - y3) ^ 2 + (y2 - y3) ^ 2 := by
            rw [← hsum4]; ring
          have hnn : 0 ≤ (-y0 - (-y1)) ^ 2 + (-y0 - y2) ^ 2 + (-y0 - y3) ^ 2 +
              (-y1 - y2) ^ 2 + (-y1 - y3) ^ 2 + (y2 - y3) ^ 2 := by positivity
          linarith only [hsq, hcs, hnn]
        have hS_wS : S ≤ wS := by nlinarith only [h4S2, hS0, hwS0]
        set u_ub := max 0 (min (2 * wM) wS - wM)
        have hu_le : u ≤ u_ub := by
          have hmin : S ≤ min (2 * wM) wS := le_min hS_2wM hS_wS
          have hsub : u ≤ min (2 * wM) wS - wM := by dsimp [u]; linarith only [hmin]
          exact hsub.trans (le_max_right 0 _)
        have hu_lt2 : u < 2 := hu_le.trans_lt hu2
        have hf1 : (2 + wM) * (2 + u) ≤ (2 - y0) * (2 - y1) := by
          have hy1_wM : -wM ≤ y1 := hy0.trans h01
          have hp : 0 ≤ (wM + y0) * (wM + y1) := mul_nonneg (by linarith only [hy0]) (by linarith only [hy1_wM])
          have hy0_eq : y0 = -y1 - wM - u := by dsimp [u]; linarith only [hS_neg]
          have hid : (2 - y0) * (2 - y1) - (2 + wM) * (2 + u) = (wM + y0) * (wM + y1) := by
            rw [hy0_eq]; ring
          linarith only [hp, hid]
        have hf2 : (2 - wM) * (2 - u) ≤ (2 - y2) * (2 - y3) := by
          have hy2_wM : y2 ≤ wM := h23.trans hy3
          have hp : 0 ≤ (wM - y2) * (wM - y3) := mul_nonneg (by linarith only [hy2_wM]) (by linarith only [hy3])
          have hy2_eq : y2 = -y3 + wM + u := by dsimp [u, S]; ring
          have hid : (2 - y2) * (2 - y3) - (2 - wM) * (2 - u) = (wM - y2) * (wM - y3) := by
            rw [hy2_eq]; ring
          linarith only [hp, hid]
        have hp1 : 0 ≤ (2 - wM) * (2 - u) := mul_nonneg (by linarith only [hwM2]) (by linarith only [hu_lt2])
        have hp2 : 0 ≤ (2 - y0) * (2 - y1) := by
          have : 0 ≤ (2 + wM) * (2 + u) := mul_nonneg (by linarith only [hwM0]) (by linarith only [hu0])
          linarith only [hf1, this]
        have hmul := mul_le_mul hf1 hf2 hp1 hp2
        have hassoc : (2 - y0) * (2 - y1) * ((2 - y2) * (2 - y3)) =
            (2 - y0) * (2 - y1) * (2 - y2) * (2 - y3) := by ring
        rw [hassoc] at hmul
        have hprod_eq : (2 + wM) * (2 + u) * ((2 - wM) * (2 - u)) = (4 - wM ^ 2) * (4 - u ^ 2) := by ring
        rw [hprod_eq] at hmul
        have hu_sq : u ^ 2 ≤ u_ub ^ 2 := pow_le_pow_left₀ hu0 hu_le 2
        have hwM_pos : 0 ≤ 4 - wM ^ 2 := by nlinarith only [hwM0, hwM2]
        have hlow : (4 - wM ^ 2) * (4 - u_ub ^ 2) ≤ (4 - wM ^ 2) * (4 - u ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hu_sq]) hwM_pos
        linarith only [hc2, hlow, hmul]

lemma sort4_exists (x0 x1 x2 x3 : ℝ) :
    ∃ y0 y1 y2 y3 : ℝ,
      y0 ≤ y1 ∧ y1 ≤ y2 ∧ y2 ≤ y3 ∧
      y0 + y1 + y2 + y3 = x0 + x1 + x2 + x3 ∧
      y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ∧
      (2 - y0) * (2 - y1) * (2 - y2) * (2 - y3) = (2 - x0) * (2 - x1) * (2 - x2) * (2 - x3) ∧
      (∀ wM, |x0| ≤ wM → |x1| ≤ wM → |x2| ≤ wM → |x3| ≤ wM → -wM ≤ y0 ∧ y3 ≤ wM) := by
  have step (a b : ℝ) : ∃ u v : ℝ,
      u ≤ v ∧ u ≤ a ∧ u ≤ b ∧ a ≤ v ∧ b ≤ v ∧
      u + v = a + b ∧ u ^ 2 + v ^ 2 = a ^ 2 + b ^ 2 ∧
      (2 - u) * (2 - v) = (2 - a) * (2 - b) ∧
      (∀ c, c ≤ a → c ≤ b → c ≤ u) ∧
      (∀ c, a ≤ c → b ≤ c → v ≤ c) := by
    by_cases h : a ≤ b
    · exact ⟨a, b, h, le_rfl, h, h, le_rfl, rfl, rfl, rfl, fun _ h1 _ => h1, fun _ _ h2 => h2⟩
    · have hba := le_of_not_ge h
      exact ⟨b, a, hba, hba, le_rfl, le_rfl, hba, by ring, by ring, by ring,
        fun _ _ h2 => h2, fun _ h1 _ => h1⟩
  obtain ⟨a1, b1, h1_le, _, _, _, _, h1_s, h1_q, h1_p, h1_lo, h1_hi⟩ := step x0 x1
  obtain ⟨a2, b2, h2_le, _, _, _, _, h2_s, h2_q, h2_p, h2_lo, h2_hi⟩ := step x2 x3
  obtain ⟨y0, m1, h3_le, hy0_a1, hy0_a2, _, _, h3_s, h3_q, h3_p, h3_lo, h3_hi⟩ := step a1 a2
  obtain ⟨m2, y3, h4_le, _, _, hb1_y3, hb2_y3, h4_s, h4_q, h4_p, h4_lo, h4_hi⟩ := step b1 b2
  obtain ⟨y1, y2, h5_le, _, _, _, _, h5_s, h5_q, h5_p, h5_lo, h5_hi⟩ := step m1 m2
  refine ⟨y0, y1, y2, y3, ?_, h5_le, ?_, ?_, ?_, ?_, ?_⟩
  · exact h5_lo y0 h3_le (h4_lo y0 (hy0_a1.trans h1_le) (hy0_a2.trans h2_le))
  · exact h5_hi y3 (h3_hi y3 (h1_le.trans hb1_y3) (h2_le.trans hb2_y3)) h4_le
  · linarith only [h1_s, h2_s, h3_s, h4_s, h5_s]
  · linarith only [h1_q, h2_q, h3_q, h4_q, h5_q]
  · calc
      (2 - y0) * (2 - y1) * (2 - y2) * (2 - y3) =
          ((2 - y0) * ((2 - y1) * (2 - y2))) * (2 - y3) := by ring
      _ = ((2 - y0) * ((2 - m1) * (2 - m2))) * (2 - y3) := by rw [h5_p]
      _ = ((2 - y0) * (2 - m1)) * ((2 - m2) * (2 - y3)) := by ring
      _ = ((2 - a1) * (2 - a2)) * ((2 - b1) * (2 - b2)) := by rw [h3_p, h4_p]
      _ = ((2 - a1) * (2 - b1)) * ((2 - a2) * (2 - b2)) := by ring
      _ = ((2 - x0) * (2 - x1)) * ((2 - x2) * (2 - x3)) := by rw [h1_p, h2_p]
      _ = (2 - x0) * (2 - x1) * (2 - x2) * (2 - x3) := by ring
  · intro wM b0 b1' b2' b3'
    have r0 := abs_le.mp b0; have r1 := abs_le.mp b1'; have r2 := abs_le.mp b2'; have r3 := abs_le.mp b3'
    exact ⟨h3_lo (-wM) (h1_lo (-wM) r0.1 r1.1) (h2_lo (-wM) r2.1 r3.1),
           h4_hi wM (h1_hi wM r0.2 r1.2) (h2_hi wM r2.2 r3.2)⟩

lemma cover_cent (a b c d : ℂ) {wM wS : ℝ}
    (hwM0 : 0 ≤ wM) (hwM2 : wM < 2) (hwS0 : 0 ≤ wS)
    (ha : ‖a - (a + b + c + d) / 4‖ ≤ wM)
    (hb : ‖b - (a + b + c + d) / 4‖ ≤ wM)
    (hc : ‖c - (a + b + c + d) / 4‖ ≤ wM)
    (hd : ‖d - (a + b + c + d) / 4‖ ≤ wM)
    (hQ : ‖a - (a + b + c + d) / 4‖ ^ 2 + ‖b - (a + b + c + d) / 4‖ ^ 2 +
          ‖c - (a + b + c + d) / 4‖ ^ 2 + ‖d - (a + b + c + d) / 4‖ ^ 2 ≤ wS ^ 2)
    (hu2 : max 0 (min (2 * wM) wS - wM) < 2)
    (hc1 : 1 < 4 * (4 - wM ^ 2))
    (hc2 : 1 < (4 - wM ^ 2) * (4 - (max 0 (min (2 * wM) wS - wM)) ^ 2)) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  set g : ℂ := (a + b + c + d) / 4
  apply finite_cover _ (Fin 1) (fun _ => g) (fun _ => 2)
  · intro _; norm_num
  · norm_num
  · intro w hw
    change ‖w - a‖ * ‖w - b‖ * ‖w - c‖ * ‖w - d‖ ≤ 1 at hw
    refine ⟨0, ?_⟩
    set R : ℝ := ‖w - g‖
    by_contra! hR
    have hRp : 0 < R := by linarith only [hR]
    let v : ℂ := (w - g) / (R : ℂ)
    have hv : ‖v‖ = 1 := by
      rw [show ‖v‖ = ‖(w - g) / (R : ℂ)‖ by rfl, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hRp.le, ← show R = ‖w - g‖ by rfl, div_self hRp.ne']
    have hv0 : v ≠ 0 := by
      intro hv0; rw [hv0, norm_zero] at hv; norm_num at hv
    have hwg : w - g = (R : ℂ) * v := by
      dsimp [v]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hRp.ne')).symm
    let pr (p : ℂ) := ((p - g) / v).re
    have hpr (p : ℂ) : |pr p| ≤ ‖p - g‖ := calc
      |pr p| ≤ ‖(p - g) / v‖ := Complex.abs_re_le_norm _
      _ = ‖p - g‖ := by rw [norm_div, hv, div_one]
    have hpoint (p : ℂ) : 2 - pr p ≤ ‖w - p‖ := by
      have he : w - p = v * ((R : ℂ) - (p - g) / v) := by
        rw [mul_sub, mul_comm v (R : ℂ), ← hwg, mul_div_cancel₀ _ hv0]; ring
      have hre : R - pr p ≤ ‖w - p‖ := by
        rw [he, norm_mul, hv, one_mul]
        simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm ((R : ℂ) - (p - g) / v)
      linarith only [hR, hre]
    have hsum : pr a + pr b + pr c + pr d = 0 := by
      have he : (a - g) / v + (b - g) / v + (c - g) / v + (d - g) / v = 0 := by
        rw [← add_div, ← add_div, ← add_div]
        have hzero : (a - g) + (b - g) + (c - g) + (d - g) = 0 := by dsimp [g]; ring
        rw [hzero, zero_div]
      simpa only [Complex.add_re, Complex.zero_re] using congrArg Complex.re he
    have hsq_pr : pr a ^ 2 + pr b ^ 2 + pr c ^ 2 + pr d ^ 2 ≤ wS ^ 2 := by
      have sq_le (p : ℂ) : pr p ^ 2 ≤ ‖p - g‖ ^ 2 := by
        rw [← sq_abs (pr p)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpr p) 2
      linarith only [sq_le a, sq_le b, sq_le c, sq_le d, hQ]
    obtain ⟨y0, y1, y2, y3, h01, h12, h23, hysum, hysq, hyprod, hyb⟩ :=
      sort4_exists (pr a) (pr b) (pr c) (pr d)
    have habs := hyb wM ((hpr a).trans ha) ((hpr b).trans hb) ((hpr c).trans hc) ((hpr d).trans hd)
    have h1lt := quartic_ordered_real hwM0 hwM2 hwS0 habs.1 h01 h12 h23 habs.2
      (by linarith only [hysum, hsum]) (by linarith only [hysq, hsq_pr]) hu2 hc1 hc2
    rw [hyprod] at h1lt
    have pos_p (p : ℂ) (hp : ‖p - g‖ ≤ wM) : 0 ≤ 2 - pr p := by
      have := (le_abs_self (pr p)).trans ((hpr p).trans hp)
      linarith only [this, hwM2]
    have hle_prod : (2 - pr a) * (2 - pr b) * (2 - pr c) * (2 - pr d) ≤
        ‖w - a‖ * ‖w - b‖ * ‖w - c‖ * ‖w - d‖ := by
      have m12 := mul_le_mul (hpoint a) (hpoint b) (pos_p b hb) (norm_nonneg _)
      have m123 := mul_le_mul m12 (hpoint c) (pos_p c hc) (by positivity)
      exact mul_le_mul m123 (hpoint d) (pos_p d hd) (by positivity)
    linarith only [hw, h1lt, hle_prod]

/- ## Family 2: `3 + 1` Cluster Cover -/

lemma cover_31 (x y z rfar : ℂ) {ρ3 R3 R1 D31 : ℝ}
    (hρ0 : 0 ≤ ρ3) (hρR3 : ρ3 < R3) (hR1 : 0 < R1) (hsum : R3 + R1 = 2)
    (hx : ‖x - (x + y + z) / 3‖ ≤ ρ3)
    (hy : ‖y - (x + y + z) / 3‖ ≤ ρ3)
    (hz : ‖z - (x + y + z) / 3‖ ≤ ρ3)
    (hD : D31 ≤ ‖rfar - (x + y + z) / 3‖)
    (he1 : 1 < R3 * (R3 ^ 2 - ρ3 ^ 2) * (max 2 D31 - R3))
    (he2 : 1 < (max 2 D31 - R1) * ((max 2 D31 - R1) ^ 2 - ρ3 ^ 2) * R1) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - x‖ * ‖w - y‖ * ‖w - z‖ * ‖w - rfar‖ ≤ 1} 2 ι) := by
  set g3 : ℂ := (x + y + z) / 3
  set De : ℝ := max 2 D31
  have hR3_pos : 0 < R3 := hρ0.trans_lt hρR3
  apply finite_cover _ (Fin 2) ![g3, rfar] ![R3, R1]
  · intro i; fin_cases i
    · simpa using hR3_pos
    · simpa using hR1
  · norm_num [Fin.sum_univ_two]
    linarith only [hsum]
  · intro w hw
    change ‖w - x‖ * ‖w - y‖ * ‖w - z‖ * ‖w - rfar‖ ≤ 1 at hw
    by_cases hu_le : ‖w - g3‖ ≤ R3
    · exact ⟨0, hu_le⟩
    by_cases hv_le : ‖w - rfar‖ ≤ R1
    · exact ⟨1, hv_le⟩
    exfalso
    set u := ‖w - g3‖
    set v := ‖w - rfar‖
    have hu : R3 < u := lt_of_not_ge hu_le
    have hv : R1 < v := lt_of_not_ge hv_le
    have huv_D : D31 ≤ u + v := hD.trans (by
      simpa only [dist_eq_norm, norm_sub_rev rfar w, add_comm] using dist_triangle rfar w g3)
    have huv_2 : 2 ≤ u + v := by linarith only [hu, hv, hsum]
    have huv : De ≤ u + v := max_le huv_2 huv_D
    have htr : u * (u ^ 2 - ρ3 ^ 2) * v ≤ ‖w - x‖ * ‖w - y‖ * ‖w - z‖ * ‖w - rfar‖ :=
      mul_le_mul_of_nonneg_right (triple_est x y z w hρ0 hx hy hz (hρR3.trans hu)) (norm_nonneg _)
    have hDe2 : 2 ≤ De := le_max_left 2 D31
    have hL_le_U : R3 ≤ De - R1 := by linarith only [hsum, hDe2]
    rcases le_or_gt (De - R1) u with hu_big | hu_mid
    · have h1 : (De - R1) ^ 2 - ρ3 ^ 2 ≤ u ^ 2 - ρ3 ^ 2 := by
        have hp : 0 ≤ De - R1 := by linarith only [hR3_pos, hL_le_U]
        have := pow_le_pow_left₀ hp hu_big 2
        linarith only [this]
      have h2 : (De - R1) * ((De - R1) ^ 2 - ρ3 ^ 2) ≤ u * (u ^ 2 - ρ3 ^ 2) := by
        have hp1 : 0 ≤ (De - R1) ^ 2 - ρ3 ^ 2 := by
          have := pow_le_pow_left₀ hρ0 (hρR3.le.trans hL_le_U) 2; linarith only [this]
        exact mul_le_mul hu_big h1 hp1 (by linarith only [hR3_pos, hL_le_U, hu_big])
      have h3 : (De - R1) * ((De - R1) ^ 2 - ρ3 ^ 2) * R1 ≤ u * (u ^ 2 - ρ3 ^ 2) * v := by
        have hp2 : 0 ≤ (De - R1) * ((De - R1) ^ 2 - ρ3 ^ 2) := by
          have := pow_le_pow_left₀ hρ0 (hρR3.le.trans hL_le_U) 2
          exact mul_nonneg (by linarith only [hR3_pos, hL_le_U]) (by linarith only [this])
        exact mul_le_mul h2 hv.le hR1.le (hp2.trans h2)
      linarith only [hw, htr, he2, h3]
    · have hv_low : De - u ≤ v := by linarith only [huv]
      have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := 1) (b2 := ρ3)
        (a3 := 1) (b3 := -ρ3) (a4 := -1) (b4 := De)
        (L := R3) (U := De - R1) (t := u)
        hu.le hu_mid.le
        (by linarith only [hR3_pos]) (by linarith only [hR3_pos, hρ0])
        (by linarith only [hρR3]) (by linarith only [hR1, hL_le_U])
        (by linarith only [hR3_pos, hL_le_U]) (by linarith only [hR3_pos, hL_le_U, hρ0])
        (by linarith only [hρR3, hL_le_U]) (by linarith only [hR1])
      have h1lt : 1 < (1 * u + 0) * (1 * u + ρ3) * (1 * u + -ρ3) * (-1 * u + De) := by
        have hm : 1 < min ((1 * R3 + 0) * (1 * R3 + ρ3) * (1 * R3 + -ρ3) * (-1 * R3 + De))
            ((1 * (De - R1) + 0) * (1 * (De - R1) + ρ3) * (1 * (De - R1) + -ρ3) * (-1 * (De - R1) + De)) :=
          lt_min (lt_of_lt_of_eq' he1 (by dsimp [De]; ring))
                 (lt_of_lt_of_eq' he2 (by dsimp [De]; ring))
        exact hm.trans_le haff
      have hprod_le : (1 * u + 0) * (1 * u + ρ3) * (1 * u + -ρ3) * (-1 * u + De) ≤ u * (u ^ 2 - ρ3 ^ 2) * v := by
        have heq : (1 * u + 0) * (1 * u + ρ3) * (1 * u + -ρ3) = u * (u ^ 2 - ρ3 ^ 2) := by ring
        rw [heq]
        have hp : 0 ≤ u * (u ^ 2 - ρ3 ^ 2) := by
          have := pow_le_pow_left₀ hρ0 (hρR3.le.trans hu.le) 2
          exact mul_nonneg (by linarith only [hR3_pos, hu]) (by linarith only [this])
        exact mul_le_mul_of_nonneg_left (by linarith only [hv_low]) hp
      linarith only [hw, htr, h1lt, hprod_le]

/- ## Family 3: `2 + 2` Cluster Cover -/

lemma cover_22 (a b c d : ℂ) {d1u d2u R1 R2 wD : ℝ}
    (hd10 : 0 ≤ d1u) (hd20 : 0 ≤ d2u)
    (hd1 : ‖a - b‖ / 2 ≤ d1u) (hd2 : ‖c - d‖ / 2 ≤ d2u)
    (hd1R1 : d1u < R1) (hd2R2 : d2u < R2) (hsum : R1 + R2 = 2)
    (hwD : wD ≤ ‖(a + b) / 2 - (c + d) / 2‖)
    (he1 : 1 < (R1 ^ 2 - d1u ^ 2) * ((max 2 wD - R1) ^ 2 - d2u ^ 2))
    (he2 : 1 < ((max 2 wD - R2) ^ 2 - d1u ^ 2) * (R2 ^ 2 - d2u ^ 2)) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  set p1 : ℂ := (a + b) / 2
  set p2 : ℂ := (c + d) / 2
  set De : ℝ := max 2 wD
  have hR1 : 0 < R1 := hd10.trans_lt hd1R1
  have hR2 : 0 < R2 := hd20.trans_lt hd2R2
  apply finite_cover _ (Fin 2) ![p1, p2] ![R1, R2]
  · intro i; fin_cases i
    · simpa using hR1
    · simpa using hR2
  · norm_num [Fin.sum_univ_two]
    linarith only [hsum]
  · intro w hw
    change ‖w - a‖ * ‖w - b‖ * ‖w - c‖ * ‖w - d‖ ≤ 1 at hw
    by_cases hu_le : ‖w - p1‖ ≤ R1
    · exact ⟨0, hu_le⟩
    by_cases hv_le : ‖w - p2‖ ≤ R2
    · exact ⟨1, hv_le⟩
    exfalso
    set u := ‖w - p1‖
    set v := ‖w - p2‖
    have hu : R1 < u := lt_of_not_ge hu_le
    have hv : R2 < v := lt_of_not_ge hv_le
    have huv_D : wD ≤ u + v := hwD.trans (by
      simpa only [dist_eq_norm, norm_sub_rev p1 w] using dist_triangle p1 w p2)
    have huv_2 : 2 ≤ u + v := by linarith only [hu, hv, hsum]
    have huv : De ≤ u + v := max_le huv_2 huv_D
    have hp_ab := pair_est a b w hd1
    have hp_cd := pair_est c d w hd2
    have hu2_pos : 0 ≤ u ^ 2 - d1u ^ 2 := by
      have := pow_le_pow_left₀ hd10 (hd1R1.le.trans hu.le) 2; linarith only [this]
    have hv2_pos : 0 ≤ v ^ 2 - d2u ^ 2 := by
      have := pow_le_pow_left₀ hd20 (hd2R2.le.trans hv.le) 2; linarith only [this]
    have hprod4 : (u ^ 2 - d1u ^ 2) * (v ^ 2 - d2u ^ 2) ≤ ‖w - a‖ * ‖w - b‖ * ‖w - c‖ * ‖w - d‖ := by
      have hm := mul_le_mul hp_ab hp_cd hv2_pos (by positivity)
      simpa only [mul_assoc] using hm
    have hDe2 : 2 ≤ De := le_max_left 2 wD
    have hL_le_U : R1 ≤ De - R2 := by linarith only [hsum, hDe2]
    rcases le_or_gt (De - R2) u with hu_big | hu_mid
    · have h1 : (De - R2) ^ 2 - d1u ^ 2 ≤ u ^ 2 - d1u ^ 2 := by
        have := pow_le_pow_left₀ (by linarith only [hR1, hL_le_U]) hu_big 2; linarith only [this]
      have h2 : R2 ^ 2 - d2u ^ 2 ≤ v ^ 2 - d2u ^ 2 := by
        have := pow_le_pow_left₀ hR2.le hv.le 2; linarith only [this]
      have hp1 : 0 ≤ R2 ^ 2 - d2u ^ 2 := by
        have := pow_le_pow_left₀ hd20 hd2R2.le 2; linarith only [this]
      have hm := mul_le_mul h1 h2 hp1 hu2_pos
      linarith only [hw, hprod4, he2, hm]
    · have hv_low : De - u ≤ v := by linarith only [huv]
      have haff := affine4_ge_min (a1 := 1) (b1 := d1u) (a2 := 1) (b2 := -d1u)
        (a3 := -1) (b3 := De + d2u) (a4 := -1) (b4 := De - d2u)
        (L := R1) (U := De - R2) (t := u)
        hu.le hu_mid.le
        (by linarith only [hR1, hd10]) (by linarith only [hd1R1])
        (by linarith only [hR2, hL_le_U, hd20]) (by linarith only [hd2R2, hL_le_U])
        (by linarith only [hR1, hL_le_U, hd10]) (by linarith only [hd1R1, hL_le_U])
        (by linarith only [hR2, hd20]) (by linarith only [hd2R2])
      have h1lt : 1 < (1 * u + d1u) * (1 * u + -d1u) * (-1 * u + (De + d2u)) * (-1 * u + (De - d2u)) := by
        have hm : 1 < min ((1 * R1 + d1u) * (1 * R1 + -d1u) * (-1 * R1 + (De + d2u)) * (-1 * R1 + (De - d2u)))
            ((1 * (De - R2) + d1u) * (1 * (De - R2) + -d1u) * (-1 * (De - R2) + (De + d2u)) * (-1 * (De - R2) + (De - d2u))) :=
          lt_min (lt_of_lt_of_eq' he1 (by dsimp [De]; ring))
                 (lt_of_lt_of_eq' he2 (by dsimp [De]; ring))
        exact hm.trans_le haff
      have hprod_le : (1 * u + d1u) * (1 * u + -d1u) * (-1 * u + (De + d2u)) * (-1 * u + (De - d2u)) ≤
          (u ^ 2 - d1u ^ 2) * (v ^ 2 - d2u ^ 2) := by
        have heq : (1 * u + d1u) * (1 * u + -d1u) * (-1 * u + (De + d2u)) * (-1 * u + (De - d2u)) =
            (u ^ 2 - d1u ^ 2) * ((De - u) ^ 2 - d2u ^ 2) := by ring
        rw [heq]
        have hv_sq : (De - u) ^ 2 - d2u ^ 2 ≤ v ^ 2 - d2u ^ 2 := by
          have := pow_le_pow_left₀ (by linarith only [hu_mid, hR2]) hv_low 2
          linarith only [this]
        exact mul_le_mul_of_nonneg_left hv_sq hu2_pos
      linarith only [hw, hprod4, h1lt, hprod_le]

/- ## Family 4: `2 + 1 + 1` Cluster Cover -/

def bps211 (R Rc Rd ucl udl d2l : ℝ) : List ℝ :=
  let u_inf := max R (max (ucl - Rc) (udl - Rd))
  [R, u_inf, ucl - Rc, udl - Rd, (ucl + udl - 2 * d2l) / 2, udl + Rc - 2 * d2l, ucl + Rd - 2 * d2l]

def pt211 (d1u Rc Rd ucl udl d2l u : ℝ) : Prop :=
  let V0 := max Rc (ucl - u)
  let W0 := max Rd (udl - u)
  if 2 * d2l ≤ V0 + W0 then
    1 < (u ^ 2 - d1u ^ 2) * V0 * W0
  else
    1 < (u ^ 2 - d1u ^ 2) * V0 * (2 * d2l - V0) ∧
    1 < (u ^ 2 - d1u ^ 2) * W0 * (2 * d2l - W0)

lemma vw_min_est {v w V0 W0 δ : ℝ} (hV0 : 0 < V0) (hW0 : 0 < W0)
    (hv : V0 ≤ v) (hw : W0 ≤ w) (hvw : δ ≤ v + w) :
    (if δ ≤ V0 + W0 then V0 * W0 else min (V0 * (δ - V0)) (W0 * (δ - W0))) ≤ v * w := by
  split_ifs with hsum
  · exact mul_le_mul hv hw hW0.le (hV0.le.trans hv)
  · have hsum' : V0 + W0 < δ := lt_of_not_ge hsum
    by_cases hv_big : δ - W0 ≤ v
    · have hm : W0 * (δ - W0) ≤ v * w := by
        have := mul_le_mul hv_big hw hW0.le (by linarith only [hV0, hsum', hv_big])
        linarith only [this]
      exact (min_le_right _ _).trans hm
    · by_cases hw_big : δ - V0 ≤ w
      · exact (min_le_left _ _).trans (mul_le_mul hv hw_big (by linarith only [hW0, hsum']) (hV0.le.trans hv))
      · have hv_lt : v < δ - W0 := lt_of_not_ge hv_big
        have hw_low : δ - v ≤ w := by linarith only [hvw]
        have hm1 : v * (δ - v) ≤ v * w := mul_le_mul_of_nonneg_left hw_low (hV0.le.trans hv)
        have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := -1) (b2 := δ)
          (a3 := 0) (b3 := 1) (a4 := 0) (b4 := 1)
          (L := V0) (U := δ - W0) (t := v) hv hv_lt.le
          (by linarith only [hV0]) (by linarith only [hW0, hsum']) (by norm_num) (by norm_num)
          (by linarith only [hV0, hsum']) (by linarith only [hW0]) (by norm_num) (by norm_num)
        have hpar : min (V0 * (δ - V0)) (W0 * (δ - W0)) ≤ v * (δ - v) := by
          convert haff using 1
          · congr 1 <;> ring
          · ring
        exact hpar.trans hm1

lemma pt211_unpack {d1u Rc Rd ucl udl d2l u : ℝ}
    (hp : pt211 d1u Rc Rd ucl udl d2l u) :
    (2 * d2l ≤ max Rc (ucl - u) + max Rd (udl - u) →
      1 < (u ^ 2 - d1u ^ 2) * max Rc (ucl - u) * max Rd (udl - u)) ∧
    (max Rc (ucl - u) + max Rd (udl - u) ≤ 2 * d2l →
      1 < (u ^ 2 - d1u ^ 2) * max Rc (ucl - u) * (2 * d2l - max Rc (ucl - u)) ∧
      1 < (u ^ 2 - d1u ^ 2) * max Rd (udl - u) * (2 * d2l - max Rd (udl - u))) := by
  dsimp [pt211] at hp
  set V0 := max Rc (ucl - u)
  set W0 := max Rd (udl - u)
  split_ifs at hp with hsum
  · refine ⟨fun _ => hp, fun hle => ?_⟩
    have heq : V0 + W0 = 2 * d2l := le_antisymm hle hsum
    have e1 : 2 * d2l - V0 = W0 := by linarith only [heq]
    have e2 : 2 * d2l - W0 = V0 := by linarith only [heq]
    rw [e1, e2]
    exact ⟨hp, lt_of_lt_of_eq' hp (by ring)⟩
  · refine ⟨fun hge => absurd hge hsum, fun _ => hp⟩

lemma cover_211 (a b c d : ℂ) {d1u Rc Rd R ucl udl d2l : ℝ}
    (hd10 : 0 ≤ d1u) (hd1 : ‖a - b‖ / 2 ≤ d1u)
    (hd1R : d1u < R) (hRc : 0 < Rc) (hRd : 0 < Rd) (hsum : R + Rc + Rd ≤ 2)
    (hucl : ucl ≤ ‖(a + b) / 2 - c‖) (hudl : udl ≤ ‖(a + b) / 2 - d‖)
    (hd2l : d2l ≤ ‖c - d‖ / 2)
    (hbps : ∀ p ∈ bps211 R Rc Rd ucl udl d2l,
      R ≤ p → p ≤ max R (max (ucl - Rc) (udl - Rd)) → pt211 d1u Rc Rd ucl udl d2l p) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  set p1 : ℂ := (a + b) / 2
  have hR : 0 < R := hd10.trans_lt hd1R
  apply finite_cover _ (Fin 3) ![p1, c, d] ![R, Rc, Rd]
  · intro i; fin_cases i
    · simpa using hR
    · simpa using hRc
    · simpa using hRd
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact hsum
  · intro z hz
    change ‖z - a‖ * ‖z - b‖ * ‖z - c‖ * ‖z - d‖ ≤ 1 at hz
    by_cases hu_le : ‖z - p1‖ ≤ R
    · exact ⟨0, hu_le⟩
    by_cases hv_le : ‖z - c‖ ≤ Rc
    · exact ⟨1, hv_le⟩
    by_cases hw_le : ‖z - d‖ ≤ Rd
    · exact ⟨2, hw_le⟩
    exfalso
    set u := ‖z - p1‖
    set v := ‖z - c‖
    set w := ‖z - d‖
    have hu : R < u := lt_of_not_ge hu_le
    have hv : Rc < v := lt_of_not_ge hv_le
    have hw : Rd < w := lt_of_not_ge hw_le
    have huv : ucl ≤ u + v := hucl.trans (by
      simpa only [dist_eq_norm, norm_sub_rev p1 z] using dist_triangle p1 z c)
    have huw : udl ≤ u + w := hudl.trans (by
      simpa only [dist_eq_norm, norm_sub_rev p1 z] using dist_triangle p1 z d)
    have hvw : 2 * d2l ≤ v + w := by
      have hcd : 2 * d2l ≤ ‖c - d‖ := by linarith only [hd2l]
      exact hcd.trans (by simpa only [dist_eq_norm, norm_sub_rev c z] using dist_triangle c z d)
    have hp_ab := pair_est a b z hd1
    have hu2_pos : 0 < u ^ 2 - d1u ^ 2 := by
      have hsq := pow_lt_pow_left₀ (n := 2) (hd1R.trans hu) hd10 (by norm_num); linarith only [hsq]
    have hprod4 : (u ^ 2 - d1u ^ 2) * (v * w) ≤ ‖z - a‖ * ‖z - b‖ * ‖z - c‖ * ‖z - d‖ := by
      have hm := mul_le_mul_of_nonneg_right hp_ab (mul_nonneg (norm_nonneg (z - c)) (norm_nonneg (z - d)))
      simpa only [mul_assoc] using hm
    set V0 : ℝ → ℝ := fun t => max Rc (ucl - t)
    set W0 : ℝ → ℝ := fun t => max Rd (udl - t)
    have hV0_pos (t : ℝ) : 0 < V0 t := hRc.trans_le (le_max_left _ _)
    have hW0_pos (t : ℝ) : 0 < W0 t := hRd.trans_le (le_max_left _ _)
    have hvV : V0 u ≤ v := max_le hv.le (by linarith only [huv])
    have hwW : W0 u ≤ w := max_le hw.le (by linarith only [huw])
    have hvw_est := vw_min_est (hV0_pos u) (hW0_pos u) hvV hwW hvw
    set u_inf := max R (max (ucl - Rc) (udl - Rd))
    have hR_le_uinf : R ≤ u_inf := le_max_left _ _
    have hucl_uinf : ucl - Rc ≤ u_inf := (le_max_left (ucl - Rc) (udl - Rd)).trans (le_max_right R _)
    have hudl_uinf : udl - Rd ≤ u_inf := (le_max_right (ucl - Rc) (udl - Rd)).trans (le_max_right R _)
    rcases le_or_gt u_inf u with hu_big | hu_mid
    · have hV_eq : V0 u = Rc := max_eq_left (by linarith only [hucl_uinf, hu_big])
      have hW_eq : W0 u = Rd := max_eq_left (by linarith only [hudl_uinf, hu_big])
      have hVi_eq : V0 u_inf = Rc := max_eq_left (by linarith only [hucl_uinf])
      have hWi_eq : W0 u_inf = Rd := max_eq_left (by linarith only [hudl_uinf])
      have hpt_inf := hbps u_inf (by simp [bps211, u_inf]) hR_le_uinf le_rfl
      dsimp [pt211] at hpt_inf
      have hu2_mono : u_inf ^ 2 - d1u ^ 2 ≤ u ^ 2 - d1u ^ 2 := by
        have := pow_le_pow_left₀ (hR.le.trans hR_le_uinf) hu_big 2; linarith only [this]
      rw [hV_eq, hW_eq] at hvw_est
      rw [show max Rc (ucl - u_inf) = Rc from hVi_eq, show max Rd (udl - u_inf) = Rd from hWi_eq] at hpt_inf
      split_ifs at hpt_inf hvw_est with hsum2
      · have hlow := mul_le_mul_of_nonneg_right hu2_mono (mul_nonneg hRc.le hRd.le)
        have hm := mul_le_mul_of_nonneg_left hvw_est hu2_pos.le
        have h1 : 1 < (u ^ 2 - d1u ^ 2) * (Rc * Rd) := by
          have : (u_inf ^ 2 - d1u ^ 2) * Rc * Rd ≤ (u ^ 2 - d1u ^ 2) * (Rc * Rd) := by
            simpa only [mul_assoc] using hlow
          exact hpt_inf.trans_le this
        linarith only [hz, hprod4, hm, h1]
      · have hsum2' : Rc + Rd < 2 * d2l := lt_of_not_ge hsum2
        have hg_pos : 0 ≤ min (Rc * (2 * d2l - Rc)) (Rd * (2 * d2l - Rd)) :=
          le_min (mul_nonneg hRc.le (by linarith only [hRd, hsum2']))
                 (mul_nonneg hRd.le (by linarith only [hRc, hsum2']))
        have hlow := mul_le_mul_of_nonneg_right hu2_mono hg_pos
        have hm := mul_le_mul_of_nonneg_left hvw_est hu2_pos.le
        have h1 : 1 < (u_inf ^ 2 - d1u ^ 2) * min (Rc * (2 * d2l - Rc)) (Rd * (2 * d2l - Rd)) := by
          rcases le_total (Rc * (2 * d2l - Rc)) (Rd * (2 * d2l - Rd)) with hle | hle
          · rw [min_eq_left hle]; simpa only [mul_assoc] using hpt_inf.1
          · rw [min_eq_right hle]; simpa only [mul_assoc] using hpt_inf.2
        linarith only [hz, hprod4, hm, hlow, h1]
    · set bps := bps211 R Rc Rd ucl udl d2l
      obtain ⟨ua, hua_mem, ub, hub_mem, hRua, huau, huub, hubinf, hgap⟩ :=
        adjacent_breakpoints bps (by simp [bps, bps211]) (by simp [bps, bps211, u_inf]) hu.le hu_mid.le
      have hpa := pt211_unpack (hbps ua hua_mem hRua (huau.trans (huub.trans hubinf)))
      have hpb := pt211_unpack (hbps ub hub_mem (hRua.trans (huau.trans huub)) hubinf)
      have hV_aff : (∃ a3 b3 : ℝ, ∀ t, ua ≤ t → t ≤ ub → V0 t = a3 * t + b3) := by
        rcases hgap (ucl - Rc) (by simp [bps, bps211]) with hle | hge
        · refine ⟨0, Rc, fun t h1 _ => ?_⟩
          simp only [zero_mul, zero_add, V0]
          exact max_eq_left (by linarith only [hle, h1])
        · refine ⟨-1, ucl, fun t _ h2 => ?_⟩
          simp only [V0]
          rw [max_eq_right (by linarith only [hge, h2])]; ring
      have hW_aff : (∃ a4 b4 : ℝ, ∀ t, ua ≤ t → t ≤ ub → W0 t = a4 * t + b4) := by
        rcases hgap (udl - Rd) (by simp [bps, bps211]) with hle | hge
        · refine ⟨0, Rd, fun t h1 _ => ?_⟩
          simp only [zero_mul, zero_add, W0]
          exact max_eq_left (by linarith only [hle, h1])
        · refine ⟨-1, udl, fun t _ h2 => ?_⟩
          simp only [W0]
          rw [max_eq_right (by linarith only [hge, h2])]; ring
      obtain ⟨a3, b3, ha3⟩ := hV_aff
      obtain ⟨a4, b4, ha4⟩ := hW_aff
      have ha3' : ∀ t, ua ≤ t → t ≤ ub → max Rc (ucl - t) = a3 * t + b3 := ha3
      have ha4' : ∀ t, ua ≤ t → t ≤ ub → max Rd (udl - t) = a4 * t + b4 := ha4
      have hsign : (∀ t, ua ≤ t → t ≤ ub → 2 * d2l ≤ V0 t + W0 t) ∨
                   (∀ t, ua ≤ t → t ≤ ub → V0 t + W0 t ≤ 2 * d2l) := by
        rcases hgap (ucl - Rc) (by simp [bps, bps211]) with vc1 | vc2 <;>
        rcases hgap (udl - Rd) (by simp [bps, bps211]) with wc1 | wc2
        · by_cases hs : 2 * d2l ≤ Rc + Rd
          · left; intro t h1 _; rw [show V0 t = Rc from max_eq_left (by linarith only [vc1, h1]),
              show W0 t = Rd from max_eq_left (by linarith only [wc1, h1])]; exact hs
          · right; intro t h1 _; rw [show V0 t = Rc from max_eq_left (by linarith only [vc1, h1]),
              show W0 t = Rd from max_eq_left (by linarith only [wc1, h1])]; linarith only [hs]
        · rcases hgap (udl + Rc - 2 * d2l) (by simp [bps, bps211]) with kc1 | kc2
          · right; intro t h1 h2
            rw [show V0 t = Rc from max_eq_left (by linarith only [vc1, h1]),
                show W0 t = udl - t from max_eq_right (by linarith only [wc2, h2])]
            linarith only [kc1, h1]
          · left; intro t h1 h2
            rw [show V0 t = Rc from max_eq_left (by linarith only [vc1, h1]),
                show W0 t = udl - t from max_eq_right (by linarith only [wc2, h2])]
            linarith only [kc2, h2]
        · rcases hgap (ucl + Rd - 2 * d2l) (by simp [bps, bps211]) with kc1 | kc2
          · right; intro t h1 h2
            rw [show V0 t = ucl - t from max_eq_right (by linarith only [vc2, h2]),
                show W0 t = Rd from max_eq_left (by linarith only [wc1, h1])]
            linarith only [kc1, h1]
          · left; intro t h1 h2
            rw [show V0 t = ucl - t from max_eq_right (by linarith only [vc2, h2]),
                show W0 t = Rd from max_eq_left (by linarith only [wc1, h1])]
            linarith only [kc2, h2]
        · rcases hgap ((ucl + udl - 2 * d2l) / 2) (by simp [bps, bps211]) with kc1 | kc2
          · right; intro t h1 h2
            rw [show V0 t = ucl - t from max_eq_right (by linarith only [vc2, h2]),
                show W0 t = udl - t from max_eq_right (by linarith only [wc2, h2])]
            linarith only [kc1, h1]
          · left; intro t h1 h2
            rw [show V0 t = ucl - t from max_eq_right (by linarith only [vc2, h2]),
                show W0 t = udl - t from max_eq_right (by linarith only [wc2, h2])]
            linarith only [kc2, h2]
      have huab : ua ≤ ub := huau.trans huub
      have hd1_ua : d1u < ua := hd1R.trans_le hRua
      have hd1_ub : d1u < ub := hd1_ua.trans_le huab
      rcases hsign with hge_all | hle_all
      · have haff := affine4_ge_min (a1 := 1) (b1 := d1u) (a2 := 1) (b2 := -d1u)
          (a3 := a3) (b3 := b3) (a4 := a4) (b4 := b4)
          (L := ua) (U := ub) (t := u) huau huub
          (by linarith only [hd10, hd1_ua]) (by linarith only [hd1_ua])
          (by rw [← ha3 ua le_rfl huab]; exact hV0_pos ua)
          (by rw [← ha4 ua le_rfl huab]; exact hW0_pos ua)
          (by linarith only [hd10, hd1_ub]) (by linarith only [hd1_ub])
          (by rw [← ha3 ub huab le_rfl]; exact hV0_pos ub)
          (by rw [← ha4 ub huab le_rfl]; exact hW0_pos ub)
        have h1lt : 1 < (u ^ 2 - d1u ^ 2) * (V0 u * W0 u) := by
          have hm : 1 < min ((1 * ua + d1u) * (1 * ua + -d1u) * (a3 * ua + b3) * (a4 * ua + b4))
              ((1 * ub + d1u) * (1 * ub + -d1u) * (a3 * ub + b3) * (a4 * ub + b4)) := by
            apply lt_min
            · exact lt_of_lt_of_eq' (hpa.1 (hge_all ua le_rfl huab))
                (by rw [ha3' ua le_rfl huab, ha4' ua le_rfl huab]; ring)
            · exact lt_of_lt_of_eq' (hpb.1 (hge_all ub huab le_rfl))
                (by rw [ha3' ub huab le_rfl, ha4' ub huab le_rfl]; ring)
          have hstep := hm.trans_le haff
          exact lt_of_lt_of_eq' hstep (by rw [ha3 u huau huub, ha4 u huau huub]; ring)
        have hvw' : V0 u * W0 u ≤ v * w := by
          have hge_u := hge_all u huau huub
          simpa only [if_pos hge_u] using hvw_est
        have hm := mul_le_mul_of_nonneg_left hvw' hu2_pos.le
        linarith only [hz, hprod4, hm, h1lt]
      · have haff1 := affine4_ge_min (a1 := 1) (b1 := d1u) (a2 := 1) (b2 := -d1u)
          (a3 := a3) (b3 := b3) (a4 := -a3) (b4 := 2 * d2l - b3)
          (L := ua) (U := ub) (t := u) huau huub
          (by linarith only [hd10, hd1_ua]) (by linarith only [hd1_ua])
          (by rw [← ha3 ua le_rfl huab]; exact hV0_pos ua)
          (by have := hle_all ua le_rfl huab; have hW := hW0_pos ua; have hv' := ha3 ua le_rfl huab; linarith only [this, hW, hv'])
          (by linarith only [hd10, hd1_ub]) (by linarith only [hd1_ub])
          (by rw [← ha3 ub huab le_rfl]; exact hV0_pos ub)
          (by have := hle_all ub huab le_rfl; have hW := hW0_pos ub; have hv' := ha3 ub huab le_rfl; linarith only [this, hW, hv'])
        have haff2 := affine4_ge_min (a1 := 1) (b1 := d1u) (a2 := 1) (b2 := -d1u)
          (a3 := a4) (b3 := b4) (a4 := -a4) (b4 := 2 * d2l - b4)
          (L := ua) (U := ub) (t := u) huau huub
          (by linarith only [hd10, hd1_ua]) (by linarith only [hd1_ua])
          (by rw [← ha4 ua le_rfl huab]; exact hW0_pos ua)
          (by have := hle_all ua le_rfl huab; have hV := hV0_pos ua; have hw' := ha4 ua le_rfl huab; linarith only [this, hV, hw'])
          (by linarith only [hd10, hd1_ub]) (by linarith only [hd1_ub])
          (by rw [← ha4 ub huab le_rfl]; exact hW0_pos ub)
          (by have := hle_all ub huab le_rfl; have hV := hV0_pos ub; have hw' := ha4 ub huab le_rfl; linarith only [this, hV, hw'])
        have h1_V : 1 < (u ^ 2 - d1u ^ 2) * (V0 u * (2 * d2l - V0 u)) := by
          have hm : 1 < min ((1 * ua + d1u) * (1 * ua + -d1u) * (a3 * ua + b3) * (-a3 * ua + (2 * d2l - b3)))
              ((1 * ub + d1u) * (1 * ub + -d1u) * (a3 * ub + b3) * (-a3 * ub + (2 * d2l - b3))) := by
            apply lt_min
            · exact lt_of_lt_of_eq' (hpa.2 (hle_all ua le_rfl huab)).1
                (by rw [ha3' ua le_rfl huab]; ring)
            · exact lt_of_lt_of_eq' (hpb.2 (hle_all ub huab le_rfl)).1
                (by rw [ha3' ub huab le_rfl]; ring)
          exact lt_of_lt_of_eq' (hm.trans_le haff1) (by rw [ha3 u huau huub]; ring)
        have h1_W : 1 < (u ^ 2 - d1u ^ 2) * (W0 u * (2 * d2l - W0 u)) := by
          have hm : 1 < min ((1 * ua + d1u) * (1 * ua + -d1u) * (a4 * ua + b4) * (-a4 * ua + (2 * d2l - b4)))
              ((1 * ub + d1u) * (1 * ub + -d1u) * (a4 * ub + b4) * (-a4 * ub + (2 * d2l - b4))) := by
            apply lt_min
            · exact lt_of_lt_of_eq' (hpa.2 (hle_all ua le_rfl huab)).2
                (by rw [ha4' ua le_rfl huab]; ring)
            · exact lt_of_lt_of_eq' (hpb.2 (hle_all ub huab le_rfl)).2
                (by rw [ha4' ub huab le_rfl]; ring)
          exact lt_of_lt_of_eq' (hm.trans_le haff2) (by rw [ha4 u huau huub]; ring)
        have h1_min : 1 < (u ^ 2 - d1u ^ 2) * (if 2 * d2l ≤ V0 u + W0 u then V0 u * W0 u else min (V0 u * (2 * d2l - V0 u)) (W0 u * (2 * d2l - W0 u))) := by
          split_ifs with hge_u
          · have heq : V0 u + W0 u = 2 * d2l := le_antisymm (hle_all u huau huub) hge_u
            rw [show W0 u = 2 * d2l - V0 u by linarith only [heq]]
            exact h1_V
          · rcases le_total (V0 u * (2 * d2l - V0 u)) (W0 u * (2 * d2l - W0 u)) with hle | hle
            · rw [min_eq_left hle]; exact h1_V
            · rw [min_eq_right hle]; exact h1_W
        have hm := mul_le_mul_of_nonneg_left hvw_est hu2_pos.le
        linarith only [hz, hprod4, hm, h1_min]

/- ## Family 5: `1 + 1 + 1 + 1` Separated Cover -/

def bps1111 (δ Se : ℝ) : List ℝ :=
  let u0_inf := max (1 / 2) (max (δ - 1 / 2) (Se / 3))
  [1 / 2, u0_inf, δ / 2, δ - 1 / 2, Se / 3, (2 * Se - 3 * δ) / 6,
   (2 * Se - 3) / 6, (Se - δ) / 4, (2 * Se - 4 * δ + 1) / 6]

def pt1111 (δ Se u0 : ℝ) : Prop :=
  let L := max (1 / 2) (δ - u0)
  let Km := max L (δ / 2)
  let T := Se - 3 * u0
  1 < u0 * Km * Km * max Km (T - 2 * Km) ∧
  (L < δ / 2 →
    1 < u0 * L * (δ - L) * max (δ - L) (T - δ) ∧
    1 < u0 * (δ / 2) * (δ / 2) * max (δ / 2) (T - δ) ∧
    (L ≤ 2 * δ - T → 2 * δ - T ≤ δ / 2 →
      1 < u0 * (2 * δ - T) * (T - δ) * (T - δ)))

lemma sort3_exists (x1 x2 x3 : ℝ) :
    ∃ u1 u2 u3 : ℝ,
      u1 ≤ u2 ∧ u2 ≤ u3 ∧
      u1 + u2 + u3 = x1 + x2 + x3 ∧
      u1 * u2 * u3 = x1 * x2 * x3 ∧
      (∀ B, B ≤ x1 → B ≤ x2 → B ≤ x3 → B ≤ u1) ∧
      (∀ δ, δ ≤ x1 + x2 → δ ≤ x1 + x3 → δ ≤ x2 + x3 → δ ≤ u1 + u2) := by
  by_cases h12 : x1 ≤ x2
  · by_cases h23 : x2 ≤ x3
    · refine ⟨x1, x2, x3, h12, h23, rfl, rfl, fun B h1 _ _ => h1, fun δ h1 _ _ => h1⟩
    · by_cases h13 : x1 ≤ x3
      · refine ⟨x1, x3, x2, h13, le_of_not_ge h23, by ring, by ring,
          fun B h1 _ _ => h1, fun δ _ h2 _ => h2⟩
      · refine ⟨x3, x1, x2, le_of_not_ge h13, h12, by ring, by ring,
          fun B _ _ h3 => h3, fun δ _ h2 _ => by linarith only [h2]⟩
  · have h21 := le_of_not_ge h12
    by_cases h13 : x1 ≤ x3
    · refine ⟨x2, x1, x3, h21, h13, by ring, by ring,
        fun B _ h2 _ => h2, fun δ h1 _ _ => by linarith only [h1]⟩
    · by_cases h23 : x2 ≤ x3
      · refine ⟨x2, x3, x1, h23, le_of_not_ge h13, by ring, by ring,
          fun B _ h2 _ => h2, fun δ _ _ h3 => h3⟩
      · refine ⟨x3, x2, x1, le_of_not_ge h23, h21, by ring, by ring,
          fun B _ _ h3 => h3, fun δ _ _ h3 => by linarith only [h3]⟩

lemma u1_branch2_min {u0 L δ T u1 : ℝ} (hu0 : 0 < u0) (hL0 : 0 < L)
    (hLu1 : L ≤ u1) (hu1d : u1 ≤ δ / 2)
    (hpL : 1 < u0 * L * (δ - L) * max (δ - L) (T - δ))
    (hpd : 1 < u0 * (δ / 2) * (δ / 2) * max (δ / 2) (T - δ))
    (hpm : L ≤ 2 * δ - T → 2 * δ - T ≤ δ / 2 → 1 < u0 * (2 * δ - T) * (T - δ) * (T - δ)) :
    1 < u0 * u1 * (δ - u1) * max (δ - u1) (T - δ) := by
  by_cases hmid_le : 2 * δ - T ≤ L
  · have hmax_eq (t : ℝ) (ht : L ≤ t) : max (δ - t) (T - δ) = T - δ :=
      max_eq_right (by linarith only [hmid_le, ht])
    rw [hmax_eq L le_rfl] at hpL
    rw [max_eq_right (by linarith only [hmid_le, hLu1, hu1d])] at hpd
    rw [hmax_eq u1 hLu1]
    have hTpos : 0 < T - δ := by
      have : δ - L ≤ T - δ := by linarith only [hmid_le]
      linarith only [hL0, hLu1, hu1d, this]
    have haff := affine4_ge_min (a1 := 0) (b1 := u0) (a2 := 1) (b2 := 0)
      (a3 := -1) (b3 := δ) (a4 := 0) (b4 := T - δ)
      (L := L) (U := δ / 2) (t := u1) hLu1 hu1d
      (by linarith only [hu0]) (by linarith only [hL0]) (by linarith only [hL0, hLu1, hu1d]) (by linarith only [hTpos])
      (by linarith only [hu0]) (by linarith only [hL0, hLu1, hu1d]) (by linarith only [hL0, hLu1, hu1d]) (by linarith only [hTpos])
    have hm : 1 < min ((0 * L + u0) * (1 * L + 0) * (-1 * L + δ) * (0 * L + (T - δ)))
        ((0 * (δ / 2) + u0) * (1 * (δ / 2) + 0) * (-1 * (δ / 2) + δ) * (0 * (δ / 2) + (T - δ))) :=
      lt_min (lt_of_lt_of_eq' hpL (by ring)) (lt_of_lt_of_eq' hpd (by ring))
    exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
  · by_cases hmid_ge : δ / 2 ≤ 2 * δ - T
    · have hmax_eq (t : ℝ) (ht : t ≤ δ / 2) : max (δ - t) (T - δ) = δ - t :=
        max_eq_left (by linarith only [hmid_ge, ht])
      rw [hmax_eq L (hLu1.trans hu1d)] at hpL
      rw [max_eq_left (by linarith only [hmid_ge])] at hpd
      rw [hmax_eq u1 hu1d]
      have haff := affine4_ge_min (a1 := 0) (b1 := u0) (a2 := 1) (b2 := 0)
        (a3 := -1) (b3 := δ) (a4 := -1) (b4 := δ)
        (L := L) (U := δ / 2) (t := u1) hLu1 hu1d
        (by linarith only [hu0]) (by linarith only [hL0]) (by linarith only [hL0, hLu1, hu1d]) (by linarith only [hL0, hLu1, hu1d])
        (by linarith only [hu0]) (by linarith only [hL0, hLu1, hu1d]) (by linarith only [hL0, hLu1, hu1d]) (by linarith only [hL0, hLu1, hu1d])
      have hm : 1 < min ((0 * L + u0) * (1 * L + 0) * (-1 * L + δ) * (-1 * L + δ))
          ((0 * (δ / 2) + u0) * (1 * (δ / 2) + 0) * (-1 * (δ / 2) + δ) * (-1 * (δ / 2) + δ)) :=
        lt_min (lt_of_lt_of_eq' hpL (by ring)) (lt_of_lt_of_eq' hpd (by ring))
      exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
    · have hmid_le' : L < 2 * δ - T := lt_of_not_ge hmid_le
      have hmid_ge' : 2 * δ - T < δ / 2 := lt_of_not_ge hmid_ge
      have hp_mid := hpm hmid_le'.le hmid_ge'.le
      rcases le_or_gt u1 (2 * δ - T) with hu1_l | hu1_r
      · rw [max_eq_left (by linarith only [hu1_l])]
        rw [max_eq_left (by linarith only [hmid_le'])] at hpL
        have haff := affine4_ge_min (a1 := 0) (b1 := u0) (a2 := 1) (b2 := 0)
          (a3 := -1) (b3 := δ) (a4 := -1) (b4 := δ)
          (L := L) (U := 2 * δ - T) (t := u1) hLu1 hu1_l
          (by linarith only [hu0]) (by linarith only [hL0]) (by linarith only [hL0, hLu1, hu1d]) (by linarith only [hL0, hLu1, hu1d])
          (by linarith only [hu0]) (by linarith only [hL0, hmid_le']) (by linarith only [hL0, hLu1, hu1d, hmid_ge']) (by linarith only [hL0, hLu1, hu1d, hmid_ge'])
        have hm : 1 < min ((0 * L + u0) * (1 * L + 0) * (-1 * L + δ) * (-1 * L + δ))
            ((0 * (2 * δ - T) + u0) * (1 * (2 * δ - T) + 0) * (-1 * (2 * δ - T) + δ) * (-1 * (2 * δ - T) + δ)) :=
          lt_min (lt_of_lt_of_eq' hpL (by ring)) (lt_of_lt_of_eq' hp_mid (by ring))
        exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
      · rw [max_eq_right (by linarith only [hu1_r])]
        rw [max_eq_right (by linarith only [hmid_ge'])] at hpd
        have hTpos : 0 < T - δ := by linarith only [hL0, hLu1, hu1d, hmid_ge']
        have haff := affine4_ge_min (a1 := 0) (b1 := u0) (a2 := 1) (b2 := 0)
          (a3 := -1) (b3 := δ) (a4 := 0) (b4 := T - δ)
          (L := 2 * δ - T) (U := δ / 2) (t := u1) hu1_r.le hu1d
          (by linarith only [hu0]) (by linarith only [hL0, hmid_le']) (by linarith only [hTpos]) (by linarith only [hTpos])
          (by linarith only [hu0]) (by linarith only [hL0, hLu1, hu1d]) (by linarith only [hL0, hLu1, hu1d]) (by linarith only [hTpos])
        have hm : 1 < min ((0 * (2 * δ - T) + u0) * (1 * (2 * δ - T) + 0) * (-1 * (2 * δ - T) + δ) * (0 * (2 * δ - T) + (T - δ)))
            ((0 * (δ / 2) + u0) * (1 * (δ / 2) + 0) * (-1 * (δ / 2) + δ) * (0 * (δ / 2) + (T - δ))) :=
          lt_min (lt_of_lt_of_eq' hp_mid (by ring)) (lt_of_lt_of_eq' hpd (by ring))
        exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)

lemma pt1111_interp {δ Se ua ub u0 : ℝ} (hd1 : 1 < δ)
    (h12_ua : 1 / 2 ≤ ua) (huau : ua ≤ u0) (huub : u0 ≤ ub)
    (hgap : ∀ p ∈ bps1111 δ Se, p ≤ ua ∨ ub ≤ p)
    (hpa : pt1111 δ Se ua) (hpb : pt1111 δ Se ub) :
    pt1111 δ Se u0 := by
  rcases eq_or_lt_of_le huau with rfl | huau_lt
  · exact hpa
  rcases eq_or_lt_of_le huub with rfl | huub_lt
  · exact hpb
  have huab : ua ≤ ub := huau.trans huub
  have hua0 : 0 < ua := by linarith only [h12_ua]
  have hub0 : 0 < ub := hua0.trans_le huab
  dsimp [pt1111] at hpa hpb ⊢
  rcases hgap (δ / 2) (by simp [bps1111]) with hd_le | hd_ge
  · have hKm (t : ℝ) (ht : ua ≤ t) : max (max (1 / 2) (δ - t)) (δ / 2) = δ / 2 := by
      apply max_eq_right
      apply max_le (by linarith only [hd1]) (by linarith only [hd_le, ht])
    have hbr1 : 1 < u0 * (max (max (1 / 2) (δ - u0)) (δ / 2)) * (max (max (1 / 2) (δ - u0)) (δ / 2)) *
        max (max (max (1 / 2) (δ - u0)) (δ / 2)) (Se - 3 * u0 - 2 * max (max (1 / 2) (δ - u0)) (δ / 2)) := by
      rw [hKm u0 huau]
      have hpa1 := hpa.1; rw [hKm ua le_rfl] at hpa1
      have hpb1 := hpb.1; rw [hKm ub huab] at hpb1
      rcases hgap ((2 * Se - 3 * δ) / 6) (by simp [bps1111]) with hk1 | hk2
      · have hmx (t : ℝ) (ht : ua ≤ t) : max (δ / 2) (Se - 3 * t - 2 * (δ / 2)) = δ / 2 :=
          max_eq_left (by linarith only [hk1, ht])
        rw [hmx ua le_rfl] at hpa1; rw [hmx ub huab] at hpb1; rw [hmx u0 huau]
        have hp : 0 ≤ (δ / 2) * (δ / 2) * (δ / 2) := by positivity
        have hm : ua * ((δ / 2) * (δ / 2) * (δ / 2)) ≤ u0 * ((δ / 2) * (δ / 2) * (δ / 2)) :=
          mul_le_mul_of_nonneg_right huau hp
        have ha' : 1 < ua * ((δ / 2) * (δ / 2) * (δ / 2)) := lt_of_lt_of_eq' hpa1 (by ring)
        exact lt_of_lt_of_eq' (ha'.trans_le hm) (by ring)
      · have hmx (t : ℝ) (ht : t ≤ ub) : max (δ / 2) (Se - 3 * t - 2 * (δ / 2)) = Se - 3 * t - δ := by
          rw [max_eq_right (by linarith only [hk2, ht])]; ring
        rw [hmx ua huab] at hpa1; rw [hmx ub le_rfl] at hpb1; rw [hmx u0 huub]
        have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := 0) (b2 := δ / 2)
          (a3 := 0) (b3 := δ / 2) (a4 := -3) (b4 := Se - δ)
          (L := ua) (U := ub) (t := u0) huau huub
          (by linarith only [hua0]) (by linarith only [hd1]) (by linarith only [hd1]) (by linarith only [hk2, huab, hd1])
          (by linarith only [hub0]) (by linarith only [hd1]) (by linarith only [hd1]) (by linarith only [hk2, hd1])
        have hm : 1 < min ((1 * ua + 0) * (0 * ua + δ / 2) * (0 * ua + δ / 2) * (-3 * ua + (Se - δ)))
            ((1 * ub + 0) * (0 * ub + δ / 2) * (0 * ub + δ / 2) * (-3 * ub + (Se - δ))) :=
          lt_min (lt_of_lt_of_eq' hpa1 (by ring)) (lt_of_lt_of_eq' hpb1 (by ring))
        exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
    refine ⟨hbr1, fun hLu0 => ?_⟩
    have hpa_all : 1 < ua * max (1 / 2) (δ - ua) * (δ - max (1 / 2) (δ - ua)) * max (δ - max (1 / 2) (δ - ua)) (Se - 3 * ua - δ) ∧
        1 < ua * (δ / 2) * (δ / 2) * max (δ / 2) (Se - 3 * ua - δ) ∧
        (max (1 / 2) (δ - ua) ≤ 2 * δ - (Se - 3 * ua) → 2 * δ - (Se - 3 * ua) ≤ δ / 2 →
          1 < ua * (2 * δ - (Se - 3 * ua)) * (Se - 3 * ua - δ) * (Se - 3 * ua - δ)) := by
      by_cases hLua : max (1 / 2) (δ - ua) < δ / 2
      · exact hpa.2 hLua
      · have heq_ua : ua = δ / 2 := by
          have : δ / 2 ≤ max (1 / 2) (δ - ua) := le_of_not_gt hLua
          rcases max_choice (1 / 2) (δ - ua) with hm | hm <;> rw [hm] at this <;> linarith only [this, hd_le, hd1]
        have hpa1 := hpa.1
        subst heq_ua
        have hdd2 : δ - δ / 2 = δ / 2 := by ring
        have hL_eq : max (1 / 2) (δ - δ / 2) = δ / 2 := by
          rw [hdd2]; exact max_eq_right (by linarith only [hd1])
        rw [hL_eq] at hpa1 ⊢
        rw [max_self] at hpa1
        rw [hdd2]
        have h1 : 1 < δ / 2 * (δ / 2) * (δ / 2) * max (δ / 2) (Se - 3 * (δ / 2) - δ) := by
          have heq2 : Se - 3 * (δ / 2) - 2 * (δ / 2) = Se - 3 * (δ / 2) - δ := by ring
          rwa [heq2] at hpa1
        refine ⟨h1, h1, fun h1' h2' => ?_⟩
        have heqT : 2 * δ - (Se - 3 * (δ / 2)) = δ / 2 := le_antisymm h2' h1'
        have heqT2 : Se - 3 * (δ / 2) - δ = δ / 2 := by linarith only [heqT]
        rw [heqT, heqT2]
        rw [heqT2, max_self] at h1
        exact h1
    have hLub : max (1 / 2) (δ - ub) < δ / 2 := by
      have : max (1 / 2) (δ - ub) ≤ max (1 / 2) (δ - u0) := max_le_max le_rfl (by linarith only [huub])
      exact this.trans_lt hLu0
    have hpb_all := hpb.2 hLub
    have hp_d2 : 1 < u0 * (δ / 2) * (δ / 2) * max (δ / 2) (Se - 3 * u0 - δ) := by
      have ha2 := hpa_all.2.1; have hb2 := hpb_all.2.1
      rcases hgap ((2 * Se - 3 * δ) / 6) (by simp [bps1111]) with hk1 | hk2
      · rw [max_eq_left (by linarith only [hk1])] at ha2
        rw [max_eq_left (by linarith only [hk1, huau])]
        have hp : 0 ≤ (δ / 2) * (δ / 2) * (δ / 2) := by positivity
        have hm := mul_le_mul_of_nonneg_right huau hp
        have ha' : 1 < ua * ((δ / 2) * (δ / 2) * (δ / 2)) := lt_of_lt_of_eq' ha2 (by ring)
        exact lt_of_lt_of_eq' (ha'.trans_le hm) (by ring)
      · rw [max_eq_right (by linarith only [hk2, huab])] at ha2
        rw [max_eq_right (by linarith only [hk2])] at hb2
        rw [max_eq_right (by linarith only [hk2, huub])]
        have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := 0) (b2 := δ / 2)
          (a3 := 0) (b3 := δ / 2) (a4 := -3) (b4 := Se - δ)
          (L := ua) (U := ub) (t := u0) huau huub
          (by linarith only [hua0]) (by linarith only [hd1]) (by linarith only [hd1]) (by linarith only [hk2, huab, hd1])
          (by linarith only [hub0]) (by linarith only [hd1]) (by linarith only [hd1]) (by linarith only [hk2, hd1])
        have hm : 1 < min ((1 * ua + 0) * (0 * ua + δ / 2) * (0 * ua + δ / 2) * (-3 * ua + (Se - δ)))
            ((1 * ub + 0) * (0 * ub + δ / 2) * (0 * ub + δ / 2) * (-3 * ub + (Se - δ))) :=
          lt_min (lt_of_lt_of_eq' ha2 (by ring)) (lt_of_lt_of_eq' hb2 (by ring))
        exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
    rcases hgap (δ - 1 / 2) (by simp [bps1111]) with hL_half | hL_du
    · have hLt (t : ℝ) (ht : ua ≤ t) : max (1 / 2) (δ - t) = 1 / 2 :=
        max_eq_left (by linarith only [hL_half, ht])
      have hp_L : 1 < u0 * max (1 / 2) (δ - u0) * (δ - max (1 / 2) (δ - u0)) * max (δ - max (1 / 2) (δ - u0)) (Se - 3 * u0 - δ) := by
        have ha1 := hpa_all.1; rw [hLt ua le_rfl] at ha1
        have hb1 := hpb_all.1; rw [hLt ub huab] at hb1
        rw [hLt u0 huau]
        rcases hgap ((2 * Se - 4 * δ + 1) / 6) (by simp [bps1111]) with hk1 | hk2
        · rw [max_eq_left (by linarith only [hk1])] at ha1
          rw [max_eq_left (by linarith only [hk1, huau])]
          have hp : 0 ≤ (1 / 2 : ℝ) * (δ - 1 / 2) * (δ - 1 / 2) :=
            mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hd1])) (by linarith only [hd1])
          have hm := mul_le_mul_of_nonneg_right huau hp
          have ha' : 1 < ua * ((1 / 2) * (δ - 1 / 2) * (δ - 1 / 2)) := lt_of_lt_of_eq' ha1 (by ring)
          exact lt_of_lt_of_eq' (ha'.trans_le hm) (by ring)
        · rw [max_eq_right (by linarith only [hk2, huab])] at ha1
          rw [max_eq_right (by linarith only [hk2])] at hb1
          rw [max_eq_right (by linarith only [hk2, huub])]
          have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := 0) (b2 := 1 / 2)
            (a3 := 0) (b3 := δ - 1 / 2) (a4 := -3) (b4 := Se - δ)
            (L := ua) (U := ub) (t := u0) huau huub
            (by linarith only [hua0]) (by norm_num) (by linarith only [hd1]) (by linarith only [hk2, huab, hd1])
            (by linarith only [hub0]) (by norm_num) (by linarith only [hd1]) (by linarith only [hk2, hd1])
          have hm : 1 < min ((1 * ua + 0) * (0 * ua + 1 / 2) * (0 * ua + (δ - 1 / 2)) * (-3 * ua + (Se - δ)))
              ((1 * ub + 0) * (0 * ub + 1 / 2) * (0 * ub + (δ - 1 / 2)) * (-3 * ub + (Se - δ))) :=
            lt_min (lt_of_lt_of_eq' ha1 (by ring)) (lt_of_lt_of_eq' hb1 (by ring))
          exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
      refine ⟨hp_L, hp_d2, fun hm1 hm2 => ?_⟩
      rw [hLt u0 huau] at hm1
      have ha_m1 : max (1 / 2) (δ - ua) ≤ 2 * δ - (Se - 3 * ua) := by
        rw [hLt ua le_rfl]
        rcases hgap ((2 * Se - 4 * δ + 1) / 6) (by simp [bps1111]) with hk1 | hk2
        · linarith only [hk1]
        · exfalso; linarith only [hk2, hm1, huub_lt]
      have hb_m1 : max (1 / 2) (δ - ub) ≤ 2 * δ - (Se - 3 * ub) := by
        rw [hLt ub huab]; linarith only [hm1, huub]
      have ha_m2 : 2 * δ - (Se - 3 * ua) ≤ δ / 2 := by linarith only [hm2, huau]
      have hb_m2 : 2 * δ - (Se - 3 * ub) ≤ δ / 2 := by
        rcases hgap ((2 * Se - 3 * δ) / 6) (by simp [bps1111]) with hk1 | hk2
        · exfalso; linarith only [hk1, hm2, huau_lt]
        · linarith only [hk2]
      have ham := hpa_all.2.2 ha_m1 ha_m2
      have hbm := hpb_all.2.2 hb_m1 hb_m2
      have hTa : 0 < Se - 3 * ua - δ := by linarith only [ha_m2, hd1]
      have hTb : 0 < Se - 3 * ub - δ := by linarith only [hb_m2, hd1]
      have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := 3) (b2 := 2 * δ - Se)
        (a3 := -3) (b3 := Se - δ) (a4 := -3) (b4 := Se - δ)
        (L := ua) (U := ub) (t := u0) huau huub
        (by linarith only [hua0]) (by rw [hLt ua le_rfl] at ha_m1; linarith only [ha_m1]) (by linarith only [hTa]) (by linarith only [hTa])
        (by linarith only [hub0]) (by rw [hLt ub huab] at hb_m1; linarith only [hb_m1]) (by linarith only [hTb]) (by linarith only [hTb])
      have hm : 1 < min ((1 * ua + 0) * (3 * ua + (2 * δ - Se)) * (-3 * ua + (Se - δ)) * (-3 * ua + (Se - δ)))
          ((1 * ub + 0) * (3 * ub + (2 * δ - Se)) * (-3 * ub + (Se - δ)) * (-3 * ub + (Se - δ))) :=
        lt_min (lt_of_lt_of_eq' ham (by ring)) (lt_of_lt_of_eq' hbm (by ring))
      exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
    · have hLt (t : ℝ) (ht : t ≤ ub) : max (1 / 2) (δ - t) = δ - t :=
        max_eq_right (by linarith only [hL_du, ht])
      have hp_L : 1 < u0 * max (1 / 2) (δ - u0) * (δ - max (1 / 2) (δ - u0)) * max (δ - max (1 / 2) (δ - u0)) (Se - 3 * u0 - δ) := by
        have ha1 := hpa_all.1; rw [hLt ua huab, sub_sub_cancel] at ha1
        have hb1 := hpb_all.1; rw [hLt ub le_rfl, sub_sub_cancel] at hb1
        rw [hLt u0 huub, sub_sub_cancel]
        rcases hgap ((Se - δ) / 4) (by simp [bps1111]) with hk1 | hk2
        · rw [max_eq_left (by linarith only [hk1])] at ha1
          rw [max_eq_left (by linarith only [hk1, huab])] at hb1
          rw [max_eq_left (by linarith only [hk1, huau])]
          have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := -1) (b2 := δ)
            (a3 := 1) (b3 := 0) (a4 := 1) (b4 := 0)
            (L := ua) (U := ub) (t := u0) huau huub
            (by linarith only [hua0]) (by linarith only [hL_du, huab]) (by linarith only [hua0]) (by linarith only [hua0])
            (by linarith only [hub0]) (by linarith only [hL_du]) (by linarith only [hub0]) (by linarith only [hub0])
          have hm : 1 < min ((1 * ua + 0) * (-1 * ua + δ) * (1 * ua + 0) * (1 * ua + 0))
              ((1 * ub + 0) * (-1 * ub + δ) * (1 * ub + 0) * (1 * ub + 0)) :=
            lt_min (lt_of_lt_of_eq' ha1 (by ring)) (lt_of_lt_of_eq' hb1 (by ring))
          exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
        · rw [max_eq_right (by linarith only [hk2, huab])] at ha1
          rw [max_eq_right (by linarith only [hk2])] at hb1
          rw [max_eq_right (by linarith only [hk2, huub])]
          have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := -1) (b2 := δ)
            (a3 := 1) (b3 := 0) (a4 := -3) (b4 := Se - δ)
            (L := ua) (U := ub) (t := u0) huau huub
            (by linarith only [hua0]) (by linarith only [hL_du, huab]) (by linarith only [hua0]) (by linarith only [hk2, huab, hua0])
            (by linarith only [hub0]) (by linarith only [hL_du]) (by linarith only [hub0]) (by linarith only [hk2, hub0])
          have hm : 1 < min ((1 * ua + 0) * (-1 * ua + δ) * (1 * ua + 0) * (-3 * ua + (Se - δ)))
              ((1 * ub + 0) * (-1 * ub + δ) * (1 * ub + 0) * (-3 * ub + (Se - δ))) :=
            lt_min (lt_of_lt_of_eq' ha1 (by ring)) (lt_of_lt_of_eq' hb1 (by ring))
          exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
      refine ⟨hp_L, hp_d2, fun hm1 hm2 => ?_⟩
      rw [hLt u0 huub] at hm1
      have ha_m1 : max (1 / 2) (δ - ua) ≤ 2 * δ - (Se - 3 * ua) := by
        rw [hLt ua huab]
        rcases hgap ((Se - δ) / 4) (by simp [bps1111]) with hk1 | hk2
        · linarith only [hk1]
        · exfalso; linarith only [hk2, hm1, huub_lt]
      have hb_m1 : max (1 / 2) (δ - ub) ≤ 2 * δ - (Se - 3 * ub) := by
        rw [hLt ub le_rfl]; linarith only [hm1, huub]
      have ha_m2 : 2 * δ - (Se - 3 * ua) ≤ δ / 2 := by linarith only [hm2, huau]
      have hb_m2 : 2 * δ - (Se - 3 * ub) ≤ δ / 2 := by
        rcases hgap ((2 * Se - 3 * δ) / 6) (by simp [bps1111]) with hk1 | hk2
        · exfalso; linarith only [hk1, hm2, huau_lt]
        · linarith only [hk2]
      have ham := hpa_all.2.2 ha_m1 ha_m2
      have hbm := hpb_all.2.2 hb_m1 hb_m2
      have hTa : 0 < Se - 3 * ua - δ := by linarith only [ha_m2, hd1]
      have hTb : 0 < Se - 3 * ub - δ := by linarith only [hb_m2, hd1]
      have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := 3) (b2 := 2 * δ - Se)
        (a3 := -3) (b3 := Se - δ) (a4 := -3) (b4 := Se - δ)
        (L := ua) (U := ub) (t := u0) huau huub
        (by linarith only [hua0]) (by rw [hLt ua huab] at ha_m1; linarith only [ha_m1, hL_du, huab]) (by linarith only [hTa]) (by linarith only [hTa])
        (by linarith only [hub0]) (by rw [hLt ub le_rfl] at hb_m1; linarith only [hb_m1, hL_du]) (by linarith only [hTb]) (by linarith only [hTb])
      have hm : 1 < min ((1 * ua + 0) * (3 * ua + (2 * δ - Se)) * (-3 * ua + (Se - δ)) * (-3 * ua + (Se - δ)))
          ((1 * ub + 0) * (3 * ub + (2 * δ - Se)) * (-3 * ub + (Se - δ)) * (-3 * ub + (Se - δ))) :=
        lt_min (lt_of_lt_of_eq' ham (by ring)) (lt_of_lt_of_eq' hbm (by ring))
      exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
  · have hLt (t : ℝ) (ht : t ≤ ub) : max (1 / 2) (δ - t) = δ - t :=
      max_eq_right (by linarith only [hd_ge, ht, hd1])
    have hKm (t : ℝ) (ht : t ≤ ub) : max (max (1 / 2) (δ - t)) (δ / 2) = δ - t := by
      rw [hLt t ht]; exact max_eq_left (by linarith only [hd_ge, ht])
    refine ⟨?_, fun hLu0 => absurd hLu0 (by rw [hLt u0 huub]; linarith only [hd_ge, huub])⟩
    have ha1 := hpa.1; rw [hKm ua huab] at ha1
    have hb1 := hpb.1; rw [hKm ub le_rfl] at hb1
    rw [hKm u0 huub]
    by_cases hS : Se ≤ 3 * δ
    · have hmx (t : ℝ) : max (δ - t) (Se - 3 * t - 2 * (δ - t)) = δ - t :=
        max_eq_left (by linarith only [hS])
      rw [hmx ua] at ha1; rw [hmx ub] at hb1; rw [hmx u0]
      have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := -1) (b2 := δ)
        (a3 := -1) (b3 := δ) (a4 := -1) (b4 := δ)
        (L := ua) (U := ub) (t := u0) huau huub
        (by linarith only [hua0]) (by linarith only [hd_ge, huab, hd1]) (by linarith only [hd_ge, huab, hd1]) (by linarith only [hd_ge, huab, hd1])
        (by linarith only [hub0]) (by linarith only [hd_ge, hd1]) (by linarith only [hd_ge, hd1]) (by linarith only [hd_ge, hd1])
      have hm : 1 < min ((1 * ua + 0) * (-1 * ua + δ) * (-1 * ua + δ) * (-1 * ua + δ))
          ((1 * ub + 0) * (-1 * ub + δ) * (-1 * ub + δ) * (-1 * ub + δ)) :=
        lt_min (lt_of_lt_of_eq' ha1 (by ring)) (lt_of_lt_of_eq' hb1 (by ring))
      exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)
    · have hmx (t : ℝ) : max (δ - t) (Se - 3 * t - 2 * (δ - t)) = -1 * t + (Se - 2 * δ) := by
        rw [max_eq_right (by linarith only [hS])]; ring
      rw [hmx ua] at ha1; rw [hmx ub] at hb1; rw [hmx u0]
      have haff := affine4_ge_min (a1 := 1) (b1 := 0) (a2 := -1) (b2 := δ)
        (a3 := -1) (b3 := δ) (a4 := -1) (b4 := Se - 2 * δ)
        (L := ua) (U := ub) (t := u0) huau huub
        (by linarith only [hua0]) (by linarith only [hd_ge, huab, hd1]) (by linarith only [hd_ge, huab, hd1]) (by linarith only [hS, hd_ge, huab, hd1])
        (by linarith only [hub0]) (by linarith only [hd_ge, hd1]) (by linarith only [hd_ge, hd1]) (by linarith only [hS, hd_ge, hd1])
      have hm : 1 < min ((1 * ua + 0) * (-1 * ua + δ) * (-1 * ua + δ) * (-1 * ua + (Se - 2 * δ)))
          ((1 * ub + 0) * (-1 * ub + δ) * (-1 * ub + δ) * (-1 * ub + (Se - 2 * δ))) :=
        lt_min (lt_of_lt_of_eq' ha1 (by ring)) (lt_of_lt_of_eq' hb1 (by ring))
      exact lt_of_lt_of_eq' (hm.trans_le haff) (by ring)

lemma cover_1111 (r0 r1 r2 r3 : ℂ) {δ Se : ℝ}
    (hd1 : 1 < δ) (_hSe6 : 6 < Se)
    (he01 : δ ≤ ‖r0 - r1‖) (he02 : δ ≤ ‖r0 - r2‖) (he03 : δ ≤ ‖r0 - r3‖)
    (he12 : δ ≤ ‖r1 - r2‖) (he13 : δ ≤ ‖r1 - r3‖) (he23 : δ ≤ ‖r2 - r3‖)
    (hSe : Se ≤ ‖r0 - r1‖ + ‖r0 - r2‖ + ‖r0 - r3‖)
    (hbps : ∀ p ∈ bps1111 δ Se,
      1 / 2 ≤ p → p ≤ max (1 / 2) (max (δ - 1 / 2) (Se / 3)) → pt1111 δ Se p) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - r0‖ * ‖w - r1‖ * ‖w - r2‖ * ‖w - r3‖ ≤ 1} 2 ι) := by
  apply finite_cover _ (Fin 4) ![r0, r1, r2, r3] (fun _ => 1 / 2)
  · intro _; norm_num
  · norm_num [Fin.sum_univ_four]
  · intro w hw
    change ‖w - r0‖ * ‖w - r1‖ * ‖w - r2‖ * ‖w - r3‖ ≤ 1 at hw
    by_cases h0 : ‖w - r0‖ ≤ 1 / 2
    · exact ⟨0, h0⟩
    by_cases h1 : ‖w - r1‖ ≤ 1 / 2
    · exact ⟨1, h1⟩
    by_cases h2 : ‖w - r2‖ ≤ 1 / 2
    · exact ⟨2, h2⟩
    by_cases h3 : ‖w - r3‖ ≤ 1 / 2
    · exact ⟨3, h3⟩
    exfalso
    set u0 := ‖w - r0‖
    have hu0_gt : 1 / 2 < u0 := lt_of_not_ge h0
    have hu0_pos : 0 < u0 := by linarith only [hu0_gt]
    have tr (p q : ℂ) : ‖p - q‖ ≤ ‖w - p‖ + ‖w - q‖ := by
      simpa only [dist_eq_norm, norm_sub_rev p w] using dist_triangle p w q
    obtain ⟨u1, u2, u3, h12, h23, hsum3, hprod3, hmin1, hmin12⟩ :=
      sort3_exists ‖w - r1‖ ‖w - r2‖ ‖w - r3‖
    have hL : max (1 / 2) (δ - u0) ≤ u1 := by
      apply hmin1
      · exact max_le (lt_of_not_ge h1).le (by have := he01.trans (tr r0 r1); linarith only [this])
      · exact max_le (lt_of_not_ge h2).le (by have := he02.trans (tr r0 r2); linarith only [this])
      · exact max_le (lt_of_not_ge h3).le (by have := he03.trans (tr r0 r3); linarith only [this])
    have hu12_d : δ ≤ u1 + u2 := hmin12 δ
      (he12.trans (tr r1 r2)) (he13.trans (tr r1 r3)) (he23.trans (tr r2 r3))
    have hT : Se - 3 * u0 ≤ u1 + u2 + u3 := by
      have t1 := tr r0 r1; have t2 := tr r0 r2; have t3 := tr r0 r3
      linarith only [hSe, t1, t2, t3, hsum3]
    set u0_inf := max (1 / 2) (max (δ - 1 / 2) (Se / 3))
    have h12_uinf : 1 / 2 ≤ u0_inf := le_max_left _ _
    have hdm_uinf : δ - 1 / 2 ≤ u0_inf := (le_max_left (δ - 1 / 2) (Se / 3)).trans (le_max_right (1 / 2) _)
    have hs3_uinf : Se / 3 ≤ u0_inf := (le_max_right (δ - 1 / 2) (Se / 3)).trans (le_max_right (1 / 2) _)
    have hpt_u0 : pt1111 δ Se u0 := by
      rcases le_or_gt u0_inf u0 with hu0_big | hu0_mid
      · have hpinf := hbps u0_inf (by simp [bps1111, u0_inf]) h12_uinf le_rfl
        dsimp [pt1111] at hpinf ⊢
        have hL_u0 : max (1 / 2) (δ - u0) = 1 / 2 := max_eq_left (by linarith only [hdm_uinf, hu0_big])
        have hL_inf : max (1 / 2) (δ - u0_inf) = 1 / 2 := max_eq_left (by linarith only [hdm_uinf])
        have hT_le0 : Se - 3 * u0 ≤ 0 := by linarith only [hs3_uinf, hu0_big]
        have hTi_le0 : Se - 3 * u0_inf ≤ 0 := by linarith only [hs3_uinf]
        have hKm0 : max (1 / 2) (δ / 2) = δ / 2 := max_eq_right (by linarith only [hd1])
        rw [hL_u0, hKm0]
        rw [hL_inf, hKm0] at hpinf
        have hmx1 : max (δ / 2) (Se - 3 * u0 - 2 * (δ / 2)) = δ / 2 :=
          max_eq_left (by linarith only [hT_le0, hd1])
        have hmxi1 : max (δ / 2) (Se - 3 * u0_inf - 2 * (δ / 2)) = δ / 2 :=
          max_eq_left (by linarith only [hTi_le0, hd1])
        rw [hmx1]; rw [hmxi1] at hpinf
        refine ⟨?_, fun _ => ?_⟩
        · have hp : 0 ≤ (δ / 2) * (δ / 2) * (δ / 2) := by positivity
          have hm := mul_le_mul_of_nonneg_right hu0_big hp
          have hi' : 1 < u0_inf * ((δ / 2) * (δ / 2) * (δ / 2)) := lt_of_lt_of_eq' hpinf.1 (by ring)
          exact lt_of_lt_of_eq' (hi'.trans_le hm) (by ring)
        · have hin := hpinf.2 (by linarith only [hd1])
          have hmx2 : max (δ - 1 / 2) (Se - 3 * u0 - δ) = δ - 1 / 2 :=
            max_eq_left (by linarith only [hT_le0, hd1])
          have hmxi2 : max (δ - 1 / 2) (Se - 3 * u0_inf - δ) = δ - 1 / 2 :=
            max_eq_left (by linarith only [hTi_le0, hd1])
          have hmx3 : max (δ / 2) (Se - 3 * u0 - δ) = δ / 2 :=
            max_eq_left (by linarith only [hT_le0, hd1])
          have hmxi3 : max (δ / 2) (Se - 3 * u0_inf - δ) = δ / 2 :=
            max_eq_left (by linarith only [hTi_le0, hd1])
          rw [hmx2, hmx3]
          rw [hmxi2, hmxi3] at hin
          refine ⟨?_, ?_, fun _ hm2 => absurd hm2 (by linarith only [hT_le0, hd1])⟩
          · have hp : 0 ≤ (1 / 2 : ℝ) * (δ - 1 / 2) * (δ - 1 / 2) :=
              mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hd1])) (by linarith only [hd1])
            have hm := mul_le_mul_of_nonneg_right hu0_big hp
            have hi' : 1 < u0_inf * ((1 / 2) * (δ - 1 / 2) * (δ - 1 / 2)) := lt_of_lt_of_eq' hin.1 (by ring)
            exact lt_of_lt_of_eq' (hi'.trans_le hm) (by ring)
          · have hp : 0 ≤ (δ / 2) * (δ / 2) * (δ / 2) := by positivity
            have hm := mul_le_mul_of_nonneg_right hu0_big hp
            have hi' : 1 < u0_inf * ((δ / 2) * (δ / 2) * (δ / 2)) := lt_of_lt_of_eq' hin.2.1 (by ring)
            exact lt_of_lt_of_eq' (hi'.trans_le hm) (by ring)
      · obtain ⟨ua, hua_mem, ub, hub_mem, h12ua, huau, huub, hubinf, hgap⟩ :=
          adjacent_breakpoints (bps1111 δ Se) (by simp [bps1111]) (by simp [bps1111, u0_inf]) hu0_gt.le hu0_mid.le
        exact pt1111_interp hd1 h12ua huau huub hgap
          (hbps ua hua_mem h12ua (huau.trans (huub.trans hubinf)))
          (hbps ub hub_mem (h12ua.trans (huau.trans huub)) hubinf)
    dsimp [pt1111] at hpt_u0
    set L := max (1 / 2) (δ - u0)
    set Km := max L (δ / 2)
    set T := Se - 3 * u0
    have hprod_eq : ‖w - r0‖ * ‖w - r1‖ * ‖w - r2‖ * ‖w - r3‖ = u0 * (u1 * u2 * u3) := by
      have : u0 * ‖w - r1‖ * ‖w - r2‖ * ‖w - r3‖ = u0 * (‖w - r1‖ * ‖w - r2‖ * ‖w - r3‖) := by ring
      dsimp [u0] at this; rw [this, ← hprod3]
    rcases le_or_gt (δ / 2) u1 with hu1_big | hu1_small
    · have hu1K : Km ≤ u1 := max_le hL hu1_big
      have hu2K : Km ≤ u2 := hu1K.trans h12
      have hu3K : Km ≤ u3 := hu2K.trans h23
      have hKm_pos : 0 < Km := by dsimp [Km]; linarith only [le_max_right L (δ / 2), hd1]
      have h3_est : Km * Km * max Km (T - 2 * Km) ≤ u1 * u2 * u3 := by
        rcases max_choice Km (T - 2 * Km) with hm | hm
        · rw [hm]
          exact mul_le_mul (mul_le_mul hu1K hu2K hKm_pos.le (hKm_pos.le.trans hu1K))
            hu3K hKm_pos.le (mul_nonneg (hKm_pos.le.trans hu1K) (hKm_pos.le.trans hu2K))
        · rw [hm]
          set x := u1 - Km; set y := u2 - Km; set z := u3 - Km
          have hx : 0 ≤ x := by dsimp [x]; linarith only [hu1K]
          have hy : 0 ≤ y := by dsimp [y]; linarith only [hu2K]
          have hz : 0 ≤ z := by dsimp [z]; linarith only [hu3K]
          have hxyz : T - 3 * Km ≤ x + y + z := by dsimp [x, y, z]; linarith only [hT]
          have heq : u1 * u2 * u3 = Km ^ 3 + Km ^ 2 * (x + y + z) + Km * (x * y + x * z + y * z) + x * y * z := by
            dsimp [x, y, z]; ring
          have hp1 : 0 ≤ Km * (x * y + x * z + y * z) := by positivity
          have hp2 : 0 ≤ x * y * z := by positivity
          have hp3 : Km ^ 2 * (T - 3 * Km) ≤ Km ^ 2 * (x + y + z) :=
            mul_le_mul_of_nonneg_left hxyz (by positivity)
          have hId : Km * Km * (T - 2 * Km) = Km ^ 3 + Km ^ 2 * (T - 3 * Km) := by ring
          linarith only [heq, hp1, hp2, hp3, hId]
      have hm := mul_le_mul_of_nonneg_left h3_est hu0_pos.le
      have h1lt : 1 < u0 * (Km * Km * max Km (T - 2 * Km)) := lt_of_lt_of_eq' hpt_u0.1 (by ring)
      linarith only [hw, hprod_eq, hm, h1lt]
    · have hLd : L < δ / 2 := hL.trans_lt hu1_small
      have hbr2 := hpt_u0.2 hLd
      have hL0 : 0 < L := by dsimp [L]; linarith only [le_max_left (1 / 2) (δ - u0)]
      have h1_u1 := u1_branch2_min hu0_pos hL0 hL hu1_small.le hbr2.1 hbr2.2.1 hbr2.2.2
      have hu2_b : δ - u1 ≤ u2 := by linarith only [hu12_d]
      have hu3_b : δ - u1 ≤ u3 := hu2_b.trans h23
      have hb_pos : 0 < δ - u1 := by linarith only [hu1_small, hd1]
      have h23_est : (δ - u1) * max (δ - u1) (T - δ) ≤ u2 * u3 := by
        rcases max_choice (δ - u1) (T - δ) with hm | hm
        · rw [hm]; exact mul_le_mul hu2_b hu3_b hb_pos.le (hb_pos.le.trans hu2_b)
        · rw [hm]
          set x := u2 - (δ - u1); set y := u3 - (δ - u1)
          have hx : 0 ≤ x := by dsimp [x]; linarith only [hu2_b]
          have hy : 0 ≤ y := by dsimp [y]; linarith only [hu3_b]
          have hxy : T - 2 * δ + u1 ≤ x + y := by dsimp [x, y]; linarith only [hT]
          have heq : u2 * u3 = (δ - u1) ^ 2 + (δ - u1) * (x + y) + x * y := by dsimp [x, y]; ring
          have hp1 : 0 ≤ x * y := mul_nonneg hx hy
          have hp2 : (δ - u1) * (T - 2 * δ + u1) ≤ (δ - u1) * (x + y) :=
            mul_le_mul_of_nonneg_left hxy hb_pos.le
          have hId : (δ - u1) * (T - δ) = (δ - u1) ^ 2 + (δ - u1) * (T - 2 * δ + u1) := by ring
          linarith only [heq, hp1, hp2, hId]
      have hu01_pos : 0 ≤ u0 * u1 := mul_nonneg hu0_pos.le (hL0.le.trans hL)
      have hm := mul_le_mul_of_nonneg_left h23_est hu01_pos
      have h1lt : 1 < u0 * u1 * ((δ - u1) * max (δ - u1) (T - δ)) := lt_of_lt_of_eq' h1_u1 (by ring)
      have hassoc : u0 * u1 * (u2 * u3) = u0 * (u1 * u2 * u3) := by ring
      rw [hassoc] at hm
      linarith only [hw, hprod_eq, hm, h1lt]



/- ## Quartic Root Ordering and Parallelogram Identities -/

def IsOrdered (a b0 c d : ℂ) : Prop :=
  ‖a - b0‖ ≤ ‖a - c‖ ∧ ‖a - b0‖ ≤ ‖a - d‖ ∧
  ‖a - b0‖ ≤ ‖b0 - c‖ ∧ ‖a - b0‖ ≤ ‖b0 - d‖ ∧
  ‖a - b0‖ ≤ ‖c - d‖ ∧
  ‖(a + b0) / 2 - c‖ ≤ ‖(a + b0) / 2 - d‖ ∧
  ‖b0 - (a + b0 + c + d) / 4‖ ≤ ‖a - (a + b0 + c + d) / 4‖

lemma order_roots4 (r0 r1 r2 r3 : ℂ) :
    ∃ a b0 c d : ℂ, IsOrdered a b0 c d ∧
      ∀ w : ℂ, ‖w - r0‖ * ‖w - r1‖ * ‖w - r2‖ * ‖w - r3‖ =
               ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ := by
  let P : Fin 6 → ℂ × ℂ × ℂ × ℂ :=
    ![(r0, r1, r2, r3), (r0, r2, r1, r3), (r0, r3, r1, r2),
      (r1, r2, r0, r3), (r1, r3, r0, r2), (r2, r3, r0, r1)]
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin 6 => ‖(P k).1 - (P k).2.1‖) Finset.univ_nonempty
  have hmin (k : Fin 6) : ‖(P i).1 - (P i).2.1‖ ≤ ‖(P k).1 - (P k).2.1‖ :=
    hi k (Finset.mem_univ k)
  have hstep1 : ∃ a1 b1 c1 d1 : ℂ,
      ‖a1 - b1‖ ≤ ‖a1 - c1‖ ∧ ‖a1 - b1‖ ≤ ‖a1 - d1‖ ∧
      ‖a1 - b1‖ ≤ ‖b1 - c1‖ ∧ ‖a1 - b1‖ ≤ ‖b1 - d1‖ ∧
      ‖a1 - b1‖ ≤ ‖c1 - d1‖ ∧
      ∀ w : ℂ, ‖w - r0‖ * ‖w - r1‖ * ‖w - r2‖ * ‖w - r3‖ =
               ‖w - a1‖ * ‖w - b1‖ * ‖w - c1‖ * ‖w - d1‖ := by
    have h0 := hmin 0; have h1 := hmin 1; have h2 := hmin 2
    have h3 := hmin 3; have h4 := hmin 4; have h5 := hmin 5
    fin_cases i
    · exact ⟨r0, r1, r2, r3, h1, h2, h3, h4, h5, fun _ => by ring⟩
    · refine ⟨r0, r2, r1, r3, h0, h2, ?_, h5, h4, fun _ => by ring⟩
      rw [norm_sub_rev r2 r1]; exact h3
    · refine ⟨r0, r3, r1, r2, h0, h1, ?_, ?_, h3, fun _ => by ring⟩
      · rw [norm_sub_rev r3 r1]; exact h4
      · rw [norm_sub_rev r3 r2]; exact h5
    · refine ⟨r1, r2, r0, r3, ?_, h4, ?_, h5, h2, fun _ => by ring⟩
      · rw [norm_sub_rev r1 r0]; exact h0
      · rw [norm_sub_rev r2 r0]; exact h1
    · refine ⟨r1, r3, r0, r2, ?_, h3, ?_, ?_, h1, fun _ => by ring⟩
      · rw [norm_sub_rev r1 r0]; exact h0
      · rw [norm_sub_rev r3 r0]; exact h2
      · rw [norm_sub_rev r3 r2]; exact h5
    · refine ⟨r2, r3, r0, r1, ?_, ?_, ?_, ?_, h0, fun _ => by ring⟩
      · rw [norm_sub_rev r2 r0]; exact h1
      · rw [norm_sub_rev r2 r1]; exact h3
      · rw [norm_sub_rev r3 r0]; exact h2
      · rw [norm_sub_rev r3 r1]; exact h4
  obtain ⟨a1, b1, c1, d1, hab_ac, hab_ad, hab_bc, hab_bd, hab_cd, hprod1⟩ := hstep1
  have hstep2 : ∃ c2 d2 : ℂ,
      ‖a1 - b1‖ ≤ ‖a1 - c2‖ ∧ ‖a1 - b1‖ ≤ ‖a1 - d2‖ ∧
      ‖a1 - b1‖ ≤ ‖b1 - c2‖ ∧ ‖a1 - b1‖ ≤ ‖b1 - d2‖ ∧
      ‖a1 - b1‖ ≤ ‖c2 - d2‖ ∧
      ‖(a1 + b1) / 2 - c2‖ ≤ ‖(a1 + b1) / 2 - d2‖ ∧
      ∀ w : ℂ, ‖w - r0‖ * ‖w - r1‖ * ‖w - r2‖ * ‖w - r3‖ =
               ‖w - a1‖ * ‖w - b1‖ * ‖w - c2‖ * ‖w - d2‖ := by
    rcases le_total ‖(a1 + b1) / 2 - c1‖ ‖(a1 + b1) / 2 - d1‖ with hcd | hdc
    · exact ⟨c1, d1, hab_ac, hab_ad, hab_bc, hab_bd, hab_cd, hcd, hprod1⟩
    · refine ⟨d1, c1, hab_ad, hab_ac, hab_bd, hab_bc, ?_, hdc, fun w => by rw [hprod1 w]; ring⟩
      rw [norm_sub_rev d1 c1]; exact hab_cd
  obtain ⟨c2, d2, h_ac, h_ad, h_bc, h_bd, h_cd, h_ucd, hprod2⟩ := hstep2
  rcases le_total ‖b1 - (a1 + b1 + c2 + d2) / 4‖ ‖a1 - (a1 + b1 + c2 + d2) / 4‖ with hba | hab
  · exact ⟨a1, b1, c2, d2, ⟨h_ac, h_ad, h_bc, h_bd, h_cd, h_ucd, hba⟩, hprod2⟩
  · refine ⟨b1, a1, c2, d2, ?_, fun w => by rw [hprod2 w]; ring⟩
    have hns : ‖b1 - a1‖ = ‖a1 - b1‖ := norm_sub_rev b1 a1
    have hp1 : (b1 + a1) / (2 : ℂ) = (a1 + b1) / 2 := by ring
    have hg : (b1 + a1 + c2 + d2) / (4 : ℂ) = (a1 + b1 + c2 + d2) / 4 := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hns]; exact h_bc
    · rw [hns]; exact h_bd
    · rw [hns]; exact h_ac
    · rw [hns]; exact h_ad
    · rw [hns]; exact h_cd
    · rw [hp1]; exact h_ucd
    · rw [hg]; exact hab

lemma id_uc (a b0 c : ℂ) :
    4 * ‖(a + b0) / 2 - c‖ ^ 2 + ‖a - b0‖ ^ 2 = 2 * ‖a - c‖ ^ 2 + 2 * ‖b0 - c‖ ^ 2 := by
  rw [show (a + b0) / (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * (a + b0) by push_cast; ring]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

lemma id_D (p1 c d : ℂ) :
    2 * ‖p1 - (c + d) / 2‖ ^ 2 = ‖p1 - c‖ ^ 2 + ‖p1 - d‖ ^ 2 - 2 * (‖c - d‖ / 2) ^ 2 := by
  rw [show (‖c - d‖ / 2) ^ 2 = ‖c - d‖ ^ 2 / 4 by ring,
      show (c + d) / (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * (c + d) by push_cast; ring]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

lemma id_md (a b0 c d : ℂ) :
    8 * ‖d - (a + b0 + c + d) / 4‖ ^ 2 =
      3 * ‖(a + b0) / 2 - d‖ ^ 2 - ‖(a + b0) / 2 - c‖ ^ 2 + 6 * (‖c - d‖ / 2) ^ 2 := by
  rw [show (‖c - d‖ / 2) ^ 2 = ‖c - d‖ ^ 2 / 4 by ring,
      show (a + b0 + c + d) / (4 : ℂ) = ((1 / 4 : ℝ) : ℂ) * (a + b0 + c + d) by push_cast; ring,
      show (a + b0) / (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * (a + b0) by push_cast; ring]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

lemma id_mab (a b0 c d : ℂ) :
    4 * ‖a - (a + b0 + c + d) / 4‖ ^ 2 + 4 * ‖b0 - (a + b0 + c + d) / 4‖ ^ 2 =
      2 * ‖(a + b0) / 2 - (c + d) / 2‖ ^ 2 + 8 * (‖a - b0‖ / 2) ^ 2 := by
  rw [show (‖a - b0‖ / 2) ^ 2 = ‖a - b0‖ ^ 2 / 4 by ring,
      show (a + b0 + c + d) / (4 : ℂ) = ((1 / 4 : ℝ) : ℂ) * (a + b0 + c + d) by push_cast; ring,
      show (a + b0) / (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * (a + b0) by push_cast; ring,
      show (c + d) / (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * (c + d) by push_cast; ring]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

lemma id_Q (a b0 c d : ℂ) :
    2 * (‖a - (a + b0 + c + d) / 4‖ ^ 2 + ‖b0 - (a + b0 + c + d) / 4‖ ^ 2 +
         ‖c - (a + b0 + c + d) / 4‖ ^ 2 + ‖d - (a + b0 + c + d) / 4‖ ^ 2) =
      ‖(a + b0) / 2 - c‖ ^ 2 + ‖(a + b0) / 2 - d‖ ^ 2 +
      4 * (‖a - b0‖ / 2) ^ 2 + 2 * (‖c - d‖ / 2) ^ 2 := by
  rw [show (‖a - b0‖ / 2) ^ 2 = ‖a - b0‖ ^ 2 / 4 by ring,
      show (‖c - d‖ / 2) ^ 2 = ‖c - d‖ ^ 2 / 4 by ring,
      show (a + b0 + c + d) / (4 : ℂ) = ((1 / 4 : ℝ) : ℂ) * (a + b0 + c + d) by push_cast; ring,
      show (a + b0) / (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * (a + b0) by push_cast; ring]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

lemma id_bp2 (a b0 c d : ℂ) :
    4 * ‖b0 - (c + d) / 2‖ ^ 2 =
      3 * (2 * ‖(a + b0) / 2 - (c + d) / 2‖ ^ 2) + 12 * (‖a - b0‖ / 2) ^ 2 -
      8 * ‖a - (a + b0 + c + d) / 4‖ ^ 2 := by
  rw [show (‖a - b0‖ / 2) ^ 2 = ‖a - b0‖ ^ 2 / 4 by ring,
      show (a + b0 + c + d) / (4 : ℂ) = ((1 / 4 : ℝ) : ℂ) * (a + b0 + c + d) by push_cast; ring,
      show (a + b0) / (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * (a + b0) by push_cast; ring,
      show (c + d) / (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * (c + d) by push_cast; ring]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

lemma id_edges_sq (r0 r1 r2 r3 : ℂ) :
    ‖r0 - r1‖ ^ 2 + ‖r0 - r2‖ ^ 2 + ‖r0 - r3‖ ^ 2 =
      (‖r0 - (r0 + r1 + r2 + r3) / 4‖ ^ 2 + ‖r1 - (r0 + r1 + r2 + r3) / 4‖ ^ 2 +
       ‖r2 - (r0 + r1 + r2 + r3) / 4‖ ^ 2 + ‖r3 - (r0 + r1 + r2 + r3) / 4‖ ^ 2) +
      4 * ‖r0 - (r0 + r1 + r2 + r3) / 4‖ ^ 2 := by
  rw [show (r0 + r1 + r2 + r3) / (4 : ℂ) = ((1 / 4 : ℝ) : ℂ) * (r0 + r1 + r2 + r3) by push_cast; ring]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

lemma id_edges_sum (r0 r1 r2 r3 : ℂ) :
    4 * ‖r0 - (r0 + r1 + r2 + r3) / 4‖ ≤ ‖r0 - r1‖ + ‖r0 - r2‖ + ‖r0 - r3‖ := by
  have heq : ((4 : ℝ) : ℂ) * (r0 - (r0 + r1 + r2 + r3) / 4) =
      (r0 - r1) + (r0 - r2) + (r0 - r3) := by push_cast; ring
  have hn := congrArg norm heq
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hn
  calc
    4 * ‖r0 - (r0 + r1 + r2 + r3) / 4‖ = ‖(r0 - r1) + (r0 - r2) + (r0 - r3)‖ := hn
    _ ≤ ‖(r0 - r1) + (r0 - r2)‖ + ‖r0 - r3‖ := norm_add_le _ _
    _ ≤ ‖r0 - r1‖ + ‖r0 - r2‖ + ‖r0 - r3‖ := by linarith only [norm_add_le (r0 - r1) (r0 - r2)]

lemma ma_le_d1_halfD (a b0 c d : ℂ) :
    ‖a - (a + b0 + c + d) / 4‖ ≤ ‖a - b0‖ / 2 + ‖(a + b0) / 2 - (c + d) / 2‖ / 2 := by
  have heq : a - (a + b0 + c + d) / 4 = (a - b0) / 2 + ((a + b0) / 2 - (c + d) / 2) / 2 := by ring
  rw [heq]
  have h := norm_add_le ((a - b0) / 2) (((a + b0) / 2 - (c + d) / 2) / 2)
  rw [norm_div, norm_div, Complex.norm_ofNat] at h
  exact h

lemma mc_le_md (a b0 c d : ℂ) (hucd : ‖(a + b0) / 2 - c‖ ≤ ‖(a + b0) / 2 - d‖) :
    ‖c - (a + b0 + c + d) / 4‖ ≤ ‖d - (a + b0 + c + d) / 4‖ := by
  have h1 := id_md a b0 c d
  have h2 := id_md a b0 d c
  rw [show a + b0 + d + c = a + b0 + c + d by ring, norm_sub_rev d c] at h2
  have hsq : ‖(a + b0) / 2 - c‖ ^ 2 ≤ ‖(a + b0) / 2 - d‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hucd 2
  have hdiff : 8 * ‖c - (a + b0 + c + d) / 4‖ ^ 2 ≤ 8 * ‖d - (a + b0 + c + d) / 4‖ ^ 2 := by
    linarith only [h1, h2, hsq]
  by_contra! hlt
  have hlt2 := pow_lt_pow_left₀ (n := 2) hlt (norm_nonneg _) (by norm_num)
  linarith only [hdiff, hlt2]

lemma g3_bounds (x y z rfar : ℂ) :
    ‖rfar - (x + y + z) / 3‖ = (4 / 3 : ℝ) * ‖rfar - (x + y + z + rfar) / 4‖ ∧
    ‖z - (x + y + z) / 3‖ = (2 / 3 : ℝ) * ‖(x + y) / 2 - z‖ ∧
    ‖x - (x + y + z) / 3‖ ≤ ‖x - y‖ / 2 + ‖(x + y) / 2 - z‖ / 3 ∧
    ‖y - (x + y + z) / 3‖ ≤ ‖x - y‖ / 2 + ‖(x + y) / 2 - z‖ / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show rfar - (x + y + z) / 3 = ((4 / 3 : ℝ) : ℂ) * (rfar - (x + y + z + rfar) / 4) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  · rw [show z - (x + y + z) / 3 = ((2 / 3 : ℝ) : ℂ) * (z - (x + y) / 2) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_sub_rev z ((x + y) / 2)]
  · rw [show x - (x + y + z) / 3 = (x - y) / 2 + (((x + y) / 2 - z) / 3) by ring]
    have h := norm_add_le ((x - y) / 2) (((x + y) / 2 - z) / 3)
    rw [norm_div, norm_div, Complex.norm_ofNat, show ‖(3 : ℂ)‖ = 3 by norm_num] at h
    exact h
  · rw [show y - (x + y + z) / 3 = -((x - y) / 2) + (((x + y) / 2 - z) / 3) by ring]
    have h := norm_add_le (-((x - y) / 2)) (((x + y) / 2 - z) / 3)
    rw [norm_neg, norm_div, norm_div, Complex.norm_ofNat, show ‖(3 : ℂ)‖ = 3 by norm_num] at h
    exact h

lemma ordered_basic_bounds {a b0 c d : ℂ} (h : IsOrdered a b0 c d) :
    let d1 := ‖a - b0‖ / 2
    let uc := ‖(a + b0) / 2 - c‖
    let ud := ‖(a + b0) / 2 - d‖
    let d2 := ‖c - d‖ / 2
    let D := ‖(a + b0) / 2 - (c + d) / 2‖
    12 * d1 ^ 2 ≤ 4 * uc ^ 2 ∧ d1 ≤ uc ∧ uc ≤ ud ∧ d1 ≤ d2 ∧ 2 * d2 ≤ uc + ud ∧
    2 * D ^ 2 = uc ^ 2 + ud ^ 2 - 2 * d2 ^ 2 ∧
    2 * D ^ 2 + 8 * d1 ^ 2 ≤ 8 * ‖a - (a + b0 + c + d) / 4‖ ^ 2 := by
  rcases h with ⟨hac, _, hbc, _, hcd, hucd, hbm⟩
  dsimp only
  have hid1 := id_uc a b0 c
  have hac2 : ‖a - b0‖ ^ 2 ≤ ‖a - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hac 2
  have hbc2 : ‖a - b0‖ ^ 2 ≤ ‖b0 - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbc 2
  have h12 : 12 * (‖a - b0‖ / 2) ^ 2 ≤ 4 * ‖(a + b0) / 2 - c‖ ^ 2 := by
    have : 12 * (‖a - b0‖ / 2) ^ 2 = 3 * ‖a - b0‖ ^ 2 := by ring
    linarith only [hid1, hac2, hbc2, this]
  have hd1_uc : ‖a - b0‖ / 2 ≤ ‖(a + b0) / 2 - c‖ := by
    by_contra! hlt
    have hlt2 := pow_lt_pow_left₀ (n := 2) hlt (norm_nonneg _) (by norm_num)
    have hp : 0 ≤ (‖a - b0‖ / 2) ^ 2 := sq_nonneg _
    linarith only [h12, hlt2, hp]
  have hd1_d2 : ‖a - b0‖ / 2 ≤ ‖c - d‖ / 2 := by linarith only [hcd]
  have h2d2 : 2 * (‖c - d‖ / 2) ≤ ‖(a + b0) / 2 - c‖ + ‖(a + b0) / 2 - d‖ := by
    have htr : ‖c - d‖ ≤ ‖(a + b0) / 2 - c‖ + ‖(a + b0) / 2 - d‖ := by
      simpa only [dist_eq_norm, norm_sub_rev c ((a + b0) / 2)] using dist_triangle c ((a + b0) / 2) d
    linarith only [htr]
  have hidmab := id_mab a b0 c d
  have hbm2 : ‖b0 - (a + b0 + c + d) / 4‖ ^ 2 ≤ ‖a - (a + b0 + c + d) / 4‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbm 2
  refine ⟨h12, hd1_uc, hucd, hd1_d2, h2d2, id_D ((a + b0) / 2) c d, ?_⟩
  linarith only [hidmab, hbm2]

/- ## Division-Free `K = 12000` Integer Certificate Checker -/

def sc (n : Int) : ℝ := (n : ℝ) / 12000

lemma sc_mono {x y : Int} (h : x ≤ y) : sc x ≤ sc y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

lemma sc_strict {x y : Int} (h : x < y) : sc x < sc y :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

lemma sc_le_iff {x y : Int} : sc x ≤ sc y ↔ x ≤ y := by
  dsimp [sc]
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 12000)
    rw [div_mul_cancel₀ _ (by norm_num), div_mul_cancel₀ _ (by norm_num)] at hm
    exact_mod_cast hm
  · exact sc_mono

lemma sc_add (x y : Int) : sc (x + y) = sc x + sc y := by dsimp [sc]; push_cast; ring
lemma sc_sub (x y : Int) : sc (x - y) = sc x - sc y := by dsimp [sc]; push_cast; ring
lemma sc_mul_int (c x : Int) : sc (c * x) = (c : ℝ) * sc x := by dsimp [sc]; push_cast; ring

lemma sc_max (x y : Int) : sc (max x y) = max (sc x) (sc y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (sc_mono h)]
  · rw [max_eq_left h, max_eq_left (sc_mono h)]

lemma sc_min (x y : Int) : sc (min x y) = min (sc x) (sc y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (sc_mono h)]
  · rw [min_eq_right h, min_eq_right (sc_mono h)]

lemma sc_gt1_4 {x y z w : Int} (h : 20736000000000000 < x * y * z * w) :
    1 < sc x * sc y * sc z * sc w := by
  have hr : (20736000000000000 : ℝ) < (x : ℝ) * (y : ℝ) * (z : ℝ) * (w : ℝ) := by exact_mod_cast h
  have hd := div_lt_div_of_pos_right hr (by norm_num : (0 : ℝ) < 20736000000000000)
  have heq1 : (20736000000000000 : ℝ) / 20736000000000000 = 1 := by norm_num
  have heq2 : ((x : ℝ) * (y : ℝ) * (z : ℝ) * (w : ℝ)) / 20736000000000000 =
      sc x * sc y * sc z * sc w := by dsimp [sc]; ring
  rwa [heq1, heq2] at hd

lemma sc_gt1_sq2 {x y z w : Int} (h : 20736000000000000 < (x * x - y * y) * z * w) :
    1 < (sc x ^ 2 - sc y ^ 2) * sc z * sc w := by
  have hr : (20736000000000000 : ℝ) < ((x : ℝ) * (x : ℝ) - (y : ℝ) * (y : ℝ)) * (z : ℝ) * (w : ℝ) := by
    exact_mod_cast h
  have hd := div_lt_div_of_pos_right hr (by norm_num : (0 : ℝ) < 20736000000000000)
  have heq1 : (20736000000000000 : ℝ) / 20736000000000000 = 1 := by norm_num
  have heq2 : (((x : ℝ) * (x : ℝ) - (y : ℝ) * (y : ℝ)) * (z : ℝ) * (w : ℝ)) / 20736000000000000 =
      (sc x ^ 2 - sc y ^ 2) * sc z * sc w := by dsimp [sc]; ring
  rwa [heq1, heq2] at hd

lemma sc_gt1_sqsq {x1 y1 x2 y2 : Int} (h : 20736000000000000 < (x1 * x1 - y1 * y1) * (x2 * x2 - y2 * y2)) :
    1 < (sc x1 ^ 2 - sc y1 ^ 2) * (sc x2 ^ 2 - sc y2 ^ 2) := by
  have hr : (20736000000000000 : ℝ) < ((x1 : ℝ) * (x1 : ℝ) - (y1 : ℝ) * (y1 : ℝ)) *
      ((x2 : ℝ) * (x2 : ℝ) - (y2 : ℝ) * (y2 : ℝ)) := by exact_mod_cast h
  have hd := div_lt_div_of_pos_right hr (by norm_num : (0 : ℝ) < 20736000000000000)
  have heq1 : (20736000000000000 : ℝ) / 20736000000000000 = 1 := by norm_num
  have heq2 : (((x1 : ℝ) * (x1 : ℝ) - (y1 : ℝ) * (y1 : ℝ)) *
      ((x2 : ℝ) * (x2 : ℝ) - (y2 : ℝ) * (y2 : ℝ))) / 20736000000000000 =
      (sc x1 ^ 2 - sc y1 ^ 2) * (sc x2 ^ 2 - sc y2 ^ 2) := by dsimp [sc]; ring
  rwa [heq1, heq2] at hd

structure Box where
  d1l : Int
  d1u : Int
  ucl : Int
  ucu : Int
  udl : Int
  udu : Int
  d2l : Int
  d2u : Int
  mal : Int
  mau : Int

inductive Leaf where
  | i0
  | i1
  | i2
  | i3
  | i4a
  | i4b
  | i5b
  | i6
  | ce (wM wS : Int)
  | cd (R3 R1 qmd quc : Int)
  | ca (R3 R1 qbp qma : Int)
  | c22 (R1 R2 wD : Int)
  | c211 (R Rc Rd huc hud : Int)
  | c11 (md mS : Int)

inductive Tree where
  | lf (l : Leaf)
  | s0 (m : Int) (tl tr : Tree)
  | s1 (m : Int) (tl tr : Tree)
  | s2 (m : Int) (tl tr : Tree)
  | s3 (m : Int) (tl tr : Tree)
  | s4 (m : Int) (tl tr : Tree)

def chkCentCore (wM wS : Int) : Bool :=
  let uub := max 0 (min (2 * wM) wS - wM)
  decide (0 ≤ wM ∧ wM < 24000 ∧ 0 ≤ wS ∧ uub < 24000 ∧
    144000000 < 4 * (4 * 144000000 - wM * wM) ∧
    20736000000000000 < (4 * 144000000 - wM * wM) * (4 * 144000000 - uub * uub))

def chk31Core (du R3 R1 qfar qnear : Int) : Bool :=
  let rho3 := max (du + qnear) (2 * qnear)
  let De := max 24000 (4 * qfar)
  decide (0 < R3 ∧ 0 < R1 ∧ R3 + R1 = 24000 ∧ 0 ≤ qfar ∧ 0 ≤ qnear ∧ rho3 < R3 ∧
    20736000000000000 < R3 * (R3 * R3 - rho3 * rho3) * (De - R3) ∧
    20736000000000000 < (De - R1) * ((De - R1) * (De - R1) - rho3 * rho3) * R1)

def chk22Core (d1u d2u R1 R2 wD : Int) : Bool :=
  let De := max 24000 wD
  decide (0 < R1 ∧ 0 < R2 ∧ R1 + R2 = 24000 ∧ 0 ≤ wD ∧ d1u < R1 ∧ d2u < R2 ∧
    20736000000000000 < (R1 * R1 - d1u * d1u) * ((De - R1) * (De - R1) - d2u * d2u) ∧
    20736000000000000 < ((De - R2) * (De - R2) - d1u * d1u) * (R2 * R2 - d2u * d2u))

def chk211Pt (d1u d2l Rc Rd ucl udl u : Int) : Bool :=
  let V0 := max Rc (ucl - u)
  let W0 := max Rd (udl - u)
  if 2 * d2l ≤ V0 + W0 then
    decide (20736000000000000 < (u * u - d1u * d1u) * V0 * W0)
  else
    decide (20736000000000000 < (u * u - d1u * d1u) * V0 * (2 * d2l - V0)) &&
    decide (20736000000000000 < (u * u - d1u * d1u) * W0 * (2 * d2l - W0))

def chk211Core (d1u d2l R Rc Rd huc hud : Int) : Bool :=
  let ucl := 2 * huc
  let udl := 2 * hud
  let uinf := max R (max (ucl - Rc) (udl - Rd))
  let bps : List Int := [R, uinf, ucl - Rc, udl - Rd, huc + hud - d2l, udl + Rc - 2 * d2l, ucl + Rd - 2 * d2l]
  decide (0 < R ∧ 0 < Rc ∧ 0 < Rd ∧ R + Rc + Rd ≤ 24000 ∧ d1u < R) &&
  bps.all (fun u => if R ≤ u ∧ u ≤ uinf then chk211Pt d1u d2l Rc Rd ucl udl u else true)

def chk1111Pt (md mS u0 : Int) : Bool :=
  let d12 := 12 * md
  let S12 := 12 * mS
  let L := max 6000 (d12 - u0)
  let Km := max L (6 * md)
  let T := S12 - 3 * u0
  decide (20736000000000000 < u0 * Km * Km * max Km (T - 2 * Km)) &&
  (if L < 6 * md then
    decide (20736000000000000 < u0 * L * (d12 - L) * max (d12 - L) (T - d12)) &&
    decide (20736000000000000 < u0 * (6 * md) * (6 * md) * max (6 * md) (T - d12)) &&
    (if L ≤ 2 * d12 - T ∧ 2 * d12 - T ≤ 6 * md then
      decide (20736000000000000 < u0 * (2 * d12 - T) * (T - d12) * (T - d12))
    else true)
  else true)

def chk1111Core (md mS : Int) : Bool :=
  let uinf := max 6000 (max (12 * md - 6000) (4 * mS))
  let bps : List Int := [6000, uinf, 6 * md, 12 * md - 6000, 4 * mS,
    4 * mS - 6 * md, 4 * mS - 6000, 3 * mS - 3 * md, 4 * mS - 8 * md + 2000]
  decide (1000 < md ∧ 6000 < mS) &&
  bps.all (fun u0 => if 6000 ≤ u0 ∧ u0 ≤ uinf then chk1111Pt md mS u0 else true)

def checkLeaf (maLeMd : Bool) (b : Box) (lf : Leaf) : Bool :=
  decide (0 ≤ b.d1l ∧ 0 ≤ b.ucl ∧ 0 ≤ b.udl ∧ 0 ≤ b.d2l ∧ 0 ≤ b.mal) &&
  match lf with
  | .i0 => decide (b.ucu < b.d1l ∨ b.udu < b.ucl ∨ b.d2u < b.d1l)
  | .i1 => decide (b.ucu + b.udu < 2 * b.d2l)
  | .i2 => decide (4 * b.ucu * b.ucu < 12 * b.d1l * b.d1l)
  | .i3 => decide (b.ucu * b.ucu + b.udu * b.udu - 2 * b.d2l * b.d2l < 0)
  | .i4a => maLeMd && decide (3 * b.udu * b.udu - b.ucl * b.ucl + 6 * b.d2u * b.d2u <
              max 0 (b.ucl * b.ucl + b.udl * b.udl - 2 * b.d2u * b.d2u) + 8 * b.d1l * b.d1l)
  | .i4b => (!maLeMd) && decide (8 * b.mau * b.mau <
              max 0 (b.ucl * b.ucl + b.udl * b.udl - 2 * b.d2u * b.d2u) + 8 * b.d1l * b.d1l)
  | .i5b => (!maLeMd) && decide (8 * b.mau * b.mau ≤
              3 * b.udl * b.udl - b.ucu * b.ucu + 6 * b.d2l * b.d2l)
  | .i6 => decide (b.d1u < b.mal ∧
              b.ucu * b.ucu + b.udu * b.udu - 2 * b.d2l * b.d2l < 8 * (b.mal - b.d1u) * (b.mal - b.d1u))
  | .ce wM wS =>
      (if maLeMd then decide (3 * b.udu * b.udu - b.ucl * b.ucl + 6 * b.d2u * b.d2u ≤ 8 * wM * wM)
       else decide (b.mau ≤ wM)) &&
      decide (b.ucu * b.ucu + b.udu * b.udu + 4 * b.d1u * b.d1u + 2 * b.d2u * b.d2u ≤ 2 * wS * wS) &&
      chkCentCore wM wS
  | .cd R3 R1 qmd quc =>
      decide (72 * qmd * qmd ≤ 3 * b.udl * b.udl - b.ucu * b.ucu + 6 * b.d2l * b.d2l ∧ b.ucu ≤ 3 * quc) &&
      chk31Core b.d1u R3 R1 qmd quc
  | .ca R3 R1 qbp qma =>
      decide (3 * (b.ucu * b.ucu + b.udu * b.udu - 2 * b.d2l * b.d2l) +
              12 * b.d1u * b.d1u - 8 * b.mal * b.mal ≤ 36 * qbp * qbp ∧ 3 * qma ≤ b.mal) &&
      chk31Core b.d2u R3 R1 qma qbp
  | .c22 R1 R2 wD =>
      decide (2 * wD * wD ≤ b.ucl * b.ucl + b.udl * b.udl - 2 * b.d2u * b.d2u) &&
      chk22Core b.d1u b.d2u R1 R2 wD
  | .c211 R Rc Rd huc hud =>
      decide (2 * huc ≤ b.ucl ∧ 2 * hud ≤ b.udl) &&
      chk211Core b.d1u b.d2l R Rc Rd huc hud
  | .c11 md mS =>
      decide (6 * md ≤ b.d1l) &&
      (if maLeMd then decide (72 * mS * mS ≤ 3 * b.udl * b.udl - b.ucu * b.ucu + 6 * b.d2l * b.d2l)
       else decide (3 * mS ≤ b.mal)) &&
      chk1111Core md mS

def checkTree (maLeMd : Bool) (b : Box) : Tree → Bool
  | .lf lf => checkLeaf maLeMd b lf
  | .s0 m tl tr => checkTree maLeMd { b with d1u := m } tl && checkTree maLeMd { b with d1l := m } tr
  | .s1 m tl tr => checkTree maLeMd { b with ucu := m } tl && checkTree maLeMd { b with ucl := m } tr
  | .s2 m tl tr => checkTree maLeMd { b with udu := m } tl && checkTree maLeMd { b with udl := m } tr
  | .s3 m tl tr => checkTree maLeMd { b with d2u := m } tl && checkTree maLeMd { b with d2l := m } tr
  | .s4 m tl tr => checkTree maLeMd { b with mau := m } tl && checkTree maLeMd { b with mal := m } tr

def InBox (b : Box) (d1 uc ud d2 ma : ℝ) : Prop :=
  sc b.d1l ≤ d1 ∧ d1 ≤ sc b.d1u ∧
  sc b.ucl ≤ uc ∧ uc ≤ sc b.ucu ∧
  sc b.udl ≤ ud ∧ ud ≤ sc b.udu ∧
  sc b.d2l ≤ d2 ∧ d2 ≤ sc b.d2u ∧
  sc b.mal ≤ ma ∧ ma ≤ sc b.mau

/- ## Soundness of Core Integer Checkers -/

lemma chk211Core_sound {a b0 c d : ℂ} {d1u d2l R Rc Rd huc hud : Int}
    (hd10 : 0 ≤ sc d1u) (hd1 : ‖a - b0‖ / 2 ≤ sc d1u)
    (hucl : sc (2 * huc) ≤ ‖(a + b0) / 2 - c‖)
    (hudl : sc (2 * hud) ≤ ‖(a + b0) / 2 - d‖)
    (hd2l : sc d2l ≤ ‖c - d‖ / 2)
    (hchk : chk211Core d1u d2l R Rc Rd huc hud = true) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  unfold chk211Core at hchk
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hR0, hRc0, hRd0, hsum, hd1R⟩, hall⟩
  apply cover_211 a b0 c d hd10 hd1 (sc_strict hd1R)
    ((by norm_num [sc] : (0 : ℝ) = sc 0).trans_lt (sc_strict hRc0))
    ((by norm_num [sc] : (0 : ℝ) = sc 0).trans_lt (sc_strict hRd0))
    (by have := sc_mono hsum; rw [sc_add, sc_add] at this; exact this.trans_eq (by norm_num [sc]))
    hucl hudl hd2l
  intro p hp hRp hpinf
  set ucl := 2 * huc; set udl := 2 * hud
  set uinf := max R (max (ucl - Rc) (udl - Rd))
  let bpsI : List Int := [R, uinf, ucl - Rc, udl - Rd, huc + hud - d2l, udl + Rc - 2 * d2l, ucl + Rd - 2 * d2l]
  have hbps_eq : bps211 (sc R) (sc Rc) (sc Rd) (sc ucl) (sc udl) (sc d2l) = bpsI.map sc := by
    dsimp [bps211, bpsI, uinf, ucl, udl]
    simp only [List.map, List.cons.injEq, and_true, sc_max, sc_sub, sc_add, sc_mul_int]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_⟩ <;> (dsimp [sc]; push_cast; ring)
  rw [hbps_eq, List.mem_map] at hp
  obtain ⟨u, hu_mem, rfl⟩ := hp
  have hRu : R ≤ u := sc_le_iff.mp hRp
  have huinf : u ≤ uinf := by
    have heq : max (sc R) (max (sc ucl - sc Rc) (sc udl - sc Rd)) = sc uinf := by
      dsimp [uinf]; simp only [sc_max, sc_sub]
    rw [heq] at hpinf
    exact sc_le_iff.mp hpinf
  have hpt := hall u hu_mem
  rw [if_pos ⟨hRu, huinf⟩] at hpt
  dsimp [chk211Pt, pt211] at hpt ⊢
  have hV0 : max (sc Rc) (sc ucl - sc u) = sc (max Rc (ucl - u)) := by rw [sc_max, sc_sub]
  have hW0 : max (sc Rd) (sc udl - sc u) = sc (max Rd (udl - u)) := by rw [sc_max, sc_sub]
  rw [hV0, hW0]
  set V0 := max Rc (ucl - u); set W0 := max Rd (udl - u)
  split_ifs at hpt with h2d
  · rw [if_pos (by have := sc_mono h2d; rw [sc_mul_int, sc_add] at this; push_cast at this; exact this)]
    exact sc_gt1_sq2 (of_decide_eq_true hpt)
  · rw [if_neg (by intro hge; apply h2d; have heq : 2 * sc d2l = sc (2 * d2l) := by dsimp [sc]; push_cast; ring
                   rw [heq, ← sc_add] at hge; exact sc_le_iff.mp hge)]
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hpt
    have e1 : 2 * sc d2l - sc V0 = sc (2 * d2l - V0) := by dsimp [sc]; push_cast; ring
    have e2 : 2 * sc d2l - sc W0 = sc (2 * d2l - W0) := by dsimp [sc]; push_cast; ring
    rw [e1, e2]
    exact ⟨sc_gt1_sq2 hpt.1, sc_gt1_sq2 hpt.2⟩

lemma chk1111Core_sound {r0 r1 r2 r3 : ℂ} {md mS : Int}
    (he01 : sc (12 * md) ≤ ‖r0 - r1‖) (he02 : sc (12 * md) ≤ ‖r0 - r2‖) (he03 : sc (12 * md) ≤ ‖r0 - r3‖)
    (he12 : sc (12 * md) ≤ ‖r1 - r2‖) (he13 : sc (12 * md) ≤ ‖r1 - r3‖) (he23 : sc (12 * md) ≤ ‖r2 - r3‖)
    (hSe : sc (12 * mS) ≤ ‖r0 - r1‖ + ‖r0 - r2‖ + ‖r0 - r3‖)
    (hchk : chk1111Core md mS = true) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - r0‖ * ‖w - r1‖ * ‖w - r2‖ * ‖w - r3‖ ≤ 1} 2 ι) := by
  unfold chk1111Core at hchk
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hmd, hmS⟩, hall⟩
  have hd1 : 1 < sc (12 * md) :=
    (by norm_num [sc] : (1 : ℝ) = sc 12000).trans_lt (sc_strict (by omega))
  have hSe6 : 6 < sc (12 * mS) :=
    (by norm_num [sc] : (6 : ℝ) = sc 72000).trans_lt (sc_strict (by omega))
  apply cover_1111 r0 r1 r2 r3 hd1 hSe6 he01 he02 he03 he12 he13 he23 hSe
  intro p hp h12p hpinf
  set uinf := max 6000 (max (12 * md - 6000) (4 * mS))
  let bpsI : List Int := [6000, uinf, 6 * md, 12 * md - 6000, 4 * mS,
    4 * mS - 6 * md, 4 * mS - 6000, 3 * mS - 3 * md, 4 * mS - 8 * md + 2000]
  have hbps_eq : bps1111 (sc (12 * md)) (sc (12 * mS)) = bpsI.map sc := by
    dsimp [bps1111, bpsI, uinf]
    simp only [List.map, List.cons.injEq, and_true, sc_max]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [sc]
    · congr 1
      · norm_num [sc]
      · congr 1 <;> (dsimp [sc]; push_cast; ring)
    · dsimp [sc]; push_cast; ring
    · dsimp [sc]; push_cast; ring
    · dsimp [sc]; push_cast; ring
    · dsimp [sc]; push_cast; ring
    · dsimp [sc]; push_cast; ring
    · dsimp [sc]; push_cast; ring
    · dsimp [sc]; push_cast; ring
  rw [hbps_eq, List.mem_map] at hp
  obtain ⟨u0, hu0_mem, rfl⟩ := hp
  have h6000 : 6000 ≤ u0 := sc_le_iff.mp ((by norm_num [sc] : sc 6000 = 1 / 2).trans_le h12p)
  have huinf : u0 ≤ uinf := by
    have heq : max (1 / 2) (max (sc (12 * md) - 1 / 2) (sc (12 * mS) / 3)) = sc uinf := by
      dsimp [uinf]
      rw [sc_max, sc_max]
      congr 1
      · norm_num [sc]
      · congr 1 <;> (dsimp [sc]; push_cast; ring)
    rw [heq] at hpinf
    exact sc_le_iff.mp hpinf
  have hpt := hall u0 hu0_mem
  rw [if_pos ⟨h6000, huinf⟩] at hpt
  dsimp [chk1111Pt, pt1111] at hpt ⊢
  rw [Bool.and_eq_true, decide_eq_true_eq] at hpt
  set d12 := 12 * md; set S12 := 12 * mS
  set L := max 6000 (d12 - u0); set Km := max L (6 * md); set T := S12 - 3 * u0
  have hL_eq : max (1 / 2) (sc d12 - sc u0) = sc L := by
    dsimp [L]; rw [sc_max, sc_sub, show (1 / 2 : ℝ) = sc 6000 by norm_num [sc]]
  have hKm_eq : max (sc L) (sc d12 / 2) = sc Km := by
    dsimp [Km]; rw [sc_max L (6 * md), show sc d12 / 2 = sc (6 * md) by dsimp [d12, sc]; push_cast; ring]
  have hT_eq : sc S12 - 3 * sc u0 = sc T := by dsimp [T, sc]; push_cast; ring
  rw [hL_eq, hKm_eq, hT_eq]
  have hmx1 : max (sc Km) (sc T - 2 * sc Km) = sc (max Km (T - 2 * Km)) := by
    rw [sc_max Km (T - 2 * Km), show sc T - 2 * sc Km = sc (T - 2 * Km) by dsimp [sc]; push_cast; ring]
  rw [hmx1]
  refine ⟨sc_gt1_4 hpt.1, fun hL_lt => ?_⟩
  have hd2_eq : sc d12 / 2 = sc (6 * md) := by dsimp [d12, sc]; push_cast; ring
  have hL_int : L < 6 * md := by
    rw [hd2_eq] at hL_lt
    by_contra! hge
    linarith only [hL_lt, sc_mono hge]
  have hb2 := hpt.2
  rw [if_pos hL_int, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb2
  rw [hd2_eq, ← sc_sub d12 L, ← sc_sub T d12, ← sc_max, ← sc_max]
  refine ⟨sc_gt1_4 hb2.1.1, sc_gt1_4 hb2.1.2, fun hm1 hm2 => ?_⟩
  have e2d : 2 * sc d12 - sc T = sc (2 * d12 - T) := by dsimp [sc]; push_cast; ring
  rw [e2d] at hm1 hm2 ⊢
  have hm1_int : L ≤ 2 * d12 - T := sc_le_iff.mp hm1
  have hm2_int : 2 * d12 - T ≤ 6 * md := sc_le_iff.mp hm2
  have hb3 := hb2.2
  rw [if_pos ⟨hm1_int, hm2_int⟩, decide_eq_true_eq] at hb3
  exact sc_gt1_4 hb3

lemma chk31Core_sound {x y z rfar : ℂ} {du R3 R1 qfar qnear : Int}
    (hxy : ‖x - y‖ / 2 ≤ sc du)
    (hqnear : ‖(x + y) / 2 - z‖ ≤ sc (3 * qnear))
    (hqfar : sc (3 * qfar) ≤ ‖rfar - (x + y + z + rfar) / 4‖)
    (hchk : chk31Core du R3 R1 qfar qnear = true) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - x‖ * ‖w - y‖ * ‖w - z‖ * ‖w - rfar‖ ≤ 1} 2 ι) := by
  dsimp [chk31Core] at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, hR1, hsum, _, hqn0, hrhoR3, he1, he2⟩
  obtain ⟨hg_far, hg_z, hg_x, hg_y⟩ := g3_bounds x y z rfar
  set rho3 := max (du + qnear) (2 * qnear)
  set De := max 24000 (4 * qfar)
  have hrho0 : 0 ≤ sc rho3 :=
    (by norm_num [sc] : (0 : ℝ) = sc 0).trans_le
      (sc_mono (le_trans (by omega) (le_max_right (du + qnear) (2 * qnear))))
  have hqn_div : ‖(x + y) / 2 - z‖ / 3 ≤ sc qnear := by
    rw [sc_mul_int] at hqnear; push_cast at hqnear; linarith only [hqnear]
  have hx_le : ‖x - (x + y + z) / 3‖ ≤ sc rho3 := by
    have h1 : ‖x - (x + y + z) / 3‖ ≤ sc (du + qnear) := by
      rw [sc_add]; linarith only [hg_x, hxy, hqn_div]
    exact h1.trans (sc_mono (le_max_left _ _))
  have hy_le : ‖y - (x + y + z) / 3‖ ≤ sc rho3 := by
    have h1 : ‖y - (x + y + z) / 3‖ ≤ sc (du + qnear) := by
      rw [sc_add]; linarith only [hg_y, hxy, hqn_div]
    exact h1.trans (sc_mono (le_max_left _ _))
  have hz_le : ‖z - (x + y + z) / 3‖ ≤ sc rho3 := by
    have h1 : ‖z - (x + y + z) / 3‖ ≤ sc (2 * qnear) := by
      rw [sc_mul_int]; push_cast; linarith only [hg_z, hqn_div]
    exact h1.trans (sc_mono (le_max_right _ _))
  have hD_le : sc (4 * qfar) ≤ ‖rfar - (x + y + z) / 3‖ := by
    rw [sc_mul_int] at hqfar ⊢; push_cast at hqfar ⊢; linarith only [hg_far, hqfar]
  have hDe_eq : max 2 (sc (4 * qfar)) = sc De := by
    dsimp [De]; rw [sc_max]; congr 1; norm_num [sc]
  apply cover_31 x y z rfar hrho0 (sc_strict hrhoR3)
    ((by norm_num [sc] : (0 : ℝ) = sc 0).trans_lt (sc_strict hR1))
    (by have := congrArg sc hsum; rw [sc_add] at this; exact this.trans (by norm_num [sc]))
    hx_le hy_le hz_le hD_le
  · rw [hDe_eq, ← sc_sub]
    have he1' : 20736000000000000 < (R3 * R3 - rho3 * rho3) * R3 * (De - R3) :=
      lt_of_lt_of_eq he1 (by ring)
    exact lt_of_lt_of_eq' (sc_gt1_sq2 he1') (by ring)
  · rw [hDe_eq, ← sc_sub]
    have he2' : 20736000000000000 < ((De - R1) * (De - R1) - rho3 * rho3) * (De - R1) * R1 :=
      lt_of_lt_of_eq he2 (by ring)
    exact lt_of_lt_of_eq' (sc_gt1_sq2 he2') (by ring)

lemma chk22Core_sound {a b0 c d : ℂ} {d1u d2u R1 R2 wD : Int}
    (hd10 : 0 ≤ sc d1u) (hd20 : 0 ≤ sc d2u)
    (hd1 : ‖a - b0‖ / 2 ≤ sc d1u) (hd2 : ‖c - d‖ / 2 ≤ sc d2u)
    (hwD : sc wD ≤ ‖(a + b0) / 2 - (c + d) / 2‖)
    (hchk : chk22Core d1u d2u R1 R2 wD = true) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  dsimp [chk22Core] at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, _, hsum, _, hd1R1, hd2R2, he1, he2⟩
  set De := max 24000 wD
  have hDe_eq : max 2 (sc wD) = sc De := by
    dsimp [De]; rw [sc_max]; congr 1; norm_num [sc]
  apply cover_22 a b0 c d hd10 hd20 hd1 hd2 (sc_strict hd1R1) (sc_strict hd2R2)
    (by have := congrArg sc hsum; rw [sc_add] at this; exact this.trans (by norm_num [sc]))
    hwD
  · rw [hDe_eq, ← sc_sub]
    exact sc_gt1_sqsq he1
  · rw [hDe_eq, ← sc_sub]
    exact sc_gt1_sqsq he2

lemma chkCentCore_sound {a b0 c d : ℂ} {wM wS : Int}
    (ha : ‖a - (a + b0 + c + d) / 4‖ ≤ sc wM)
    (hb : ‖b0 - (a + b0 + c + d) / 4‖ ≤ sc wM)
    (hc : ‖c - (a + b0 + c + d) / 4‖ ≤ sc wM)
    (hd : ‖d - (a + b0 + c + d) / 4‖ ≤ sc wM)
    (hQ : ‖a - (a + b0 + c + d) / 4‖ ^ 2 + ‖b0 - (a + b0 + c + d) / 4‖ ^ 2 +
          ‖c - (a + b0 + c + d) / 4‖ ^ 2 + ‖d - (a + b0 + c + d) / 4‖ ^ 2 ≤ sc wS ^ 2)
    (hchk : chkCentCore wM wS = true) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  dsimp [chkCentCore] at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hwM0, hwM2, hwS0, hu2, hc1, hc2⟩
  set uub := max 0 (min (2 * wM) wS - wM)
  have hu_eq : max 0 (min (2 * sc wM) (sc wS) - sc wM) = sc uub := by
    dsimp [uub]
    rw [sc_max, sc_sub, sc_min, sc_mul_int]
    simp only [sc, Int.cast_zero, zero_div, Int.cast_ofNat]
  apply cover_cent a b0 c d
    (by simpa [sc] using sc_mono hwM0)
    ((sc_strict hwM2).trans_eq (by norm_num [sc]))
    (by simpa [sc] using sc_mono hwS0)
    ha hb hc hd hQ
    (by rw [hu_eq]; exact (sc_strict hu2).trans_eq (by norm_num [sc]))
  · have hr : (144000000 : ℝ) < 4 * (4 * 144000000 - (wM : ℝ) * (wM : ℝ)) := by exact_mod_cast hc1
    have hd1 := div_lt_div_of_pos_right hr (by norm_num : (0 : ℝ) < 144000000)
    have heq1 : (144000000 : ℝ) / 144000000 = 1 := by norm_num
    have heq2 : (4 * (4 * 144000000 - (wM : ℝ) * (wM : ℝ))) / 144000000 = 4 * (4 - sc wM ^ 2) := by
      dsimp [sc]; ring
    rwa [heq1, heq2] at hd1
  · rw [hu_eq]
    have hc2' : 20736000000000000 < (24000 * 24000 - wM * wM) * (24000 * 24000 - uub * uub) :=
      lt_of_lt_of_eq hc2 (by ring)
    exact lt_of_lt_of_eq' (sc_gt1_sqsq hc2') (by norm_num [sc])

/- ## Soundness of `checkLeaf` and `checkTree` -/

lemma sq_sc_eq (n : Int) : sc n ^ 2 = ((n : ℝ) * (n : ℝ)) / 144000000 := by
  dsimp [sc]; ring

lemma leaf_sound (maLeMd : Bool) (b : Box) (lf : Leaf) (a b0 c d : ℂ)
    (hord : IsOrdered a b0 c d)
    (hmode : if maLeMd then ‖a - (a + b0 + c + d) / 4‖ ≤ ‖d - (a + b0 + c + d) / 4‖
             else ‖d - (a + b0 + c + d) / 4‖ < ‖a - (a + b0 + c + d) / 4‖)
    (hbox : InBox b (‖a - b0‖ / 2) ‖(a + b0) / 2 - c‖ ‖(a + b0) / 2 - d‖
                    (‖c - d‖ / 2) ‖a - (a + b0 + c + d) / 4‖)
    (hchk : checkLeaf maLeMd b lf = true) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  unfold checkLeaf at hchk
  rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hd1l0, hucl0, hudl0, hd2l0, hmal0⟩, hleaf⟩
  rcases hbox with ⟨hd1l, hd1u, hucl, hucu, hudl, hudu, hd2l, hd2u, hmal, hmau⟩
  obtain ⟨h12_uc, hd1_uc, huc_ud, hd1_d2, h2d2, h2D2, hmab8⟩ := ordered_basic_bounds hord
  set d1 := ‖a - b0‖ / 2
  set uc := ‖(a + b0) / 2 - c‖
  set ud := ‖(a + b0) / 2 - d‖
  set d2 := ‖c - d‖ / 2
  set D := ‖(a + b0) / 2 - (c + d) / 2‖
  set g := (a + b0 + c + d) / 4
  set ma := ‖a - g‖
  set md := ‖d - g‖
  have h8md2 : 8 * md ^ 2 = 3 * ud ^ 2 - uc ^ 2 + 6 * d2 ^ 2 := id_md a b0 c d
  have sd1l : 0 ≤ sc b.d1l := by simpa [sc] using sc_mono hd1l0
  have sucl : 0 ≤ sc b.ucl := by simpa [sc] using sc_mono hucl0
  have sudl : 0 ≤ sc b.udl := by simpa [sc] using sc_mono hudl0
  have sd2l : 0 ≤ sc b.d2l := by simpa [sc] using sc_mono hd2l0
  have smal : 0 ≤ sc b.mal := by simpa [sc] using sc_mono hmal0
  have qd1l : ((b.d1l : ℝ) * (b.d1l : ℝ)) / 144000000 ≤ d1 ^ 2 := by
    have := pow_le_pow_left₀ sd1l hd1l 2; rwa [sq_sc_eq] at this
  have qd1u : d1 ^ 2 ≤ ((b.d1u : ℝ) * (b.d1u : ℝ)) / 144000000 := by
    have := pow_le_pow_left₀ (sd1l.trans hd1l) hd1u 2; rwa [sq_sc_eq] at this
  have qucl : ((b.ucl : ℝ) * (b.ucl : ℝ)) / 144000000 ≤ uc ^ 2 := by
    have := pow_le_pow_left₀ sucl hucl 2; rwa [sq_sc_eq] at this
  have qucu : uc ^ 2 ≤ ((b.ucu : ℝ) * (b.ucu : ℝ)) / 144000000 := by
    have := pow_le_pow_left₀ (sucl.trans hucl) hucu 2; rwa [sq_sc_eq] at this
  have qudl : ((b.udl : ℝ) * (b.udl : ℝ)) / 144000000 ≤ ud ^ 2 := by
    have := pow_le_pow_left₀ sudl hudl 2; rwa [sq_sc_eq] at this
  have qudu : ud ^ 2 ≤ ((b.udu : ℝ) * (b.udu : ℝ)) / 144000000 := by
    have := pow_le_pow_left₀ (sudl.trans hudl) hudu 2; rwa [sq_sc_eq] at this
  have qd2l : ((b.d2l : ℝ) * (b.d2l : ℝ)) / 144000000 ≤ d2 ^ 2 := by
    have := pow_le_pow_left₀ sd2l hd2l 2; rwa [sq_sc_eq] at this
  have qd2u : d2 ^ 2 ≤ ((b.d2u : ℝ) * (b.d2u : ℝ)) / 144000000 := by
    have := pow_le_pow_left₀ (sd2l.trans hd2l) hd2u 2; rwa [sq_sc_eq] at this
  have qmal : ((b.mal : ℝ) * (b.mal : ℝ)) / 144000000 ≤ ma ^ 2 := by
    have := pow_le_pow_left₀ smal hmal 2; rwa [sq_sc_eq] at this
  have qmau : ma ^ 2 ≤ ((b.mau : ℝ) * (b.mau : ℝ)) / 144000000 := by
    have := pow_le_pow_left₀ (smal.trans hmal) hmau 2; rwa [sq_sc_eq] at this
  cases lf with
  | i0 =>
    exfalso
    dsimp only at hleaf
    rw [decide_eq_true_eq] at hleaf
    rcases hleaf with h | h | h
    · linarith only [sc_strict h, hd1l, hucu, hd1_uc]
    · linarith only [sc_strict h, hucl, hudu, huc_ud]
    · linarith only [sc_strict h, hd1l, hd2u, hd1_d2]
  | i1 =>
    exfalso
    dsimp only at hleaf
    rw [decide_eq_true_eq] at hleaf
    have hs := sc_strict hleaf
    rw [sc_add, sc_mul_int] at hs; push_cast at hs
    linarith only [hs, hucu, hudu, hd2l, h2d2]
  | i2 =>
    exfalso
    dsimp only at hleaf
    rw [decide_eq_true_eq] at hleaf
    have hr : 4 * (b.ucu : ℝ) * (b.ucu : ℝ) < 12 * (b.d1l : ℝ) * (b.d1l : ℝ) := by exact_mod_cast hleaf
    linarith only [hr, qucu, qd1l, h12_uc]
  | i3 =>
    exfalso
    dsimp only at hleaf
    rw [decide_eq_true_eq] at hleaf
    have hr : (b.ucu : ℝ) * (b.ucu : ℝ) + (b.udu : ℝ) * (b.udu : ℝ) - 2 * (b.d2l : ℝ) * (b.d2l : ℝ) < 0 := by
      exact_mod_cast hleaf
    have hD0 : 0 ≤ 2 * D ^ 2 := by positivity
    linarith only [hr, qucu, qudu, qd2l, h2D2, hD0]
  | i4a =>
    exfalso
    dsimp only at hleaf
    cases maLeMd
    · simp at hleaf
    · simp only [Bool.true_and, decide_eq_true_eq] at hleaf
      rw [if_pos rfl] at hmode
      have hma_md : 8 * ma ^ 2 ≤ 8 * md ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hmode 2; linarith only [this]
      have hD_lo : ((max 0 (b.ucl * b.ucl + b.udl * b.udl - 2 * b.d2u * b.d2u) : Int) : ℝ) / 144000000 ≤ 2 * D ^ 2 := by
        rcases max_choice 0 (b.ucl * b.ucl + b.udl * b.udl - 2 * b.d2u * b.d2u) with hm | hm
        · rw [hm]; simp; positivity
        · rw [hm]; push_cast; linarith only [h2D2, qucl, qudl, qd2u]
      have hr : 3 * (b.udu : ℝ) * (b.udu : ℝ) - (b.ucl : ℝ) * (b.ucl : ℝ) + 6 * (b.d2u : ℝ) * (b.d2u : ℝ) <
          ((max 0 (b.ucl * b.ucl + b.udl * b.udl - 2 * b.d2u * b.d2u) : Int) : ℝ) + 8 * (b.d1l : ℝ) * (b.d1l : ℝ) := by
        exact_mod_cast hleaf
      linarith only [hr, qudu, qucl, qd2u, h8md2, hma_md, hmab8, hD_lo, qd1l]
  | i4b =>
    exfalso
    dsimp only at hleaf
    cases maLeMd
    · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at hleaf
      have hD_lo : ((max 0 (b.ucl * b.ucl + b.udl * b.udl - 2 * b.d2u * b.d2u) : Int) : ℝ) / 144000000 ≤ 2 * D ^ 2 := by
        rcases max_choice 0 (b.ucl * b.ucl + b.udl * b.udl - 2 * b.d2u * b.d2u) with hm | hm
        · rw [hm]; simp; positivity
        · rw [hm]; push_cast; linarith only [h2D2, qucl, qudl, qd2u]
      have hr : 8 * (b.mau : ℝ) * (b.mau : ℝ) <
          ((max 0 (b.ucl * b.ucl + b.udl * b.udl - 2 * b.d2u * b.d2u) : Int) : ℝ) + 8 * (b.d1l : ℝ) * (b.d1l : ℝ) := by
        exact_mod_cast hleaf
      linarith only [hr, qmau, hmab8, hD_lo, qd1l]
    · simp at hleaf
  | i5b =>
    exfalso
    dsimp only at hleaf
    cases maLeMd
    · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at hleaf
      simp at hmode
      have hlt2 : 8 * md ^ 2 < 8 * ma ^ 2 := by
        have := pow_lt_pow_left₀ (n := 2) hmode (norm_nonneg _) (by norm_num); linarith only [this]
      have hr : 8 * (b.mau : ℝ) * (b.mau : ℝ) ≤
          3 * (b.udl : ℝ) * (b.udl : ℝ) - (b.ucu : ℝ) * (b.ucu : ℝ) + 6 * (b.d2l : ℝ) * (b.d2l : ℝ) := by
        exact_mod_cast hleaf
      linarith only [hr, qmau, qudl, qucu, qd2l, h8md2, hlt2]
    · simp at hleaf
  | i6 =>
    exfalso
    dsimp only at hleaf
    rw [decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨hdu_mal, hsq⟩
    have hpos : 0 < sc b.mal - sc b.d1u := by linarith only [sc_strict hdu_mal]
    have hdiff : sc b.mal - sc b.d1u ≤ D / 2 := by
      have hm : ma ≤ d1 + D / 2 := ma_le_d1_halfD a b0 c d
      linarith only [hm, hmal, hd1u]
    have hsq_le : 8 * (sc b.mal - sc b.d1u) ^ 2 ≤ 2 * D ^ 2 := by
      have := pow_le_pow_left₀ hpos.le hdiff 2
      linarith only [this]
    have heq : 8 * (sc b.mal - sc b.d1u) ^ 2 =
        (8 * ((b.mal : ℝ) - (b.d1u : ℝ)) * ((b.mal : ℝ) - (b.d1u : ℝ))) / 144000000 := by
      dsimp [sc]; ring
    have hr : (b.ucu : ℝ) * (b.ucu : ℝ) + (b.udu : ℝ) * (b.udu : ℝ) - 2 * (b.d2l : ℝ) * (b.d2l : ℝ) <
        8 * ((b.mal : ℝ) - (b.d1u : ℝ)) * ((b.mal : ℝ) - (b.d1u : ℝ)) := by exact_mod_cast hsq
    linarith only [hr, heq, hsq_le, h2D2, qucu, qudu, qd2l]
  | ce wM wS =>
    dsimp only at hleaf
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨⟨hM_cond, hS_cond⟩, hcore⟩
    have hwM0 : 0 ≤ sc wM := by
      dsimp [chkCentCore] at hcore; rw [decide_eq_true_eq] at hcore
      simpa [sc] using sc_mono hcore.1
    have hM_bound : ma ≤ sc wM ∧ md ≤ sc wM := by
      cases maLeMd
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hM_cond
        simp at hmode
        have hm1 : ma ≤ sc wM := hmau.trans (sc_mono hM_cond)
        exact ⟨hm1, hmode.le.trans hm1⟩
      · simp only [↓reduceIte, decide_eq_true_eq] at hM_cond
        rw [if_pos rfl] at hmode
        have hr : 3 * (b.udu : ℝ) * (b.udu : ℝ) - (b.ucl : ℝ) * (b.ucl : ℝ) + 6 * (b.d2u : ℝ) * (b.d2u : ℝ) ≤
            8 * (wM : ℝ) * (wM : ℝ) := by exact_mod_cast hM_cond
        have hmd_sq : 8 * md ^ 2 ≤ 8 * sc wM ^ 2 := by
          have hw2 := sq_sc_eq wM
          linarith only [h8md2, qudu, qucl, qd2u, hr, hw2]
        have hmd_le : md ≤ sc wM := by
          by_contra! hlt
          have := pow_lt_pow_left₀ (n := 2) hlt hwM0 (by norm_num)
          linarith only [hmd_sq, this]
        exact ⟨hmode.trans hmd_le, hmd_le⟩
    have hQ_le : ‖a - g‖ ^ 2 + ‖b0 - g‖ ^ 2 + ‖c - g‖ ^ 2 + ‖d - g‖ ^ 2 ≤ sc wS ^ 2 := by
      have hidQ : 2 * (‖a - g‖ ^ 2 + ‖b0 - g‖ ^ 2 + ‖c - g‖ ^ 2 + ‖d - g‖ ^ 2) =
          uc ^ 2 + ud ^ 2 + 4 * d1 ^ 2 + 2 * d2 ^ 2 := id_Q a b0 c d
      have hr : (b.ucu : ℝ) * (b.ucu : ℝ) + (b.udu : ℝ) * (b.udu : ℝ) +
          4 * (b.d1u : ℝ) * (b.d1u : ℝ) + 2 * (b.d2u : ℝ) * (b.d2u : ℝ) ≤ 2 * (wS : ℝ) * (wS : ℝ) := by
        exact_mod_cast hS_cond
      have hwS2 := sq_sc_eq wS
      linarith only [hidQ, qucu, qudu, qd1u, qd2u, hr, hwS2]
    exact chkCentCore_sound hM_bound.1 (hord.2.2.2.2.2.2.trans hM_bound.1)
      ((mc_le_md a b0 c d huc_ud).trans hM_bound.2) hM_bound.2 hQ_le hcore
  | cd R3 R1 qmd quc =>
    dsimp only at hleaf
    rw [Bool.and_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨⟨hqmd, hquc⟩, hcore⟩
    have hmd_lo : sc (3 * qmd) ≤ md := by
      have hr : 72 * (qmd : ℝ) * (qmd : ℝ) ≤
          3 * (b.udl : ℝ) * (b.udl : ℝ) - (b.ucu : ℝ) * (b.ucu : ℝ) + 6 * (b.d2l : ℝ) * (b.d2l : ℝ) := by
        exact_mod_cast hqmd
      have hsq : 8 * sc (3 * qmd) ^ 2 ≤ 8 * md ^ 2 := by
        have heq : 8 * sc (3 * qmd) ^ 2 = (72 * (qmd : ℝ) * (qmd : ℝ)) / 144000000 := by
          dsimp [sc]; push_cast; ring
        linarith only [h8md2, qudl, qucu, qd2l, hr, heq]
      by_contra! hlt
      have := pow_lt_pow_left₀ (n := 2) hlt (norm_nonneg _) (by norm_num)
      linarith only [hsq, this]
    exact chk31Core_sound hd1u (hucu.trans (sc_mono hquc)) hmd_lo hcore
  | ca R3 R1 qbp qma =>
    dsimp only at hleaf
    rw [Bool.and_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨⟨hqbp, hqma⟩, hcore⟩
    have hqbp0 : 0 ≤ sc (3 * qbp) := by
      dsimp [chk31Core] at hcore; rw [decide_eq_true_eq] at hcore
      have : 0 ≤ 3 * qbp := by omega
      simpa [sc] using sc_mono this
    have hbp_hi : ‖(c + d) / 2 - b0‖ ≤ sc (3 * qbp) := by
      rw [norm_sub_rev ((c + d) / 2) b0]
      have hid : 4 * ‖b0 - (c + d) / 2‖ ^ 2 = 3 * (2 * D ^ 2) + 12 * d1 ^ 2 - 8 * ma ^ 2 := id_bp2 a b0 c d
      have hr : 3 * ((b.ucu : ℝ) * (b.ucu : ℝ) + (b.udu : ℝ) * (b.udu : ℝ) - 2 * (b.d2l : ℝ) * (b.d2l : ℝ)) +
          12 * (b.d1u : ℝ) * (b.d1u : ℝ) - 8 * (b.mal : ℝ) * (b.mal : ℝ) ≤ 36 * (qbp : ℝ) * (qbp : ℝ) := by
        exact_mod_cast hqbp
      have hsq : 4 * ‖b0 - (c + d) / 2‖ ^ 2 ≤ 4 * sc (3 * qbp) ^ 2 := by
        have heq : 4 * sc (3 * qbp) ^ 2 = (36 * (qbp : ℝ) * (qbp : ℝ)) / 144000000 := by
          dsimp [sc]; push_cast; ring
        linarith only [hid, h2D2, qucu, qudu, qd2l, qd1u, qmal, hr, heq]
      by_contra! hlt
      have := pow_lt_pow_left₀ (n := 2) hlt hqbp0 (by norm_num)
      linarith only [hsq, this]
    have hg_eq : (c + d + b0 + a) / (4 : ℂ) = g := by dsimp [g]; ring
    have hcov := chk31Core_sound (x := c) (y := d) (z := b0) (rfar := a)
      hd2u hbp_hi (by rw [hg_eq]; exact (sc_mono hqma).trans hmal) hcore
    have hset : {w : ℂ | ‖w - c‖ * ‖w - d‖ * ‖w - b0‖ * ‖w - a‖ ≤ 1} =
        {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} := by
      ext w; change (_ ≤ (1 : ℝ)) ↔ (_ ≤ (1 : ℝ))
      exact Iff.of_eq (congrArg (· ≤ 1) (by ring))
    rwa [hset] at hcov
  | c22 R1 R2 wD =>
    dsimp only at hleaf
    rw [Bool.and_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨hwD_sq, hcore⟩
    have hwD_le : sc wD ≤ D := by
      have hr : 2 * (wD : ℝ) * (wD : ℝ) ≤
          (b.ucl : ℝ) * (b.ucl : ℝ) + (b.udl : ℝ) * (b.udl : ℝ) - 2 * (b.d2u : ℝ) * (b.d2u : ℝ) := by
        exact_mod_cast hwD_sq
      have hsq : 2 * sc wD ^ 2 ≤ 2 * D ^ 2 := by
        have heq : 2 * sc wD ^ 2 = (2 * (wD : ℝ) * (wD : ℝ)) / 144000000 := by
          dsimp [sc]; ring
        linarith only [h2D2, qucl, qudl, qd2u, hr, heq]
      by_contra! hlt
      have := pow_lt_pow_left₀ (n := 2) hlt (norm_nonneg _) (by norm_num)
      linarith only [hsq, this]
    exact chk22Core_sound (sd1l.trans (hd1l.trans hd1u)) (sd2l.trans (hd2l.trans hd2u))
      hd1u hd2u hwD_le hcore
  | c211 R Rc Rd huc hud =>
    dsimp only at hleaf
    rw [Bool.and_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨⟨hhuc, hhud⟩, hcore⟩
    exact chk211Core_sound (sd1l.trans (hd1l.trans hd1u)) hd1u
      ((sc_mono hhuc).trans hucl) ((sc_mono hhud).trans hudl) hd2l hcore
  | c11 md_i mS_i =>
    dsimp only at hleaf
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨⟨hmd_i, hmS_cond⟩, hcore⟩
    have hdel : sc (12 * md_i) ≤ ‖a - b0‖ := by
      have h1 : sc (6 * md_i) ≤ d1 := (sc_mono hmd_i).trans hd1l
      rw [sc_mul_int] at h1 ⊢; push_cast at h1 ⊢; dsimp [d1] at h1; linarith only [h1]
    rcases hord with ⟨hac, had, hbc, hbd, hcd, _, _⟩
    cases maLeMd
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hmS_cond
      have hSe_a : sc (12 * mS_i) ≤ ‖a - b0‖ + ‖a - c‖ + ‖a - d‖ := by
        have h1 : sc (3 * mS_i) ≤ ma := (sc_mono hmS_cond).trans hmal
        have hsum := id_edges_sum a b0 c d
        rw [sc_mul_int] at h1 ⊢; push_cast at h1 ⊢; dsimp [ma, g] at h1
        linarith only [h1, hsum]
      exact chk1111Core_sound hdel (hdel.trans hac) (hdel.trans had)
        (hdel.trans hbc) (hdel.trans hbd) (hdel.trans hcd) hSe_a hcore
    · simp only [↓reduceIte, decide_eq_true_eq] at hmS_cond
      have hmd_lo : sc (3 * mS_i) ≤ md := by
        have hr : 72 * (mS_i : ℝ) * (mS_i : ℝ) ≤
            3 * (b.udl : ℝ) * (b.udl : ℝ) - (b.ucu : ℝ) * (b.ucu : ℝ) + 6 * (b.d2l : ℝ) * (b.d2l : ℝ) := by
          exact_mod_cast hmS_cond
        have hsq : 8 * sc (3 * mS_i) ^ 2 ≤ 8 * md ^ 2 := by
          have heq : 8 * sc (3 * mS_i) ^ 2 = (72 * (mS_i : ℝ) * (mS_i : ℝ)) / 144000000 := by
            dsimp [sc]; push_cast; ring
          linarith only [h8md2, qudl, qucu, qd2l, hr, heq]
        by_contra! hlt
        have := pow_lt_pow_left₀ (n := 2) hlt (norm_nonneg _) (by norm_num)
        linarith only [hsq, this]
      have hSe_d : sc (12 * mS_i) ≤ ‖d - a‖ + ‖d - b0‖ + ‖d - c‖ := by
        have hsum := id_edges_sum d a b0 c
        rw [show (d + a + b0 + c) / (4 : ℂ) = g by dsimp [g]; ring] at hsum
        rw [sc_mul_int] at hmd_lo ⊢; push_cast at hmd_lo ⊢
        linarith only [hmd_lo, hsum]
      have hcov := chk1111Core_sound (r0 := d) (r1 := a) (r2 := b0) (r3 := c)
        (by rw [norm_sub_rev d a]; exact hdel.trans had)
        (by rw [norm_sub_rev d b0]; exact hdel.trans hbd)
        (by rw [norm_sub_rev d c]; exact hdel.trans hcd)
        hdel (hdel.trans hac) (hdel.trans hbc) hSe_d hcore
      have hset : {w : ℂ | ‖w - d‖ * ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ ≤ 1} =
          {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} := by
        ext w; change (_ ≤ (1 : ℝ)) ↔ (_ ≤ (1 : ℝ))
        exact Iff.of_eq (congrArg (· ≤ 1) (by ring))
      rwa [hset] at hcov

lemma tree_sound (maLeMd : Bool) (t : Tree) :
    ∀ (b : Box) (a b0 c d : ℂ),
      IsOrdered a b0 c d →
      (if maLeMd then ‖a - (a + b0 + c + d) / 4‖ ≤ ‖d - (a + b0 + c + d) / 4‖
       else ‖d - (a + b0 + c + d) / 4‖ < ‖a - (a + b0 + c + d) / 4‖) →
      InBox b (‖a - b0‖ / 2) ‖(a + b0) / 2 - c‖ ‖(a + b0) / 2 - d‖
              (‖c - d‖ / 2) ‖a - (a + b0 + c + d) / 4‖ →
      checkTree maLeMd b t = true →
      ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
        {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  induction t with
  | lf lf =>
    intro b a b0 c d hord hmode hbox hchk
    exact leaf_sound maLeMd b lf a b0 c d hord hmode hbox hchk
  | s0 m tl tr ihl ihr =>
    intro b a b0 c d hord hmode hbox hchk
    dsimp [checkTree] at hchk; rw [Bool.and_eq_true] at hchk
    rcases le_total (‖a - b0‖ / 2) (sc m) with hm | hm
    · exact ihl { b with d1u := m } a b0 c d hord hmode ⟨hbox.1, hm, hbox.2.2⟩ hchk.1
    · exact ihr { b with d1l := m } a b0 c d hord hmode ⟨hm, hbox.2⟩ hchk.2
  | s1 m tl tr ihl ihr =>
    intro b a b0 c d hord hmode hbox hchk
    dsimp [checkTree] at hchk; rw [Bool.and_eq_true] at hchk
    rcases le_total ‖(a + b0) / 2 - c‖ (sc m) with hm | hm
    · exact ihl { b with ucu := m } a b0 c d hord hmode ⟨hbox.1, hbox.2.1, hbox.2.2.1, hm, hbox.2.2.2.2⟩ hchk.1
    · exact ihr { b with ucl := m } a b0 c d hord hmode ⟨hbox.1, hbox.2.1, hm, hbox.2.2.2⟩ hchk.2
  | s2 m tl tr ihl ihr =>
    intro b a b0 c d hord hmode hbox hchk
    dsimp [checkTree] at hchk; rw [Bool.and_eq_true] at hchk
    rcases le_total ‖(a + b0) / 2 - d‖ (sc m) with hm | hm
    · exact ihl { b with udu := m } a b0 c d hord hmode ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1,
        hbox.2.2.2.2.1, hm, hbox.2.2.2.2.2.2⟩ hchk.1
    · exact ihr { b with udl := m } a b0 c d hord hmode ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1,
        hm, hbox.2.2.2.2.2⟩ hchk.2
  | s3 m tl tr ihl ihr =>
    intro b a b0 c d hord hmode hbox hchk
    dsimp [checkTree] at hchk; rw [Bool.and_eq_true] at hchk
    rcases le_total (‖c - d‖ / 2) (sc m) with hm | hm
    · exact ihl { b with d2u := m } a b0 c d hord hmode ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1,
        hbox.2.2.2.2.1, hbox.2.2.2.2.2.1, hbox.2.2.2.2.2.2.1, hm, hbox.2.2.2.2.2.2.2.2⟩ hchk.1
    · exact ihr { b with d2l := m } a b0 c d hord hmode ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1,
        hbox.2.2.2.2.1, hbox.2.2.2.2.2.1, hm, hbox.2.2.2.2.2.2.2⟩ hchk.2
  | s4 m tl tr ihl ihr =>
    intro b a b0 c d hord hmode hbox hchk
    dsimp [checkTree] at hchk; rw [Bool.and_eq_true] at hchk
    rcases le_total ‖a - (a + b0 + c + d) / 4‖ (sc m) with hm | hm
    · exact ihl { b with mau := m } a b0 c d hord hmode ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1,
        hbox.2.2.2.2.1, hbox.2.2.2.2.2.1, hbox.2.2.2.2.2.2.1, hbox.2.2.2.2.2.2.2.1,
        hbox.2.2.2.2.2.2.2.2.1, hm⟩ hchk.1
    · exact ihr { b with mal := m } a b0 c d hord hmode ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1,
        hbox.2.2.2.2.1, hbox.2.2.2.2.2.1, hbox.2.2.2.2.2.2.1, hbox.2.2.2.2.2.2.2.1,
        hm, hbox.2.2.2.2.2.2.2.2.2⟩ hchk.2

/- ## Asymptotic Cutoffs Outside the Compact Box -/

lemma sum3_ge_of_sq_gt {e1 e2 e3 : ℝ} (h1 : 7 / 4 ≤ e1) (h2 : 7 / 4 ≤ e2) (h3 : 7 / 4 ≤ e3)
    (hsq : (43 / 4 : ℝ) + 4 * (173 / 100) ^ 2 < e1 ^ 2 + e2 ^ 2 + e3 ^ 2) :
    (36 / 5 : ℝ) ≤ e1 + e2 + e3 := by
  by_contra! hlt
  set x1 := e1 - 7 / 4; set x2 := e2 - 7 / 4; set x3 := e3 - 7 / 4
  have hx1 : 0 ≤ x1 := by dsimp [x1]; linarith only [h1]
  have hx2 : 0 ≤ x2 := by dsimp [x2]; linarith only [h2]
  have hx3 : 0 ≤ x3 := by dsimp [x3]; linarith only [h3]
  have hsum : x1 + x2 + x3 < 39 / 20 := by dsimp [x1, x2, x3]; linarith only [hlt]
  have hp12 : 0 ≤ x1 * x2 := mul_nonneg hx1 hx2
  have hp13 : 0 ≤ x1 * x3 := mul_nonneg hx1 hx3
  have hp23 : 0 ≤ x2 * x3 := mul_nonneg hx2 hx3
  have hsq_sum : (x1 + x2 + x3) ^ 2 < (39 / 20 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (n := 2) hsum (by linarith only [hx1, hx2, hx3]) (by norm_num)
  have heq : e1 ^ 2 + e2 ^ 2 + e3 ^ 2 =
      (x1 + x2 + x3) ^ 2 - 2 * (x1 * x2 + x1 * x3 + x2 * x3) +
      (7 / 2) * (x1 + x2 + x3) + 3 * (7 / 4 : ℝ) ^ 2 := by
    dsimp [x1, x2, x3]; ring
  linarith only [hsq, hp12, hp13, hp23, hsq_sum, hsum, heq]

lemma cutoff_d1_large {a b0 c d : ℂ} (hord : IsOrdered a b0 c d) (hd1 : 7 / 8 ≤ ‖a - b0‖ / 2) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  set g := (a + b0 + c + d) / 4
  set M := max ‖a - g‖ ‖d - g‖
  set Q := ‖a - g‖ ^ 2 + ‖b0 - g‖ ^ 2 + ‖c - g‖ ^ 2 + ‖d - g‖ ^ 2
  have hma_M : ‖a - g‖ ≤ M := le_max_left _ _
  have hmd_M : ‖d - g‖ ≤ M := le_max_right _ _
  have hmb_M : ‖b0 - g‖ ≤ M := hord.2.2.2.2.2.2.trans hma_M
  have hmc_M : ‖c - g‖ ≤ M := (mc_le_md a b0 c d hord.2.2.2.2.2.1).trans hmd_M
  by_cases hM1 : M ≤ 173 / 100
  · have hQ_ub : Q ≤ 4 * (173 / 100 : ℝ) ^ 2 := by
      have s1 := pow_le_pow_left₀ (norm_nonneg _) (hma_M.trans hM1) 2
      have s2 := pow_le_pow_left₀ (norm_nonneg _) (hmb_M.trans hM1) 2
      have s3 := pow_le_pow_left₀ (norm_nonneg _) (hmc_M.trans hM1) 2
      have s4 := pow_le_pow_left₀ (norm_nonneg _) (hmd_M.trans hM1) 2
      dsimp [Q]; linarith only [s1, s2, s3, s4]
    have eM : (173 / 100 : ℝ) = sc 20760 := by norm_num [sc]
    have eS : 4 * (173 / 100 : ℝ) ^ 2 = sc 41520 ^ 2 := by norm_num [sc]
    exact chkCentCore_sound (wM := 20760) (wS := 41520)
      ((hma_M.trans hM1).trans_eq eM) ((hmb_M.trans hM1).trans_eq eM)
      ((hmc_M.trans hM1).trans_eq eM) ((hmd_M.trans hM1).trans_eq eM)
      (hQ_ub.trans_eq eS) (by decide)
  · by_cases hM2 : M ≤ 37 / 20 ∧ Q ≤ 43 / 4
    · have eM : (37 / 20 : ℝ) = sc 22200 := by norm_num [sc]
      exact chkCentCore_sound (wM := 22200) (wS := 39600)
        ((hma_M.trans hM2.1).trans_eq eM) ((hmb_M.trans hM2.1).trans_eq eM)
        ((hmc_M.trans hM2.1).trans_eq eM) ((hmd_M.trans hM2.1).trans_eq eM)
        (hM2.2.trans (by norm_num [sc])) (by decide)
    · have hM_gt : 173 / 100 < M := lt_of_not_ge hM1
      have hor : 37 / 20 < M ∨ 43 / 4 < Q := by
        by_cases h37 : M ≤ 37 / 20
        · right; exact lt_of_not_ge fun hq => hM2 ⟨h37, hq⟩
        · left; exact lt_of_not_ge h37
      have hdel : 7 / 4 ≤ ‖a - b0‖ := by linarith only [hd1]
      rcases hord with ⟨hac, had, hbc, hbd, hcd, _, _⟩
      have hSe_gen (r0 r1 r2 r3 : ℂ) (hrM : ‖r0 - (r0 + r1 + r2 + r3) / 4‖ = M)
          (hrQ : ‖r0 - (r0 + r1 + r2 + r3) / 4‖ ^ 2 + ‖r1 - (r0 + r1 + r2 + r3) / 4‖ ^ 2 +
                 ‖r2 - (r0 + r1 + r2 + r3) / 4‖ ^ 2 + ‖r3 - (r0 + r1 + r2 + r3) / 4‖ ^ 2 = Q)
          (e1 : 7 / 4 ≤ ‖r0 - r1‖) (e2 : 7 / 4 ≤ ‖r0 - r2‖) (e3 : 7 / 4 ≤ ‖r0 - r3‖) :
          (36 / 5 : ℝ) ≤ ‖r0 - r1‖ + ‖r0 - r2‖ + ‖r0 - r3‖ := by
        rcases hor with hM37 | hQ43
        · have hs := id_edges_sum r0 r1 r2 r3
          rw [hrM] at hs; linarith only [hs, hM37]
        · apply sum3_ge_of_sq_gt e1 e2 e3
          have hsq := id_edges_sq r0 r1 r2 r3
          rw [hrQ, hrM] at hsq
          have hMsq : (173 / 100 : ℝ) ^ 2 < M ^ 2 := pow_lt_pow_left₀ (n := 2) hM_gt (by norm_num) (by norm_num)
          linarith only [hsq, hQ43, hMsq]
      have hsc_md : sc (12 * 1750) = 7 / 4 := by norm_num [sc]
      have hsc_mS : sc (12 * 7200) = 36 / 5 := by norm_num [sc]
      rcases le_total ‖a - g‖ ‖d - g‖ with hle | hle
      · have hM_eq : M = ‖d - g‖ := max_eq_right hle
        have hg_d : (d + a + b0 + c) / (4 : ℂ) = g := by dsimp [g]; ring
        have hSe_d := hSe_gen d a b0 c (by rw [hg_d, hM_eq]) (by rw [hg_d]; dsimp [Q]; ring)
          (by rw [norm_sub_rev d a]; exact hdel.trans had)
          (by rw [norm_sub_rev d b0]; exact hdel.trans hbd)
          (by rw [norm_sub_rev d c]; exact hdel.trans hcd)
        have hcov := chk1111Core_sound (r0 := d) (r1 := a) (r2 := b0) (r3 := c) (md := 1750) (mS := 7200)
          (by rw [hsc_md, norm_sub_rev d a]; exact hdel.trans had)
          (by rw [hsc_md, norm_sub_rev d b0]; exact hdel.trans hbd)
          (by rw [hsc_md, norm_sub_rev d c]; exact hdel.trans hcd)
          (by rw [hsc_md]; exact hdel)
          (by rw [hsc_md]; exact hdel.trans hac)
          (by rw [hsc_md]; exact hdel.trans hbc)
          (by rw [hsc_mS]; exact hSe_d)
          (by decide)
        have hset : {w : ℂ | ‖w - d‖ * ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ ≤ 1} =
            {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} := by
          ext w; change (_ ≤ (1 : ℝ)) ↔ (_ ≤ (1 : ℝ))
          exact Iff.of_eq (congrArg (· ≤ 1) (by ring))
        rwa [hset] at hcov
      · have hM_eq : M = ‖a - g‖ := max_eq_left hle
        have hSe_a := hSe_gen a b0 c d hM_eq.symm rfl hdel (hdel.trans hac) (hdel.trans had)
        exact chk1111Core_sound (r0 := a) (r1 := b0) (r2 := c) (r3 := d) (md := 1750) (mS := 7200)
          (by rw [hsc_md]; exact hdel)
          (by rw [hsc_md]; exact hdel.trans hac)
          (by rw [hsc_md]; exact hdel.trans had)
          (by rw [hsc_md]; exact hdel.trans hbc)
          (by rw [hsc_md]; exact hdel.trans hbd)
          (by rw [hsc_md]; exact hdel.trans hcd)
          (by rw [hsc_mS]; exact hSe_a)
          (by decide)

lemma cutoff_uc_large {a b0 c d : ℂ} (hord : IsOrdered a b0 c d)
    (hd1 : ‖a - b0‖ / 2 ≤ 7 / 8) (huc : 7 / 2 ≤ ‖(a + b0) / 2 - c‖) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  have hud : 7 / 2 ≤ ‖(a + b0) / 2 - d‖ := huc.trans hord.2.2.2.2.2.1
  exact chk211Core_sound (d1u := 10500) (d2l := 0) (R := 13200) (Rc := 5400) (Rd := 5400)
    (huc := 21000) (hud := 21000)
    (by norm_num [sc]) (hd1.trans_eq (by norm_num [sc]))
    ((by norm_num [sc] : sc (2 * 21000) = 7 / 2).trans_le huc)
    ((by norm_num [sc] : sc (2 * 21000) = 7 / 2).trans_le hud)
    (by simp only [sc, Int.cast_zero, zero_div]; positivity)
    (by decide)

lemma cutoff_ud_large {a b0 c d : ℂ} (_hord : IsOrdered a b0 c d)
    (hd1 : ‖a - b0‖ / 2 ≤ 7 / 8) (_huc : ‖(a + b0) / 2 - c‖ ≤ 7 / 2)
    (hud : 5 ≤ ‖(a + b0) / 2 - d‖) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  rcases le_or_gt (51 / 20 : ℝ) ‖(a + b0) / 2 - c‖ with huc_mid | huc_low
  · exact chk211Core_sound (d1u := 10500) (d2l := 0) (R := 13200) (Rc := 7800) (Rd := 3000)
      (huc := 15300) (hud := 30000)
      (by norm_num [sc]) (hd1.trans_eq (by norm_num [sc]))
      ((by norm_num [sc] : sc (2 * 15300) = 51 / 20).trans_le huc_mid)
      ((by norm_num [sc] : sc (2 * 30000) = 5).trans_le hud)
      (by simp only [sc, Int.cast_zero, zero_div]; positivity)
      (by decide)
  · have h8md2 := id_md a b0 c d
    have hud2 : (5 : ℝ) ^ 2 ≤ ‖(a + b0) / 2 - d‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hud 2
    have huc2 : ‖(a + b0) / 2 - c‖ ^ 2 ≤ (51 / 20 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) huc_low.le 2
    have hd2_sq : 0 ≤ (‖c - d‖ / 2) ^ 2 := sq_nonneg _
    have hmd_sq : 8 * (29 / 10 : ℝ) ^ 2 ≤ 8 * ‖d - (a + b0 + c + d) / 4‖ ^ 2 := by
      linarith only [h8md2, hud2, huc2, hd2_sq]
    have hmd_lo : 29 / 10 ≤ ‖d - (a + b0 + c + d) / 4‖ := by
      by_contra! hlt
      have := pow_lt_pow_left₀ (n := 2) hlt (norm_nonneg _) (by norm_num)
      linarith only [hmd_sq, this]
    exact chk31Core_sound (x := a) (y := b0) (z := c) (rfar := d)
      (du := 10500) (R3 := 21840) (R1 := 2160) (qfar := 11600) (qnear := 10200)
      (hd1.trans_eq (by norm_num [sc]))
      (huc_low.le.trans_eq (by norm_num [sc]))
      ((by norm_num [sc] : sc (3 * 11600) = 29 / 10).trans_le hmd_lo)
      (by decide)

/- ## Compact Box Certificate Trees (`K = 12000`) -/

def initBox : Box :=
  { d1l := 0, d1u := 10500, ucl := 0, ucu := 42000, udl := 0, udu := 60000,
    d2l := 0, d2u := 51000, mal := 0, mau := 42000 }

def treeA : Tree :=
  (.s3 25500 (.s2 30000 (.s1 21000 (.s3 12750 (.lf (.ce 21435 32459)) (.s2 15000 (.s3 19125 (.lf (.ce 18940 30320)) (.lf .i1)) (.s1 10500 (.s0 5250 (.lf (.cd 16200 7800 4625 3500)) (.s0 7875 (.lf (.cd 18000 6000 4625 3500)) (.lf .i2))) (.s0 5250 (.s3 19125 (.s2 22500 (.lf (.ce 21223 29909)) (.lf (.c211 14400 6000 3600 5250 11250))) (.lf (.c211 12000 6000 6000 5250 7500))) (.s3 19125 (.s2 22500 (.lf (.ce 21223 32556)) (.s3 15937 (.lf (.ce 22677 33838)) (.s0 7875 (.lf (.c211 14400 6000 3600 5250 11250)) (.s2 26250 (.lf (.ce 22781 33931)) (.s1 15750 (.lf (.cd 20400 3600 6814 5250)) (.s1 18375 (.s0 9187 (.lf (.cd 20400 3600 6722 6125)) (.s3 17531 (.s2 28125 (.lf (.ce 22274 33048)) (.lf (.cd 20400 3600 7031 6125))) (.lf (.cd 20400 3600 7045 6125)))) (.s3 17531 (.lf (.ce 22931 34617)) (.s2 28125 (.lf (.ce 22995 34674)) (.lf (.cd 21360 2640 7241 7000)))))))))) (.s2 22500 (.s0 7875 (.lf (.c211 14400 4800 4800 5250 7500)) (.s3 22312 (.s2 18750 (.lf (.ce 22169 33386)) (.s1 15750 (.s0 9187 (.lf (.cd 20400 3600 6456 5250)) (.lf .i2)) (.s1 18375 (.s3 20718 (.lf (.ce 21927 32737)) (.lf .i1)) (.lf (.ce 22826 34525))))) (.lf .i1))) (.s1 15750 (.lf (.cd 20400 3600 6937 5250)) (.s0 7875 (.lf (.cd 19200 4800 6741 7000)) (.s3 22312 (.s2 26250 (.s1 18375 (.lf (.cd 21360 2640 6847 6125)) (.s0 9187 (.lf (.cd 21360 2640 6741 7000)) (.s3 20718 (.s2 24375 (.lf (.ce 22418 34166)) (.lf (.cd 21360 2640 7007 7000))) (.lf (.cd 21360 2640 7123 7000))))) (.lf (.cd 21360 2640 7284 7000))) (.lf (.cd 20400 3600 7513 7000))))))))))) (.s3 12750 (.lf (.ce 20108 41414)) (.s2 15000 (.lf .i0) (.s1 31500 (.s0 5250 (.s3 19125 (.s2 22500 (.lf (.ce 20225 34208)) (.lf (.c211 14400 6000 3600 10500 11250))) (.lf (.c211 12000 6000 6000 10500 7500))) (.s3 19125 (.s2 22500 (.lf (.ce 20225 36545)) (.s3 15937 (.lf (.ce 21746 37692)) (.s0 7875 (.lf (.c211 13200 6600 4200 10500 11250)) (.s2 26250 (.lf (.ce 21855 37775)) (.s1 26250 (.s3 17531 (.lf (.ce 22647 36365)) (.s1 23625 (.s0 9187 (.lf (.c211 14400 6000 3600 10500 13125)) (.s2 28125 (.lf (.ce 22712 35509)) (.s1 22312 (.lf (.cd 21360 2640 7187 7438)) (.lf (.c211 14400 6000 3600 11156 14062))))) (.lf (.c211 14400 6000 3600 11812 13125)))) (.lf (.c211 14400 6000 3600 13125 13125))))))) (.s2 22500 (.s1 26250 (.s0 7875 (.lf (.c211 14400 4800 4800 10500 7500)) (.s3 22312 (.lf (.ce 22541 36277)) (.s2 18750 (.lf .i0) (.s1 23625 (.s2 20625 (.lf .i0) (.lf (.c211 14400 6000 3600 10500 10312))) (.lf .i0))))) (.lf .i0)) (.s1 26250 (.s0 7875 (.lf (.c211 12000 6000 6000 10500 11250)) (.s3 22312 (.s1 23625 (.s2 26250 (.s3 20718 (.lf (.ce 22918 35684)) (.lf (.c211 14400 6000 3600 10500 11250))) (.s0 9187 (.lf (.cd 20400 3600 7172 7875)) (.s3 20718 (.s2 28125 (.s1 22312 (.lf (.cd 21360 2640 7230 7438)) (.lf (.c211 14400 6000 3600 11156 13125))) (.lf (.cd 21360 2640 7462 7875))) (.lf (.cd 21360 2640 7531 7875))))) (.lf (.c211 14400 6000 3600 11812 11250))) (.lf (.c211 14400 6000 3600 10500 11250)))) (.lf (.c211 14400 6000 3600 13125 11250)))))) (.lf .i0))))) (.s1 21000 (.s2 45000 (.s3 12750 (.s2 37500 (.s1 10500 (.s0 5250 (.lf (.cd 16200 7800 5997 3500)) (.s0 7875 (.lf (.cd 18000 6000 5997 3500)) (.lf .i2))) (.s0 5250 (.s1 15750 (.lf (.cd 18000 6000 5835 5250)) (.s3 6375 (.lf (.ce 22953 31928)) (.s2 33750 (.lf (.ce 22761 31745)) (.lf (.cd 19200 4800 6687 7000))))) (.s3 6375 (.s1 15750 (.s2 33750 (.lf (.ce 21068 30899)) (.lf (.cd 20400 3600 6634 5250))) (.lf (.ce 22953 34421))) (.s1 15750 (.s2 33750 (.s3 9562 (.lf (.ce 21954 31710)) (.s0 7875 (.lf (.cd 18000 6000 6455 5250)) (.s1 13125 (.lf .i2) (.lf (.ce 22969 32812))))) (.lf (.cd 20400 3600 6884 5250))) (.s2 33750 (.lf (.ce 22761 34251)) (.s0 7875 (.lf (.cd 19200 4800 6687 7000)) (.s3 9562 (.s1 18375 (.lf (.cd 21360 2640 6793 6125)) (.s2 35625 (.lf (.ce 22412 34162)) (.lf (.cd 21360 2640 7081 7000)))) (.lf (.cd 21360 2640 6996 7000))))))))) (.lf (.cd 21360 2640 7243 7000))) (.s1 10500 (.lf (.cd 18000 6000 7036 3500)) (.s0 5250 (.lf (.cd 19200 4800 6702 7000)) (.s3 19125 (.s2 37500 (.s1 15750 (.lf (.cd 20400 3600 6899 5250)) (.s0 7875 (.lf (.cd 19200 4800 6702 7000)) (.s3 15937 (.s2 33750 (.s1 18375 (.lf (.cd 21360 2640 6808 6125)) (.s3 14343 (.s2 31875 (.lf (.ce 22206 33982)) (.lf (.cd 21360 2640 7053 7000))) (.lf (.cd 21360 2640 6965 7000)))) (.lf (.cd 21360 2640 7408 7000))) (.lf (.cd 21360 2640 7248 7000))))) (.lf (.cd 20400 3600 8125 7000))) (.lf (.cd 20400 3600 7864 7000)))))) (.lf (.cd 20400 3600 8845 7000))) (.s3 12750 (.s2 45000 (.s1 31500 (.s0 5250 (.s2 37500 (.s3 6375 (.lf (.ce 22421 35987)) (.s1 26250 (.s2 33750 (.lf (.ce 22225 33642)) (.lf (.c211 11400 7200 5400 10500 16875))) (.lf (.c211 9600 7200 7200 13125 15000)))) (.lf (.c211 11400 7200 5400 10500 18750))) (.s3 6375 (.s2 37500 (.lf (.ce 22421 38216)) (.s0 7875 (.lf (.c22 12000 12000 29715)) (.lf .i0))) (.s2 37500 (.s2 33750 (.lf (.ce 22225 38063)) (.s1 26250 (.s0 7875 (.s1 23625 (.s3 9562 (.s3 7968 (.lf (.ce 22800 34202)) (.lf (.cd 20400 3600 6708 7875))) (.lf (.cd 20400 3600 6879 7875))) (.lf (.c211 12600 7200 4200 11812 16875))) (.s3 9562 (.s3 7968 (.lf (.ce 22800 36492)) (.s2 35625 (.lf (.ce 22122 35931)) (.s1 23625 (.s0 9187 (.lf (.cd 21360 2640 7100 7875)) (.s0 9843 (.lf (.cd 21360 2640 7100 7875)) (.lf .i0))) (.s0 9187 (.lf (.c211 13200 6600 4200 11812 17812)) (.s0 9843 (.lf (.c211 14400 6000 3600 11812 17812)) (.lf .i0)))))) (.s1 23625 (.s0 9187 (.lf (.cd 21360 2640 6879 7875)) (.s3 11156 (.s2 35625 (.lf (.ce 22675 35477)) (.s1 22312 (.lf (.cd 21360 2640 7320 7438)) (.s0 9843 (.lf (.cd 21360 2640 7262 7875)) (.s3 10359 (.s2 36562 (.lf (.ce 22794 35711)) (.lf (.cd 21360 2640 7454 7875))) (.lf (.cd 22200 1800 7353 7875)))))) (.s2 35625 (.s0 9843 (.lf (.cd 21360 2640 7076 7875)) (.s2 34687 (.lf (.ce 22760 35549)) (.s1 22312 (.lf (.cd 21360 2640 7320 7438)) (.s3 11953 (.lf (.ce 22823 35736)) (.lf (.cd 22200 1800 7367 7875)))))) (.lf (.cd 21360 2640 7449 7875))))) (.s0 9187 (.lf (.c211 14400 6000 3600 11812 16875)) (.s3 11156 (.s2 35625 (.lf (.ce 22350 36388)) (.s1 24937 (.s0 9843 (.lf (.c211 14400 6000 3600 11812 17812)) (.s2 36562 (.s3 10359 (.lf (.ce 22628 36155)) (.s1 24281 (.s3 10757 (.lf (.ce 22767 36048)) (.lf (.cd 22200 1800 7371 8094))) (.lf (.ce 22825 36391)))) (.lf (.cd 22200 1800 7394 8313)))) (.lf (.c211 14400 6000 3600 12468 17812)))) (.s2 35625 (.s1 24937 (.s3 11953 (.lf (.ce 22657 36179)) (.s2 34687 (.lf (.ce 22436 35995)) (.s0 9843 (.lf (.cd 21360 2640 7307 8313)) (.s2 35156 (.lf (.ce 22708 36222)) (.lf (.cd 22200 1800 7400 8313)))))) (.lf (.ce 22807 36908))) (.s1 24937 (.lf (.cd 22200 1800 7390 8313)) (.lf (.c211 14400 6000 3600 12468 17812))))))))) (.lf (.c211 14400 6000 3600 13125 16875)))) (.s1 26250 (.s0 7875 (.lf (.cd 21360 2640 7239 8750)) (.s3 9562 (.s2 41250 (.s1 23625 (.lf (.cd 22200 1800 7364 7875)) (.s0 9187 (.lf (.cd 21360 2640 7239 8750)) (.s3 7968 (.lf .i0) (.s2 39375 (.s1 24937 (.lf (.cd 22200 1800 7432 8313)) (.lf (.c211 14400 6000 3600 12468 18750))) (.lf (.cd 22200 1800 7766 8750)))))) (.lf (.cd 22200 1800 8044 8750))) (.lf (.cd 22200 1800 7526 8750)))) (.lf (.c211 14400 6000 3600 13125 18750)))))) (.s0 5250 (.lf (.c211 9600 7200 7200 15750 15000)) (.s2 37500 (.s1 36750 (.s3 6375 (.lf (.ce 20828 40492)) (.s3 9562 (.lf (.ce 21723 41114)) (.lf (.c211 14400 6000 3600 15750 15000)))) (.lf (.c211 13200 6600 4200 18375 15000))) (.lf (.c211 12600 7200 4200 15750 18750))))) (.s1 31500 (.s0 5250 (.lf (.c211 9600 7200 7200 10500 22500)) (.s3 6375 (.lf (.c22 13200 10800 34530)) (.s2 52500 (.s1 26250 (.lf (.cd 21360 2640 8842 8750)) (.lf (.c211 12600 7200 4200 13125 22500))) (.lf (.cd 22200 1800 10220 10500))))) (.lf (.c211 12000 6000 6000 15750 22500)))) (.s1 31500 (.s2 45000 (.s0 5250 (.lf (.c211 14400 6000 3600 10500 15000)) (.s3 19125 (.s2 37500 (.s1 26250 (.s0 7875 (.s3 15937 (.s2 33750 (.s1 23625 (.s3 14343 (.lf (.ce 22942 34328)) (.lf (.cd 20400 3600 6847 7875))) (.lf (.c211 14400 6000 3600 11812 15000))) (.lf (.cd 21360 2640 7171 8750))) (.lf (.cd 21360 2640 7006 8750))) (.s3 15937 (.s2 33750 (.s2 31875 (.lf (.ce 22724 36429)) (.s1 23625 (.s0 9187 (.lf (.cd 21360 2640 6937 7875)) (.s3 14343 (.s1 22312 (.lf (.ce 22942 35280)) (.lf (.ce 22787 35705))) (.s1 22312 (.lf (.cd 21360 2640 7250 7438)) (.s0 9843 (.lf (.cd 21360 2640 7192 7875)) (.s2 32812 (.s3 15140 (.lf (.ce 22659 35597)) (.s1 22968 (.lf (.cd 21360 2640 7355 7656)) (.s3 15538 (.lf (.ce 22779 35768)) (.lf (.cd 21360 2640 7396 7875))))) (.lf (.cd 22200 1800 7365 7875))))))) (.s3 14343 (.lf (.ce 22621 36610)) (.s0 9187 (.lf (.c211 14400 6000 3600 11812 15937)) (.s1 24937 (.s0 9843 (.s2 32812 (.lf (.ce 22902 36014)) (.lf (.cd 21360 2640 7305 8313))) (.s3 15140 (.s2 32812 (.lf (.ce 22492 36042)) (.s2 33281 (.lf (.ce 22749 36256)) (.lf (.cd 22200 1800 7393 8313)))) (.s2 32812 (.s1 24281 (.s3 15538 (.lf (.ce 22695 35987)) (.lf (.cd 22200 1800 7366 8094))) (.lf (.ce 22816 36384))) (.lf (.cd 22200 1800 7438 8313))))) (.s0 9843 (.lf (.c211 14400 6000 3600 12468 15937)) (.s2 32812 (.lf (.ce 22727 36842)) (.s3 15140 (.s1 25593 (.lf (.ce 22833 36699)) (.lf (.ce 22742 36930))) (.s1 25593 (.s0 10171 (.lf (.cd 22200 1800 7407 8531)) (.s3 15538 (.s2 33281 (.lf (.ce 22775 36651)) (.lf (.cd 22200 1800 7493 8531))) (.lf (.cd 22200 1800 7475 8531)))) (.lf (.c211 14400 6000 3600 12796 16406))))))))))) (.s0 9187 (.lf (.cd 21360 2640 7171 8750)) (.s2 35625 (.s1 23625 (.s3 14343 (.s1 22312 (.lf (.cd 21360 2640 7354 7438)) (.s0 9843 (.lf (.cd 21360 2640 7297 7875)) (.s3 13546 (.s2 34687 (.s1 22968 (.lf (.cd 21360 2640 7326 7656)) (.lf (.ce 22867 35843))) (.lf (.cd 21360 2640 7478 7875))) (.lf (.cd 21360 2640 7416 7875))))) (.lf (.cd 21360 2640 7540 7875))) (.s3 14343 (.s1 24937 (.s2 34687 (.s3 13546 (.lf (.ce 22783 36284)) (.s0 9843 (.lf (.cd 21360 2640 7356 8313)) (.s1 24281 (.lf (.cd 22200 1800 7386 8094)) (.s2 34218 (.lf (.ce 22797 36368)) (.lf (.cd 22200 1800 7445 8313)))))) (.lf (.cd 22200 1800 7419 8313))) (.s0 9843 (.lf (.c211 14400 6000 3600 12468 16875)) (.s2 34687 (.s3 13546 (.lf (.ce 22608 36744)) (.s1 25593 (.s2 34218 (.lf (.ce 22708 36595)) (.lf (.cd 22200 1800 7414 8531))) (.lf (.c211 14400 6000 3600 12796 16875)))) (.lf (.c211 14400 6000 3600 12468 17343))))) (.s1 24937 (.lf (.cd 22200 1800 7481 8313)) (.s0 9843 (.lf (.cd 22200 1800 7418 8750)) (.s3 15140 (.s2 34687 (.s1 25593 (.lf (.cd 22200 1800 7450 8531)) (.lf (.c211 14400 6000 3600 12796 16875))) (.lf (.cd 22200 1800 7596 8750))) (.lf (.cd 22200 1800 7549 8750))))))) (.lf (.cd 22200 1800 7540 8750))))) (.s2 33750 (.s1 23625 (.s0 9187 (.lf (.cd 20400 3600 7135 7875)) (.s3 17531 (.s2 31875 (.s1 22312 (.lf (.cd 21360 2640 7193 7438)) (.s0 9843 (.lf (.cd 21360 2640 7135 7875)) (.s3 16734 (.s2 30937 (.lf (.ce 22511 35471)) (.s1 22968 (.lf (.cd 21360 2640 7329 7656)) (.lf (.ce 22915 35884)))) (.s2 30937 (.s1 22968 (.lf (.cd 21360 2640 7314 7656)) (.lf (.ce 22880 35854))) (.lf (.cd 21360 2640 7447 7875)))))) (.lf (.cd 21360 2640 7466 7875))) (.lf (.cd 21360 2640 7440 7875)))) (.s0 9187 (.lf (.c211 14400 6000 3600 11812 15000)) (.s3 17531 (.s1 24937 (.s2 31875 (.s3 16734 (.lf (.ce 22832 36325)) (.lf (.c211 14400 6000 3600 11812 15000))) (.lf (.cd 22200 1800 7406 8313))) (.lf (.c211 14400 6000 3600 12468 15000))) (.lf (.c211 14400 6000 3600 11812 15000))))) (.lf (.cd 22200 1800 7684 8750))))) (.s0 7875 (.lf (.c211 12000 6000 6000 13125 15000)) (.s3 15937 (.s2 33750 (.s1 28875 (.s0 9187 (.lf (.c211 14400 6000 3600 13125 15000)) (.s3 14343 (.lf (.ce 22256 37586)) (.s2 31875 (.lf (.ce 22031 37409)) (.s1 27562 (.s3 15140 (.lf (.ce 22648 37405)) (.lf (.c211 14400 6000 3600 13125 15937))) (.lf (.c211 14400 6000 3600 13781 15937)))))) (.lf (.c211 14400 6000 3600 14437 15000))) (.lf (.c211 14400 6000 3600 13125 16875))) (.lf (.c211 14400 6000 3600 13125 15000))))) (.s1 26250 (.lf (.cd 22200 1800 7910 8750)) (.lf (.c211 14400 6000 3600 13125 18750)))) (.s1 26250 (.lf (.cd 22200 1800 7642 8750)) (.lf (.c211 13200 6600 4200 13125 15000))))) (.s0 5250 (.lf (.c211 9600 7200 7200 10500 22500)) (.s2 52500 (.s1 26250 (.lf (.cd 21360 2640 9399 8750)) (.lf (.c211 12600 7200 4200 13125 22500))) (.lf (.cd 22200 1800 10705 10500))))) (.lf (.c211 14400 6000 3600 15750 15000)))))) (.lf (.c211 14400 4800 4800 0 0)))

def treeB : Tree :=
  (.s3 25500 (.s4 21000 (.s2 30000 (.s1 21000 (.lf (.ce 21000 39259)) (.s4 10500 (.lf (.ce 10500 46934)) (.s3 12750 (.lf (.ce 21000 41414)) (.s2 15000 (.lf .i0) (.s1 31500 (.s0 5250 (.lf (.ce 21000 40639)) (.s4 15750 (.lf (.ce 15750 42625)) (.s3 19125 (.lf (.ce 21000 39146)) (.s2 22500 (.lf (.ce 21000 40250)) (.s1 26250 (.lf (.ce 21000 40808)) (.lf (.c211 14400 6000 3600 13125 11250))))))) (.lf .i0)))))) (.s4 10500 (.lf .i5b) (.s2 45000 (.s1 21000 (.s3 12750 (.lf (.ce 21000 40201)) (.s1 10500 (.lf .i5b) (.s0 5250 (.lf (.cd 19200 4800 6702 7000)) (.s4 15750 (.lf .i5b) (.s3 19125 (.s2 37500 (.lf (.ce 21000 38858)) (.lf .i5b)) (.lf .i5b)))))) (.s3 12750 (.s4 15750 (.lf (.ce 15750 47724)) (.s1 31500 (.s0 5250 (.lf (.ce 21000 41549)) (.s2 37500 (.lf (.ce 21000 39779)) (.s1 26250 (.lf .i5b) (.lf (.c211 14400 6000 3600 13125 18750))))) (.s0 5250 (.lf (.c211 9600 7200 7200 15750 15000)) (.s2 37500 (.s1 36750 (.s3 6375 (.lf (.ce 21000 40492)) (.s3 9562 (.lf (.ce 21000 41114)) (.lf (.c211 14400 6000 3600 15750 15000)))) (.lf (.c211 13200 6600 4200 18375 15000))) (.lf (.c211 12600 7200 4200 15750 18750)))))) (.s1 31500 (.s0 5250 (.lf (.c211 14400 6000 3600 10500 15000)) (.s4 15750 (.lf .i5b) (.s3 19125 (.s2 37500 (.s1 26250 (.lf (.ce 21000 40422)) (.s3 15937 (.lf (.ce 21000 40912)) (.lf (.c211 14400 6000 3600 13125 15000)))) (.lf .i5b)) (.lf .i5b)))) (.lf (.c211 14400 6000 3600 15750 15000))))) (.lf .i5b)))) (.s2 30000 (.s4 31500 (.s1 21000 (.s2 15000 (.lf .i6) (.s3 12750 (.s1 10500 (.lf (.ca 21360 2640 4790 7000)) (.s0 5250 (.lf .i6) (.s4 26250 (.s3 6375 (.lf (.ca 18000 6000 7107 7000)) (.s2 22500 (.lf .i6) (.s0 7875 (.lf .i6) (.s4 23625 (.s3 9562 (.lf (.ca 20400 3600 6613 7000)) (.s1 15750 (.lf (.ca 21360 2640 4380 7000)) (.s2 26250 (.lf (.ca 21360 2640 4206 7000)) (.s4 22312 (.lf (.ce 22312 32459)) (.lf (.ca 20400 3600 4758 7437)))))) (.lf .i6))))) (.lf .i6)))) (.s1 10500 (.lf .i6) (.s0 5250 (.lf .i6) (.s4 26250 (.s3 19125 (.s2 22500 (.lf .i6) (.s1 15750 (.lf .i6) (.s0 7875 (.lf .i6) (.s4 23625 (.s3 15937 (.s2 26250 (.lf .i6) (.s4 22312 (.lf (.ce 22312 33838)) (.lf .i6))) (.lf .i6)) (.lf .i6))))) (.lf .i6)) (.lf .i6)))))) (.s2 15000 (.lf .i0) (.s1 31500 (.s3 12750 (.s0 5250 (.lf .i6) (.s4 26250 (.s3 6375 (.s2 22500 (.lf (.ca 20400 3600 7977 7000)) (.s1 26250 (.lf (.ca 21360 2640 8437 7000)) (.s0 7875 (.s4 23625 (.s3 3187 (.lf .i0) (.s2 26250 (.lf (.ca 19200 4800 7816 7000)) (.s0 6562 (.lf (.ca 21360 2640 8506 7000)) (.lf .i0)))) (.lf .i6)) (.lf .i0)))) (.s2 22500 (.s1 26250 (.s3 9562 (.lf (.ca 19200 4800 5621 7000)) (.lf (.ca 21360 2640 4809 7000))) (.lf .i0)) (.s1 26250 (.s4 23625 (.s3 9562 (.lf (.ca 21360 2640 8025 7000)) (.s0 7875 (.s2 26250 (.lf .i6) (.s1 23625 (.lf .i6) (.s4 22312 (.lf (.ce 22312 32881)) (.lf .i6)))) (.s2 26250 (.s4 22312 (.lf (.ce 22312 32744)) (.lf (.ca 21360 2640 5073 7437))) (.s4 22312 (.lf (.ce 22312 34317)) (.s1 23625 (.lf (.ca 21360 2640 5692 7437)) (.s3 11156 (.lf (.ca 21360 2640 6581 7437)) (.lf (.ca 22200 1800 6149 7437)))))))) (.lf (.ca 21360 2640 6195 7875))) (.s0 7875 (.s4 23625 (.s3 9562 (.s2 26250 (.lf (.ca 21360 2640 7484 7000)) (.s1 28875 (.lf (.ca 21360 2640 7771 7000)) (.s4 22312 (.lf (.ce 22312 34083)) (.lf (.ca 20400 3600 7808 7437))))) (.s2 26250 (.s1 28875 (.lf .i6) (.lf .i0)) (.s1 28875 (.s4 22312 (.lf (.ce 22312 33963)) (.lf .i6)) (.lf (.c211 12600 7200 4200 14437 13125))))) (.lf .i6)) (.s4 23625 (.s3 9562 (.s4 22312 (.lf (.ce 22312 35470)) (.lf (.ca 21360 2640 8778 7437))) (.s2 26250 (.s1 28875 (.s4 22312 (.lf (.ce 22312 33831)) (.lf (.ca 22200 1800 6148 7437))) (.lf .i0)) (.s4 22312 (.lf (.ce 22312 36459)) (.s1 28875 (.s3 11156 (.lf (.ca 22200 1800 7441 7437)) (.s0 9187 (.lf (.ca 22200 1800 6423 7437)) (.s2 28125 (.lf (.ca 22200 1800 6386 7437)) (.s4 22968 (.s1 27562 (.lf (.ce 22968 34827)) (.s0 9843 (.lf (.ce 22968 34975)) (.s3 11953 (.lf (.ce 22968 35076)) (.s2 29062 (.lf (.ce 22968 34961)) (.s1 28218 (.lf (.ce 22968 35089)) (.s4 22640 (.lf (.ce 22640 35355)) (.lf (.ca 22200 1800 6597 7546)))))))) (.lf (.ca 22200 1800 6578 7656)))))) (.s0 9187 (.lf (.c211 14400 6000 3600 14437 13125)) (.s2 28125 (.lf .i0) (.s1 30187 (.s3 11156 (.lf (.ca 22200 1800 7863 7437)) (.s0 9843 (.lf (.c211 14400 6000 3600 14437 14062)) (.s4 22968 (.s3 11953 (.s2 29062 (.lf (.ca 22200 1800 7191 7437)) (.s1 29531 (.s4 22640 (.lf (.ce 22640 35348)) (.lf (.ca 22200 1800 7056 7546))) (.lf (.c211 14400 6000 3600 14765 14531)))) (.s2 29062 (.s1 29531 (.s4 22640 (.lf (.ce 22640 35234)) (.lf (.ca 22200 1800 6488 7546))) (.lf .i0)) (.s1 29531 (.s0 10171 (.lf (.c211 14400 6000 3600 14437 14531)) (.s4 22640 (.lf (.ce 22640 35625)) (.lf (.c11 1695 7546)))) (.lf (.c211 14400 6000 3600 14765 14531))))) (.s3 11953 (.lf (.ca 22200 1800 7051 7656)) (.s2 29062 (.lf (.ca 22200 1800 6484 7656)) (.s1 29531 (.lf (.ca 22200 1800 6587 7656)) (.lf (.c211 14400 6000 3600 14765 14531)))))))) (.lf .i0)))))))) (.s3 9562 (.lf (.ca 20400 3600 7978 7875)) (.s2 26250 (.lf (.ca 21360 2640 6132 7875)) (.s1 28875 (.lf (.ca 22200 1800 6478 7875)) (.s3 11156 (.lf (.ca 21360 2640 7428 7875)) (.lf (.ca 22200 1800 7048 7875))))))))))) (.lf .i6))) (.s0 5250 (.lf .i6) (.s4 26250 (.s3 19125 (.s2 22500 (.s1 26250 (.lf .i6) (.lf .i0)) (.s1 26250 (.s0 7875 (.lf .i6) (.s4 23625 (.s3 15937 (.s2 26250 (.s4 22312 (.lf (.ce 22312 34111)) (.lf .i6)) (.s4 22312 (.lf (.ce 22312 35624)) (.s0 9187 (.lf .i6) (.s1 23625 (.s3 14343 (.lf (.ca 22200 1800 4533 7437)) (.lf .i6)) (.s3 14343 (.s2 28125 (.lf (.ca 22200 1800 4730 7437)) (.s4 22968 (.lf (.ce 22968 34940)) (.lf (.ca 22200 1800 4985 7656)))) (.s2 28125 (.lf .i6) (.s1 24937 (.lf .i6) (.s0 9843 (.lf .i6) (.s4 22968 (.s4 22640 (.lf (.ce 22640 35624)) (.lf .i6)) (.lf .i6)))))))))) (.s2 26250 (.lf .i6) (.s4 22312 (.lf (.ce 22312 37160)) (.lf .i6)))) (.lf .i6))) (.s0 7875 (.s2 26250 (.lf .i6) (.lf (.c211 14400 6000 3600 13125 13125))) (.s4 23625 (.s3 15937 (.s2 26250 (.s1 28875 (.s4 22312 (.lf (.ce 22312 35156)) (.s0 9187 (.lf .i6) (.s3 14343 (.s2 24375 (.lf .i0) (.s1 27562 (.lf (.ca 22200 1800 4445 7437)) (.lf .i0))) (.lf .i6)))) (.lf .i0)) (.s4 22312 (.lf (.ce 22312 37692)) (.s1 28875 (.s0 9187 (.s3 14343 (.s2 28125 (.lf .i6) (.s1 27562 (.lf .i6) (.lf (.c211 14400 6000 3600 13781 14062)))) (.lf .i6)) (.s3 14343 (.s2 28125 (.s1 27562 (.s4 22968 (.lf (.ce 22968 34664)) (.lf .i6)) (.s2 27187 (.lf .i0) (.s0 9843 (.s4 22968 (.lf (.ce 22968 34813)) (.lf .i6)) (.s1 28218 (.s4 22968 (.lf (.ce 22968 34927)) (.lf (.ca 22200 1800 4970 7656))) (.lf .i0))))) (.s1 27562 (.s0 9843 (.s4 22968 (.lf (.ce 22968 35062)) (.lf .i6)) (.s4 22968 (.s3 13546 (.lf (.ce 22968 35126)) (.s2 29062 (.lf (.ce 22968 35048)) (.s4 22640 (.lf (.ce 22640 35441)) (.s0 10171 (.s1 26906 (.lf (.ce 22968 34995)) (.s3 13944 (.lf (.ce 22968 35088)) (.s2 29531 (.lf .i6) (.s1 27234 (.lf (.ce 22968 35121)) (.s4 22804 (.lf (.ce 22804 35249)) (.lf .i6)))))) (.lf (.c11 1695 7546)))))) (.s3 13546 (.lf (.ca 22200 1800 5544 7656)) (.s2 29062 (.lf .i6) (.s0 10171 (.lf .i6) (.lf (.c11 1695 7656))))))) (.s0 9843 (.s2 29062 (.s4 22968 (.s3 13546 (.lf (.ce 22968 34878)) (.s1 28218 (.lf (.ce 22968 34928)) (.lf (.c211 14400 6000 3600 14109 14062)))) (.lf .i6)) (.lf (.c211 14400 6000 3600 13781 14531))) (.s4 22968 (.s3 13546 (.s2 29062 (.s1 28218 (.lf (.ce 22968 34992)) (.s0 10171 (.lf (.ce 22968 35066)) (.s4 22640 (.lf (.ce 22640 35259)) (.lf (.c11 1695 7546))))) (.s4 22640 (.lf (.ce 22640 35650)) (.s0 10171 (.s1 28218 (.s3 13148 (.lf (.ce 22968 35042)) (.lf (.ca 22200 1800 5756 7546))) (.lf (.c211 14400 6000 3600 14109 14531))) (.lf (.c11 1695 7546))))) (.s2 29062 (.s4 22640 (.lf (.ce 22640 35573)) (.s0 10171 (.s1 28218 (.lf (.ce 22968 35115)) (.s3 13944 (.s2 28593 (.lf (.ce 22968 35029)) (.s1 28546 (.lf (.ce 22968 35087)) (.lf (.c211 14400 6000 3600 14273 14296)))) (.s2 28593 (.s1 28546 (.lf .i6) (.s4 22804 (.lf (.ce 22804 35190)) (.lf .i6))) (.s1 28546 (.s4 22804 (.lf (.ce 22804 35248)) (.lf .i6)) (.lf (.c211 14400 6000 3600 14273 14296)))))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 35960)) (.s0 10171 (.s1 28218 (.s3 13944 (.s2 29531 (.lf (.ca 22200 1800 5388 7546)) (.s1 27890 (.s4 22804 (.lf (.ce 22804 35218)) (.lf (.ca 22200 1800 5307 7601))) (.lf (.c211 14400 6000 3600 13945 14765)))) (.s2 29531 (.s4 22804 (.lf (.ce 22804 35310)) (.lf (.ca 22200 1800 5055 7601))) (.s1 27890 (.s0 10007 (.lf (.c211 14400 6000 3600 13781 14765)) (.s4 22804 (.lf (.ce 22804 35378)) (.s3 14143 (.lf (.ca 22200 1800 5133 7601)) (.lf (.ca 22200 1800 5041 7601))))) (.lf (.c211 14400 6000 3600 13945 14765))))) (.lf (.c211 14400 6000 3600 14109 14531))) (.lf (.c11 1695 7546)))))) (.s3 13546 (.s2 29062 (.lf (.ca 22200 1800 5683 7656)) (.s0 10171 (.lf (.ca 22200 1800 5886 7656)) (.lf (.c11 1695 7656)))) (.s2 29062 (.s0 10171 (.lf (.ca 22200 1800 5152 7656)) (.lf (.c11 1695 7656))) (.s0 10171 (.s1 28218 (.s3 13944 (.lf (.ca 22200 1800 5295 7656)) (.lf .i6)) (.lf (.c211 14400 6000 3600 14109 14531))) (.lf (.c11 1695 7656))))))))) (.s2 28125 (.s0 9843 (.lf .i6) (.s4 22968 (.s3 15140 (.s1 27562 (.lf (.ce 22968 35001)) (.s2 27187 (.lf .i0) (.s1 28218 (.s4 22640 (.lf (.ce 22640 35262)) (.lf .i6)) (.lf .i0)))) (.lf (.c211 14400 6000 3600 13125 13125))) (.lf .i6))) (.s0 9843 (.lf (.c211 14400 6000 3600 13125 14062)) (.s3 15140 (.s1 27562 (.s4 22968 (.s2 29062 (.s1 26906 (.lf (.ce 22968 35129)) (.s0 10171 (.lf (.c211 14400 6000 3600 13453 14062)) (.s4 22640 (.lf (.ce 22640 35382)) (.lf (.c11 1695 7546))))) (.s4 22640 (.lf (.ce 22640 35771)) (.s0 10171 (.s1 26906 (.lf .i6) (.lf (.c211 14400 6000 3600 13453 14531))) (.lf (.c11 1695 7546))))) (.s2 29062 (.lf .i6) (.s0 10171 (.lf .i6) (.lf (.c11 1695 7656))))) (.s4 22968 (.s2 29062 (.s0 10171 (.lf (.c211 14400 6000 3600 13781 14062)) (.s4 22640 (.lf (.ce 22640 35902)) (.lf (.c11 1695 7546)))) (.s0 10171 (.lf (.c211 14400 6000 3600 13781 14531)) (.s4 22640 (.lf (.ce 22640 36286)) (.lf (.c11 1695 7546))))) (.s0 10171 (.lf (.c211 14400 6000 3600 13781 14062)) (.lf (.c11 1695 7656))))) (.lf (.c211 14400 6000 3600 13125 14062))))))) (.s0 9187 (.lf (.c211 14400 6000 3600 14437 13125)) (.s2 28125 (.lf .i0) (.s1 30187 (.s3 14343 (.s0 9843 (.lf (.c211 14400 6000 3600 14437 14062)) (.s4 22968 (.s3 13546 (.s2 29062 (.s1 29531 (.s4 22640 (.lf (.ce 22640 35530)) (.s0 10171 (.s2 28593 (.lf .i0) (.lf (.c211 14400 6000 3600 14437 14296))) (.lf (.c11 1695 7546)))) (.lf .i0)) (.s1 29531 (.s0 10171 (.lf (.c211 14400 6000 3600 14437 14531)) (.s4 22640 (.lf (.ce 22640 35918)) (.lf (.c11 1695 7546)))) (.lf (.c211 14400 6000 3600 14765 14531)))) (.s2 29062 (.s1 29531 (.s4 22640 (.lf (.ce 22640 35841)) (.s0 10171 (.s2 28593 (.lf .i0) (.lf (.c211 14400 6000 3600 14437 14296))) (.lf (.c11 1695 7546)))) (.lf .i0)) (.s1 29531 (.s0 10171 (.lf (.c211 14400 6000 3600 14437 14531)) (.s4 22640 (.lf (.ce 22640 36226)) (.lf (.c11 1695 7546)))) (.lf (.c211 14400 6000 3600 14765 14531))))) (.s3 13546 (.s2 29062 (.s1 29531 (.lf (.ca 22200 1800 5957 7656)) (.lf .i0)) (.s0 10171 (.lf (.c211 14400 6000 3600 14437 14531)) (.lf (.c11 1695 7656)))) (.s2 29062 (.s1 29531 (.s0 10171 (.s2 28593 (.lf .i0) (.lf (.c211 14400 6000 3600 14437 14296))) (.lf (.c11 1695 7656))) (.lf .i0)) (.s0 10171 (.lf (.c211 14400 6000 3600 14437 14531)) (.lf (.c11 1695 7656))))))) (.s0 9843 (.lf (.c211 14400 6000 3600 14437 14062)) (.s3 15140 (.s4 22968 (.s2 29062 (.s1 29531 (.s0 10171 (.lf (.c211 14400 6000 3600 14437 14062)) (.s4 22640 (.lf (.ce 22640 36168)) (.lf (.c11 1695 7546)))) (.lf .i0)) (.s1 29531 (.s0 10171 (.lf (.c211 14400 6000 3600 14437 14531)) (.s4 22640 (.lf (.ce 22640 36549)) (.lf (.c11 1695 7546)))) (.lf (.c211 14400 6000 3600 14765 14531)))) (.s0 10171 (.lf (.c211 14400 6000 3600 14437 14062)) (.lf (.c11 1695 7656)))) (.lf (.c211 14400 6000 3600 14437 14062))))) (.lf .i0))))))) (.s2 26250 (.s1 28875 (.s4 22312 (.lf (.ce 22312 36711)) (.lf .i6)) (.lf .i0)) (.lf (.c211 14400 6000 3600 13125 13125)))) (.s2 26250 (.lf .i6) (.s3 15937 (.s0 9187 (.lf .i6) (.s4 24937 (.s1 28875 (.s3 14343 (.s2 28125 (.lf .i6) (.s1 27562 (.lf .i6) (.s3 13546 (.lf (.ca 22200 1800 5487 7875)) (.lf .i6)))) (.lf .i6)) (.s2 28125 (.lf .i0) (.s1 30187 (.s3 14343 (.s0 9843 (.lf .i6) (.s4 24281 (.s3 13546 (.lf (.ca 22200 1800 6047 7875)) (.s2 29062 (.lf (.ca 22200 1800 5335 7875)) (.s1 29531 (.lf (.ca 22200 1800 5460 7875)) (.lf (.c211 14400 6000 3600 14765 14531))))) (.lf .i6))) (.s0 9843 (.lf .i6) (.s4 24281 (.s3 15140 (.s2 29062 (.lf .i6) (.s1 29531 (.lf .i6) (.lf (.c211 14400 6000 3600 14765 14531)))) (.lf .i6)) (.lf .i6)))) (.lf .i0)))) (.lf .i6))) (.lf (.c211 14400 6000 3600 13125 13125)))))))) (.s2 22500 (.lf .i6) (.s1 26250 (.lf .i6) (.lf (.c211 14400 6000 3600 13125 11250))))) (.lf .i6)))) (.lf .i0)))) (.lf .i6)) (.s1 21000 (.s2 45000 (.s4 31500 (.s3 12750 (.s2 37500 (.s0 5250 (.lf .i6) (.s4 26250 (.s1 10500 (.s3 6375 (.lf (.ca 20400 3600 8071 7000)) (.s0 7875 (.lf (.cd 18000 6000 6273 3500)) (.lf .i2))) (.s3 6375 (.s0 7875 (.lf (.ca 21360 2640 8753 7000)) (.lf .i0)) (.s1 15750 (.s4 23625 (.s2 33750 (.s0 7875 (.lf .i6) (.s3 9562 (.lf (.ca 20400 3600 6898 7000)) (.s0 9187 (.lf (.cd 20400 3600 6455 5250)) (.lf .i2)))) (.lf (.cd 20400 3600 6884 5250))) (.lf (.ca 22200 1800 6619 7875))) (.s0 7875 (.s4 23625 (.s2 33750 (.s3 9562 (.lf (.ca 20400 3600 6898 7000)) (.s1 18375 (.lf .i6) (.s4 22312 (.lf (.ce 22312 32812)) (.lf .i6)))) (.lf (.cd 19200 4800 6687 7000))) (.lf .i6)) (.s4 23625 (.s3 9562 (.s2 33750 (.lf (.ca 21360 2640 7978 7000)) (.s1 18375 (.lf (.cd 21360 2640 6793 6125)) (.s4 22312 (.lf (.ce 22312 35151)) (.lf (.ca 21360 2640 8561 7437))))) (.s2 33750 (.s4 22312 (.lf (.ce 22312 34251)) (.s1 18375 (.lf (.ca 22200 1800 5826 7437)) (.s3 11156 (.lf (.ca 21360 2640 6524 7437)) (.lf (.ca 22200 1800 6087 7437))))) (.lf (.cd 21360 2640 6996 7000)))) (.s3 9562 (.lf (.ca 20400 3600 7739 7875)) (.s2 33750 (.lf (.ca 21360 2640 5400 7875)) (.lf (.cd 21360 2640 6996 7000))))))))) (.lf .i6))) (.lf (.cd 21360 2640 7243 7000))) (.s1 10500 (.lf (.cd 18000 6000 7036 3500)) (.s0 5250 (.lf (.cd 19200 4800 6702 7000)) (.s3 19125 (.s2 37500 (.s4 26250 (.s1 15750 (.lf (.cd 20400 3600 6899 5250)) (.s0 7875 (.lf (.cd 19200 4800 6702 7000)) (.s3 15937 (.s2 33750 (.s4 23625 (.s1 18375 (.lf (.cd 21360 2640 6808 6125)) (.s4 22312 (.lf (.ce 22312 35561)) (.s0 9187 (.lf .i6) (.s3 14343 (.s2 31875 (.lf (.ca 22200 1800 4522 7437)) (.lf (.cd 21360 2640 7053 7000))) (.lf (.cd 21360 2640 6965 7000)))))) (.lf .i6)) (.lf (.cd 21360 2640 7408 7000))) (.lf (.cd 21360 2640 7248 7000))))) (.lf .i6)) (.lf (.cd 20400 3600 8125 7000))) (.lf (.cd 20400 3600 7864 7000)))))) (.lf .i6)) (.lf (.cd 20400 3600 8845 7000))) (.s4 31500 (.s3 12750 (.s2 45000 (.s1 31500 (.s0 5250 (.s4 26250 (.s2 37500 (.s1 26250 (.s3 6375 (.s2 33750 (.lf .i6) (.lf (.c22 10800 13200 27375))) (.s2 33750 (.lf .i6) (.lf (.c211 11400 7200 5400 10500 16875)))) (.lf (.c211 9600 7200 7200 13125 15000))) (.lf (.c211 11400 7200 5400 10500 18750))) (.lf .i6)) (.s4 26250 (.s3 6375 (.s2 37500 (.s0 7875 (.s4 23625 (.s3 3187 (.lf .i0) (.s1 26250 (.s2 33750 (.lf (.ca 21360 2640 8563 7000)) (.s0 6562 (.lf (.c211 13200 6600 4200 10500 16875)) (.lf .i0))) (.s2 33750 (.s0 6562 (.lf (.c211 11400 7200 5400 13125 15000)) (.lf .i0)) (.lf (.c22 12000 12000 29553))))) (.lf (.ca 22200 1800 9825 7875))) (.lf .i0)) (.s0 7875 (.lf (.c22 12000 12000 29715)) (.lf .i0))) (.s2 37500 (.s1 26250 (.s0 7875 (.s4 23625 (.s3 9562 (.s4 22312 (.lf (.ce 22312 35541)) (.lf (.ca 21360 2640 8825 7437))) (.s2 33750 (.s4 22312 (.lf (.ce 22312 34651)) (.lf .i6)) (.s1 23625 (.lf (.cd 20400 3600 6879 7875)) (.lf (.c211 12600 7200 4200 11812 16875))))) (.s3 9562 (.lf (.ca 20400 3600 8030 7875)) (.lf .i6))) (.s4 23625 (.s3 9562 (.s2 33750 (.s4 22312 (.lf (.ce 22312 35015)) (.lf (.ca 21360 2640 8468 7437))) (.s4 22312 (.lf (.ce 22312 36873)) (.s1 23625 (.lf (.ca 22200 1800 9114 7437)) (.s0 9187 (.lf (.ca 22200 1800 9239 7437)) (.s3 7968 (.lf .i0) (.lf (.ca 22200 1800 9495 7437))))))) (.s2 33750 (.s4 22312 (.lf (.ce 22312 36016)) (.s3 11156 (.lf (.ca 22200 1800 7952 7437)) (.s1 23625 (.s0 9187 (.lf (.ca 22200 1800 6181 7437)) (.s2 31875 (.lf (.ca 22200 1800 6047 7437)) (.s4 22968 (.lf (.ce 22968 35096)) (.lf (.ca 22200 1800 6342 7656))))) (.s0 9187 (.s2 31875 (.lf (.ca 22200 1800 6234 7437)) (.s1 24937 (.s4 22968 (.lf (.ce 22968 34812)) (.lf .i6)) (.lf (.c211 14400 6000 3600 12468 15937)))) (.s2 31875 (.s4 22968 (.s1 24937 (.lf (.ce 22968 34670)) (.s0 9843 (.lf (.ce 22968 34769)) (.s3 11953 (.lf (.ce 22968 34870)) (.s2 30937 (.lf (.ce 22968 34730)) (.s1 25593 (.lf (.ce 22968 34909)) (.s4 22640 (.lf (.ce 22640 35152)) (.lf (.ca 22200 1800 6413 7546)))))))) (.lf (.ca 22200 1800 6393 7656))) (.s1 24937 (.s4 22968 (.s3 11953 (.lf (.ca 22200 1800 7220 7437)) (.s2 32812 (.lf (.ce 22968 35105)) (.s0 9843 (.s1 24281 (.lf (.ce 22968 34938)) (.s4 22640 (.lf (.ce 22640 35169)) (.lf (.ca 22200 1800 6429 7546)))) (.s4 22640 (.lf (.ce 22640 35547)) (.s0 10171 (.lf (.ca 22200 1800 6597 7546)) (.lf (.c11 1695 7546))))))) (.lf (.ca 22200 1800 6747 7656))) (.s0 9843 (.s2 32812 (.s4 22968 (.s3 11953 (.lf (.ce 22968 34922)) (.s1 25593 (.lf (.ce 22968 34960)) (.lf (.c211 14400 6000 3600 12796 15937)))) (.lf (.ca 22200 1800 6440 7656))) (.lf (.c211 14400 6000 3600 12468 16406))) (.s4 22968 (.s3 11953 (.s2 32812 (.lf (.ca 22200 1800 7248 7437)) (.s4 22640 (.lf (.ce 22640 35742)) (.lf (.ca 22200 1800 7379 7546)))) (.s2 32812 (.s4 22640 (.lf (.ce 22640 35580)) (.s0 10171 (.lf (.ca 22200 1800 6627 7546)) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 36016)) (.s0 10171 (.s1 25593 (.s3 12351 (.lf (.ca 22200 1800 6803 7546)) (.s2 33281 (.lf (.ca 22200 1800 6484 7546)) (.s1 25265 (.lf (.ca 22200 1800 6578 7546)) (.lf (.c211 14400 6000 3600 12632 16640))))) (.lf (.c211 14400 6000 3600 12796 16406))) (.lf (.c11 1695 7546)))))) (.s3 11953 (.lf (.ca 22200 1800 7150 7656)) (.s2 32812 (.lf (.ca 22200 1800 6546 7656)) (.s0 10171 (.lf (.ca 22200 1800 6767 7656)) (.lf (.c11 1695 7656))))))))))))) (.s4 22312 (.lf (.ce 22312 37825)) (.s1 23625 (.s0 9187 (.lf (.cd 21360 2640 6879 7875)) (.s3 11156 (.s2 35625 (.lf (.ca 22200 1800 7948 7437)) (.s1 22312 (.lf (.cd 21360 2640 7320 7438)) (.s3 10359 (.lf (.ca 22200 1800 8637 7437)) (.lf (.cd 22200 1800 7353 7875))))) (.s2 35625 (.s0 9843 (.lf (.cd 21360 2640 7076 7875)) (.s1 22312 (.s4 22968 (.s2 34687 (.lf (.ce 22968 35123)) (.lf (.cd 21360 2640 7320 7438))) (.lf (.ca 22200 1800 6785 7656))) (.s4 22968 (.s3 11953 (.s2 34687 (.lf (.ca 22200 1800 7222 7437)) (.s1 22968 (.lf (.cd 21360 2640 7292 7656)) (.s4 22640 (.lf (.ce 22640 35736)) (.lf (.ca 22200 1800 7375 7546))))) (.s2 34687 (.s4 22640 (.lf (.ce 22640 35549)) (.s0 10171 (.lf (.ca 22200 1800 6599 7546)) (.lf (.c11 1695 7546)))) (.lf (.cd 22200 1800 7367 7875)))) (.s3 11953 (.lf (.ca 22200 1800 7146 7656)) (.s2 34687 (.lf (.ca 22200 1800 6519 7656)) (.lf (.cd 22200 1800 7367 7875))))))) (.lf (.cd 21360 2640 7449 7875))))) (.s0 9187 (.lf (.c211 14400 6000 3600 11812 16875)) (.s3 11156 (.s2 35625 (.s4 22968 (.s3 10359 (.lf (.ca 22200 1800 8607 7437)) (.s1 24937 (.s0 9843 (.lf (.ca 22200 1800 7834 7437)) (.s2 34687 (.lf (.ca 22200 1800 7767 7437)) (.s1 24281 (.lf (.ca 22200 1800 7946 7437)) (.s4 22640 (.lf (.ce 22640 35923)) (.lf (.ca 22200 1800 7909 7546)))))) (.s0 9843 (.lf (.c211 14400 6000 3600 12468 16875)) (.s2 34687 (.s1 25593 (.lf (.ca 22200 1800 7943 7437)) (.lf (.c211 14400 6000 3600 12796 16875))) (.lf (.c211 14400 6000 3600 12468 17343)))))) (.lf (.ca 22200 1800 8214 7656))) (.s1 24937 (.s0 9843 (.lf (.c211 14400 6000 3600 11812 17812)) (.s2 36562 (.s4 22968 (.s3 10359 (.lf (.ca 22200 1800 8609 7437)) (.s4 22640 (.lf (.ce 22640 36391)) (.s0 10171 (.lf (.ca 22200 1800 8119 7546)) (.lf (.c11 1695 7546))))) (.lf (.ca 22200 1800 8216 7656))) (.lf (.cd 22200 1800 7394 8313)))) (.lf (.c211 14400 6000 3600 12468 17812)))) (.s2 35625 (.s1 24937 (.s0 9843 (.s4 22968 (.s1 24281 (.s3 11953 (.s2 34687 (.lf (.ce 22968 35115)) (.lf (.cd 21360 2640 7232 8094))) (.lf (.cd 21360 2640 7153 8094))) (.lf (.c211 14400 6000 3600 12140 16875))) (.s3 11953 (.lf (.ca 22200 1800 7205 7656)) (.s2 34687 (.lf (.ca 22200 1800 6584 7656)) (.lf (.cd 21360 2640 7307 8313))))) (.s4 22968 (.s3 11953 (.s2 34687 (.s4 22640 (.lf (.ce 22640 35720)) (.lf (.ca 22200 1800 7362 7546))) (.s4 22640 (.lf (.ce 22640 36179)) (.s0 10171 (.s1 24281 (.lf (.ca 22200 1800 7398 7546)) (.lf (.c211 14400 6000 3600 12140 17343))) (.lf (.c11 1695 7546))))) (.s2 34687 (.s4 22640 (.lf (.ce 22640 35995)) (.s0 10171 (.s3 12351 (.lf (.ca 22200 1800 6990 7546)) (.s1 24281 (.s2 34218 (.lf (.ca 22200 1800 6470 7546)) (.s1 23953 (.lf (.cd 21360 2640 7316 7985)) (.s4 22804 (.lf (.ce 22804 35579)) (.lf (.ca 22200 1800 6550 7601))))) (.s2 34218 (.s1 24609 (.lf (.ca 22200 1800 6573 7546)) (.s4 22804 (.lf (.ce 22804 35579)) (.lf (.ca 22200 1800 6550 7601)))) (.s1 24609 (.s4 22804 (.lf (.ce 22804 35692)) (.lf (.ca 22200 1800 6651 7601))) (.lf (.c211 14400 6000 3600 12304 17109)))))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 36450)) (.s0 10171 (.s1 24281 (.lf (.cd 21360 2640 7338 8094)) (.lf (.c211 14400 6000 3600 12140 17343))) (.lf (.c11 1695 7546)))))) (.s3 11953 (.lf (.ca 22200 1800 7508 7656)) (.s2 34687 (.s0 10171 (.lf (.ca 22200 1800 6748 7656)) (.lf (.c11 1695 7656))) (.s0 10171 (.s1 24281 (.lf (.cd 21360 2640 7338 8094)) (.lf (.c211 14400 6000 3600 12140 17343))) (.lf (.c11 1695 7656))))))) (.s0 9843 (.lf (.c211 14400 6000 3600 12468 16875)) (.s2 34687 (.s1 25593 (.s4 22968 (.s3 11953 (.s0 10171 (.lf (.c211 14400 6000 3600 12468 16875)) (.s4 22640 (.lf (.ce 22640 35951)) (.lf (.c11 1695 7546)))) (.s0 10171 (.lf (.c211 14400 6000 3600 12468 16875)) (.s4 22640 (.lf (.ce 22640 36224)) (.lf (.c11 1695 7546))))) (.s3 11953 (.lf (.ca 22200 1800 7324 7656)) (.s0 10171 (.lf (.c211 14400 6000 3600 12468 16875)) (.lf (.c11 1695 7656))))) (.lf (.c211 14400 6000 3600 12796 16875))) (.lf (.c211 14400 6000 3600 12468 17343))))) (.s1 24937 (.lf (.cd 22200 1800 7390 8313)) (.lf (.c211 14400 6000 3600 12468 17812)))))))))) (.s3 9562 (.lf (.ca 21360 2640 8976 7875)) (.s2 33750 (.lf (.ca 22200 1800 7059 7875)) (.s3 11156 (.lf (.ca 22200 1800 8491 7875)) (.s4 24937 (.s1 23625 (.s2 35625 (.lf (.ca 22200 1800 6653 7875)) (.lf (.cd 21360 2640 7449 7875))) (.s0 9187 (.lf (.c211 14400 6000 3600 11812 16875)) (.s2 35625 (.s1 24937 (.lf (.ca 22200 1800 7040 7875)) (.s2 34687 (.lf (.ca 22200 1800 7048 7875)) (.lf (.c211 14400 6000 3600 12468 17343)))) (.s1 24937 (.lf (.cd 22200 1800 7390 8313)) (.lf (.c211 14400 6000 3600 12468 17812)))))) (.lf (.ca 22200 1800 7241 8312)))))))) (.s0 7875 (.lf (.c211 12600 7200 4200 13125 15000)) (.s2 33750 (.s4 23625 (.s3 9562 (.s4 22312 (.lf (.ce 22312 37116)) (.s1 28875 (.lf (.ca 22200 1800 9152 7437)) (.s2 31875 (.lf (.ca 22200 1800 9312 7437)) (.lf (.c211 14400 6000 3600 14437 15937))))) (.s1 28875 (.s0 9187 (.lf (.c211 14400 6000 3600 13125 15000)) (.s4 22312 (.lf (.ce 22312 37007)) (.s3 11156 (.s2 31875 (.s1 27562 (.lf (.ca 22200 1800 7672 7437)) (.s3 10359 (.lf (.ca 21360 2640 8065 7437)) (.lf (.ca 22200 1800 7899 7437)))) (.s1 27562 (.s2 32812 (.lf (.ca 22200 1800 7995 7437)) (.lf (.c211 14400 6000 3600 13125 16406))) (.lf (.c211 14400 6000 3600 13781 15937)))) (.s2 31875 (.s1 27562 (.s0 9843 (.s4 22968 (.s2 30937 (.lf (.ce 22968 34853)) (.lf (.c211 14400 6000 3600 13125 15468))) (.lf (.ca 22200 1800 6504 7656))) (.s4 22968 (.s3 11953 (.s2 30937 (.lf (.ce 22968 34954)) (.s1 26906 (.lf (.ce 22968 35120)) (.s4 22640 (.lf (.ce 22640 35373)) (.lf (.ca 22200 1800 7077 7546))))) (.s2 30937 (.s1 26906 (.lf (.ce 22968 34980)) (.s4 22640 (.lf (.ce 22640 35235)) (.lf (.ca 22200 1800 6489 7546)))) (.s4 22640 (.lf (.ce 22640 35650)) (.s1 26906 (.lf (.ca 22200 1800 6636 7546)) (.s0 10171 (.lf (.c211 14400 6000 3600 13453 15468)) (.lf (.c11 1695 7546))))))) (.s3 11953 (.lf (.ca 22200 1800 6838 7656)) (.lf (.ca 22200 1800 6610 7656))))) (.s0 9843 (.lf (.c211 14400 6000 3600 13781 15000)) (.s2 30937 (.s1 28218 (.s4 22968 (.s3 11953 (.lf (.ca 22200 1800 7176 7437)) (.s0 10171 (.lf (.c211 14400 6000 3600 13781 15000)) (.s4 22640 (.lf (.ce 22640 35493)) (.lf (.c11 1695 7546))))) (.lf (.ca 22200 1800 6701 7656))) (.lf (.c211 14400 6000 3600 14109 15000))) (.lf (.c211 14400 6000 3600 13781 15468))))) (.s1 27562 (.s0 9843 (.lf (.c211 14400 6000 3600 13125 15937)) (.s2 32812 (.s4 22968 (.s1 26906 (.s3 11953 (.s4 22640 (.lf (.ce 22640 35548)) (.lf (.ca 22200 1800 7222 7546))) (.s0 10171 (.lf (.c211 14400 6000 3600 13125 15937)) (.s4 22640 (.lf (.ce 22640 35824)) (.lf (.c11 1695 7546))))) (.lf (.c211 14400 6000 3600 13453 15937))) (.s3 11953 (.lf (.ca 22200 1800 7198 7656)) (.s1 26906 (.lf (.ca 22200 1800 6765 7656)) (.lf (.c211 14400 6000 3600 13453 15937))))) (.lf (.c211 14400 6000 3600 13125 16406)))) (.lf (.c211 14400 6000 3600 13781 15937))))))) (.lf (.c211 14400 6000 3600 14437 15000)))) (.s3 9562 (.lf (.ca 21360 2640 9141 7875)) (.s1 28875 (.s0 9187 (.lf (.c211 14400 6000 3600 13125 15000)) (.s4 24937 (.s3 11156 (.lf (.ca 22200 1800 7867 7875)) (.s2 31875 (.lf (.ca 22200 1800 6792 7875)) (.s1 27562 (.s3 11953 (.lf (.ca 22200 1800 7086 7875)) (.lf (.ca 22200 1800 6866 7875))) (.lf (.c211 14400 6000 3600 13781 15937))))) (.lf (.ca 22200 1800 6909 8312)))) (.lf (.c211 14400 6000 3600 14437 15000))))) (.lf (.c211 14400 6000 3600 13125 16875))))) (.s1 26250 (.s0 7875 (.lf (.cd 21360 2640 7239 8750)) (.s3 9562 (.s2 41250 (.s1 23625 (.lf (.cd 22200 1800 7364 7875)) (.s4 23625 (.s0 9187 (.lf (.cd 21360 2640 7239 8750)) (.s4 22312 (.lf (.ce 22312 38824)) (.s3 7968 (.lf .i0) (.s2 39375 (.s1 24937 (.lf (.cd 22200 1800 7432 8313)) (.lf (.c211 14400 6000 3600 12468 18750))) (.lf (.cd 22200 1800 7766 8750)))))) (.s2 39375 (.lf (.ca 22200 1800 9622 7875)) (.lf (.cd 22200 1800 7643 8750))))) (.lf (.cd 22200 1800 8044 8750))) (.lf (.cd 22200 1800 7526 8750)))) (.lf (.c211 14400 6000 3600 13125 18750))))) (.s3 6375 (.s2 37500 (.lf (.ca 20400 3600 9138 8750)) (.s0 7875 (.lf (.c22 12000 12000 29715)) (.lf .i0))) (.s2 37500 (.s1 26250 (.lf (.ca 22200 1800 7174 8750)) (.s2 33750 (.lf (.ca 22200 1800 7380 8750)) (.lf (.c211 14400 6000 3600 13125 16875)))) (.s1 26250 (.s3 9562 (.lf (.ca 22200 1800 10151 8750)) (.lf (.cd 22200 1800 7526 8750))) (.lf (.c211 14400 6000 3600 13125 18750))))))) (.s0 5250 (.lf (.c211 9600 7200 7200 15750 15000)) (.s2 37500 (.s1 36750 (.s4 26250 (.s3 6375 (.s0 7875 (.lf (.c22 12000 12000 30091)) (.lf .i0)) (.s0 7875 (.lf (.c211 11400 7200 5400 15750 15000)) (.s3 9562 (.s2 33750 (.s1 34125 (.s4 23625 (.s0 9187 (.lf (.c211 12000 6000 6000 15750 15000)) (.s3 7968 (.lf .i0) (.lf (.c211 14400 6000 3600 15750 15000)))) (.lf (.ca 22200 1800 9895 7875))) (.lf .i0)) (.lf (.c211 13200 6600 4200 15750 16875))) (.lf (.c211 14400 6000 3600 15750 15000))))) (.s3 6375 (.s0 7875 (.lf (.ca 22200 1800 9864 8750)) (.lf .i0)) (.s0 7875 (.lf .i6) (.s4 28875 (.s3 9562 (.s2 33750 (.lf (.ca 21360 2640 9183 8750)) (.lf (.c211 13200 6600 4200 15750 16875))) (.lf (.c211 14400 6000 3600 15750 15000))) (.lf .i6))))) (.lf (.c211 13200 6600 4200 18375 15000))) (.lf (.c211 12600 7200 4200 15750 18750))))) (.s1 31500 (.s0 5250 (.lf (.c211 9600 7200 7200 10500 22500)) (.s3 6375 (.lf (.c22 13200 10800 34530)) (.s2 52500 (.s1 26250 (.lf (.cd 21360 2640 8842 8750)) (.lf (.c211 12600 7200 4200 13125 22500))) (.lf (.cd 22200 1800 10220 10500))))) (.lf (.c211 12000 6000 6000 15750 22500)))) (.s1 31500 (.s2 45000 (.s0 5250 (.lf (.c211 14400 6000 3600 10500 15000)) (.s4 26250 (.s3 19125 (.s2 37500 (.s1 26250 (.s0 7875 (.s4 23625 (.s3 15937 (.s2 33750 (.s1 23625 (.lf .i6) (.lf (.c211 14400 6000 3600 11812 15000))) (.lf (.cd 21360 2640 7171 8750))) (.lf (.cd 21360 2640 7006 8750))) (.lf .i6)) (.s4 23625 (.s3 15937 (.s2 33750 (.s4 22312 (.lf (.ce 22312 37264)) (.s1 23625 (.s0 9187 (.lf .i6) (.s3 14343 (.s2 31875 (.s4 22968 (.lf (.ce 22968 34833)) (.lf (.ca 22200 1800 4859 7656))) (.s1 22312 (.s0 9843 (.lf (.cd 21360 2640 6997 7438)) (.s2 32812 (.s4 22968 (.lf (.ce 22968 34835)) (.lf (.ca 22200 1800 4862 7656))) (.lf (.cd 21360 2640 7175 7438)))) (.s0 9843 (.s4 22968 (.s3 13546 (.lf (.ce 22968 35013)) (.lf (.cd 21360 2640 7062 7875))) (.lf .i6)) (.s4 22968 (.s3 13546 (.s2 32812 (.lf (.ce 22968 34949)) (.s4 22640 (.lf (.ce 22640 35393)) (.s0 10171 (.s1 22968 (.lf (.ce 22968 34982)) (.s3 13148 (.lf (.ce 22968 35049)) (.lf (.ca 22200 1800 5763 7546)))) (.lf (.c11 1695 7546))))) (.s2 32812 (.s1 22968 (.lf (.ce 22968 35048)) (.s0 10171 (.lf (.ce 22968 35072)) (.s4 22640 (.lf (.ce 22640 35265)) (.lf (.c11 1695 7546))))) (.s1 22968 (.lf (.cd 21360 2640 7268 7656)) (.s0 10171 (.lf (.cd 21360 2640 7238 7875)) (.s4 22640 (.lf (.ce 22640 35705)) (.lf (.c11 1695 7546))))))) (.s3 13546 (.lf (.ca 22200 1800 5820 7656)) (.s2 32812 (.lf (.ca 22200 1800 5017 7656)) (.s0 10171 (.lf (.cd 21360 2640 7238 7875)) (.lf (.c11 1695 7656))))))))) (.s2 31875 (.s1 22312 (.lf .i6) (.s0 9843 (.lf .i6) (.s4 22968 (.s3 15140 (.s2 30937 (.lf .i6) (.s1 22968 (.lf (.ce 22968 34950)) (.s4 22640 (.lf (.ce 22640 35169)) (.lf .i6)))) (.lf .i6)) (.lf .i6)))) (.s1 22312 (.lf (.cd 21360 2640 7250 7438)) (.s0 9843 (.lf (.cd 21360 2640 7192 7875)) (.s2 32812 (.s4 22968 (.s3 15140 (.s4 22640 (.lf (.ce 22640 35597)) (.s0 10171 (.lf .i6) (.lf (.c11 1695 7546)))) (.s1 22968 (.lf (.cd 21360 2640 7355 7656)) (.s4 22640 (.lf (.ce 22640 35943)) (.lf .i6)))) (.lf .i6)) (.lf (.cd 22200 1800 7365 7875)))))))) (.s0 9187 (.s3 14343 (.s2 31875 (.s4 22968 (.lf (.ce 22968 35030)) (.lf .i6)) (.s1 24937 (.s2 32812 (.lf .i6) (.lf (.cd 21360 2640 7054 8313))) (.lf (.c211 14400 6000 3600 12468 15937)))) (.lf (.c211 14400 6000 3600 11812 15000))) (.s3 14343 (.s2 31875 (.s1 24937 (.s0 9843 (.s4 22968 (.lf (.ce 22968 34906)) (.lf .i6)) (.s4 22968 (.s3 13546 (.lf (.ce 22968 34971)) (.s2 30937 (.lf (.ce 22968 34867)) (.s1 24281 (.lf (.ce 22968 35058)) (.s0 10171 (.lf (.ce 22968 35094)) (.s4 22640 (.lf (.ce 22640 35287)) (.lf (.c11 1695 7546))))))) (.s3 13546 (.lf (.ca 22200 1800 5378 7656)) (.lf (.ca 22200 1800 5043 7656))))) (.s0 9843 (.s4 22968 (.s3 13546 (.lf (.ce 22968 35069)) (.s2 30937 (.lf (.ce 22968 34966)) (.s4 22640 (.lf (.ce 22640 35385)) (.s1 25593 (.lf .i6) (.s2 31406 (.lf .i6) (.lf (.c211 14400 6000 3600 12796 15703))))))) (.s3 13546 (.lf (.ca 22200 1800 5483 7656)) (.lf .i6))) (.s4 22968 (.s3 13546 (.s2 30937 (.lf (.ce 22968 35030)) (.s4 22640 (.lf (.ce 22640 35448)) (.s0 10171 (.s1 25593 (.lf (.ce 22968 35013)) (.s3 13148 (.lf (.ce 22968 35105)) (.lf (.ca 22200 1800 5819 7546)))) (.lf (.c11 1695 7546))))) (.s2 30937 (.s1 25593 (.lf (.ce 22968 35104)) (.s4 22640 (.lf (.ce 22640 35346)) (.s0 10171 (.s3 13944 (.lf (.ce 22968 34992)) (.lf (.ca 22200 1800 5036 7546))) (.lf (.c11 1695 7546))))) (.s4 22640 (.lf (.ce 22640 35760)) (.s0 10171 (.s1 25593 (.s3 13944 (.lf (.ca 22200 1800 5409 7546)) (.s2 31406 (.lf (.ce 22968 35119)) (.s4 22804 (.lf (.ce 22804 35329)) (.lf (.ca 22200 1800 5077 7601))))) (.s3 13944 (.s2 31406 (.lf (.ca 22200 1800 5442 7546)) (.s4 22804 (.lf (.ce 22804 35411)) (.lf (.ca 22200 1800 5517 7601)))) (.s2 31406 (.s4 22804 (.lf (.ce 22804 35360)) (.lf (.ca 22200 1800 5113 7601))) (.s4 22804 (.lf (.ce 22804 35570)) (.s1 25921 (.s3 14143 (.lf (.ca 22200 1800 5214 7601)) (.lf (.ca 22200 1800 5123 7601))) (.s0 10007 (.lf (.c211 14400 6000 3600 12960 15703)) (.s3 14143 (.s2 31640 (.lf (.ca 22200 1800 5231 7601)) (.s1 26085 (.lf (.ca 22200 1800 5281 7601)) (.lf (.c211 14400 6000 3600 13042 15820)))) (.s2 31640 (.s1 26085 (.lf (.ca 22200 1800 5071 7601)) (.s0 10089 (.lf .i6) (.lf (.c11 1681 7601)))) (.s1 26085 (.s0 10089 (.lf (.c211 14400 6000 3600 12960 15820)) (.lf (.c11 1681 7601))) (.lf (.c211 14400 6000 3600 13042 15820))))))))))) (.lf (.c11 1695 7546)))))) (.s3 13546 (.lf (.ca 22200 1800 5876 7656)) (.s2 30937 (.lf (.ca 22200 1800 5111 7656)) (.s0 10171 (.s1 25593 (.lf .i6) (.s3 13944 (.lf (.ca 22200 1800 5364 7656)) (.lf (.ca 22200 1800 5191 7656)))) (.lf (.c11 1695 7656)))))))) (.s1 24937 (.s0 9843 (.s4 22968 (.s3 13546 (.s2 32812 (.lf (.ce 22968 35022)) (.s4 22640 (.lf (.ce 22640 35465)) (.s3 13148 (.lf (.ca 22200 1800 6168 7546)) (.s1 24281 (.lf (.cd 21360 2640 7146 8094)) (.s0 9515 (.lf (.cd 21360 2640 7115 8313)) (.s2 33281 (.lf (.ca 22200 1800 5806 7546)) (.s1 24609 (.lf (.cd 21360 2640 7221 8203)) (.lf (.c211 14400 6000 3600 12304 16640))))))))) (.s2 32812 (.s1 24281 (.lf (.ce 22968 35109)) (.s4 22640 (.lf (.ce 22640 35338)) (.s3 13944 (.lf (.ca 22200 1800 5418 7546)) (.lf .i6)))) (.s1 24281 (.lf (.cd 21360 2640 7208 8094)) (.s0 9515 (.lf (.cd 21360 2640 7177 8313)) (.s4 22640 (.lf (.ce 22640 35777)) (.s2 33281 (.s1 24609 (.s3 13944 (.s4 22804 (.lf (.ce 22804 35282)) (.lf (.ca 22200 1800 5378 7601))) (.lf (.cd 21360 2640 7256 8203))) (.lf (.c211 14400 6000 3600 12304 16406))) (.lf (.cd 21360 2640 7266 8313)))))))) (.s3 13546 (.lf (.ca 22200 1800 5892 7656)) (.s2 32812 (.lf .i6) (.s1 24281 (.lf .i6) (.s3 13944 (.lf (.ca 22200 1800 5589 7656)) (.lf .i6)))))) (.s4 22968 (.s3 13546 (.s2 32812 (.s4 22640 (.lf (.ce 22640 35402)) (.s0 10171 (.s1 24281 (.lf (.ce 22968 34979)) (.s3 13148 (.lf (.ce 22968 35058)) (.lf (.ca 22200 1800 5772 7546)))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 35840)) (.s0 10171 (.s1 24281 (.s3 13148 (.lf (.ca 22200 1800 6127 7546)) (.s2 33281 (.lf (.ca 22200 1800 5762 7546)) (.s4 22804 (.lf (.ce 22804 35422)) (.lf (.ca 22200 1800 5845 7601))))) (.s3 13148 (.s2 33281 (.lf (.ca 22200 1800 6133 7546)) (.s1 24609 (.lf (.ca 22200 1800 6235 7546)) (.s4 22804 (.lf (.ce 22804 35500)) (.lf (.ca 22200 1800 6211 7601))))) (.s2 33281 (.s4 22804 (.lf (.ce 22804 35428)) (.lf (.ca 22200 1800 5851 7601))) (.s4 22804 (.lf (.ce 22804 35649)) (.s3 13347 (.lf (.ca 22200 1800 6071 7601)) (.s1 24609 (.lf (.ca 22200 1800 5884 7601)) (.s0 10007 (.lf (.ca 22200 1800 5906 7601)) (.s2 33515 (.lf (.ca 22200 1800 5888 7601)) (.s4 22886 (.lf (.ce 22886 35649)) (.lf (.ca 22200 1800 5929 7628))))))))))) (.lf (.c11 1695 7546))))) (.s2 32812 (.s4 22640 (.lf (.ce 22640 35714)) (.s0 10171 (.s1 24281 (.s3 13944 (.lf (.ce 22968 35135)) (.s2 32343 (.lf (.ce 22968 35078)) (.s4 22804 (.lf (.ce 22804 35295)) (.lf (.ca 22200 1800 5037 7601))))) (.s3 13944 (.s2 32343 (.lf (.ca 22200 1800 5385 7546)) (.s4 22804 (.lf (.ce 22804 35364)) (.lf (.ca 22200 1800 5467 7601)))) (.s2 32343 (.s4 22804 (.lf (.ce 22804 35307)) (.lf (.ca 22200 1800 5051 7601))) (.s4 22804 (.lf (.ce 22804 35523)) (.s0 10007 (.lf .i6) (.s3 14143 (.lf (.ca 22200 1800 5297 7601)) (.s1 24609 (.lf (.ca 22200 1800 5077 7601)) (.s2 32577 (.lf (.ca 22200 1800 5084 7601)) (.s4 22886 (.lf (.ce 22886 35523)) (.lf (.ca 22200 1800 5128 7628))))))))))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 36149)) (.s0 10171 (.s1 24281 (.s3 13944 (.s2 33281 (.s4 22804 (.lf (.ce 22804 35355)) (.lf (.ca 22200 1800 5457 7601))) (.s1 23953 (.lf (.cd 21360 2640 7312 7985)) (.s0 10007 (.lf (.cd 21360 2640 7297 8094)) (.s4 22804 (.lf (.ce 22804 35576)) (.s3 13745 (.lf (.ca 22200 1800 5692 7601)) (.lf (.cd 21360 2640 7328 8094))))))) (.s2 33281 (.s1 23953 (.lf (.cd 21360 2640 7286 7985)) (.s0 10007 (.lf (.cd 21360 2640 7271 8094)) (.s4 22804 (.lf (.ce 22804 35514)) (.s3 14143 (.lf (.ca 22200 1800 5287 7601)) (.s2 33046 (.lf (.ca 22200 1800 5072 7601)) (.lf (.cd 21360 2640 7347 8094))))))) (.lf (.cd 21360 2640 7359 8094)))) (.s3 13944 (.s2 33281 (.s4 22804 (.lf (.ce 22804 35582)) (.s3 13745 (.lf (.ca 22200 1800 5698 7601)) (.s1 24609 (.lf (.ca 22200 1800 5496 7601)) (.s0 10007 (.lf (.ca 22200 1800 5519 7601)) (.s2 33046 (.lf (.ca 22200 1800 5501 7601)) (.s4 22886 (.lf (.ce 22886 35582)) (.lf (.ca 22200 1800 5544 7628)))))))) (.s4 22804 (.lf (.ce 22804 35803)) (.s1 24609 (.s2 33515 (.s3 13745 (.lf (.ca 22200 1800 5694 7601)) (.s0 10007 (.lf (.cd 21360 2640 7313 8203)) (.s1 24445 (.lf (.cd 22200 1800 7320 8149)) (.s4 22886 (.lf (.ce 22886 35578)) (.lf (.ca 22200 1800 5539 7628)))))) (.lf (.cd 22200 1800 7326 8203))) (.s0 10007 (.s2 33515 (.s3 13745 (.lf (.ca 22200 1800 5716 7601)) (.s1 24773 (.s4 22886 (.lf (.ce 22886 35542)) (.lf (.ca 22200 1800 5500 7628))) (.lf (.c211 14400 6000 3600 12386 16640)))) (.lf (.c211 14400 6000 3600 12304 16757))) (.s3 13745 (.s2 33515 (.s4 22886 (.lf (.ce 22886 35615)) (.lf (.ca 22200 1800 5739 7628))) (.s0 10089 (.s1 24773 (.s4 22886 (.lf (.ce 22886 35622)) (.lf (.ca 22200 1800 5747 7628))) (.lf (.c211 14400 6000 3600 12386 16757))) (.lf (.c11 1681 7601)))) (.s2 33515 (.s0 10089 (.s4 22886 (.lf (.ce 22886 35645)) (.s1 24773 (.lf (.ca 22200 1800 5550 7628)) (.s2 33398 (.lf (.ca 22200 1800 5552 7628)) (.lf (.c211 14400 6000 3600 12386 16699))))) (.lf (.c11 1681 7601))) (.lf (.cd 22200 1800 7342 8313)))))))) (.s2 33281 (.s4 22804 (.lf (.ce 22804 35741)) (.s1 24609 (.s0 10007 (.s3 14143 (.lf (.ca 22200 1800 5309 7601)) (.lf (.cd 21360 2640 7288 8203))) (.s3 14143 (.s2 33046 (.lf (.ca 22200 1800 5291 7601)) (.s4 22886 (.lf (.ce 22886 35547)) (.lf (.ca 22200 1800 5335 7628)))) (.s2 33046 (.s4 22886 (.lf (.ce 22886 35517)) (.lf (.ca 22200 1800 5121 7628))) (.lf (.cd 22200 1800 7332 8203))))) (.s0 10007 (.s3 14143 (.s2 33046 (.lf (.ca 22200 1800 5314 7601)) (.s4 22886 (.lf (.ce 22886 35568)) (.lf (.ca 22200 1800 5358 7628)))) (.s2 33046 (.s1 24773 (.lf .i6) (.s4 22886 (.lf (.ce 22886 35538)) (.lf .i6))) (.s1 24773 (.lf (.cd 21360 2640 7324 8258)) (.s0 9925 (.lf (.cd 21360 2640 7316 8313)) (.s4 22886 (.lf (.ce 22886 35648)) (.s2 33163 (.lf .i6) (.lf (.cd 22200 1800 7338 8313)))))))) (.s3 14143 (.s2 33046 (.s4 22886 (.lf (.ce 22886 35551)) (.lf (.ca 22200 1800 5340 7628))) (.s0 10089 (.s4 22886 (.lf (.ce 22886 35614)) (.s1 24773 (.lf (.ca 22200 1800 5346 7628)) (.s3 14043 (.lf (.ca 22200 1800 5409 7628)) (.s2 33163 (.lf (.ca 22200 1800 5305 7628)) (.s0 10048 (.lf (.ca 22200 1800 5341 7628)) (.lf (.c11 1674 7628))))))) (.lf (.c11 1681 7601)))) (.s2 33046 (.s0 10089 (.s4 22886 (.lf (.ce 22886 35585)) (.s1 24773 (.lf .i6) (.s3 14243 (.lf (.ca 22200 1800 5199 7628)) (.lf .i6)))) (.lf (.c11 1681 7601))) (.s0 10089 (.s1 24773 (.lf (.cd 22200 1800 7324 8258)) (.s4 22886 (.lf (.ce 22886 35694)) (.s3 14243 (.s2 33163 (.lf (.ca 22200 1800 5261 7628)) (.lf (.cd 22200 1800 7338 8313))) (.lf (.cd 22200 1800 7332 8313))))) (.lf (.c11 1681 7601)))))))) (.s1 24609 (.lf (.cd 22200 1800 7344 8203)) (.s0 10007 (.lf (.cd 22200 1800 7329 8313)) (.s4 22804 (.lf (.ce 22804 35960)) (.s3 14143 (.s2 33515 (.s1 24773 (.lf (.cd 22200 1800 7336 8258)) (.s0 10089 (.s4 22886 (.lf (.ce 22886 35724)) (.s3 14043 (.s2 33398 (.s1 24855 (.lf (.cd 22200 1800 7333 8285)) (.lf (.c211 14400 6000 3600 12427 16640))) (.lf (.cd 22200 1800 7351 8313))) (.lf (.cd 22200 1800 7344 8313)))) (.lf (.c11 1681 7601)))) (.lf (.cd 22200 1800 7373 8313))) (.lf (.cd 22200 1800 7360 8313))))))))) (.lf (.c11 1695 7546)))))) (.s3 13546 (.s2 32812 (.lf (.ca 22200 1800 5829 7656)) (.s0 10171 (.s1 24281 (.lf (.ca 22200 1800 5850 7656)) (.s3 13148 (.lf (.ca 22200 1800 6075 7656)) (.lf (.ca 22200 1800 5932 7656)))) (.lf (.c11 1695 7656)))) (.s2 32812 (.s0 10171 (.s1 24281 (.lf .i6) (.s3 13944 (.lf (.ca 22200 1800 5312 7656)) (.lf .i6))) (.lf (.c11 1695 7656))) (.s0 10171 (.s1 24281 (.s4 23296 (.s3 13944 (.lf (.ca 22200 1800 5543 7656)) (.s2 33281 (.lf .i6) (.lf (.cd 21360 2640 7359 8094)))) (.lf .i6)) (.s4 23296 (.s3 13944 (.s2 33281 (.lf (.ca 22200 1800 5550 7656)) (.s4 23132 (.s3 13745 (.lf (.ca 22200 1800 5781 7656)) (.s1 24609 (.lf (.ca 22200 1800 5582 7656)) (.s2 33515 (.lf (.ca 22200 1800 5586 7656)) (.lf (.cd 22200 1800 7342 8313))))) (.lf (.ca 22200 1800 5634 7710)))) (.s2 33281 (.s0 10007 (.lf .i6) (.s4 23132 (.s3 14143 (.lf (.ca 22200 1800 5383 7656)) (.s1 24609 (.lf (.ca 22200 1800 5166 7656)) (.s2 33046 (.lf (.ca 22200 1800 5172 7656)) (.s0 10089 (.s1 24773 (.lf .i6) (.s3 14243 (.lf (.ca 22200 1800 5243 7656)) (.lf .i6))) (.lf (.c11 1681 7656)))))) (.lf .i6))) (.s1 24609 (.lf (.cd 22200 1800 7344 8203)) (.s0 10007 (.lf (.cd 22200 1800 7329 8313)) (.s4 23132 (.s3 14143 (.s2 33515 (.s1 24773 (.lf (.cd 22200 1800 7336 8258)) (.s0 10089 (.s3 14043 (.lf (.ca 22200 1800 5452 7656)) (.lf (.cd 22200 1800 7344 8313))) (.lf (.c11 1681 7656)))) (.lf (.cd 22200 1800 7373 8313))) (.lf (.cd 22200 1800 7360 8313))) (.lf (.c11 1667 7710))))))) (.s3 13944 (.lf (.ca 22200 1800 5482 7765)) (.lf .i6)))) (.lf (.c11 1695 7656))))))) (.s0 9843 (.s2 32812 (.s1 25593 (.s4 22968 (.s3 13546 (.s2 32343 (.lf (.ce 22968 35040)) (.lf (.c211 14400 6000 3600 12468 16171))) (.s0 9515 (.lf (.c211 14400 6000 3600 12468 15937)) (.s4 22640 (.lf (.ce 22640 35572)) (.s2 32343 (.s3 13944 (.lf (.ca 22200 1800 5438 7546)) (.s1 25265 (.lf .i6) (.lf (.c211 14400 6000 3600 12632 15937)))) (.lf (.c211 14400 6000 3600 12468 16171)))))) (.s3 13546 (.lf (.ca 22200 1800 5682 7656)) (.lf .i6))) (.lf (.c211 14400 6000 3600 12796 15937))) (.lf (.c211 14400 6000 3600 12468 16406))) (.s4 22968 (.s3 13546 (.s2 32812 (.s4 22640 (.lf (.ce 22640 35873)) (.s0 10171 (.s1 25593 (.s3 13148 (.lf (.ca 22200 1800 6148 7546)) (.s2 32343 (.lf (.ca 22200 1800 5790 7546)) (.s4 22804 (.lf (.ce 22804 35444)) (.lf (.ca 22200 1800 5867 7601))))) (.s2 32343 (.s3 13148 (.lf (.ca 22200 1800 6171 7546)) (.s1 25921 (.s4 22804 (.lf (.ce 22804 35347)) (.lf (.ca 22200 1800 5769 7601))) (.lf (.c211 14400 6000 3600 12960 15937)))) (.lf (.c211 14400 6000 3600 12796 16171)))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 36306)) (.s0 10171 (.s1 25593 (.s1 25265 (.s3 13148 (.s2 33281 (.s4 22804 (.lf (.ce 22804 35395)) (.lf (.ca 22200 1800 6110 7601))) (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16640)) (.s4 22804 (.lf (.ce 22804 35616)) (.s3 12949 (.lf (.ca 22200 1800 6321 7601)) (.lf (.ca 22200 1800 6253 7601)))))) (.s2 33281 (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16406)) (.s4 22804 (.lf (.ce 22804 35544)) (.s3 13347 (.lf (.ca 22200 1800 5968 7601)) (.lf (.ca 22200 1800 5894 7601))))) (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16640)) (.s4 22804 (.lf (.ce 22804 35765)) (.s2 33515 (.s3 13347 (.lf (.ca 22200 1800 6076 7601)) (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16640)) (.lf (.c11 1681 7601)))) (.lf (.c211 14400 6000 3600 12468 16757))))))) (.lf (.c211 14400 6000 3600 12632 16406))) (.lf (.c211 14400 6000 3600 12796 16406))) (.lf (.c11 1695 7546))))) (.s2 32812 (.s4 22640 (.lf (.ce 22640 36182)) (.s0 10171 (.s1 25593 (.s3 13944 (.s2 32343 (.s4 22804 (.lf (.ce 22804 35382)) (.lf (.ca 22200 1800 5486 7601))) (.s4 22804 (.lf (.ce 22804 35598)) (.s3 13745 (.lf (.ca 22200 1800 5714 7601)) (.s1 25265 (.lf (.ca 22200 1800 5509 7601)) (.s0 10007 (.lf (.c211 14400 6000 3600 12632 16171)) (.s2 32577 (.lf (.ca 22200 1800 5519 7601)) (.s0 10089 (.lf (.c211 14400 6000 3600 12632 16288)) (.lf (.c11 1681 7601))))))))) (.s2 32343 (.s4 22804 (.lf (.ce 22804 35541)) (.s3 14143 (.lf (.ca 22200 1800 5318 7601)) (.s1 25265 (.lf (.ca 22200 1800 5095 7601)) (.s0 10007 (.lf .i6) (.s2 32109 (.lf (.ca 22200 1800 5108 7601)) (.s4 22886 (.lf (.ce 22886 35541)) (.lf (.ca 22200 1800 5149 7628)))))))) (.s4 22804 (.lf (.ce 22804 35756)) (.s1 25265 (.s0 10007 (.s3 14143 (.lf (.ca 22200 1800 5323 7601)) (.s2 32577 (.lf .i6) (.s1 25101 (.lf .i6) (.lf (.c211 14400 6000 3600 12550 16288))))) (.s3 14143 (.s2 32577 (.lf (.ca 22200 1800 5306 7601)) (.s4 22886 (.lf (.ce 22886 35559)) (.lf (.ca 22200 1800 5348 7628)))) (.s2 32577 (.s4 22886 (.lf (.ce 22886 35531)) (.lf (.ca 22200 1800 5137 7628))) (.s0 10089 (.s4 22886 (.lf (.ce 22886 35592)) (.s1 25101 (.lf .i6) (.s3 14243 (.lf (.ca 22200 1800 5207 7628)) (.lf .i6)))) (.lf (.c11 1681 7601)))))) (.s0 10007 (.lf (.c211 14400 6000 3600 12632 16171)) (.s3 14143 (.s2 32577 (.s4 22886 (.lf (.ce 22886 35568)) (.lf (.ca 22200 1800 5358 7628))) (.s0 10089 (.lf (.c211 14400 6000 3600 12632 16288)) (.lf (.c11 1681 7601)))) (.s2 32577 (.s0 10089 (.s1 25429 (.s4 22886 (.lf (.ce 22886 35543)) (.lf .i6)) (.lf (.c211 14400 6000 3600 12714 16171))) (.lf (.c11 1681 7601))) (.s0 10089 (.lf (.c211 14400 6000 3600 12632 16288)) (.lf (.c11 1681 7601)))))))))) (.s2 32343 (.s1 25921 (.s3 13944 (.s0 10007 (.lf (.c211 14400 6000 3600 12796 15937)) (.s4 22804 (.lf (.ce 22804 35501)) (.s3 13745 (.lf (.ca 22200 1800 5613 7601)) (.s2 32109 (.lf (.ca 22200 1800 5417 7601)) (.s1 25757 (.lf (.ca 22200 1800 5468 7601)) (.lf (.c211 14400 6000 3600 12878 16054))))))) (.s0 10007 (.lf (.c211 14400 6000 3600 12796 15937)) (.s4 22804 (.lf (.ce 22804 35660)) (.s3 14143 (.s2 32109 (.s0 10089 (.lf (.ca 22200 1800 5280 7601)) (.lf (.c11 1681 7601))) (.s0 10089 (.lf (.c211 14400 6000 3600 12796 16054)) (.lf (.c11 1681 7601)))) (.s2 32109 (.s0 10089 (.s1 25757 (.lf (.ca 22200 1800 5122 7601)) (.lf (.c211 14400 6000 3600 12878 15937))) (.lf (.c11 1681 7601))) (.s0 10089 (.lf (.c211 14400 6000 3600 12796 16054)) (.lf (.c11 1681 7601)))))))) (.lf (.c211 14400 6000 3600 12960 15937))) (.lf (.c211 14400 6000 3600 12796 16171)))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 36610)) (.s0 10171 (.s1 25593 (.s1 25265 (.s3 13944 (.s2 33281 (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16406)) (.s4 22804 (.lf (.ce 22804 35698)) (.s3 13745 (.s2 33046 (.lf (.ca 22200 1800 5705 7601)) (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16523)) (.lf (.c11 1681 7601)))) (.s2 33046 (.s4 22886 (.lf (.ce 22886 35589)) (.lf (.ca 22200 1800 5550 7628))) (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16523)) (.lf (.c11 1681 7601))))))) (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16640)) (.s4 22804 (.lf (.ce 22804 35917)) (.s2 33515 (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16640)) (.lf (.c11 1681 7601))) (.lf (.c211 14400 6000 3600 12468 16757)))))) (.s2 33281 (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16406)) (.s4 22804 (.lf (.ce 22804 35856)) (.s3 14143 (.s2 33046 (.s0 10089 (.s1 25101 (.s4 22886 (.lf (.ce 22886 35562)) (.lf (.ca 22200 1800 5352 7628))) (.lf (.c211 14400 6000 3600 12550 16406))) (.lf (.c11 1681 7601))) (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16523)) (.lf (.c11 1681 7601)))) (.s2 33046 (.s0 10089 (.s1 25101 (.s4 22886 (.lf (.ce 22886 35642)) (.s3 14243 (.s2 32929 (.lf (.ca 22200 1800 5203 7628)) (.s1 25019 (.lf (.ca 22200 1800 5232 7628)) (.lf (.c211 14400 6000 3600 12509 16464)))) (.s2 32929 (.lf .i6) (.s0 10048 (.lf .i6) (.lf (.c11 1674 7628)))))) (.lf (.c211 14400 6000 3600 12550 16406))) (.lf (.c11 1681 7601))) (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16523)) (.lf (.c11 1681 7601))))))) (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16640)) (.s4 22804 (.lf (.ce 22804 36074)) (.s2 33515 (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16640)) (.lf (.c11 1681 7601))) (.lf (.cd 22200 1800 7357 8422))))))) (.lf (.c211 14400 6000 3600 12632 16406))) (.lf (.c211 14400 6000 3600 12796 16406))) (.lf (.c11 1695 7546)))))) (.s3 13546 (.s2 32812 (.s0 10171 (.s1 25593 (.lf (.ca 22200 1800 5871 7656)) (.s3 13148 (.lf (.ca 22200 1800 6108 7656)) (.lf (.ca 22200 1800 5966 7656)))) (.lf (.c11 1695 7656))) (.s0 10171 (.s1 25593 (.s4 23296 (.s3 13148 (.lf (.ca 22200 1800 6299 7656)) (.s2 33281 (.lf (.ca 22200 1800 5944 7656)) (.s1 25265 (.s3 13347 (.lf (.ca 22200 1800 6047 7656)) (.lf (.ca 22200 1800 5974 7656))) (.lf (.c211 14400 6000 3600 12632 16640))))) (.lf (.ca 22200 1800 6025 7765))) (.lf (.c211 14400 6000 3600 12796 16406))) (.lf (.c11 1695 7656)))) (.s2 32812 (.s0 10171 (.s1 25593 (.s4 23296 (.s3 13944 (.lf (.ca 22200 1800 5566 7656)) (.s2 32343 (.lf (.ca 22200 1800 5158 7656)) (.s0 10007 (.lf .i6) (.s4 23132 (.s3 14143 (.lf (.ca 22200 1800 5400 7656)) (.s1 25265 (.lf (.ca 22200 1800 5180 7656)) (.s2 32577 (.lf (.ca 22200 1800 5191 7656)) (.s0 10089 (.lf (.c211 14400 6000 3600 12632 16288)) (.lf (.c11 1681 7656)))))) (.lf .i6))))) (.lf .i6)) (.s2 32343 (.s4 23296 (.s3 13944 (.lf (.ca 22200 1800 5592 7656)) (.s1 25921 (.s0 10007 (.lf .i6) (.s4 23132 (.s3 14143 (.lf (.ca 22200 1800 5293 7656)) (.s2 32109 (.lf .i6) (.s1 25757 (.lf .i6) (.lf (.c211 14400 6000 3600 12878 16054))))) (.lf .i6))) (.lf (.c211 14400 6000 3600 12960 15937)))) (.lf .i6)) (.lf (.c211 14400 6000 3600 12796 16171)))) (.lf (.c11 1695 7656))) (.s0 10171 (.s1 25593 (.s4 23296 (.s1 25265 (.s3 13944 (.s2 33281 (.s3 13745 (.lf (.ca 22200 1800 5672 7656)) (.lf (.ca 22200 1800 5592 7656))) (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16640)) (.s4 23132 (.s2 33515 (.s3 13745 (.lf (.ca 22200 1800 5786 7656)) (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16640)) (.lf (.c11 1681 7656)))) (.lf (.c211 14400 6000 3600 12468 16757))) (.lf (.c11 1667 7710))))) (.s2 33281 (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16406)) (.s4 23132 (.s3 14143 (.s2 33046 (.lf (.ca 22200 1800 5390 7656)) (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16523)) (.lf (.c11 1681 7656)))) (.s2 33046 (.s0 10089 (.s1 25101 (.lf .i6) (.lf (.c211 14400 6000 3600 12550 16406))) (.lf (.c11 1681 7656))) (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16523)) (.lf (.c11 1681 7656))))) (.lf (.c11 1667 7710)))) (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16640)) (.s4 23132 (.s2 33515 (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16640)) (.lf (.c11 1681 7656))) (.lf (.cd 22200 1800 7357 8422))) (.lf (.c11 1667 7710)))))) (.lf (.c211 14400 6000 3600 12632 16406))) (.s3 13944 (.lf (.ca 22200 1800 5728 7765)) (.s2 33281 (.lf .i6) (.s0 10007 (.lf .i6) (.lf (.c11 1667 7765)))))) (.lf (.c211 14400 6000 3600 12796 16406))) (.lf (.c11 1695 7656))))))))) (.s2 31875 (.s1 24937 (.s0 9843 (.lf .i6) (.s4 22968 (.s3 15140 (.s2 30937 (.s1 24281 (.lf (.ce 22968 34973)) (.s4 22640 (.lf (.ce 22640 35203)) (.lf .i6))) (.s4 22640 (.lf (.ce 22640 35619)) (.s0 10171 (.lf .i6) (.lf (.c11 1695 7546))))) (.s2 30937 (.s1 24281 (.lf .i6) (.s4 22640 (.lf (.ce 22640 35553)) (.lf .i6))) (.s4 22640 (.lf (.ce 22640 35965)) (.s0 10171 (.lf .i6) (.lf (.c11 1695 7546)))))) (.lf .i6))) (.s0 9843 (.lf (.c211 14400 6000 3600 12468 15000)) (.s4 22968 (.s3 15140 (.s2 30937 (.s4 22640 (.lf (.ce 22640 35677)) (.s0 10171 (.lf .i6) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 36087)) (.s0 10171 (.s3 14741 (.s1 25593 (.s2 31406 (.lf .i6) (.s1 25265 (.lf .i6) (.s4 22804 (.lf (.ce 22804 35493)) (.lf .i6)))) (.s2 31406 (.s4 22804 (.lf (.ce 22804 35524)) (.lf .i6)) (.s0 10007 (.lf (.c211 14400 6000 3600 12796 15703)) (.s4 22804 (.lf (.ce 22804 35732)) (.s1 25921 (.lf .i6) (.s3 14542 (.s0 10089 (.lf (.c211 14400 6000 3600 12960 15703)) (.lf (.c11 1681 7601))) (.lf (.c211 14400 6000 3600 12960 15703)))))))) (.lf (.c211 14400 6000 3600 12468 15468))) (.lf (.c11 1695 7546))))) (.s1 25593 (.s2 30937 (.s4 22640 (.lf (.ce 22640 35785)) (.lf .i6)) (.s0 10171 (.lf (.c211 14400 6000 3600 12468 15468)) (.s4 22640 (.lf (.ce 22640 36194)) (.lf (.c11 1695 7546))))) (.lf (.c211 14400 6000 3600 12796 15000)))) (.s2 30937 (.lf .i6) (.s0 10171 (.lf .i6) (.lf (.c11 1695 7656))))))) (.s1 24937 (.s0 9843 (.s4 22968 (.s3 15140 (.s2 32812 (.s1 24281 (.lf (.cd 21360 2640 7161 8094)) (.s4 22640 (.lf (.ce 22640 35669)) (.lf .i6))) (.lf (.cd 21360 2640 7305 8313))) (.lf (.cd 21360 2640 7266 8313))) (.lf .i6)) (.s4 22968 (.s3 15140 (.s2 32812 (.s4 22640 (.lf (.ce 22640 36042)) (.s0 10171 (.s1 24281 (.s3 14741 (.s2 32343 (.lf .i6) (.s1 23953 (.lf .i6) (.s4 22804 (.lf (.ce 22804 35459)) (.lf .i6)))) (.lf .i6)) (.s3 14741 (.s2 32343 (.s1 24609 (.lf .i6) (.s4 22804 (.lf (.ce 22804 35471)) (.lf .i6))) (.s4 22804 (.lf (.ce 22804 35686)) (.s1 24609 (.lf .i6) (.s0 10007 (.lf .i6) (.s3 14542 (.s2 32577 (.lf .i6) (.s0 10089 (.lf .i6) (.lf (.c11 1681 7601)))) (.lf .i6)))))) (.s2 32343 (.lf .i6) (.s4 22804 (.lf (.ce 22804 35852)) (.lf .i6))))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 36472)) (.s0 10171 (.s1 24281 (.lf (.cd 21360 2640 7335 8094)) (.s3 14741 (.s2 33281 (.s4 22804 (.lf (.ce 22804 35902)) (.s2 33046 (.s0 10007 (.lf .i6) (.s1 24609 (.s3 14542 (.s0 10089 (.lf .i6) (.lf (.c11 1681 7601))) (.lf .i6)) (.s3 14542 (.s0 10089 (.s4 22886 (.lf (.ce 22886 35665)) (.lf .i6)) (.lf (.c11 1681 7601))) (.s0 10089 (.lf .i6) (.lf (.c11 1681 7601)))))) (.lf (.cd 22200 1800 7349 8313)))) (.lf (.cd 22200 1800 7393 8313))) (.lf (.cd 22200 1800 7370 8313)))) (.lf (.c11 1695 7546))))) (.s2 32812 (.s4 22640 (.lf (.ce 22640 36384)) (.s0 10171 (.lf .i6) (.lf (.c11 1695 7546)))) (.lf (.cd 22200 1800 7438 8313)))) (.s3 15140 (.s2 32812 (.s0 10171 (.lf .i6) (.lf (.c11 1695 7656))) (.s0 10171 (.s1 24281 (.lf (.cd 21360 2640 7335 8094)) (.s4 23296 (.s3 14741 (.s2 33281 (.s1 24609 (.lf .i6) (.s2 33046 (.lf .i6) (.lf (.cd 22200 1800 7349 8313)))) (.lf (.cd 22200 1800 7393 8313))) (.lf (.cd 22200 1800 7370 8313))) (.lf .i6))) (.lf (.c11 1695 7656)))) (.s2 32812 (.lf .i6) (.lf (.cd 22200 1800 7438 8313)))))) (.s0 9843 (.lf (.c211 14400 6000 3600 12468 15937)) (.s4 22968 (.s3 15140 (.s2 32812 (.s4 22640 (.lf (.ce 22640 36505)) (.s0 10171 (.s3 14741 (.s1 25593 (.s2 32343 (.s4 22804 (.lf (.ce 22804 35704)) (.s1 25265 (.lf .i6) (.s0 10007 (.lf .i6) (.s2 32109 (.lf .i6) (.s0 10089 (.lf .i6) (.lf (.c11 1681 7601))))))) (.s4 22804 (.lf (.ce 22804 35917)) (.s1 25265 (.s0 10007 (.lf .i6) (.s3 14542 (.s2 32577 (.s0 10089 (.lf .i6) (.lf (.c11 1681 7601))) (.s0 10089 (.s4 22886 (.lf (.ce 22886 35673)) (.lf .i6)) (.lf (.c11 1681 7601)))) (.s2 32577 (.lf .i6) (.s0 10089 (.lf .i6) (.lf (.c11 1681 7601)))))) (.s0 10007 (.lf (.c211 14400 6000 3600 12632 16171)) (.s3 14542 (.s2 32577 (.s0 10089 (.s1 25429 (.s4 22886 (.lf (.ce 22886 35623)) (.lf .i6)) (.lf (.c211 14400 6000 3600 12714 16171))) (.lf (.c11 1681 7601))) (.s0 10089 (.lf (.c211 14400 6000 3600 12632 16288)) (.lf (.c11 1681 7601)))) (.s0 10089 (.lf (.c211 14400 6000 3600 12632 16171)) (.lf (.c11 1681 7601)))))))) (.s2 32343 (.s1 25921 (.s0 10007 (.lf (.c211 14400 6000 3600 12796 15937)) (.s4 22804 (.lf (.ce 22804 35822)) (.s3 14542 (.s2 32109 (.s0 10089 (.lf .i6) (.lf (.c11 1681 7601))) (.s0 10089 (.lf (.c211 14400 6000 3600 12796 16054)) (.lf (.c11 1681 7601)))) (.lf (.c211 14400 6000 3600 12796 15937))))) (.lf (.c211 14400 6000 3600 12960 15937))) (.lf (.c211 14400 6000 3600 12796 16171)))) (.lf (.c211 14400 6000 3600 12468 15937))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 36930)) (.s0 10171 (.s1 25593 (.s3 14741 (.s1 25265 (.s2 33281 (.s0 10007 (.lf (.c211 14400 6000 3600 12468 16406)) (.s4 22804 (.lf (.ce 22804 36017)) (.s3 14542 (.s2 33046 (.s0 10089 (.s1 25101 (.s4 22886 (.lf (.ce 22886 35723)) (.s3 14442 (.s2 32929 (.lf .i6) (.s1 25019 (.lf .i6) (.lf (.c211 14400 6000 3600 12509 16464)))) (.lf .i6))) (.lf (.c211 14400 6000 3600 12550 16406))) (.lf (.c11 1681 7601))) (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16523)) (.lf (.c11 1681 7601)))) (.s2 33046 (.s0 10089 (.s1 25101 (.s4 22886 (.lf (.ce 22886 35804)) (.lf .i6)) (.lf (.c211 14400 6000 3600 12550 16406))) (.lf (.c11 1681 7601))) (.lf (.cd 22200 1800 7366 8422)))))) (.lf (.cd 22200 1800 7377 8422))) (.lf (.c211 14400 6000 3600 12632 16406))) (.lf (.c211 14400 6000 3600 12468 16406))) (.lf (.c211 14400 6000 3600 12796 16406))) (.lf (.c11 1695 7546))))) (.s1 25593 (.s2 32812 (.s0 10171 (.lf (.c211 14400 6000 3600 12468 15937)) (.s4 22640 (.lf (.ce 22640 36611)) (.lf (.c11 1695 7546)))) (.s0 10171 (.lf (.cd 22200 1800 7407 8531)) (.s4 22640 (.lf (.ce 22640 37035)) (.lf (.c11 1695 7546))))) (.lf (.c211 14400 6000 3600 12796 15937)))) (.s3 15140 (.s2 32812 (.s0 10171 (.s4 23296 (.s3 14741 (.s1 25593 (.s2 32343 (.lf .i6) (.s1 25265 (.lf .i6) (.s0 10007 (.lf .i6) (.s4 23132 (.s3 14542 (.s2 32577 (.lf .i6) (.s0 10089 (.lf .i6) (.lf (.c11 1681 7656)))) (.lf .i6)) (.lf .i6))))) (.s2 32343 (.s1 25921 (.lf .i6) (.lf (.c211 14400 6000 3600 12960 15937))) (.lf (.c211 14400 6000 3600 12796 16171)))) (.lf (.c211 14400 6000 3600 12468 15937))) (.lf .i6)) (.lf (.c11 1695 7656))) (.s0 10171 (.s1 25593 (.s3 14741 (.s4 23296 (.s1 25265 (.s2 33281 (.s0 10007 (.lf .i6) (.s4 23132 (.s3 14542 (.s2 33046 (.s0 10089 (.lf .i6) (.lf (.c11 1681 7656))) (.s0 10089 (.lf (.c211 14400 6000 3600 12468 16523)) (.lf (.c11 1681 7656)))) (.s2 33046 (.lf .i6) (.lf (.cd 22200 1800 7366 8422)))) (.lf .i6))) (.lf (.cd 22200 1800 7377 8422))) (.lf (.c211 14400 6000 3600 12632 16406))) (.s2 33281 (.lf .i6) (.s1 25265 (.lf .i6) (.lf (.c211 14400 6000 3600 12632 16640))))) (.lf (.c211 14400 6000 3600 12468 16406))) (.lf (.c211 14400 6000 3600 12796 16406))) (.lf (.c11 1695 7656)))) (.s0 10171 (.lf (.c211 14400 6000 3600 12468 15937)) (.lf (.c11 1695 7656)))))))))))) (.s0 9187 (.lf (.cd 21360 2640 7171 8750)) (.s4 22312 (.lf (.ce 22312 39015)) (.s2 35625 (.s1 23625 (.s3 14343 (.s1 22312 (.lf (.cd 21360 2640 7354 7438)) (.s0 9843 (.lf (.cd 21360 2640 7297 7875)) (.s3 13546 (.s2 34687 (.s1 22968 (.lf (.cd 21360 2640 7326 7656)) (.s4 22968 (.s0 10171 (.lf (.cd 21360 2640 7297 7875)) (.s4 22640 (.lf (.ce 22640 35843)) (.lf (.c11 1695 7546)))) (.s0 10171 (.lf (.cd 21360 2640 7297 7875)) (.lf (.c11 1695 7656))))) (.lf (.cd 21360 2640 7478 7875))) (.lf (.cd 21360 2640 7416 7875))))) (.lf (.cd 21360 2640 7540 7875))) (.s3 14343 (.s1 24937 (.s2 34687 (.s0 9843 (.s3 13546 (.s1 24281 (.lf (.cd 21360 2640 7267 8094)) (.lf (.c211 14400 6000 3600 12140 16875))) (.lf (.cd 21360 2640 7356 8313))) (.s4 22968 (.s3 13546 (.s4 22640 (.lf (.ce 22640 36284)) (.s0 10171 (.s1 24281 (.s3 13148 (.s2 34218 (.s1 23953 (.lf (.cd 21360 2640 7282 7985)) (.s4 22804 (.lf (.ce 22804 35497)) (.lf (.ca 22200 1800 6208 7601)))) (.lf (.cd 21360 2640 7358 8094))) (.lf (.cd 21360 2640 7326 8094))) (.s3 13148 (.s2 34218 (.s4 22804 (.lf (.ce 22804 35723)) (.s1 24609 (.lf (.ca 22200 1800 6315 7601)) (.s2 33984 (.lf (.ca 22200 1800 6317 7601)) (.lf (.c211 14400 6000 3600 12304 16992))))) (.s1 24609 (.lf (.cd 22200 1800 7343 8203)) (.lf (.c211 14400 6000 3600 12304 17109)))) (.s2 34218 (.s4 22804 (.lf (.ce 22804 35872)) (.s2 33984 (.s1 24609 (.s3 13347 (.lf (.ca 22200 1800 6068 7601)) (.lf (.cd 22200 1800 7341 8203))) (.s0 10007 (.lf (.c211 14400 6000 3600 12304 16875)) (.s0 10089 (.lf (.c211 14400 6000 3600 12304 16875)) (.lf (.c11 1681 7601))))) (.lf (.cd 22200 1800 7341 8313)))) (.lf (.cd 22200 1800 7386 8313))))) (.lf (.c11 1695 7546)))) (.s1 24281 (.lf (.cd 22200 1800 7386 8094)) (.s0 10171 (.lf (.cd 22200 1800 7356 8313)) (.s4 22640 (.lf (.ce 22640 36589)) (.lf (.c11 1695 7546)))))) (.s3 13546 (.s0 10171 (.s1 24281 (.s3 13148 (.lf (.ca 22200 1800 6290 7656)) (.lf (.cd 21360 2640 7326 8094))) (.s4 23296 (.s3 13148 (.s2 34218 (.lf (.ca 22200 1800 6290 7656)) (.s1 24609 (.lf (.cd 22200 1800 7343 8203)) (.lf (.c211 14400 6000 3600 12304 17109)))) (.s2 34218 (.s4 23132 (.s3 13347 (.lf (.ca 22200 1800 6152 7656)) (.s1 24609 (.lf (.cd 22200 1800 7341 8203)) (.s2 33984 (.lf (.ca 22200 1800 5969 7656)) (.lf (.cd 22200 1800 7370 8313))))) (.lf (.ca 22200 1800 6014 7710))) (.lf (.cd 22200 1800 7386 8313)))) (.s3 13148 (.lf (.ca 22200 1800 6236 7765)) (.lf (.ca 22200 1800 6096 7765))))) (.lf (.c11 1695 7656))) (.s0 10171 (.lf (.cd 22200 1800 7356 8313)) (.lf (.c11 1695 7656)))))) (.lf (.cd 22200 1800 7419 8313))) (.s0 9843 (.lf (.c211 14400 6000 3600 12468 16875)) (.s2 34687 (.s1 25593 (.s4 22968 (.s3 13546 (.s0 10171 (.lf (.c211 14400 6000 3600 12468 16875)) (.s4 22640 (.lf (.ce 22640 36512)) (.lf (.c11 1695 7546)))) (.s0 10171 (.lf (.c211 14400 6000 3600 12468 16875)) (.s4 22640 (.lf (.ce 22640 36815)) (.lf (.c11 1695 7546))))) (.s0 10171 (.lf (.c211 14400 6000 3600 12468 16875)) (.lf (.c11 1695 7656)))) (.lf (.c211 14400 6000 3600 12796 16875))) (.lf (.c211 14400 6000 3600 12468 17343))))) (.s1 24937 (.lf (.cd 22200 1800 7481 8313)) (.s0 9843 (.lf (.cd 22200 1800 7418 8750)) (.s3 15140 (.s2 34687 (.s1 25593 (.lf (.cd 22200 1800 7450 8531)) (.lf (.c211 14400 6000 3600 12796 16875))) (.lf (.cd 22200 1800 7596 8750))) (.lf (.cd 22200 1800 7549 8750))))))) (.lf (.cd 22200 1800 7540 8750)))))) (.s2 33750 (.s4 22312 (.lf (.ce 22312 38735)) (.s0 9187 (.lf .i6) (.s1 23625 (.s2 31875 (.lf .i6) (.lf (.cd 21360 2640 7466 7875))) (.s3 17531 (.s1 24937 (.s2 31875 (.s0 9843 (.lf .i6) (.s4 22968 (.s3 16734 (.s2 30937 (.lf .i6) (.s1 24281 (.lf .i6) (.lf (.c211 14400 6000 3600 12140 15468)))) (.lf .i6)) (.lf .i6))) (.lf (.cd 22200 1800 7406 8313))) (.lf (.c211 14400 6000 3600 12468 15000))) (.lf (.c211 14400 6000 3600 11812 15000)))))) (.lf (.cd 22200 1800 7684 8750)))) (.s3 15937 (.s2 33750 (.s1 23625 (.lf .i6) (.s0 9187 (.lf .i6) (.s4 24937 (.s3 14343 (.s2 31875 (.lf (.ca 22200 1800 5265 7875)) (.s0 9843 (.lf .i6) (.s4 24281 (.s3 13546 (.lf (.ca 22200 1800 6162 7875)) (.s1 24937 (.lf (.ca 22200 1800 5374 7875)) (.s2 32812 (.lf (.ca 22200 1800 5411 7875)) (.s0 10171 (.s1 25593 (.lf .i6) (.lf (.c211 14400 6000 3600 12796 16406))) (.lf (.c11 1695 7875)))))) (.lf .i6)))) (.s2 31875 (.lf .i6) (.s1 24937 (.lf .i6) (.s0 9843 (.lf .i6) (.s4 24281 (.s3 15140 (.s2 32812 (.lf .i6) (.s0 10171 (.lf .i6) (.lf (.c11 1695 7875)))) (.lf .i6)) (.lf .i6)))))) (.lf .i6)))) (.s0 9187 (.lf (.cd 21360 2640 7171 8750)) (.s2 35625 (.s4 24937 (.s1 23625 (.s3 14343 (.s1 22312 (.lf (.cd 21360 2640 7354 7438)) (.s3 13546 (.lf (.ca 22200 1800 6157 7875)) (.lf (.cd 21360 2640 7416 7875)))) (.lf (.cd 21360 2640 7540 7875))) (.s3 14343 (.s1 24937 (.s2 34687 (.s0 9843 (.lf .i6) (.s4 24281 (.s3 13546 (.lf (.ca 22200 1800 6141 7875)) (.s0 10171 (.lf (.cd 22200 1800 7356 8313)) (.lf (.c11 1695 7875)))) (.lf .i6))) (.lf (.cd 22200 1800 7419 8313))) (.s0 9843 (.lf (.c211 14400 6000 3600 12468 16875)) (.s4 24281 (.s2 34687 (.s0 10171 (.lf (.c211 14400 6000 3600 12468 16875)) (.lf (.c11 1695 7875))) (.lf (.c211 14400 6000 3600 12468 17343))) (.lf (.c11 1640 8093))))) (.s1 24937 (.lf (.cd 22200 1800 7481 8313)) (.s0 9843 (.lf (.cd 22200 1800 7418 8750)) (.s4 24281 (.s3 15140 (.s2 34687 (.s1 25593 (.lf (.cd 22200 1800 7450 8531)) (.lf (.c211 14400 6000 3600 12796 16875))) (.lf (.cd 22200 1800 7596 8750))) (.lf (.cd 22200 1800 7549 8750))) (.lf (.c11 1640 8093))))))) (.lf .i6)) (.lf (.cd 22200 1800 7540 8750))))) (.s2 33750 (.lf .i6) (.lf (.cd 22200 1800 7684 8750)))))) (.s0 7875 (.lf (.c211 12000 6000 6000 13125 15000)) (.s3 15937 (.s2 33750 (.s1 28875 (.s4 23625 (.s0 9187 (.lf (.c211 14400 6000 3600 13125 15000)) (.s4 22312 (.lf (.ce 22312 38222)) (.s3 14343 (.s2 31875 (.s1 27562 (.s0 9843 (.s2 30937 (.s4 22968 (.s1 26906 (.s3 13546 (.lf (.ce 22968 34897)) (.s3 13944 (.lf (.ce 22968 35054)) (.lf (.c211 14400 6000 3600 13125 15000)))) (.lf (.c211 14400 6000 3600 13453 15000))) (.s3 13546 (.lf (.ca 22200 1800 5571 7656)) (.lf .i6))) (.lf (.c211 14400 6000 3600 13125 15468))) (.s4 22968 (.s3 13546 (.s2 30937 (.s4 22640 (.lf (.ce 22640 35530)) (.s0 10171 (.s1 26906 (.lf (.ce 22968 35085)) (.s2 30468 (.lf (.ce 22968 35134)) (.lf (.c211 14400 6000 3600 13453 15234)))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 35943)) (.s0 10171 (.s1 26906 (.s3 13148 (.lf (.ca 22200 1800 6204 7546)) (.s2 31406 (.s1 26578 (.lf (.ca 22200 1800 5730 7546)) (.lf (.c211 14400 6000 3600 13289 15468))) (.lf (.c211 14400 6000 3600 13125 15703)))) (.lf (.c211 14400 6000 3600 13453 15468))) (.lf (.c11 1695 7546))))) (.s2 30937 (.s4 22640 (.lf (.ce 22640 35842)) (.s0 10171 (.s1 26906 (.s3 13944 (.s2 30468 (.lf (.ce 22968 35035)) (.s1 26578 (.lf (.ce 22968 35116)) (.s4 22804 (.lf (.ce 22804 35240)) (.lf (.ca 22200 1800 5332 7601))))) (.s2 30468 (.s1 26578 (.lf (.ce 22968 35071)) (.s4 22804 (.lf (.ce 22804 35196)) (.lf .i6))) (.s4 22804 (.lf (.ce 22804 35400)) (.s1 26578 (.lf .i6) (.s3 14143 (.lf (.ca 22200 1800 5158 7601)) (.lf (.ca 22200 1800 5067 7601))))))) (.s2 30468 (.s1 27234 (.s3 13944 (.lf (.ca 22200 1800 5401 7546)) (.s4 22804 (.lf (.ce 22804 35322)) (.lf (.ca 22200 1800 5068 7601)))) (.lf (.c211 14400 6000 3600 13617 15000))) (.lf (.c211 14400 6000 3600 13453 15234)))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 36250)) (.s0 10171 (.s1 26906 (.s2 31406 (.s1 26578 (.s3 13944 (.s4 22804 (.lf (.ce 22804 35323)) (.lf (.ca 22200 1800 5423 7601))) (.s0 10007 (.lf (.c211 14400 6000 3600 13125 15468)) (.s4 22804 (.lf (.ce 22804 35483)) (.s3 14143 (.lf (.ca 22200 1800 5252 7601)) (.s2 31171 (.lf (.ca 22200 1800 5042 7601)) (.s1 26414 (.lf (.ca 22200 1800 5092 7601)) (.lf (.c211 14400 6000 3600 13207 15585)))))))) (.lf (.c211 14400 6000 3600 13289 15468))) (.lf (.c211 14400 6000 3600 13125 15703))) (.lf (.c211 14400 6000 3600 13453 15468))) (.lf (.c11 1695 7546)))))) (.s3 13546 (.s2 30937 (.lf (.ca 22200 1800 5958 7656)) (.s0 10171 (.s1 26906 (.lf (.ca 22200 1800 5930 7656)) (.lf (.c211 14400 6000 3600 13453 15468))) (.lf (.c11 1695 7656)))) (.s2 30937 (.s0 10171 (.s1 26906 (.lf (.ca 22200 1800 5173 7656)) (.s4 23296 (.s3 13944 (.lf (.ca 22200 1800 5454 7656)) (.s2 30468 (.lf .i6) (.lf (.c211 14400 6000 3600 13453 15234)))) (.lf .i6))) (.lf (.c11 1695 7656))) (.s0 10171 (.s1 26906 (.s4 23296 (.s2 31406 (.s3 13944 (.lf (.ca 22200 1800 5404 7656)) (.s1 26578 (.lf .i6) (.lf (.c211 14400 6000 3600 13289 15468)))) (.lf (.c211 14400 6000 3600 13125 15703))) (.lf .i6)) (.lf (.c211 14400 6000 3600 13453 15468))) (.lf (.c11 1695 7656))))))) (.s0 9843 (.lf (.c211 14400 6000 3600 13781 15000)) (.s2 30937 (.s1 28218 (.s4 22968 (.s3 13546 (.s0 10171 (.lf (.c211 14400 6000 3600 13781 15000)) (.s4 22640 (.lf (.ce 22640 35787)) (.lf (.c11 1695 7546)))) (.s0 10171 (.lf (.c211 14400 6000 3600 13781 15000)) (.s4 22640 (.lf (.ce 22640 36096)) (.lf (.c11 1695 7546))))) (.s0 10171 (.lf (.c211 14400 6000 3600 13781 15000)) (.lf (.c11 1695 7656)))) (.lf (.c211 14400 6000 3600 14109 15000))) (.lf (.c211 14400 6000 3600 13781 15468))))) (.s1 27562 (.s0 9843 (.lf (.c211 14400 6000 3600 13125 15937)) (.s2 32812 (.s4 22968 (.s1 26906 (.s3 13546 (.s0 10171 (.lf (.c211 14400 6000 3600 13125 15937)) (.s4 22640 (.lf (.ce 22640 36115)) (.lf (.c11 1695 7546)))) (.s0 10171 (.lf (.c211 14400 6000 3600 13125 15937)) (.s4 22640 (.lf (.ce 22640 36422)) (.lf (.c11 1695 7546))))) (.lf (.c211 14400 6000 3600 13453 15937))) (.s0 10171 (.lf (.c211 14400 6000 3600 13125 15937)) (.lf (.c11 1695 7656)))) (.lf (.c211 14400 6000 3600 13125 16406)))) (.lf (.c211 14400 6000 3600 13781 15937)))) (.s2 31875 (.s0 9843 (.lf (.c211 14400 6000 3600 13125 15000)) (.s3 15140 (.s1 27562 (.s4 22968 (.s2 30937 (.s4 22640 (.lf (.ce 22640 36168)) (.s0 10171 (.s1 26906 (.s3 14741 (.s2 30468 (.lf .i6) (.s1 26578 (.s4 22804 (.lf (.ce 22804 35440)) (.lf .i6)) (.lf (.c211 14400 6000 3600 13289 15234)))) (.lf (.c211 14400 6000 3600 13125 15000))) (.lf (.c211 14400 6000 3600 13453 15000))) (.lf (.c11 1695 7546)))) (.s4 22640 (.lf (.ce 22640 36573)) (.s0 10171 (.s1 26906 (.s3 14741 (.s2 31406 (.s1 26578 (.s0 10007 (.lf (.c211 14400 6000 3600 13125 15468)) (.s4 22804 (.lf (.ce 22804 35645)) (.s3 14542 (.s2 31171 (.lf .i6) (.s1 26414 (.lf .i6) (.lf (.c211 14400 6000 3600 13207 15585)))) (.lf .i6)))) (.lf (.c211 14400 6000 3600 13289 15468))) (.lf (.c211 14400 6000 3600 13125 15703))) (.lf (.c211 14400 6000 3600 13125 15468))) (.lf (.c211 14400 6000 3600 13453 15468))) (.lf (.c11 1695 7546))))) (.s2 30937 (.s0 10171 (.lf .i6) (.lf (.c11 1695 7656))) (.s0 10171 (.s1 26906 (.s2 31406 (.lf .i6) (.lf (.c211 14400 6000 3600 13125 15703))) (.lf (.c211 14400 6000 3600 13453 15468))) (.lf (.c11 1695 7656))))) (.s2 30937 (.s1 28218 (.s4 22968 (.s0 10171 (.lf (.c211 14400 6000 3600 13781 15000)) (.s4 22640 (.lf (.ce 22640 36420)) (.lf (.c11 1695 7546)))) (.s0 10171 (.lf (.c211 14400 6000 3600 13781 15000)) (.lf (.c11 1695 7656)))) (.lf (.c211 14400 6000 3600 14109 15000))) (.lf (.c211 14400 6000 3600 13781 15468)))) (.lf (.c211 14400 6000 3600 13125 15000)))) (.s1 27562 (.s0 9843 (.lf (.c211 14400 6000 3600 13125 15937)) (.s3 15140 (.s2 32812 (.s4 22968 (.s1 26906 (.s0 10171 (.lf (.c211 14400 6000 3600 13125 15937)) (.s4 22640 (.lf (.ce 22640 36743)) (.lf (.c11 1695 7546)))) (.lf (.c211 14400 6000 3600 13453 15937))) (.s0 10171 (.lf (.c211 14400 6000 3600 13125 15937)) (.lf (.c11 1695 7656)))) (.lf (.c211 14400 6000 3600 13125 16406))) (.lf (.c211 14400 6000 3600 13125 15937)))) (.lf (.c211 14400 6000 3600 13781 15937))))))) (.s0 9187 (.lf .i6) (.s4 24937 (.s3 14343 (.s2 31875 (.s1 27562 (.s0 9843 (.lf .i6) (.s4 24281 (.s3 13546 (.lf (.ca 22200 1800 5797 7875)) (.s2 30937 (.lf .i6) (.s0 10171 (.lf .i6) (.lf (.c11 1695 7875))))) (.lf .i6))) (.s0 9843 (.lf (.c211 14400 6000 3600 13781 15000)) (.s4 24281 (.s2 30937 (.s3 13546 (.lf (.ca 22200 1800 5905 7875)) (.s1 28218 (.lf (.ca 22200 1800 5315 7875)) (.lf (.c211 14400 6000 3600 14109 15000)))) (.lf (.c211 14400 6000 3600 13781 15468))) (.lf (.c11 1640 8093))))) (.s1 27562 (.s0 9843 (.lf (.c211 14400 6000 3600 13125 15937)) (.s4 24281 (.s2 32812 (.s3 13546 (.lf (.ca 22200 1800 6217 7875)) (.s0 10171 (.lf (.c211 14400 6000 3600 13125 15937)) (.lf (.c11 1695 7875)))) (.lf (.c211 14400 6000 3600 13125 16406))) (.lf (.c11 1640 8093)))) (.lf (.c211 14400 6000 3600 13781 15937)))) (.s2 31875 (.s1 27562 (.lf .i6) (.s0 9843 (.lf .i6) (.s4 24281 (.s3 15140 (.s2 30937 (.s1 28218 (.lf .i6) (.lf (.c211 14400 6000 3600 14109 15000))) (.lf (.c211 14400 6000 3600 13781 15468))) (.lf (.c211 14400 6000 3600 13781 15000))) (.lf .i6)))) (.s1 27562 (.s0 9843 (.lf .i6) (.s4 24281 (.s3 15140 (.s2 32812 (.s0 10171 (.lf .i6) (.lf (.c11 1695 7875))) (.lf (.c211 14400 6000 3600 13125 16406))) (.lf (.c211 14400 6000 3600 13125 15937))) (.lf .i6))) (.lf (.c211 14400 6000 3600 13781 15937))))) (.lf .i6)))) (.lf (.c211 14400 6000 3600 14437 15000))) (.lf (.c211 14400 6000 3600 13125 16875))) (.lf (.c211 14400 6000 3600 13125 15000))))) (.s1 26250 (.lf (.cd 22200 1800 7910 8750)) (.lf (.c211 14400 6000 3600 13125 18750)))) (.s1 26250 (.lf (.cd 22200 1800 7642 8750)) (.lf (.c211 13200 6600 4200 13125 15000)))) (.s3 19125 (.s2 37500 (.s1 26250 (.lf .i6) (.s2 33750 (.lf .i6) (.lf (.c211 14400 6000 3600 13125 16875)))) (.s1 26250 (.lf (.cd 22200 1800 7910 8750)) (.lf (.c211 14400 6000 3600 13125 18750)))) (.s2 37500 (.lf .i6) (.s1 26250 (.lf .i6) (.lf (.c211 13200 6600 4200 13125 18750))))))) (.s0 5250 (.lf (.c211 9600 7200 7200 10500 22500)) (.s4 26250 (.lf .i5b) (.s2 52500 (.s1 26250 (.lf (.cd 21360 2640 9399 8750)) (.lf (.c211 12600 7200 4200 13125 22500))) (.lf .i5b))))) (.lf (.c211 14400 6000 3600 15750 15000)))) (.s3 12750 (.s2 45000 (.s1 31500 (.lf .i6) (.s2 37500 (.lf .i6) (.lf (.c211 12600 7200 4200 15750 18750)))) (.s1 31500 (.s0 5250 (.lf .i6) (.s4 36750 (.s3 6375 (.lf (.c22 13200 10800 34530)) (.s2 52500 (.s1 26250 (.lf .i6) (.lf (.c211 12600 7200 4200 13125 22500))) (.lf (.cd 22200 1800 10220 10500)))) (.lf .i6))) (.lf (.c211 12000 6000 6000 15750 22500)))) (.s2 45000 (.lf .i6) (.s1 31500 (.s2 52500 (.lf .i6) (.lf (.cd 22200 1800 10705 10500))) (.lf (.c211 12000 6000 6000 15750 22500))))))))) (.lf (.c211 14400 4800 4800 0 0)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma treeA_ok : checkTree true initBox treeA = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma treeB_ok : checkTree false initBox treeB = true := by decide

lemma ordered_quartic_cover (a b0 c d : ℂ) (hord : IsOrdered a b0 c d) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} 2 ι) := by
  by_cases hd1 : 7 / 8 ≤ ‖a - b0‖ / 2
  · exact cutoff_d1_large hord hd1
  by_cases huc : 7 / 2 ≤ ‖(a + b0) / 2 - c‖
  · exact cutoff_uc_large hord (le_of_not_ge hd1) huc
  by_cases hud : 5 ≤ ‖(a + b0) / 2 - d‖
  · exact cutoff_ud_large hord (le_of_not_ge hd1) (le_of_not_ge huc) hud
  have hd1' : ‖a - b0‖ / 2 < 7 / 8 := lt_of_not_ge hd1
  have huc' : ‖(a + b0) / 2 - c‖ < 7 / 2 := lt_of_not_ge huc
  have hud' : ‖(a + b0) / 2 - d‖ < 5 := lt_of_not_ge hud
  obtain ⟨_, _, _, _, h2d2, h2D2, _⟩ := ordered_basic_bounds hord
  have hd2_ub : ‖c - d‖ / 2 ≤ 17 / 4 := by linarith only [h2d2, huc', hud']
  have hD_ub : ‖(a + b0) / 2 - (c + d) / 2‖ ≤ 19 / 4 := by
    have huc2 : ‖(a + b0) / 2 - c‖ ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huc'.le 2
    have hud2 : ‖(a + b0) / 2 - d‖ ^ 2 ≤ (5 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hud'.le 2
    have hd2_0 : 0 ≤ (‖c - d‖ / 2) ^ 2 := sq_nonneg _
    have hD2 : 2 * ‖(a + b0) / 2 - (c + d) / 2‖ ^ 2 ≤ 2 * (19 / 4 : ℝ) ^ 2 := by
      linarith only [h2D2, huc2, hud2, hd2_0]
    by_contra! hlt
    have := pow_lt_pow_left₀ (n := 2) hlt (by norm_num) (by norm_num)
    linarith only [hD2, this]
  have hma_ub : ‖a - (a + b0 + c + d) / 4‖ ≤ 7 / 2 := by
    have hm := ma_le_d1_halfD a b0 c d
    linarith only [hm, hd1', hD_ub]
  have hin : InBox initBox (‖a - b0‖ / 2) ‖(a + b0) / 2 - c‖ ‖(a + b0) / 2 - d‖
                   (‖c - d‖ / 2) ‖a - (a + b0 + c + d) / 4‖ := by
    dsimp [InBox, initBox]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sc, Int.cast_zero, zero_div]; positivity
    · exact hd1'.le.trans_eq (by norm_num [sc])
    · simp only [sc, Int.cast_zero, zero_div]; positivity
    · exact huc'.le.trans_eq (by norm_num [sc])
    · simp only [sc, Int.cast_zero, zero_div]; positivity
    · exact hud'.le.trans_eq (by norm_num [sc])
    · simp only [sc, Int.cast_zero, zero_div]; positivity
    · exact hd2_ub.trans_eq (by norm_num [sc])
    · simp only [sc, Int.cast_zero, zero_div]; positivity
    · exact hma_ub.trans_eq (by norm_num [sc])
  rcases le_or_gt ‖a - (a + b0 + c + d) / 4‖ ‖d - (a + b0 + c + d) / 4‖ with hle | hgt
  · exact tree_sound true treeA initBox a b0 c d hord (by simp [hle]) hin treeA_ok
  · exact tree_sound false treeB initBox a b0 c d hord (by simp [hgt]) hin treeB_ok

end QuarticErdos509

theorem OMA.solution : OMA.R_Erdos509_erdos_509_R2.H1 := by
  intro f hf hdeg
  have hcard : f.roots.card = 4 := by
    rw [(IsAlgClosed.splits f).natDegree_eq_card_roots.symm, hdeg]
  have he : (f.roots.map fun a => Polynomial.X - Polynomial.C a).prod = f :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf
      ((IsAlgClosed.splits f).natDegree_eq_card_roots.symm)
  obtain ⟨r0, hs1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < f.roots.card)
  obtain ⟨t1, ht1⟩ := Multiset.exists_cons_of_mem hs1
  rw [ht1, Multiset.card_cons] at hcard
  obtain ⟨r1, hs2⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < t1.card)
  obtain ⟨t2, ht2⟩ := Multiset.exists_cons_of_mem hs2
  rw [ht2, Multiset.card_cons] at hcard
  obtain ⟨r2, r3, ht3⟩ := Multiset.card_eq_two.mp (by omega : t2.card = 2)
  rw [ht1, ht2, ht3] at he
  have hf_eq : f = (Polynomial.X - Polynomial.C r0) * (Polynomial.X - Polynomial.C r1) *
      (Polynomial.X - Polynomial.C r2) * (Polynomial.X - Polynomial.C r3) := by
    simpa [mul_assoc] using he.symm
  obtain ⟨a, b0, c, d, hord, hprod⟩ := QuarticErdos509.order_roots4 r0 r1 r2 r3
  obtain ⟨ι, hcov⟩ := QuarticErdos509.ordered_quartic_cover a b0 c d hord
  have hset : {z : ℂ | ‖f.eval z‖ ≤ 1} =
      {w : ℂ | ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1} := by
    ext w
    change ‖f.eval w‖ ≤ 1 ↔ ‖w - a‖ * ‖w - b0‖ * ‖w - c‖ * ‖w - d‖ ≤ 1
    rw [hf_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, norm_mul, hprod w]
  rw [hset]
  exact ⟨ι, hcov⟩
