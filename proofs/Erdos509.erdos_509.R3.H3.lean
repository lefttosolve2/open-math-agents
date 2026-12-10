import OMAReductions.R_Erdos509_erdos_509_R3

/-!
# Proof of Step Erdos509.erdos_509.R3.H3

Self-contained proof of hypothesis `H3` of reduction `Erdos509.erdos_509.R3`
(`5/2`-separated factorisation via log-concavity split rescaling, and proper-power degree descent).

Credit: @josephabickel
-/

open Polynomial

namespace Erdos509R3H3

private lemma log_two_lt_four_fifths : Real.log 2 < (4 : ℝ) / 5 := by
  have h := Real.log_two_lt_d9
  linarith

private lemma log_lower_side {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1 / 2) :
    (Real.log 2) ^ 2 - (4 / 5 : ℝ) * u ^ 2 ≤ Real.log (2 - u) * Real.log (2 + u) := by
  have h2mu : 0 < 2 - u := by linarith
  have h2pu : 0 < 2 + u := by linarith
  have h_upper1 : Real.log (2 / (2 - u)) ≤ u / (2 - u) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) h2mu)
    have heq : 2 / (2 - u) - 1 = u / (2 - u) := by field_simp; ring
    linarith
  have h_lower1 : Real.log 2 - u / (2 - u) ≤ Real.log (2 - u) := by
    have hdiv : Real.log (2 / (2 - u)) = Real.log 2 - Real.log (2 - u) :=
      Real.log_div (by norm_num) h2mu.ne'
    linarith
  have h_upper2 : Real.log (2 / (2 + u)) ≤ -(u / (2 + u)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) h2pu)
    have heq : 2 / (2 + u) - 1 = -(u / (2 + u)) := by field_simp; ring
    linarith
  have h_lower2 : Real.log 2 + u / (2 + u) ≤ Real.log (2 + u) := by
    have hdiv : Real.log (2 / (2 + u)) = Real.log 2 - Real.log (2 + u) :=
      Real.log_div (by norm_num) h2pu.ne'
    linarith
  have hln2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hu_frac : u / (2 - u) < 1 / 3 := by
    rw [div_lt_iff₀ h2mu]
    linarith
  have hpos1 : 0 ≤ Real.log 2 - u / (2 - u) := by linarith
  have hpos2 : 0 ≤ Real.log 2 + u / (2 + u) := by
    have : 0 ≤ u / (2 + u) := div_nonneg hu0 h2pu.le
    linarith
  have hmul : (Real.log 2 - u / (2 - u)) * (Real.log 2 + u / (2 + u)) ≤
      Real.log (2 - u) * Real.log (2 + u) :=
    mul_le_mul h_lower1 h_lower2 hpos2 (le_trans hpos1 h_lower1)
  have halg : (Real.log 2 - u / (2 - u)) * (Real.log 2 + u / (2 + u)) =
      (Real.log 2) ^ 2 - (2 * Real.log 2 + 1) * u ^ 2 / (4 - u ^ 2) := by
    have h4 : (2 - u) * (2 + u) = 4 - u ^ 2 := by ring
    have h4ne : 4 - u ^ 2 ≠ 0 := by nlinarith
    field_simp [h2mu.ne', h2pu.ne', h4ne]
    ring
  have hcoeff : (2 * Real.log 2 + 1) * u ^ 2 / (4 - u ^ 2) ≤ (4 / 5 : ℝ) * u ^ 2 := by
    have h4pos : 0 < 4 - u ^ 2 := by nlinarith
    rw [div_le_iff₀ h4pos]
    have hln2_lt : Real.log 2 < 4 / 5 := log_two_lt_four_fifths
    have h4ge : (15 / 4 : ℝ) ≤ 4 - u ^ 2 := by nlinarith
    nlinarith [sq_nonneg u]
  linarith

private lemma deriv_aux_F (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt (fun t : ℝ => 2 * t * Real.log 2 - (1 + t) * Real.log (1 + t) +
        (1 - t) * Real.log (1 - t) + (2 / 5 : ℝ) * t * (1 - t ^ 2))
      (2 * Real.log 2 - 8 / 5 - Real.log (1 - s ^ 2) - (6 / 5 : ℝ) * s ^ 2) s := by
  have h1ps : 0 < 1 + s := by linarith
  have h1ms : 0 < 1 - s := by linarith
  have h1 : HasDerivAt (fun t : ℝ => 2 * t * Real.log 2) (2 * Real.log 2) s := by
    have h0 := ((hasDerivAt_id' s).const_mul (2 : ℝ)).mul_const (Real.log 2)
    have hd : (2 : ℝ) * 1 * Real.log 2 = 2 * Real.log 2 := by ring
    rwa [hd] at h0
  have h2 : HasDerivAt (fun t : ℝ => (1 + t) * Real.log (1 + t)) (Real.log (1 + s) + 1) s := by
    have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 s := (hasDerivAt_id' s).const_add 1
    have hb : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + s)) s := ha.log h1ps.ne'
    have hm := ha.fun_mul hb
    have hd : 1 * Real.log (1 + s) + (1 + s) * (1 / (1 + s)) = Real.log (1 + s) + 1 := by
      field_simp [h1ps.ne']
    rwa [hd] at hm
  have h3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - s) + 1)) s := by
    have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
    have hb : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - s)) s := ha.log h1ms.ne'
    have hm := ha.fun_mul hb
    have hd : (-1 : ℝ) * Real.log (1 - s) + (1 - s) * (-1 / (1 - s)) = -(Real.log (1 - s) + 1) := by
      field_simp [h1ms.ne']
      ring
    rwa [hd] at hm
  have h4 : HasDerivAt (fun t : ℝ => (2 / 5 : ℝ) * t * (1 - t ^ 2))
      ((2 / 5 : ℝ) - (6 / 5 : ℝ) * s ^ 2) s := by
    have ha : HasDerivAt (fun t : ℝ => (2 / 5 : ℝ) * t) ((2 / 5 : ℝ) * 1) s :=
      (hasDerivAt_id' s).const_mul (2 / 5 : ℝ)
    have hb : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * s ^ (2 - 1))) s :=
      (hasDerivAt_pow 2 s).const_sub 1
    have hm := ha.fun_mul hb
    have hd : (2 / 5 : ℝ) * 1 * (1 - s ^ 2) + (2 / 5 : ℝ) * s * -(2 * s ^ (2 - 1)) =
        (2 / 5 : ℝ) - (6 / 5 : ℝ) * s ^ 2 := by
      norm_num
      ring
    rwa [hd] at hm
  have hlog : Real.log (1 - s ^ 2) = Real.log (1 + s) + Real.log (1 - s) := by
    have hprod : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
    rw [hprod, Real.log_mul h1ps.ne' h1ms.ne']
  have hall := ((h1.fun_sub h2).fun_add h3).fun_add h4
  have hd : 2 * Real.log 2 - (Real.log (1 + s) + 1) + -(Real.log (1 - s) + 1) +
      (2 / 5 - 6 / 5 * s ^ 2) =
      2 * Real.log 2 - 8 / 5 - Real.log (1 - s ^ 2) - (6 / 5 : ℝ) * s ^ 2 := by
    linarith
  rwa [hd] at hall

private lemma aux_F_nonpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    2 * s * Real.log 2 - (1 + s) * Real.log (1 + s) +
      (1 - s) * Real.log (1 - s) + (2 / 5 : ℝ) * s * (1 - s ^ 2) ≤ 0 := by
  let F : ℝ → ℝ := fun t =>
    2 * t * Real.log 2 - (1 + t) * Real.log (1 + t) +
      (1 - t) * Real.log (1 - t) + (2 / 5 : ℝ) * t * (1 - t ^ 2)
  let G : ℝ → ℝ := fun x => 2 * Real.log 2 - 8 / 5 - Real.log (1 - x) - (6 / 5 : ℝ) * x
  have hF_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt F (G (t ^ 2)) t := by
    intro t ht
    exact deriv_aux_F t ht.1 ht.2
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    have hc1 : ContinuousOn (fun t : ℝ => 2 * t * Real.log 2) (Set.Icc 0 1) :=
      by fun_prop
    have hc2 : ContinuousOn (fun t : ℝ => (1 + t) * Real.log (1 + t)) (Set.Icc 0 1) :=
      (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).continuousOn
    have hc3 : ContinuousOn (fun t : ℝ => (1 - t) * Real.log (1 - t)) (Set.Icc 0 1) :=
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
    have hc4 : ContinuousOn (fun t : ℝ => (2 / 5 : ℝ) * t * (1 - t ^ 2)) (Set.Icc 0 1) :=
      by fun_prop
    exact ((hc1.sub hc2).add hc3).add hc4
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 0 := by
    simp only [F]
    norm_num
  have hG_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt G (1 / (1 - x) - 6 / 5) x := by
    intro x hx
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun _ : ℝ => 2 * Real.log 2 - 8 / 5) 0 x := hasDerivAt_const x _
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub 1).log h1mx.ne'
    have h3 : HasDerivAt (fun t : ℝ => (6 / 5 : ℝ) * t) ((6 / 5 : ℝ) * 1) x :=
      (hasDerivAt_id' x).const_mul (6 / 5 : ℝ)
    have hall := (h1.fun_sub h2).fun_sub h3
    have hd : 0 - -1 / (1 - x) - 6 / 5 * 1 = 1 / (1 - x) - 6 / 5 := by ring
    rwa [hd] at hall
  have hG_anti : AntitoneOn G (Set.Icc 0 (1 / 6)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 6))
    · intro x hx
      exact (hG_deriv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hG_deriv x ⟨hx.1.le, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hG_deriv x ⟨hx.1.le, by linarith [hx.2]⟩).deriv]
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      have hle : 1 / (1 - x) ≤ 6 / 5 := by
        rw [div_le_iff₀ h1mx]
        linarith [hx.2]
      linarith
  have hG_mono : MonotoneOn G (Set.Ico (1 / 6) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico (1 / 6) 1)
    · intro x hx
      exact (hG_deriv x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hG_deriv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hG_deriv x ⟨by linarith [hx.1], hx.2⟩).deriv]
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      have hge : (6 / 5 : ℝ) ≤ 1 / (1 - x) := by
        rw [le_div_iff₀ h1mx]
        linarith [hx.1]
      linarith
  have hG0_neg : G 0 < 0 := by
    simp only [G, sub_zero, Real.log_one, mul_zero]
    have := log_two_lt_four_fifths
    linarith
  have hG_neg_left : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 6), G x < 0 := by
    intro x hx
    exact lt_of_le_of_lt (hG_anti ⟨le_rfl, by norm_num⟩ hx hx.1) hG0_neg
  let s1 : ℝ := Real.sqrt (1 / 6)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by norm_num)
  have hs1_sq : s1 ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hs1_lt1 : s1 < 1 := by
    have : s1 ^ 2 < 1 ^ 2 := by rw [hs1_sq]; norm_num
    nlinarith
  have hF_anti_left : AntitoneOn F (Set.Icc 0 s1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s1)
    · exact hF_cont.mono (Set.Icc_subset_Icc_right hs1_lt1.le)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hF_deriv t ⟨ht.1.le, lt_trans ht.2 hs1_lt1⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hF_deriv t ⟨ht.1.le, lt_trans ht.2 hs1_lt1⟩).deriv]
      have ht2 : t ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 6) :=
        ⟨sq_nonneg t, by nlinarith [ht.1, ht.2, hs1_sq]⟩
      exact (hG_neg_left (t ^ 2) ht2).le
  by_contra hpos
  push Not at hpos
  change 0 < F s at hpos
  by_cases hle : s ≤ s1
  · have := hF_anti_left ⟨le_rfl, hs1_pos.le⟩ ⟨hs0, hle⟩ hs0
    linarith
  · push Not at hle
    have hFs1_le : F s1 ≤ 0 := by
      have := hF_anti_left ⟨le_rfl, hs1_pos.le⟩ ⟨hs1_pos.le, le_rfl⟩ hs1_pos.le
      linarith
    have h_mvt : ∃ c ∈ Set.Ioo s1 s, deriv F c = (F s - F s1) / (s - s1) := by
      apply exists_deriv_eq_slope F hle
      · exact hF_cont.mono (Set.Icc_subset_Icc hs1_pos.le hs1.le)
      · intro t ht
        exact (hF_deriv t ⟨by linarith [ht.1, hs1_pos], lt_trans ht.2 hs1⟩).differentiableAt.differentiableWithinAt
    rcases h_mvt with ⟨c, hc, hderiv_c⟩
    have hc_deriv_pos : 0 < G (c ^ 2) := by
      have hc0 : 0 ≤ c := by linarith [hc.1, hs1_pos]
      have hc1 : c < 1 := lt_trans hc.2 hs1
      rw [← (hF_deriv c ⟨hc0, hc1⟩).deriv, hderiv_c]
      exact div_pos (by linarith) (by linarith)
    have hF_mono_right : MonotoneOn F (Set.Icc s 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s 1)
      · exact hF_cont.mono (Set.Icc_subset_Icc_left hs0)
      · intro t ht
        rw [interior_Icc] at ht
        exact (hF_deriv t ⟨by linarith [ht.1, hs0], ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hF_deriv t ⟨by linarith [ht.1, hs0], ht.2⟩).deriv]
        have hc2_mem : c ^ 2 ∈ Set.Ico (1 / 6 : ℝ) 1 := by
          refine ⟨by nlinarith [hc.1, hs1_pos, hs1_sq], by nlinarith [hc.1, hc.2, hs1, hs1_pos]⟩
        have ht2_mem : t ^ 2 ∈ Set.Ico (1 / 6 : ℝ) 1 := by
          refine ⟨by nlinarith [ht.1, hle, hs1_pos, hs1_sq], by nlinarith [ht.1, ht.2, hs0]⟩
        have hcle : c ^ 2 ≤ t ^ 2 := by nlinarith [hc.1, hc.2, ht.1, hs1_pos]
        exact le_trans hc_deriv_pos.le (hG_mono hc2_mem ht2_mem hcle)
    have := hF_mono_right ⟨le_rfl, hs1.le⟩ ⟨hs1.le, le_rfl⟩ hs1.le
    linarith

private lemma deriv_aux_R (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt (fun t : ℝ =>
        (Real.log 2 - Real.log (1 + t)) * (Real.log 2 - Real.log (1 - t)) + (1 / 5 : ℝ) * t ^ 2)
      ((2 * s * Real.log 2 - (1 + s) * Real.log (1 + s) +
        (1 - s) * Real.log (1 - s) + (2 / 5 : ℝ) * s * (1 - s ^ 2)) / (1 - s ^ 2)) s := by
  have h1ps : 0 < 1 + s := by linarith
  have h1ms : 0 < 1 - s := by linarith
  have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
  have hA : HasDerivAt (fun t : ℝ => Real.log 2 - Real.log (1 + t)) (-(1 / (1 + s))) s :=
    (((hasDerivAt_id' s).const_add 1).log h1ps.ne').const_sub (Real.log 2)
  have hB : HasDerivAt (fun t : ℝ => Real.log 2 - Real.log (1 - t)) (1 / (1 - s)) s := by
    have h0 := (((hasDerivAt_id' s).const_sub 1).log h1ms.ne').const_sub (Real.log 2)
    have hd : -(-1 / (1 - s)) = 1 / (1 - s) := by ring
    rwa [hd] at h0
  have hC : HasDerivAt (fun t : ℝ => (1 / 5 : ℝ) * t ^ 2) ((2 / 5 : ℝ) * s) s := by
    have h0 := (hasDerivAt_pow 2 s).const_mul (1 / 5 : ℝ)
    have hd : (1 / 5 : ℝ) * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) = (2 / 5 : ℝ) * s := by
      norm_num
      ring
    rwa [hd] at h0
  have hall := (hA.fun_mul hB).fun_add hC
  have hd : -(1 / (1 + s)) * (Real.log 2 - Real.log (1 - s)) +
      (Real.log 2 - Real.log (1 + s)) * (1 / (1 - s)) + (2 / 5 : ℝ) * s =
      (2 * s * Real.log 2 - (1 + s) * Real.log (1 + s) +
        (1 - s) * Real.log (1 - s) + (2 / 5 : ℝ) * s * (1 - s ^ 2)) / (1 - s ^ 2) := by
    field_simp [h1ps.ne', h1ms.ne', h1ms2.ne']
    ring
  rwa [hd] at hall

private lemma log_upper_side {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1 / 2) :
    Real.log (2 / (1 + 2 * u)) * Real.log (2 / (1 - 2 * u)) ≤
      (Real.log 2) ^ 2 - (4 / 5 : ℝ) * u ^ 2 := by
  let R : ℝ → ℝ := fun s =>
    (Real.log 2 - Real.log (1 + s)) * (Real.log 2 - Real.log (1 - s)) + (1 / 5 : ℝ) * s ^ 2
  have hR_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt R
        ((2 * s * Real.log 2 - (1 + s) * Real.log (1 + s) +
          (1 - s) * Real.log (1 - s) + (2 / 5 : ℝ) * s * (1 - s ^ 2)) / (1 - s ^ 2)) s := by
    intro s hs
    exact deriv_aux_R s hs.1 hs.2
  have hR_anti : AntitoneOn R (Set.Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    · intro s hs
      exact (hR_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      exact (hR_deriv s ⟨hs.1.le, hs.2⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      rw [(hR_deriv s ⟨hs.1.le, hs.2⟩).deriv]
      have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      exact div_nonpos_of_nonpos_of_nonneg (aux_F_nonpos hs.1.le hs.2) hden.le
  have h2u_mem : 2 * u ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hle := hR_anti ⟨le_rfl, by norm_num⟩ h2u_mem (by linarith)
  have hR0 : R 0 = (Real.log 2) ^ 2 := by
    simp [R, sq]
  have h1pu : 0 < 1 + 2 * u := by linarith
  have h1mu : 0 < 1 - 2 * u := by linarith
  have hdiv1 : Real.log (2 / (1 + 2 * u)) = Real.log 2 - Real.log (1 + 2 * u) :=
    Real.log_div (by norm_num) h1pu.ne'
  have hdiv2 : Real.log (2 / (1 - 2 * u)) = Real.log 2 - Real.log (1 - 2 * u) :=
    Real.log_div (by norm_num) h1mu.ne'
  rw [hdiv1, hdiv2]
  rw [hR0] at hle
  simp only [R] at hle
  linarith

private lemma symmetric_log_ineq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (-Real.log x) * (-Real.log (1 - x)) ≤ Real.log (5 / 2 - x) * Real.log (3 / 2 + x) := by
  by_cases h : (1 / 2 : ℝ) ≤ x
  · set u : ℝ := x - 1 / 2 with hu_def
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u < 1 / 2 := by linarith
    have h1 : Real.log (5 / 2 - x) * Real.log (3 / 2 + x) =
        Real.log (2 - u) * Real.log (2 + u) := by
      have ha : 5 / 2 - x = 2 - u := by linarith
      have hb : 3 / 2 + x = 2 + u := by linarith
      rw [ha, hb]
    have h2 : (-Real.log x) * (-Real.log (1 - x)) =
        Real.log (2 / (1 + 2 * u)) * Real.log (2 / (1 - 2 * u)) := by
      have ha : 2 / (1 + 2 * u) = x⁻¹ := by
        have hxne : x ≠ 0 := hx0.ne'
        have : 1 + 2 * u = 2 * x := by linarith
        rw [this]; field_simp [hxne]
      have hb : 2 / (1 - 2 * u) = (1 - x)⁻¹ := by
        have h1xne : 1 - x ≠ 0 := by linarith
        have : 1 - 2 * u = 2 * (1 - x) := by linarith
        rw [this]; field_simp [h1xne]
      rw [ha, hb, Real.log_inv, Real.log_inv]
    rw [h1, h2]
    exact le_trans (log_upper_side hu0 hu1) (log_lower_side hu0 hu1)
  · push Not at h
    set u : ℝ := 1 / 2 - x with hu_def
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u < 1 / 2 := by linarith
    have h1 : Real.log (5 / 2 - x) * Real.log (3 / 2 + x) =
        Real.log (2 - u) * Real.log (2 + u) := by
      have ha : 5 / 2 - x = 2 + u := by linarith
      have hb : 3 / 2 + x = 2 - u := by linarith
      rw [ha, hb, mul_comm]
    have h2 : (-Real.log x) * (-Real.log (1 - x)) =
        Real.log (2 / (1 + 2 * u)) * Real.log (2 / (1 - 2 * u)) := by
      have ha : 2 / (1 + 2 * u) = (1 - x)⁻¹ := by
        have h1xne : 1 - x ≠ 0 := by linarith
        have : 1 + 2 * u = 2 * (1 - x) := by linarith
        rw [this]; field_simp [h1xne]
      have hb : 2 / (1 - 2 * u) = x⁻¹ := by
        have hxne : x ≠ 0 := hx0.ne'
        have : 1 - 2 * u = 2 * x := by linarith
        rw [this]; field_simp [hxne]
      rw [ha, hb, Real.log_inv, Real.log_inv, mul_comm]
    rw [h1, h2]
    exact le_trans (log_upper_side hu0 hu1) (log_lower_side hu0 hu1)

private lemma log_strict_concave {a b w₁ w₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₁ + w₂ = 1) :
    w₁ * Real.log a + w₂ * Real.log b < Real.log (w₁ * a + w₂ * b) := by
  set m := w₁ * a + w₂ * b
  have hm : 0 < m := by nlinarith
  have ham_ne : a / m ≠ 1 := by
    intro h
    have h1 : a = m := (div_eq_one_iff_eq hm.ne').mp h
    have h2 : w₂ * (a - b) = 0 := by
      have : w₁ * a + w₂ * b = a := h1.symm
      nlinarith
    rcases mul_eq_zero.mp h2 with h0 | h0
    · linarith
    · exact hne (sub_eq_zero.mp h0)
  have h1 : Real.log (a / m) < a / m - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos ha hm) ham_ne
  have h2 : Real.log (b / m) ≤ b / m - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb hm)
  rw [Real.log_div ha.ne' hm.ne'] at h1
  rw [Real.log_div hb.ne' hm.ne'] at h2
  have hm1 := mul_lt_mul_of_pos_left h1 hw₁
  have hm2 := mul_le_mul_of_nonneg_left h2 hw₂.le
  have hcomb : w₁ * (a / m - 1) + w₂ * (b / m - 1) = 0 := by
    have : w₁ * (a / m) + w₂ * (b / m) = (w₁ * a + w₂ * b) / m := by ring
    have hdiv : (w₁ * a + w₂ * b) / m = 1 := div_self hm.ne'
    linarith
  have hdist : w₁ * (Real.log a - Real.log m) + w₂ * (Real.log b - Real.log m) =
      w₁ * Real.log a + w₂ * Real.log b - Real.log m := by
    calc w₁ * (Real.log a - Real.log m) + w₂ * (Real.log b - Real.log m)
        = w₁ * Real.log a + w₂ * Real.log b - (w₁ + w₂) * Real.log m := by ring
      _ = w₁ * Real.log a + w₂ * Real.log b - Real.log m := by rw [hsum, one_mul]
  linarith

private lemma exists_split_param {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      1 ≤ (1 - t) ^ q * (5 / 2 - (1 - t)) ^ p ∧
      1 ≤ t ^ p * (5 / 2 - t) ^ q := by
  set r : ℝ := (q : ℝ) / (p : ℝ)
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hr : 0 < r := div_pos hqR hpR
  let φ : ℝ → ℝ := fun x => x ^ r * (5 / 2 - x)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun x : ℝ => x ^ r) (Set.Icc 0 1) :=
      (Real.continuous_rpow_const hr.le).continuousOn
    have h2 : ContinuousOn (fun x : ℝ => 5 / 2 - x) (Set.Icc 0 1) := by fun_prop
    exact h1.mul h2
  have hφ0 : φ 0 = 0 := by simp [φ, Real.zero_rpow hr.ne']
  have hφ1 : φ 1 = 3 / 2 := by simp [φ]; norm_num
  have hmem : (1 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := by rw [hφ0, hφ1]; norm_num
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hφ_cont hmem with ⟨x, hxIcc, hx_eq⟩
  have hx0 : 0 < x := by
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hlt
    · linarith [hφ0, hx_eq]
    · exact hlt
  have hx1 : x < 1 := by
    rcases eq_or_lt_of_le hxIcc.2 with rfl | hlt
    · linarith [hφ1, hx_eq]
    · exact hlt
  change x ^ r * (5 / 2 - x) = 1 at hx_eq
  refine ⟨1 - x, by linarith, by linarith, ?_, ?_⟩
  · have h1 : (1 - (1 - x)) = x := by ring
    rw [h1]
    have hpow : (x ^ r * (5 / 2 - x)) ^ p = 1 := by
      rw [hx_eq, one_pow]
    have hxrp : (x ^ r) ^ p = x ^ q := by
      rw [← Real.rpow_natCast (x ^ r) p, ← Real.rpow_mul hx0.le]
      have : r * (p : ℝ) = (q : ℝ) := div_mul_cancel₀ (q : ℝ) hpR.ne'
      rw [this, Real.rpow_natCast]
    have hmul : (x ^ r * (5 / 2 - x)) ^ p = x ^ q * (5 / 2 - x) ^ p := by
      rw [mul_pow, hxrp]
    linarith
  · have h52 : (5 / 2 - (1 - x)) = 3 / 2 + x := by ring
    rw [h52]
    have hlog_eq : r * Real.log x + Real.log (5 / 2 - x) = 0 := by
      have h1 := congrArg Real.log hx_eq
      rw [Real.log_mul (Real.rpow_pos_of_pos hx0 r).ne' (by linarith),
        Real.log_rpow hx0, Real.log_one] at h1
      exact h1
    have hneg_lnx : 0 < -Real.log x := by
      have : Real.log x < 0 := Real.log_neg hx0 hx1
      linarith
    have hr_eq : r = Real.log (5 / 2 - x) / (-Real.log x) := by
      rw [eq_div_iff hneg_lnx.ne']
      linarith
    have hsym := symmetric_log_ineq hx0 hx1
    have hineq : -Real.log (1 - x) ≤ r * Real.log (3 / 2 + x) := by
      rw [hr_eq, div_mul_eq_mul_div, le_div_iff₀ hneg_lnx]
      linarith
    have hlog_nonneg : 0 ≤ (p : ℝ) * Real.log (1 - x) + (q : ℝ) * Real.log (3 / 2 + x) := by
      have hmul := mul_le_mul_of_nonneg_left hineq hpR.le
      have hrp : (p : ℝ) * r = (q : ℝ) := mul_div_cancel₀ (q : ℝ) hpR.ne'
      have : (p : ℝ) * (r * Real.log (3 / 2 + x)) = (q : ℝ) * Real.log (3 / 2 + x) := by
        rw [← mul_assoc, hrp]
      linarith
    have hexp := Real.one_le_exp hlog_nonneg
    have h1mx : 0 < 1 - x := by linarith
    have h32x : 0 < 3 / 2 + x := by linarith
    have heq : Real.exp ((p : ℝ) * Real.log (1 - x) + (q : ℝ) * Real.log (3 / 2 + x)) =
        (1 - x) ^ p * (3 / 2 + x) ^ q := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h1mx, Real.exp_log h32x]
    linarith

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun w => ‖w‖)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma norm_eval_eq_prod_roots (P : ℂ[X]) (hP : P.Monic) (z : ℂ) :
    ‖P.eval z‖ = (P.roots.map (fun a => ‖z - a‖)).prod := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hprod := hsp.eq_prod_roots_of_monic hP
  conv_lhs => rw [hprod]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [norm_multiset_prod_complex, Multiset.map_map]
  rfl

private lemma multiset_pow_le_prod {s : Multiset ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hge : ∀ x ∈ s, d ≤ x) : d ^ s.card ≤ s.prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.card_cons, pow_succ', Multiset.prod_cons]
    have ha : d ≤ a := hge a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, d ≤ x := fun x hx => hge x (Multiset.mem_cons_of_mem hx)
    exact mul_le_mul ha (ih ht) (pow_nonneg hd _) (le_trans hd ha)

private lemma exists_min_root_dist (P : ℂ[X]) (hP : P.Monic) (hdeg : 0 < P.natDegree) (z : ℂ) :
    ∃ a ∈ P.roots, ‖z - a‖ ^ P.natDegree ≤ ‖P.eval z‖ := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsp.natDegree_eq_card_roots.symm
  have hne : P.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro hemp
    rw [hemp, Multiset.card_zero] at hcard
    omega
  rcases Finset.exists_min_image P.roots.toFinset (fun a => ‖z - a‖) hne with ⟨a, ha_mem, ha_min⟩
  refine ⟨a, Multiset.mem_toFinset.mp ha_mem, ?_⟩
  rw [norm_eval_eq_prod_roots P hP z, ← hcard, ← Multiset.card_map (fun b => ‖z - b‖) P.roots]
  apply multiset_pow_le_prod (norm_nonneg _)
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
  exact ha_min b (Multiset.mem_toFinset.mpr hb)

private lemma dichotomy_separated
    {g h : ℂ[X]} (hg : g.Monic) (hh : h.Monic)
    (hgp : 0 < g.natDegree) (hhp : 0 < h.natDegree)
    (hsep : ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hbound1 : 1 ≤ (1 - t) ^ h.natDegree * (5 / 2 - (1 - t)) ^ g.natDegree)
    (hbound2 : 1 ≤ t ^ g.natDegree * (5 / 2 - t) ^ h.natDegree)
    {z : ℂ} (hz : ‖(g * h).eval z‖ ≤ 1) :
    ‖g.eval z‖ ≤ t ^ g.natDegree ∨ ‖h.eval z‖ ≤ (1 - t) ^ h.natDegree := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hgt, hht⟩
  set p := g.natDegree
  set q := h.natDegree
  set x := 1 - t
  have hx0 : 0 < x := by linarith
  have hprod : ‖g.eval z‖ * ‖h.eval z‖ ≤ 1 := by
    simpa [Polynomial.eval_mul, norm_mul] using hz
  rcases exists_min_root_dist g hg hgp z with ⟨a, ha, hαp⟩
  rcases exists_min_root_dist h hh hhp z with ⟨b, hb, hβq⟩
  set α := ‖z - a‖
  set β := ‖z - b‖
  have hα0 : 0 ≤ α := norm_nonneg _
  have hβ0 : 0 ≤ β := norm_nonneg _
  have hαβ_sum : (5 : ℝ) / 2 ≤ α + β := by
    have htri : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
      have : a - b = -(z - a) + (z - b) := by ring
      rw [this]
      exact le_trans (norm_add_le _ _) (by rw [norm_neg])
    exact le_trans (hsep a ha b hb) htri
  have hα_lt : α < 5 / 2 - x := by
    have h1 : α ^ p * x ^ q < 1 := by
      have h2 : ‖g.eval z‖ * x ^ q < ‖g.eval z‖ * ‖h.eval z‖ :=
        mul_lt_mul_of_pos_left hht (lt_trans (pow_pos ht0 p) hgt)
      have h3 : α ^ p * x ^ q ≤ ‖g.eval z‖ * x ^ q :=
        mul_le_mul_of_nonneg_right hαp (pow_nonneg hx0.le q)
      linarith
    have h2 : α ^ p < (5 / 2 - x) ^ p := by
      have hxqp : 0 < x ^ q := pow_pos hx0 q
      nlinarith
    by_contra hge
    push Not at hge
    have : (5 / 2 - x) ^ p ≤ α ^ p := pow_le_pow_left₀ (by linarith) hge p
    linarith
  have hβ_lt : β < 5 / 2 - t := by
    have h1 : t ^ p * β ^ q < 1 := by
      have h2 : t ^ p * ‖h.eval z‖ < ‖g.eval z‖ * ‖h.eval z‖ :=
        mul_lt_mul_of_pos_right hgt (lt_trans (pow_pos hx0 q) hht)
      have h3 : t ^ p * β ^ q ≤ t ^ p * ‖h.eval z‖ :=
        mul_le_mul_of_nonneg_left hβq (pow_nonneg ht0.le p)
      linarith
    have h2 : β ^ q < (5 / 2 - t) ^ q := by
      have htpp : 0 < t ^ p := pow_pos ht0 p
      nlinarith
    by_contra hge
    push Not at hge
    have : (5 / 2 - t) ^ q ≤ β ^ q := pow_le_pow_left₀ (by linarith) hge q
    linarith
  have hα_gt : t < α := by linarith
  have h52mα_pos : 0 < 5 / 2 - α := by linarith
  have hβ_ge : 5 / 2 - α ≤ β := by linarith
  have hspan : 0 < (5 / 2 - x) - t := by linarith
  set lam : ℝ := (α - t) / ((5 / 2 - x) - t)
  have hlam0 : 0 < lam := div_pos (by linarith) hspan
  have hlam1 : lam < 1 := by
    rw [div_lt_one hspan]
    linarith
  have h1mlam : 0 < 1 - lam := by linarith
  have hα_comb : (1 - lam) * t + lam * (5 / 2 - x) = α := by
    simp only [lam]
    field_simp [hspan.ne']
    ring
  have hβ_comb : (1 - lam) * (5 / 2 - t) + lam * x = 5 / 2 - α := by
    simp only [lam]
    field_simp [hspan.ne']
    ring
  have hlog_α : (1 - lam) * Real.log t + lam * Real.log (5 / 2 - x) < Real.log α := by
    rw [← hα_comb]
    exact log_strict_concave ht0 (by linarith) (by linarith) h1mlam hlam0 (by ring)
  have hlog_β : (1 - lam) * Real.log (5 / 2 - t) + lam * Real.log x < Real.log (5 / 2 - α) := by
    rw [← hβ_comb]
    exact log_strict_concave (by linarith) hx0 (by linarith) h1mlam hlam0 (by ring)
  have hlog_b1 : 0 ≤ (q : ℝ) * Real.log x + (p : ℝ) * Real.log (5 / 2 - x) := by
    have h1 := Real.log_nonneg hbound1
    rw [Real.log_mul (pow_pos hx0 q).ne' (pow_pos (by linarith) p).ne',
      Real.log_pow, Real.log_pow] at h1
    exact h1
  have hlog_b2 : 0 ≤ (p : ℝ) * Real.log t + (q : ℝ) * Real.log (5 / 2 - t) := by
    have h1 := Real.log_nonneg hbound2
    rw [Real.log_mul (pow_pos ht0 p).ne' (pow_pos (by linarith) q).ne',
      Real.log_pow, Real.log_pow] at h1
    exact h1
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hgp
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hhp
  have hlog_sum_pos : 0 < (p : ℝ) * Real.log α + (q : ℝ) * Real.log (5 / 2 - α) := by
    have h1 := mul_lt_mul_of_pos_left hlog_α hpR
    have h2 := mul_lt_mul_of_pos_left hlog_β hqR
    have hcomb : (1 - lam) * ((p : ℝ) * Real.log t + (q : ℝ) * Real.log (5 / 2 - t)) +
        lam * ((q : ℝ) * Real.log x + (p : ℝ) * Real.log (5 / 2 - x)) ≥ 0 :=
      add_nonneg (mul_nonneg h1mlam.le hlog_b2) (mul_nonneg hlam0.le hlog_b1)
    linarith
  have hlog_β_le : Real.log (5 / 2 - α) ≤ Real.log β :=
    Real.log_le_log h52mα_pos hβ_ge
  have hlog_αβ_pos : 0 < (p : ℝ) * Real.log α + (q : ℝ) * Real.log β := by
    have := mul_le_mul_of_nonneg_left hlog_β_le hqR.le
    linarith
  have hα_pos : 0 < α := lt_trans ht0 hα_gt
  have hβ_pos : 0 < β := lt_of_lt_of_le h52mα_pos hβ_ge
  have hαpβq_gt1 : 1 < α ^ p * β ^ q := by
    have hexp := Real.one_lt_exp_iff.mpr hlog_αβ_pos
    have heq : Real.exp ((p : ℝ) * Real.log α + (q : ℝ) * Real.log β) = α ^ p * β ^ q := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hα_pos, Real.exp_log hβ_pos]
    linarith
  have hαpβq_le1 : α ^ p * β ^ q ≤ 1 :=
    le_trans (mul_le_mul hαp hβq (pow_nonneg hβ0 q) (norm_nonneg _)) hprod
  linarith

private noncomputable def rescalePoly (P : ℂ[X]) (s : ℝ) : ℂ[X] :=
  C ((s : ℂ)⁻¹ ^ P.natDegree) * P.comp (C (s : ℂ) * X)

private lemma rescalePoly_eval (P : ℂ[X]) (s : ℝ) (w : ℂ) :
    (rescalePoly P s).eval w = (s : ℂ)⁻¹ ^ P.natDegree * P.eval ((s : ℂ) * w) := by
  simp [rescalePoly, Polynomial.eval_comp]

private lemma rescalePoly_monic_and_deg (P : ℂ[X]) (hP : P.Monic) {s : ℝ} (hs : 0 < s) :
    (rescalePoly P s).Monic ∧ (rescalePoly P s).natDegree = P.natDegree := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hlin_deg : (C (s : ℂ) * X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hsC, Polynomial.natDegree_X]
  have hlin_lc : (C (s : ℂ) * X).leadingCoeff = (s : ℂ) := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  have hcomp_deg : (P.comp (C (s : ℂ) * X)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hlin_deg, mul_one]
  have hcomp_lc : (P.comp (C (s : ℂ) * X)).leadingCoeff = (s : ℂ) ^ P.natDegree := by
    rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; exact Nat.one_ne_zero),
      hP.leadingCoeff, hlin_lc, one_mul]
  have hinv_ne : ((s : ℂ)⁻¹ ^ P.natDegree) ≠ 0 := pow_ne_zero _ (inv_ne_zero hsC)
  have hdeg : (rescalePoly P s).natDegree = P.natDegree := by
    rw [rescalePoly, Polynomial.natDegree_C_mul hinv_ne, hcomp_deg]
  have hmonic : (rescalePoly P s).Monic := by
    rw [Polynomial.Monic, rescalePoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hcomp_lc, ← mul_pow, inv_mul_cancel₀ hsC, one_pow]
  exact ⟨hmonic, hdeg⟩

private noncomputable def scaleCover {P : ℂ[X]} {s : ℝ} (hs : 0 < s) {ι : Type}
    (bdc : Erdos509.BoundedDiscCover {w : ℂ | ‖(rescalePoly P s).eval w‖ ≤ 1} 2 ι) :
    Erdos509.BoundedDiscCover {z : ℂ | ‖P.eval z‖ ≤ s ^ P.natDegree} (2 * s) ι where
  C := fun i => (s : ℂ) * bdc.C i
  R := fun i => s * bdc.R i
  h_cover := by
    intro z hz
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hnorm_s : ‖(s : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
    have hw_mem : (z / (s : ℂ)) ∈ {w : ℂ | ‖(rescalePoly P s).eval w‖ ≤ 1} := by
      show ‖(rescalePoly P s).eval (z / (s : ℂ))‖ ≤ 1
      rw [rescalePoly_eval]
      have hmul : (s : ℂ) * (z / (s : ℂ)) = z := mul_div_cancel₀ z hsC
      rw [hmul, norm_mul, norm_pow, norm_inv, hnorm_s]
      have hsp : 0 < s ^ P.natDegree := pow_pos hs _
      rw [inv_pow, inv_mul_le_iff₀ hsp, mul_one]
      exact hz
    have hcov := bdc.h_cover hw_mem
    rw [Set.mem_iUnion] at hcov ⊢
    rcases hcov with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hi ⊢
    have heq : z - (s : ℂ) * bdc.C i = (s : ℂ) * (z / (s : ℂ) - bdc.C i) := by
      field_simp [hsC]
    rw [heq, norm_mul, hnorm_s]
    exact mul_le_mul_of_nonneg_left hi hs.le
  h_summable := bdc.h_summable.mul_left s
  h_bdd := by
    rw [tsum_mul_left]
    linarith [mul_le_mul_of_nonneg_left bdc.h_bdd hs.le]
  h_pos := fun i => mul_pos hs (bdc.h_pos i)

private lemma hasSum_sum_elim {ι₁ ι₂ : Type} {f : ι₁ → ℝ} {g : ι₂ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) : HasSum (Sum.elim f g) (a + b) := by
  classical
  rw [HasSum] at hf hg ⊢
  change Filter.Tendsto (fun s : Finset ι₁ => ∑ i ∈ s, f i) Filter.atTop (nhds a) at hf
  change Filter.Tendsto (fun s : Finset ι₂ => ∑ j ∈ s, g j) Filter.atTop (nhds b) at hg
  change Filter.Tendsto (fun s : Finset (ι₁ ⊕ ι₂) => ∑ x ∈ s, Sum.elim f g x)
    Filter.atTop (nhds (a + b))
  have hprod : Filter.Tendsto (fun p : Finset ι₁ × Finset ι₂ => (∑ i ∈ p.1, f i) + (∑ j ∈ p.2, g j))
      (Filter.atTop ×ˢ Filter.atTop) (nhds (a + b)) :=
    (hf.comp Filter.tendsto_fst).add (hg.comp Filter.tendsto_snd)
  let proj : Finset (ι₁ ⊕ ι₂) → Finset ι₁ × Finset ι₂ := fun s =>
    (s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h),
     s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h))
  have hproj_tendsto : Filter.Tendsto proj Filter.atTop (Filter.atTop ×ˢ Filter.atTop) := by
    rw [Filter.tendsto_prod_iff']
    constructor
    · rw [Filter.tendsto_atTop_atTop]
      intro t₁
      refine ⟨t₁.map ⟨Sum.inl, Sum.inl_injective⟩, fun s hs i hi => ?_⟩
      show i ∈ s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
      exact Finset.mem_preimage.mpr (hs (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
    · rw [Filter.tendsto_atTop_atTop]
      intro t₂
      refine ⟨t₂.map ⟨Sum.inr, Sum.inr_injective⟩, fun s hs j hj => ?_⟩
      show j ∈ s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
      exact Finset.mem_preimage.mpr (hs (Finset.mem_map.mpr ⟨j, hj, rfl⟩))
  have hsum_eq : ∀ s : Finset (ι₁ ⊕ ι₂),
      ∑ x ∈ s, Sum.elim f g x = (∑ i ∈ (proj s).1, f i) + (∑ j ∈ (proj s).2, g j) := by
    intro s
    have hdisj : Disjoint ((proj s).1.map ⟨Sum.inl, Sum.inl_injective⟩)
        ((proj s).2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨j, _, h⟩
      simp only [Function.Embedding.coeFn_mk] at h
      cases h
    have hunion : s = (proj s).1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (proj s).2.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      cases x with
      | inl i => simp [proj]
      | inr j => simp [proj]
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    rfl
  simpa only [Function.comp_def, hsum_eq] using hprod.comp hproj_tendsto

private noncomputable def unionCover {S₁ S₂ : Set ℂ} {r₁ r₂ : ℝ} {ι₁ ι₂ : Type}
    (bdc₁ : Erdos509.BoundedDiscCover S₁ r₁ ι₁)
    (bdc₂ : Erdos509.BoundedDiscCover S₂ r₂ ι₂) :
    Erdos509.BoundedDiscCover (S₁ ∪ S₂) (r₁ + r₂) (ι₁ ⊕ ι₂) where
  C := Sum.elim bdc₁.C bdc₂.C
  R := Sum.elim bdc₁.R bdc₂.R
  h_cover := by
    intro z hz
    rw [Set.mem_iUnion]
    rcases hz with h1 | h2
    · rcases Set.mem_iUnion.mp (bdc₁.h_cover h1) with ⟨i, hi⟩
      exact ⟨Sum.inl i, hi⟩
    · rcases Set.mem_iUnion.mp (bdc₂.h_cover h2) with ⟨j, hj⟩
      exact ⟨Sum.inr j, hj⟩
  h_summable := (hasSum_sum_elim bdc₁.h_summable.hasSum bdc₂.h_summable.hasSum).summable
  h_bdd := by
    rw [(hasSum_sum_elim bdc₁.h_summable.hasSum bdc₂.h_summable.hasSum).tsum_eq]
    exact add_le_add bdc₁.h_bdd bdc₂.h_bdd
  h_pos := fun x => Sum.casesOn x bdc₁.h_pos bdc₂.h_pos

end Erdos509R3H3

theorem OMA.solution : OMA.R_Erdos509_erdos_509_R3.H3 := by
  intro f hf hfnz ih hcase
  rcases hcase with ⟨g, h, hg, hh, hgp, hglt, hhp, hhlt, rfl, hsep⟩ | ⟨g, m, hm, hg, rfl⟩
  · rcases Erdos509R3H3.exists_split_param hgp hhp with ⟨t, ht0, ht1, hb1, hb2⟩
    have h1mt : 0 < 1 - t := by linarith
    have hg_sc := Erdos509R3H3.rescalePoly_monic_and_deg g hg ht0
    have hh_sc := Erdos509R3H3.rescalePoly_monic_and_deg h hh h1mt
    rcases ih (Erdos509R3H3.rescalePoly g t) hg_sc.1
        (by rw [hg_sc.2]; omega) (by rw [hg_sc.2]; exact hglt) with ⟨ι₁, ⟨bdc₁⟩⟩
    rcases ih (Erdos509R3H3.rescalePoly h (1 - t)) hh_sc.1
        (by rw [hh_sc.2]; omega) (by rw [hh_sc.2]; exact hhlt) with ⟨ι₂, ⟨bdc₂⟩⟩
    let cov₁ := Erdos509R3H3.scaleCover ht0 bdc₁
    let cov₂ := Erdos509R3H3.scaleCover h1mt bdc₂
    let covU := Erdos509R3H3.unionCover cov₁ cov₂
    refine ⟨ι₁ ⊕ ι₂, ⟨{
      C := covU.C
      R := covU.R
      h_cover := fun z hz => covU.h_cover (Erdos509R3H3.dichotomy_separated hg hh hgp hhp hsep
        ht0 ht1 hb1 hb2 hz)
      h_summable := covU.h_summable
      h_bdd := by linarith [covU.h_bdd]
      h_pos := covU.h_pos
    }⟩⟩
  · have hdeg_pow : (g ^ m).natDegree = m * g.natDegree := hg.natDegree_pow m
    have hgnz : g.natDegree ≠ 0 := by
      intro h0
      rw [hdeg_pow, h0, mul_zero] at hfnz
      exact hfnz rfl
    have hglt : g.natDegree < (g ^ m).natDegree := by
      rw [hdeg_pow]
      have : 0 < g.natDegree := Nat.pos_of_ne_zero hgnz
      nlinarith
    rcases ih g hg hgnz hglt with ⟨ι, ⟨bdc⟩⟩
    have hset : {z : ℂ | ‖(g ^ m).eval z‖ ≤ 1} = {z : ℂ | ‖g.eval z‖ ≤ 1} := by
      ext z
      change ‖(g ^ m).eval z‖ ≤ 1 ↔ ‖g.eval z‖ ≤ 1
      rw [Polynomial.eval_pow, norm_pow]
      constructor
      · intro hle
        by_contra hgt
        push Not at hgt
        have : 1 < ‖g.eval z‖ ^ m := one_lt_pow₀ hgt (by omega)
        linarith
      · intro hle
        exact pow_le_one₀ (norm_nonneg _) hle
    rw [hset]
    exact ⟨ι, ⟨bdc⟩⟩
