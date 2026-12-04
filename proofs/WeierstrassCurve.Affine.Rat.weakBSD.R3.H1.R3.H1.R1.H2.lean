import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1.H2 := by
  intro a s hs hb
  set b : ℕ → ℂ := fun n => (n.divisorsAntidiagonal.card : ℂ) with hbdef
  have hs' : 1 < (s - 1 / 2).re := by
    rw [Complex.sub_re]
    norm_num
    linarith
  have hb_sum : LSeriesSummable b (s - 1 / 2) := by
    have h1 : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) (s - 1 / 2) :=
      LSeriesSummable_one_iff.mpr hs'
    have hconv :
        LSeriesSummable (LSeries.convolution (fun _ : ℕ => (1 : ℂ))
          (fun _ : ℕ => (1 : ℂ))) (s - 1 / 2) :=
      LSeriesSummable.convolution h1 h1
    have hb_eq : b = LSeries.convolution (fun _ : ℕ => (1 : ℂ))
        (fun _ : ℕ => (1 : ℂ)) := by
      funext n
      rw [LSeries.convolution_def]
      simp [b]
    rwa [hb_eq]
  refine hb_sum.norm.of_norm_bounded ?_
  intro n
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn, if_neg hn]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hbn : ‖b n‖ = (n.divisorsAntidiagonal.card : ℝ) := by simp [b]
    rw [hbn]
    have hle := hb n (Nat.pos_of_ne_zero hn)
    have hsub : (s - 1 / 2).re = s.re - 1 / 2 := by
      rw [Complex.sub_re]
      norm_num
    rw [hsub, div_le_div_iff₀ (Real.rpow_pos_of_pos hnpos _) (Real.rpow_pos_of_pos hnpos _)]
    calc
      ‖a n‖ * (n : ℝ) ^ (s.re - 1 / 2) ≤
          ((n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) *
            (n : ℝ) ^ (s.re - 1 / 2) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hnpos.le _)
      _ = (n.divisorsAntidiagonal.card : ℝ) *
            ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (s.re - 1 / 2)) := by ring_nf
      _ = (n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ s.re := by
        rw [← Real.rpow_add hnpos]
        congr 1
        ring_nf
