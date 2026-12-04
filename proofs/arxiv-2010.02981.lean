import OMAStatements.S_arxiv_2010_02981
import Mathlib

-- Proof against a statement another account has sent (pull request 141455); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2010_02981.main)`.

namespace OMA.S_arxiv_2010_02981
open MeasureTheory Set


theorem real_beta (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    ∫ x in (0 : ℝ)..1, x ^ (u - 1) * (1 - x) ^ (v - 1) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) (by simpa using hu) (by simpa using hv)
  unfold Complex.betaIntegral at h
  have hc : (∫ x in (0 : ℝ)..1, (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)) =
      ((∫ x in (0 : ℝ)..1, x ^ (u - 1) * (1 - x) ^ (v - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.2 hx.2)]
    push_cast
    rfl
  rw [hc, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  exact_mod_cast h

theorem sol (d : ℕ) (γ : ℝ) (hd : 0 < d) (hγ : 0 ≤ γ) :
    ((2 * Real.pi) ^ d)⁻¹ *
        (∫ p : EuclideanSpace ℝ (Fin d), negativeMoment γ (‖p‖ ^ 2)) =
      Real.Gamma (γ + 1) /
        (2 ^ d * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (γ + (d : ℝ) / 2 + 1)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun y => negativeMoment γ (y ^ 2))
  simp only [finrank_euclideanSpace_fin] at h1
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal]
    have : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • negativeMoment γ (y ^ 2) =
      (1 / 2) * ∫ t in Ioi (0 : ℝ), t ^ ((d : ℝ) / 2 - 1) * negativeMoment γ t := by
    have hc := integral_comp_rpow_Ioi (fun t => t ^ ((d : ℝ) / 2 - 1) * negativeMoment γ t)
      (p := 2) (by norm_num)
    rw [← hc, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    simp only [smul_eq_mul]
    rw [show x ^ (2 : ℝ) = x ^ 2 by norm_cast]
    have e1 : (x ^ 2) ^ ((d : ℝ) / 2 - 1) = x ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
    have e2 : x ^ (d - 1) = x ^ ((2 : ℝ) - 1) * x ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub hd]; push_cast; ring
    rw [e1, e2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have h3 : ∫ t in Ioi (0 : ℝ), t ^ ((d : ℝ) / 2 - 1) * negativeMoment γ t =
      ∫ t in (0 : ℝ)..1, t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (γ + 1 - 1) := by
    have hind : (fun t => t ^ ((d : ℝ) / 2 - 1) * negativeMoment γ t) =
        (Iio 1).indicator (fun t => t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (γ + 1 - 1)) := by
      funext t
      unfold negativeMoment
      by_cases ht : t < 1
      · rw [if_pos ht, Set.indicator_of_mem (show t ∈ Iio 1 from ht)]; ring_nf
      · rw [if_neg ht, Set.indicator_of_notMem (show t ∉ Iio 1 from ht), mul_zero]
    rw [hind, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hb := real_beta ((d : ℝ) / 2) (γ + 1) (by positivity) (by linarith)
  rw [h1, h2, h3, hb, hvol]
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) = (d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hsq : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; ring_nf
  have hpi : Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]; ring_nf
  have hsum : (d : ℝ) / 2 + (γ + 1) = γ + (d : ℝ) / 2 + 1 := by ring
  rw [hG, hsq, hsum, mul_pow, hpi]
  have hg0 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg1 : Real.Gamma (γ + (d : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp0 : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp

end OMA.S_arxiv_2010_02981

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ _ _
  exact OMA.S_arxiv_2010_02981.sol d γ hd hγ
