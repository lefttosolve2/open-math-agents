import OMAReductions.R_aist_ovals_problem_benguria_loss_R1
import Mathlib.Analysis.Fourier.AddCircle

open scoped BigOperators
open MeasureTheory Set

namespace OMA.P_aist_ovals_problem_benguria_loss_R1_H1

private lemma memLp_of_continuous_Ioc {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Ioc_subset_Icc_self hx)

private lemma wirtinger_1d {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hmean : (∫ s in (0 : ℝ)..2 * Real.pi, f s) = 0) :
    ∫ s in (0 : ℝ)..2 * Real.pi, (f s) ^ 2 ≤
      ∫ s in (0 : ℝ)..2 * Real.pi, (deriv f s) ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hf'_cont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
  let g : ℝ → ℂ := fun s => Complex.ofReal (f s)
  let g' : ℝ → ℂ := fun s => Complex.ofReal (deriv f s)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp hf.continuous
  have hg'_cont : Continuous g' := Complex.continuous_ofReal.comp hf'_cont
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x :=
    fun x => (hdiff x).hasDerivAt.ofReal_comp
  have hg_per : g (2 * Real.pi) = g 0 := by
    simp only [g]
    congr 1
    simpa using hper 0
  have hcoeff_le : ∀ n : ℤ,
      ‖fourierCoeffOn h2pi g n‖ ^ 2 ≤ ‖fourierCoeffOn h2pi g' n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : fourierCoeffOn h2pi g 0 = 0 := by
        rw [fourierCoeffOn_eq_integral]
        have htriv : (∫ x in (0 : ℝ)..2 * Real.pi,
            fourier (-(0 : ℤ)) (x : AddCircle (2 * Real.pi - 0)) • g x) = 0 := by
          simp only [neg_zero, fourier_zero, one_smul, g]
          rw [intervalIntegral.integral_ofReal, hmean, Complex.ofReal_zero]
        rw [htriv, smul_zero]
      rw [h0, norm_zero, zero_pow two_ne_zero]
      positivity
    · have hrel := fourierCoeffOn_of_hasDerivAt h2pi hn
        (fun x _ => hg_deriv x)
        (hg'_cont.intervalIntegrable 0 (2 * Real.pi))
      rw [hg_per, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hrel
      have hrel' : fourierCoeffOn h2pi g n =
          (1 / (Complex.I * (n : ℂ))) * fourierCoeffOn h2pi g' n := by
        rw [hrel]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        push_cast
        field_simp [hpi, hnC, hI]
      have hnorm : ‖fourierCoeffOn h2pi g n‖ =
          ‖fourierCoeffOn h2pi g' n‖ / |(n : ℝ)| := by
        rw [hrel', norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_intCast, one_div_mul_eq_div]
      have hn_ge : (1 : ℝ) ≤ |(n : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        exact_mod_cast h1
      have hle : ‖fourierCoeffOn h2pi g n‖ ≤ ‖fourierCoeffOn h2pi g' n‖ := by
        rw [hnorm]
        exact div_le_self (norm_nonneg _) hn_ge
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsum_g := hasSum_sq_fourierCoeffOn h2pi (memLp_of_continuous_Ioc hg_cont)
  have hsum_g' := hasSum_sq_fourierCoeffOn h2pi (memLp_of_continuous_Ioc hg'_cont)
  have hle_sum : ((2 * Real.pi - 0)⁻¹ • ∫ x in (0 : ℝ)..2 * Real.pi, ‖g x‖ ^ 2) ≤
      ((2 * Real.pi - 0)⁻¹ • ∫ x in (0 : ℝ)..2 * Real.pi, ‖g' x‖ ^ 2) :=
    hasSum_le hcoeff_le hsum_g hsum_g'
  simp only [sub_zero, smul_eq_mul] at hle_sum
  have hinv_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr h2pi
  have hle_int : (∫ x in (0 : ℝ)..2 * Real.pi, ‖g x‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..2 * Real.pi, ‖g' x‖ ^ 2 :=
    le_of_mul_le_mul_left hle_sum hinv_pos
  have hnorm_g : ∀ x : ℝ, ‖g x‖ ^ 2 = (f x) ^ 2 := fun x => by
    simp [g, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_g' : ∀ x : ℝ, ‖g' x‖ ^ 2 = (deriv f x) ^ 2 := fun x => by
    simp [g', Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [hnorm_g, hnorm_g'] using hle_int

end OMA.P_aist_ovals_problem_benguria_loss_R1_H1

theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R1.H1 := by
  intro m Ψ hΨ hΨper hΨmean
  have hΨdiff : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  let proj : Fin m → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj
  have hcoord_cont : ∀ i : Fin m,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => Ψ s i) :=
    fun i => (proj i).contDiff.comp hΨ
  have hcoord_deriv : ∀ (i : Fin m) (s : ℝ),
      deriv (fun t => Ψ t i) s = deriv Ψ s i := fun i s =>
    ((proj i).hasFDerivAt.comp_hasDerivAt s (hΨdiff s).hasDerivAt).deriv
  have hcoord_per : ∀ i : Fin m, Function.Periodic (fun s => Ψ s i) (2 * Real.pi) :=
    fun i s => congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) (hΨper s)
  have hcoord_mean : ∀ i : Fin m, (∫ s in (0 : ℝ)..2 * Real.pi, Ψ s i) = 0 := fun i => by
    have hcomm := (proj i).intervalIntegral_comp_comm (μ := volume)
      (hΨ.continuous.intervalIntegrable 0 (2 * Real.pi))
    simpa [proj, hΨmean] using hcomm
  have hlhs : (∫ s in (0 : ℝ)..2 * Real.pi, ‖Ψ s‖ ^ 2) =
      ∑ i : Fin m, ∫ s in (0 : ℝ)..2 * Real.pi, (Ψ s i) ^ 2 := by
    have hpt : ∀ s : ℝ, ‖Ψ s‖ ^ 2 = ∑ i : Fin m, (Ψ s i) ^ 2 := fun s => by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hpt]
    exact intervalIntegral.integral_finsetSum fun i _ =>
      ((hcoord_cont i).continuous.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hrhs : (∫ s in (0 : ℝ)..2 * Real.pi, ‖deriv Ψ s‖ ^ 2) =
      ∑ i : Fin m, ∫ s in (0 : ℝ)..2 * Real.pi, (deriv (fun t => Ψ t i) s) ^ 2 := by
    have hpt : ∀ s : ℝ, ‖deriv Ψ s‖ ^ 2 = ∑ i : Fin m, (deriv (fun t => Ψ t i) s) ^ 2 := fun s => by
      rw [EuclideanSpace.norm_sq_eq]
      simp [hcoord_deriv, Real.norm_eq_abs, sq_abs]
    simp_rw [hpt]
    exact intervalIntegral.integral_finsetSum fun i _ =>
      (((contDiff_infty_iff_deriv.mp (hcoord_cont i)).2.continuous).pow 2).intervalIntegrable
        0 (2 * Real.pi)
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum fun i _ =>
    OMA.P_aist_ovals_problem_benguria_loss_R1_H1.wirtinger_1d
      (hcoord_cont i) (hcoord_per i) (hcoord_mean i)
