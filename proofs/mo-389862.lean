import OMAStatements.S_mo_389862

namespace OMA.S_mo_389862_proof

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open OMA.S_mo_389862 (partialFourierSum)

/-!
### Section 1: Exponential character and basic properties
-/

noncomputable def echar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

lemma norm_echar (t : ℝ) : ‖echar t‖ = 1 := by
  unfold echar
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma echar_ne_zero (t : ℝ) : echar t ≠ 0 :=
  Complex.exp_ne_zero _

lemma echar_add (s t : ℝ) : echar (s + t) = echar s * echar t := by
  unfold echar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma echar_neg (t : ℝ) : echar (-t) = (echar t)⁻¹ := by
  unfold echar
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma echar_mul_neg (t : ℝ) : echar t * echar (-t) = 1 := by
  rw [echar_neg, mul_inv_cancel₀ (echar_ne_zero t)]

lemma echar_nat_mul (k : ℕ) (t : ℝ) : echar ((k : ℝ) * t) = echar t ^ k := by
  unfold echar
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma echar_neg_nat_mul (k : ℕ) (t : ℝ) : echar (-((k : ℝ) * t)) = echar (-t) ^ k := by
  rw [← echar_nat_mul]
  congr 1
  ring

lemma continuous_echar : Continuous echar :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

lemma exp_two_pi_I_mul_int (n : ℤ) (t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * n * t) = echar ((n : ℝ) * t) := by
  unfold echar
  congr 1
  push_cast
  ring

lemma exp_neg_two_pi_I_mul_int (n : ℤ) (t : ℝ) :
    Complex.exp (-2 * Real.pi * Complex.I * n * t) = echar (-((n : ℝ) * t)) := by
  unfold echar
  congr 1
  push_cast
  ring

lemma exp_neg_two_pi_I_mul_nat (k : ℕ) (t : ℝ) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℤ) * t) = echar (-t) ^ k := by
  rw [exp_neg_two_pi_I_mul_int, Int.cast_natCast, echar_neg_nat_mul]

/-!
### Section 2: Measure helpers on [0, 1] and Markov inequality
-/

lemma volume_Icc_zero_one : volume (Icc (0 : ℝ) 1) = 1 := by
  simp [Real.volume_Icc]

lemma volume_ne_top_of_subset_Icc {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1) :
    volume s ≠ ∞ :=
  ne_top_of_le_ne_top (by simp [volume_Icc_zero_one]) (measure_mono hs)

lemma volume_toReal_mono_Icc {s t : Set ℝ} (ht : t ⊆ Icc (0 : ℝ) 1) (hst : s ⊆ t) :
    (volume s).toReal ≤ (volume t).toReal :=
  ENNReal.toReal_mono (volume_ne_top_of_subset_Icc ht) (measure_mono hst)

lemma volume_toReal_union_le_Icc {s t : Set ℝ}
    (hs : s ⊆ Icc (0 : ℝ) 1) (ht : t ⊆ Icc (0 : ℝ) 1) :
    (volume (s ∪ t)).toReal ≤ (volume s).toReal + (volume t).toReal := by
  have hs_ne := volume_ne_top_of_subset_Icc hs
  have ht_ne := volume_ne_top_of_subset_Icc ht
  calc
    (volume (s ∪ t)).toReal ≤ (volume s + volume t).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs_ne, ht_ne⟩) (measure_union_le s t)
    _ = (volume s).toReal + (volume t).toReal := ENNReal.toReal_add hs_ne ht_ne

lemma markov_Icc_le {φ : ℝ → ℝ} (hφ_nn : ∀ t, 0 ≤ φ t)
    (hφ_int : IntegrableOn φ (Icc (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    (volume {θ ∈ Icc (0 : ℝ) 1 | ε ≤ φ θ}).toReal ≤
      (∫ θ in Icc (0 : ℝ) 1, φ θ) / ε := by
  have hM := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (ae_of_all _ hφ_nn) hφ_int ε
  have hset : (volume.restrict (Icc (0 : ℝ) 1)) {θ | ε ≤ φ θ} =
      volume {θ ∈ Icc (0 : ℝ) 1 | ε ≤ φ θ} := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    congr 1
    ext θ
    simp [and_comm]
  rw [measureReal_def, hset] at hM
  exact (le_div_iff₀ hε).mpr (by linarith)

/-!
### Section 3: Fourier coefficient helpers
-/

lemma norm_fourierCoeff_le (f : ℝ → ℂ) (n : ℤ) :
    ‖OMA.S_mo_389862.fourierCoeff f n‖ ≤ ∫ t in Icc (0 : ℝ) 1, ‖f t‖ := by
  unfold OMA.S_mo_389862.fourierCoeff
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [norm_mul, exp_neg_two_pi_I_mul_int, norm_echar, mul_one]

lemma integrableOn_mul_echar {f : ℝ → ℂ} (hf : IntegrableOn f (Icc (0 : ℝ) 1)) (c : ℝ) :
    IntegrableOn (fun t => f t * echar (c * t)) (Icc (0 : ℝ) 1) := by
  have hcont : Continuous (fun t : ℝ => echar (c * t)) :=
    continuous_echar.comp (continuous_const.mul continuous_id)
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (ae_of_all _ fun t => le_of_eq ?_)
  rw [norm_mul, norm_echar, mul_one]

lemma integrableOn_echar_mul {f : ℝ → ℂ} (hf : IntegrableOn f (Icc (0 : ℝ) 1)) (c : ℝ) :
    IntegrableOn (fun t => echar (c * t) * f t) (Icc (0 : ℝ) 1) := by
  simpa only [mul_comm] using integrableOn_mul_echar hf c

lemma integrableOn_fourier_integrand {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc (0 : ℝ) 1)) (n : ℤ) :
    IntegrableOn (fun t => f t * Complex.exp (-2 * Real.pi * Complex.I * n * t))
      (Icc (0 : ℝ) 1) := by
  have h := integrableOn_mul_echar hf (-(n : ℝ))
  refine h.congr (ae_of_all _ fun t => ?_)
  dsimp only
  rw [exp_neg_two_pi_I_mul_int]
  congr 2
  ring

lemma fourierCoeff_add {f₁ f₂ : ℝ → ℂ}
    (h₁ : IntegrableOn f₁ (Icc (0 : ℝ) 1)) (h₂ : IntegrableOn f₂ (Icc (0 : ℝ) 1)) (n : ℤ) :
    OMA.S_mo_389862.fourierCoeff (fun t => f₁ t + f₂ t) n =
      OMA.S_mo_389862.fourierCoeff f₁ n + OMA.S_mo_389862.fourierCoeff f₂ n := by
  unfold OMA.S_mo_389862.fourierCoeff
  have heq : (fun t => (f₁ t + f₂ t) * Complex.exp (-2 * Real.pi * Complex.I * n * t)) =
      fun t => f₁ t * Complex.exp (-2 * Real.pi * Complex.I * n * t) +
               f₂ t * Complex.exp (-2 * Real.pi * Complex.I * n * t) := by
    ext t
    ring
  rw [heq, integral_add (integrableOn_fourier_integrand h₁ n) (integrableOn_fourier_integrand h₂ n)]

lemma fourierCoeff_sub {f₁ f₂ : ℝ → ℂ}
    (h₁ : IntegrableOn f₁ (Icc (0 : ℝ) 1)) (h₂ : IntegrableOn f₂ (Icc (0 : ℝ) 1)) (n : ℤ) :
    OMA.S_mo_389862.fourierCoeff (fun t => f₁ t - f₂ t) n =
      OMA.S_mo_389862.fourierCoeff f₁ n - OMA.S_mo_389862.fourierCoeff f₂ n := by
  unfold OMA.S_mo_389862.fourierCoeff
  have heq : (fun t => (f₁ t - f₂ t) * Complex.exp (-2 * Real.pi * Complex.I * n * t)) =
      fun t => f₁ t * Complex.exp (-2 * Real.pi * Complex.I * n * t) -
               f₂ t * Complex.exp (-2 * Real.pi * Complex.I * n * t) := by
    ext t
    ring
  rw [heq, integral_sub (integrableOn_fourier_integrand h₁ n) (integrableOn_fourier_integrand h₂ n)]

lemma fourierCoeff_const_mul (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    OMA.S_mo_389862.fourierCoeff (fun t => c * f t) n = c * OMA.S_mo_389862.fourierCoeff f n := by
  unfold OMA.S_mo_389862.fourierCoeff
  have heq : (fun t => (c * f t) * Complex.exp (-2 * Real.pi * Complex.I * n * t)) =
      fun t => c * (f t * Complex.exp (-2 * Real.pi * Complex.I * n * t)) := by
    ext t
    ring
  rw [heq, integral_const_mul]

/-!
### Section 4: Herglotz integral, power series, and weak-type bound for nonnegative functions
-/

noncomputable def herglotz (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Icc (0 : ℝ) 1, ((echar t + z) / (echar t - z)) * (h t : ℂ)

noncomputable def herglotzCoeff (h : ℝ → ℝ) : ℕ → ℂ
  | 0 => OMA.S_mo_389862.fourierCoeff (fun t => (h t : ℂ)) 0
  | n + 1 => 2 * OMA.S_mo_389862.fourierCoeff (fun t => (h t : ℂ)) ((n + 1 : ℕ) : ℤ)

noncomputable def herglotzSeries (h : ℝ → ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (herglotzCoeff h n)

noncomputable def geomCoeffTerm (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => 2 * w ^ (n + 1)

lemma one_sub_norm_le_norm_echar_sub {z : ℂ} (t : ℝ) :
    1 - ‖z‖ ≤ ‖echar t - z‖ := by
  have h := norm_add_le (echar t - z) z
  rw [sub_add_cancel, norm_echar] at h
  linarith

lemma echar_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : echar t - z ≠ 0 := by
  intro h0
  have h := one_sub_norm_le_norm_echar_sub (z := z) t
  rw [h0, norm_zero] at h
  linarith

lemma norm_herglotz_kernel_le {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    ‖(echar t + z) / (echar t - z)‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
  rw [norm_div]
  have h1 : ‖echar t + z‖ ≤ 1 + ‖z‖ := by
    calc
      ‖echar t + z‖ ≤ ‖echar t‖ + ‖z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by rw [norm_echar]
  have h2 : 1 - ‖z‖ ≤ ‖echar t - z‖ := one_sub_norm_le_norm_echar_sub t
  have hpos1 : 0 < ‖echar t - z‖ := norm_pos_iff.mpr (echar_sub_ne_zero hz t)
  have hpos2 : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  rw [div_le_div_iff₀ hpos1 hpos2]
  nlinarith [norm_nonneg (echar t + z), norm_nonneg z]

lemma herglotz_kernel_re_nonneg {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    0 ≤ ((echar t + z) / (echar t - z)).re := by
  rw [Complex.div_re, ← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have h1 : Complex.normSq (echar t) = 1 := by
    rw [← Complex.norm_mul_self_eq_normSq, norm_echar, mul_one]
  have h2 : Complex.normSq z ≤ 1 := by
    rw [← Complex.norm_mul_self_eq_normSq]
    nlinarith [norm_nonneg z]
  have hnum : (echar t + z).re * (echar t - z).re + (echar t + z).im * (echar t - z).im =
      Complex.normSq (echar t) - Complex.normSq z := by
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.normSq_apply]
    ring
  rw [hnum, h1]
  linarith

lemma integrableOn_herglotz_integrand {h : ℝ → ℝ} (hh_int : IntegrableOn h (Icc (0 : ℝ) 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    IntegrableOn (fun t => ((echar t + z) / (echar t - z)) * (h t : ℂ)) (Icc (0 : ℝ) 1) := by
  have hk_cont : Continuous (fun t : ℝ => (echar t + z) / (echar t - z)) :=
    (continuous_echar.add continuous_const).div (continuous_echar.sub continuous_const)
      (echar_sub_ne_zero hz)
  have hmeas : AEStronglyMeasurable
      (fun t => ((echar t + z) / (echar t - z)) * (h t : ℂ))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    hk_cont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_int.aestronglyMeasurable)
  refine (hh_int.norm.const_mul ((1 + ‖z‖) / (1 - ‖z‖))).mono' hmeas (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_herglotz_kernel_le hz t) (norm_nonneg _)

lemma herglotz_re_nonneg {h : ℝ → ℝ} (hh_int : IntegrableOn h (Icc (0 : ℝ) 1))
    (hh_nn : ∀ t, 0 ≤ h t) {z : ℂ} (hz : ‖z‖ < 1) :
    0 ≤ (herglotz h z).re := by
  unfold herglotz
  have hcomm := Complex.reCLM.integral_comp_comm (integrableOn_herglotz_integrand hh_int hz)
  change ∫ t in Icc (0 : ℝ) 1, (((echar t + z) / (echar t - z)) * (h t : ℂ)).re =
      (∫ t in Icc (0 : ℝ) 1, ((echar t + z) / (echar t - z)) * (h t : ℂ)).re at hcomm
  rw [← hcomm]
  refine integral_nonneg fun t => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (herglotz_kernel_re_nonneg hz t) (hh_nn t)

lemma herglotz_zero (h : ℝ → ℝ) :
    herglotz h 0 = ((∫ t in Icc (0 : ℝ) 1, h t : ℝ) : ℂ) := by
  unfold herglotz
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [add_zero, sub_zero, div_self (echar_ne_zero t), one_mul]

lemma hasSum_geomCoeffTerm {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (geomCoeffTerm w) ((1 + w) / (1 - w)) := by
  have h1 : HasSum (fun n : ℕ => 2 * w ^ n) (2 * (1 - w)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hw).mul_left 2
  have h2 : HasSum (fun n : ℕ => if n = 0 then (-1 : ℂ) else 0) (-1) :=
    hasSum_ite_eq 0 (-1 : ℂ)
  have hsum := h1.add h2
  have hfun : (fun n : ℕ => 2 * w ^ n + if n = 0 then (-1 : ℂ) else 0) = geomCoeffTerm w := by
    ext n
    cases n with
    | zero =>
      rw [if_pos rfl]
      simp only [geomCoeffTerm, pow_zero, mul_one]
      ring
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)]
      simp only [geomCoeffTerm, add_zero]
  have hval : 2 * (1 - w)⁻¹ + (-1 : ℂ) = (1 + w) / (1 - w) := by
    have hne : (1 : ℂ) - w ≠ 0 := by
      intro h0
      have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
      rw [hw1, norm_one] at hw
      exact lt_irrefl 1 hw
    field_simp [hne]
    ring
  rw [hfun, hval] at hsum
  exact hsum

lemma herglotz_kernel_eq_one_add_div {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    (echar t + z) / (echar t - z) = (1 + z * echar (-t)) / (1 - z * echar (-t)) := by
  have h1 : echar t - z ≠ 0 := echar_sub_ne_zero hz t
  have h2 : (1 : ℂ) - z * echar (-t) ≠ 0 := by
    intro h0
    have heq : z * echar (-t) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖z * echar (-t)‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, norm_echar, mul_one] at hnorm
    linarith
  rw [div_eq_div_iff h1 h2]
  have he := echar_mul_neg t
  calc
    (echar t + z) * (1 - z * echar (-t)) =
        echar t - z * (echar t * echar (-t)) + z - z ^ 2 * echar (-t) := by ring
    _ = echar t - z ^ 2 * echar (-t) := by rw [he]; ring
    _ = (1 + z * echar (-t)) * (echar t - z) := by
      have htmp : (1 + z * echar (-t)) * (echar t - z) =
          echar t + z * (echar t * echar (-t)) - z - z ^ 2 * echar (-t) := by ring
      rw [htmp, he]
      ring

lemma hasSum_herglotz {h : ℝ → ℝ} (hh_int : IntegrableOn h (Icc (0 : ℝ) 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => herglotzCoeff h n * z ^ n) (herglotz h z) := by
  let F : ℕ → ℝ → ℂ := fun n t => geomCoeffTerm (z * echar (-t)) n * (h t : ℂ)
  have hF_norm : ∀ n t, ‖F n t‖ ≤ 2 * ‖z‖ ^ n * ‖h t‖ := by
    intro n t
    cases n with
    | zero =>
      simp only [F, geomCoeffTerm, one_mul, pow_zero, mul_one, Complex.norm_real]
      linarith [norm_nonneg (h t)]
    | succ n =>
      simp only [F, geomCoeffTerm, norm_mul, Complex.norm_two, norm_pow, norm_echar,
        mul_one, Complex.norm_real]
      exact le_rfl
  have hF_int : ∀ n, IntegrableOn (F n) (Icc (0 : ℝ) 1) := by
    intro n
    have hg_cont : Continuous (fun t : ℝ => geomCoeffTerm (z * echar (-t)) n) := by
      cases n with
      | zero => exact continuous_const
      | succ n =>
        exact continuous_const.mul
          ((continuous_const.mul (continuous_echar.comp continuous_neg)).pow (n + 1))
    have hmeas : AEStronglyMeasurable (F n) (volume.restrict (Icc (0 : ℝ) 1)) :=
      hg_cont.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_int.aestronglyMeasurable)
    exact (hh_int.norm.const_mul (2 * ‖z‖ ^ n)).mono' hmeas (ae_of_all _ (hF_norm n))
  have hF_sum : Summable (fun n : ℕ => ∫ t in Icc (0 : ℝ) 1, ‖F n t‖) := by
    have hgeom : Summable (fun n : ℕ => (2 * ∫ t in Icc (0 : ℝ) 1, ‖h t‖) * ‖z‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _)
      (fun n => ?_) hgeom
    calc
      ∫ t in Icc (0 : ℝ) 1, ‖F n t‖
          ≤ ∫ t in Icc (0 : ℝ) 1, (2 * ‖z‖ ^ n) * ‖h t‖ :=
            integral_mono (hF_int n).norm (hh_int.norm.const_mul _) (hF_norm n)
      _ = (2 * ‖z‖ ^ n) * ∫ t in Icc (0 : ℝ) 1, ‖h t‖ := integral_const_mul _ _
      _ = (2 * ∫ t in Icc (0 : ℝ) 1, ‖h t‖) * ‖z‖ ^ n := by ring
  have hcomm := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_eq : ∀ t : ℝ, ∑' n : ℕ, F n t = ((echar t + z) / (echar t - z)) * (h t : ℂ) := by
    intro t
    have hw : ‖z * echar (-t)‖ < 1 := by
      rw [norm_mul, norm_echar, mul_one]
      exact hz
    have hpt : HasSum (fun n : ℕ => F n t)
        (((1 + z * echar (-t)) / (1 - z * echar (-t))) * (h t : ℂ)) :=
      (hasSum_geomCoeffTerm hw).mul_right (h t : ℂ)
    rw [hpt.tsum_eq, ← herglotz_kernel_eq_one_add_div hz t]
  have hint_eq : ∀ n : ℕ, (∫ t in Icc (0 : ℝ) 1, F n t) = herglotzCoeff h n * z ^ n := by
    intro n
    cases n with
    | zero =>
      simp only [F, geomCoeffTerm, one_mul, herglotzCoeff, pow_zero, mul_one,
        OMA.S_mo_389862.fourierCoeff]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp
    | succ n =>
      have hterm : (fun t => F (n + 1) t) =
          fun t => (2 * z ^ (n + 1)) *
            ((h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℤ) * t)) := by
        ext t
        simp only [F, geomCoeffTerm, mul_pow, exp_neg_two_pi_I_mul_nat]
        ring
      rw [hterm, integral_const_mul]
      simp only [herglotzCoeff, OMA.S_mo_389862.fourierCoeff]
      ring
  have hcomm' : HasSum (fun n : ℕ => herglotzCoeff h n * z ^ n)
      (∫ t in Icc (0 : ℝ) 1, ∑' n : ℕ, F n t) :=
    hcomm.congr_fun fun n => (hint_eq n).symm
  have hgoal : (∫ t in Icc (0 : ℝ) 1, ∑' n : ℕ, F n t) = herglotz h z := by
    unfold herglotz
    exact integral_congr_ae (ae_of_all _ htsum_eq)
  rwa [hgoal] at hcomm'

lemma hasFPowerSeriesOnBall_herglotz {h : ℝ → ℝ} (hh_int : IntegrableOn h (Icc (0 : ℝ) 1)) :
    HasFPowerSeriesOnBall (herglotz h) (herglotzSeries h) 0 1 where
  r_le := by
    have hM : ∀ n : ℕ, ‖herglotzSeries h n‖ * ((1 : ℝ≥0) : ℝ) ^ n ≤
        2 * ∫ t in Icc (0 : ℝ) 1, ‖h t‖ := by
      intro n
      have hnorm : ‖herglotzSeries h n‖ = ‖herglotzCoeff h n‖ := by
        simp [herglotzSeries]
      rw [hnorm, NNReal.coe_one, one_pow, mul_one]
      have hI_eq : ∫ t in Icc (0 : ℝ) 1, ‖(h t : ℂ)‖ = ∫ t in Icc (0 : ℝ) 1, ‖h t‖ :=
        integral_congr_ae (ae_of_all _ fun t => Complex.norm_real (h t))
      have hI_nn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖h t‖ :=
        integral_nonneg fun t => norm_nonneg _
      cases n with
      | zero =>
        simp only [herglotzCoeff]
        have hle := norm_fourierCoeff_le (fun t => (h t : ℂ)) 0
        rw [hI_eq] at hle
        linarith
      | succ n =>
        simp only [herglotzCoeff, norm_mul, Complex.norm_two]
        have hle := norm_fourierCoeff_le (fun t => (h t : ℂ)) ((n + 1 : ℕ) : ℤ)
        rw [hI_eq] at hle
        linarith
    simpa using (herglotzSeries h).le_radius_of_bound (2 * ∫ t in Icc (0 : ℝ) 1, ‖h t‖) hM
  r_pos := zero_lt_one
  hasSum := by
    intro y hy
    rw [zero_add]
    have hy' : ‖y‖ < 1 := by
      rwa [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] at hy
    refine (hasSum_herglotz hh_int hy').congr_fun fun n => ?_
    simp only [herglotzSeries, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

lemma differentiableOn_herglotz {h : ℝ → ℝ} (hh_int : IntegrableOn h (Icc (0 : ℝ) 1)) :
    DifferentiableOn ℂ (herglotz h) (Metric.ball 0 1) := by
  have hd := (hasFPowerSeriesOnBall_herglotz hh_int).differentiableOn
  refine hd.mono fun z hz => ?_
  rw [mem_ball_zero_iff] at hz
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
  exact hz

lemma circleMap_zero_two_pi_mul (r θ : ℝ) :
    circleMap 0 r (2 * Real.pi * θ) = (r : ℂ) * echar θ := by
  unfold circleMap echar
  rw [zero_add]
  congr 2
  push_cast
  ring

lemma integral_Icc_eq_zero_value_of_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ θ in Icc (0 : ℝ) 1, F ((r : ℂ) * echar θ) = F 0 := by
  have hsub : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, abs_of_pos hr0] at hz
    rw [Metric.mem_ball]
    exact hz.trans_lt hr1
  have hdc : DiffContOnCl ℂ F (Metric.ball 0 |r|) := hF.diffContOnCl_ball hsub
  have havg : Real.circleAverage F 0 r = F 0 := hdc.circleAverage
  rw [← havg, Real.circleAverage_def]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hfun : (fun θ : ℝ => F ((r : ℂ) * echar θ)) =
      fun θ : ℝ => F (circleMap 0 r (2 * Real.pi * θ)) := by
    ext θ
    rw [circleMap_zero_two_pi_mul]
  rw [hfun]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left (fun u => F (circleMap 0 r u)) h2pi]
  simp only [mul_zero, mul_one]

lemma continuous_comp_mul_echar_of_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ => F ((r : ℂ) * echar θ)) := by
  refine hF.continuousOn.comp_continuous (continuous_const.mul continuous_echar) fun θ => ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, norm_echar, mul_one]
  exact hr1

lemma integral_re_Icc_eq_re_zero_of_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ θ in Icc (0 : ℝ) 1, (F ((r : ℂ) * echar θ)).re = (F 0).re := by
  have hint : IntegrableOn (fun θ : ℝ => F ((r : ℂ) * echar θ)) (Icc (0 : ℝ) 1) :=
    (continuous_comp_mul_echar_of_differentiableOn hF hr0 hr1).continuousOn.integrableOn_Icc
  have hcomm := Complex.reCLM.integral_comp_comm hint
  change ∫ θ in Icc (0 : ℝ) 1, (F ((r : ℂ) * echar θ)).re =
      (∫ θ in Icc (0 : ℝ) 1, F ((r : ℂ) * echar θ)).re at hcomm
  rw [hcomm, integral_Icc_eq_zero_value_of_differentiableOn hF hr0 hr1]

lemma re_div_add_ofReal_nonneg {w : ℂ} (hw : 0 ≤ w.re) {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ (w / (w + (μ : ℂ))).re := by
  rw [Complex.div_re, ← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  nlinarith

lemma half_le_re_div_add_ofReal {w : ℂ} (hw : 0 ≤ w.re) {μ : ℝ} (hμ : 0 < μ)
    (hnorm : μ < ‖w‖) :
    (1 : ℝ) / 2 ≤ (w / (w + (μ : ℂ))).re := by
  rw [Complex.div_re, ← add_div]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero,
    Complex.normSq_apply]
  have hden : 0 < (w.re + μ) * (w.re + μ) + w.im * w.im := by nlinarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
  have hsq : μ * μ < w.re * w.re + w.im * w.im := by
    have hnsq := Complex.norm_mul_self_eq_normSq w
    rw [Complex.normSq_apply] at hnsq
    nlinarith [norm_nonneg w]
  have halg : (w.re * (w.re + μ) + w.im * w.im) * 2 -
      1 * ((w.re + μ) * (w.re + μ) + w.im * w.im) =
      w.re * w.re + w.im * w.im - μ * μ := by
    ring
  linarith

lemma weak_type_herglotz {h : ℝ → ℝ} (hh_int : IntegrableOn h (Icc (0 : ℝ) 1))
    (hh_nn : ∀ t, 0 ≤ h t) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {μ : ℝ} (hμ : 0 < μ) :
    (volume {θ ∈ Icc (0 : ℝ) 1 | μ < ‖herglotz h ((r : ℂ) * echar θ)‖}).toReal ≤
      (2 / μ) * ∫ t in Icc (0 : ℝ) 1, h t := by
  let G : ℂ → ℂ := fun z => herglotz h z / (herglotz h z + (μ : ℂ))
  have hH_diff := differentiableOn_herglotz hh_int
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, herglotz h z + (μ : ℂ) ≠ 0 := by
    intro z hz h0
    rw [mem_ball_zero_iff] at hz
    have hre_nn : 0 ≤ (herglotz h z).re := herglotz_re_nonneg hh_int hh_nn hz
    have hre0 : (herglotz h z + (μ : ℂ)).re = 0 := by rw [h0]; simp
    simp only [Complex.add_re, Complex.ofReal_re] at hre0
    linarith
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    hH_diff.fun_div (hH_diff.add_const (μ : ℂ)) hden_ne
  have hG_int_re : ∫ θ in Icc (0 : ℝ) 1, (G ((r : ℂ) * echar θ)).re = (G 0).re :=
    integral_re_Icc_eq_re_zero_of_differentiableOn hG_diff hr0 hr1
  have hG_re_int : IntegrableOn (fun θ : ℝ => (G ((r : ℂ) * echar θ)).re) (Icc (0 : ℝ) 1) :=
    (Complex.continuous_re.comp
      (continuous_comp_mul_echar_of_differentiableOn hG_diff hr0 hr1)).continuousOn.integrableOn_Icc
  have hG_re_nn : ∀ θ : ℝ, 0 ≤ (G ((r : ℂ) * echar θ)).re := by
    intro θ
    have hz : ‖(r : ℂ) * echar θ‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg hr0.le, norm_echar, mul_one]
      exact hr1
    exact re_div_add_ofReal_nonneg (herglotz_re_nonneg hh_int hh_nn hz) hμ
  have hsub : {θ ∈ Icc (0 : ℝ) 1 | μ < ‖herglotz h ((r : ℂ) * echar θ)‖} ⊆
      {θ ∈ Icc (0 : ℝ) 1 | (1 : ℝ) / 2 ≤ (G ((r : ℂ) * echar θ)).re} := by
    intro θ hθ
    refine ⟨hθ.1, ?_⟩
    have hz : ‖(r : ℂ) * echar θ‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg hr0.le, norm_echar, mul_one]
      exact hr1
    exact half_le_re_div_add_ofReal (herglotz_re_nonneg hh_int hh_nn hz) hμ hθ.2
  have hI_nn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, h t := integral_nonneg hh_nn
  have hG0_re : (G 0).re = (∫ t in Icc (0 : ℝ) 1, h t) / ((∫ t in Icc (0 : ℝ) 1, h t) + μ) := by
    simp only [G, herglotz_zero]
    rw [← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
  have hG0_le : (G 0).re ≤ (∫ t in Icc (0 : ℝ) 1, h t) / μ := by
    rw [hG0_re, div_le_div_iff₀ (by linarith) hμ]
    nlinarith
  calc
    (volume {θ ∈ Icc (0 : ℝ) 1 | μ < ‖herglotz h ((r : ℂ) * echar θ)‖}).toReal
        ≤ (volume {θ ∈ Icc (0 : ℝ) 1 | (1 : ℝ) / 2 ≤ (G ((r : ℂ) * echar θ)).re}).toReal :=
          volume_toReal_mono_Icc (fun _ h => h.1) hsub
    _ ≤ (∫ θ in Icc (0 : ℝ) 1, (G ((r : ℂ) * echar θ)).re) / ((1 : ℝ) / 2) :=
          markov_Icc_le hG_re_nn hG_re_int (by norm_num)
    _ = (G 0).re / ((1 : ℝ) / 2) := by rw [hG_int_re]
    _ ≤ ((∫ t in Icc (0 : ℝ) 1, h t) / μ) / ((1 : ℝ) / 2) :=
          div_le_div_of_nonneg_right hG0_le (by norm_num)
    _ = (2 / μ) * ∫ t in Icc (0 : ℝ) 1, h t := by ring

/-!
### Section 5: Abel-regularized Riesz projection `abelProj`
-/

noncomputable def abelProj (r : ℝ) (g : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ∑' k : ℕ, (r : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff g k * echar ((k : ℝ) * θ)

lemma summable_abelProj_term (g : ℝ → ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    Summable (fun k : ℕ => (r : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff g k * echar ((k : ℝ) * θ)) := by
  have hgeom : Summable (fun k : ℕ => (∫ t in Icc (0 : ℝ) 1, ‖g t‖) * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine Summable.of_norm_bounded hgeom fun k => ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hr0, norm_echar, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_le g k) (pow_nonneg hr0 k)

lemma two_mul_abelProj_eq_herglotz_add {h : ℝ → ℝ} (hh_int : IntegrableOn h (Icc (0 : ℝ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    2 * abelProj r (fun t => (h t : ℂ)) θ =
      herglotz h ((r : ℂ) * echar θ) + ((∫ t in Icc (0 : ℝ) 1, h t : ℝ) : ℂ) := by
  let z : ℂ := (r : ℂ) * echar θ
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr0.le, norm_echar, mul_one]
    exact hr1
  have hz_pow : ∀ k : ℕ, z ^ k = (r : ℂ) ^ k * echar ((k : ℝ) * θ) := by
    intro k
    simp only [z, mul_pow, echar_nat_mul]
  have hI0 : OMA.S_mo_389862.fourierCoeff (fun t => (h t : ℂ)) 0 =
      ((∫ t in Icc (0 : ℝ) 1, h t : ℝ) : ℂ) := by
    unfold OMA.S_mo_389862.fourierCoeff
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp
  have h1 : HasSum (fun k : ℕ => 2 * ((r : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff (fun t => (h t : ℂ)) k *
      echar ((k : ℝ) * θ))) (2 * abelProj r (fun t => (h t : ℂ)) θ) :=
    (summable_abelProj_term (fun t => (h t : ℂ)) hr0.le hr1 θ).hasSum.mul_left 2
  have h2 : HasSum (fun k : ℕ => herglotzCoeff h k * z ^ k +
      if k = 0 then ((∫ t in Icc (0 : ℝ) 1, h t : ℝ) : ℂ) else 0)
      (herglotz h z + ((∫ t in Icc (0 : ℝ) 1, h t : ℝ) : ℂ)) :=
    (hasSum_herglotz hh_int hz).add (hasSum_ite_eq 0 ((∫ t in Icc (0 : ℝ) 1, h t : ℝ) : ℂ))
  have hfun : (fun k : ℕ => 2 * ((r : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff (fun t => (h t : ℂ)) k *
      echar ((k : ℝ) * θ))) =
      fun k : ℕ => herglotzCoeff h k * z ^ k +
        if k = 0 then ((∫ t in Icc (0 : ℝ) 1, h t : ℝ) : ℂ) else 0 := by
    ext k
    cases k with
    | zero =>
      rw [if_pos rfl]
      simp only [herglotzCoeff, pow_zero, one_mul, Nat.cast_zero, zero_mul, echar,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hI0]
      ring
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k), add_zero, hz_pow]
      simp only [herglotzCoeff]
      ring
  rw [hfun] at h1
  exact h1.unique h2

lemma weak_type_abelProj_nonneg {h : ℝ → ℝ} (hh_int : IntegrableOn h (Icc (0 : ℝ) 1))
    (hh_nn : ∀ t, 0 ≤ h t) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {lam : ℝ} (hlam : 0 < lam) :
    (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelProj r (fun t => (h t : ℂ)) θ‖}).toReal ≤
      (2 / lam) * ∫ t in Icc (0 : ℝ) 1, h t := by
  set I_h : ℝ := ∫ t in Icc (0 : ℝ) 1, h t
  have hI_nn : 0 ≤ I_h := integral_nonneg hh_nn
  rcases le_or_gt I_h lam with hle | hgt
  · have hsub : {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelProj r (fun t => (h t : ℂ)) θ‖} ⊆
        {θ ∈ Icc (0 : ℝ) 1 | lam < ‖herglotz h ((r : ℂ) * echar θ)‖} := by
      intro θ hθ
      refine ⟨hθ.1, ?_⟩
      have h2 := two_mul_abelProj_eq_herglotz_add hh_int hr0 hr1 θ
      have hnorm : 2 * ‖abelProj r (fun t => (h t : ℂ)) θ‖ ≤
          ‖herglotz h ((r : ℂ) * echar θ)‖ + I_h := by
        calc
          2 * ‖abelProj r (fun t => (h t : ℂ)) θ‖
              = ‖2 * abelProj r (fun t => (h t : ℂ)) θ‖ := by rw [norm_mul, Complex.norm_two]
          _ = ‖herglotz h ((r : ℂ) * echar θ) + (I_h : ℂ)‖ := by rw [h2]
          _ ≤ ‖herglotz h ((r : ℂ) * echar θ)‖ + ‖(I_h : ℂ)‖ := norm_add_le _ _
          _ = ‖herglotz h ((r : ℂ) * echar θ)‖ + I_h := by rw [Complex.norm_of_nonneg hI_nn]
      linarith [hθ.2]
    exact (volume_toReal_mono_Icc (fun _ h => h.1) hsub).trans
      (weak_type_herglotz hh_int hh_nn hr0 hr1 hlam)
  · have hle1 : (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelProj r (fun t => (h t : ℂ)) θ‖}).toReal ≤ 1 := by
      calc
        (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelProj r (fun t => (h t : ℂ)) θ‖}).toReal
            ≤ (volume (Icc (0 : ℝ) 1)).toReal :=
              volume_toReal_mono_Icc Subset.rfl (fun _ h => h.1)
        _ = 1 := by simp [volume_Icc_zero_one]
    have h1_le : 1 ≤ (2 / lam) * I_h := by
      have : lam < 2 * I_h := by linarith
      rw [div_mul_eq_mul_div, one_le_div hlam]
      linarith
    exact hle1.trans h1_le

lemma abelProj_add {g₁ g₂ : ℝ → ℂ}
    (h₁ : IntegrableOn g₁ (Icc (0 : ℝ) 1)) (h₂ : IntegrableOn g₂ (Icc (0 : ℝ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    abelProj r (fun t => g₁ t + g₂ t) θ = abelProj r g₁ θ + abelProj r g₂ θ := by
  unfold abelProj
  rw [← (summable_abelProj_term g₁ hr0 hr1 θ).tsum_add (summable_abelProj_term g₂ hr0 hr1 θ)]
  refine tsum_congr fun k => ?_
  rw [fourierCoeff_add h₁ h₂]
  ring

lemma abelProj_sub {g₁ g₂ : ℝ → ℂ}
    (h₁ : IntegrableOn g₁ (Icc (0 : ℝ) 1)) (h₂ : IntegrableOn g₂ (Icc (0 : ℝ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    abelProj r (fun t => g₁ t - g₂ t) θ = abelProj r g₁ θ - abelProj r g₂ θ := by
  unfold abelProj
  rw [← (summable_abelProj_term g₁ hr0 hr1 θ).tsum_sub (summable_abelProj_term g₂ hr0 hr1 θ)]
  refine tsum_congr fun k => ?_
  rw [fourierCoeff_sub h₁ h₂]
  ring

lemma abelProj_const_mul (c : ℂ) (g : ℝ → ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    abelProj r (fun t => c * g t) θ = c * abelProj r g θ := by
  unfold abelProj
  rw [← (summable_abelProj_term g hr0 hr1 θ).tsum_mul_left c]
  refine tsum_congr fun k => ?_
  rw [fourierCoeff_const_mul]
  ring

lemma weak_type_abelProj {g : ℝ → ℂ} (hg : IntegrableOn g (Icc (0 : ℝ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {lam : ℝ} (hlam : 0 < lam) :
    (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelProj r g θ‖}).toReal ≤
      (32 / lam) * ∫ t in Icc (0 : ℝ) 1, ‖g t‖ := by
  let g₁ : ℝ → ℝ := fun t => max (g t).re 0
  let g₂ : ℝ → ℝ := fun t => max (-(g t).re) 0
  let g₃ : ℝ → ℝ := fun t => max (g t).im 0
  let g₄ : ℝ → ℝ := fun t => max (-(g t).im) 0
  have hg_re : IntegrableOn (fun t => (g t).re) (Icc (0 : ℝ) 1) :=
    Complex.reCLM.integrable_comp hg
  have hg_im : IntegrableOn (fun t => (g t).im) (Icc (0 : ℝ) 1) :=
    Complex.imCLM.integrable_comp hg
  have hmax_int : ∀ {φ : ℝ → ℝ}, IntegrableOn φ (Icc (0 : ℝ) 1) →
      IntegrableOn (fun t => max (φ t) 0) (Icc (0 : ℝ) 1) := by
    intro φ hφ
    exact hφ.real_toNNReal.congr (ae_of_all _ fun t => Real.coe_toNNReal' (φ t))
  have hg₁_int : IntegrableOn g₁ (Icc (0 : ℝ) 1) := hmax_int hg_re
  have hg₂_int : IntegrableOn g₂ (Icc (0 : ℝ) 1) := hmax_int hg_re.neg
  have hg₃_int : IntegrableOn g₃ (Icc (0 : ℝ) 1) := hmax_int hg_im
  have hg₄_int : IntegrableOn g₄ (Icc (0 : ℝ) 1) := hmax_int hg_im.neg
  have hg₁_nn : ∀ t, 0 ≤ g₁ t := fun t => le_max_right _ _
  have hg₂_nn : ∀ t, 0 ≤ g₂ t := fun t => le_max_right _ _
  have hg₃_nn : ∀ t, 0 ≤ g₃ t := fun t => le_max_right _ _
  have hg₄_nn : ∀ t, 0 ≤ g₄ t := fun t => le_max_right _ _
  have hg₁_le : ∀ t, g₁ t ≤ ‖g t‖ := fun t =>
    max_le ((le_abs_self _).trans (Complex.abs_re_le_norm (g t))) (norm_nonneg _)
  have hg₂_le : ∀ t, g₂ t ≤ ‖g t‖ := fun t =>
    max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm (g t))) (norm_nonneg _)
  have hg₃_le : ∀ t, g₃ t ≤ ‖g t‖ := fun t =>
    max_le ((le_abs_self _).trans (Complex.abs_im_le_norm (g t))) (norm_nonneg _)
  have hg₄_le : ∀ t, g₄ t ≤ ‖g t‖ := fun t =>
    max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm (g t))) (norm_nonneg _)
  have hg_eq : g = fun t => ((g₁ t : ℂ) - (g₂ t : ℂ)) + Complex.I * ((g₃ t : ℂ) - (g₄ t : ℂ)) := by
    ext t
    have hre : g₁ t - g₂ t = (g t).re := by
      simp only [g₁, g₂]
      rcases le_total 0 (g t).re with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have him : g₃ t - g₄ t = (g t).im := by
      simp only [g₃, g₄]
      rcases le_total 0 (g t).im with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    apply Complex.ext
    · simp [hre]
    · simp [him]
  have hg₁c : IntegrableOn (fun t => (g₁ t : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.ofRealCLM.integrable_comp hg₁_int
  have hg₂c : IntegrableOn (fun t => (g₂ t : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.ofRealCLM.integrable_comp hg₂_int
  have hg₃c : IntegrableOn (fun t => (g₃ t : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.ofRealCLM.integrable_comp hg₃_int
  have hg₄c : IntegrableOn (fun t => (g₄ t : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.ofRealCLM.integrable_comp hg₄_int
  have h12 : IntegrableOn (fun t => (g₁ t : ℂ) - (g₂ t : ℂ)) (Icc (0 : ℝ) 1) := hg₁c.sub hg₂c
  have h34 : IntegrableOn (fun t => Complex.I * ((g₃ t : ℂ) - (g₄ t : ℂ))) (Icc (0 : ℝ) 1) :=
    (hg₃c.sub hg₄c).const_mul Complex.I
  have hdecomp : ∀ θ : ℝ,
      abelProj r g θ =
        (abelProj r (fun t => (g₁ t : ℂ)) θ - abelProj r (fun t => (g₂ t : ℂ)) θ) +
        Complex.I * (abelProj r (fun t => (g₃ t : ℂ)) θ - abelProj r (fun t => (g₄ t : ℂ)) θ) := by
    intro θ
    conv_lhs => rw [hg_eq]
    rw [abelProj_add h12 h34 hr0.le hr1 θ,
      abelProj_sub hg₁c hg₂c hr0.le hr1 θ,
      abelProj_const_mul Complex.I (fun t => (g₃ t : ℂ) - (g₄ t : ℂ)) hr0.le hr1 θ,
      abelProj_sub hg₃c hg₄c hr0.le hr1 θ]
  set S₁ := {θ ∈ Icc (0 : ℝ) 1 | lam / 4 < ‖abelProj r (fun t => (g₁ t : ℂ)) θ‖}
  set S₂ := {θ ∈ Icc (0 : ℝ) 1 | lam / 4 < ‖abelProj r (fun t => (g₂ t : ℂ)) θ‖}
  set S₃ := {θ ∈ Icc (0 : ℝ) 1 | lam / 4 < ‖abelProj r (fun t => (g₃ t : ℂ)) θ‖}
  set S₄ := {θ ∈ Icc (0 : ℝ) 1 | lam / 4 < ‖abelProj r (fun t => (g₄ t : ℂ)) θ‖}
  have hsub : {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelProj r g θ‖} ⊆ (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
    intro θ hθ
    have htri : ‖abelProj r g θ‖ ≤
        ‖abelProj r (fun t => (g₁ t : ℂ)) θ‖ + ‖abelProj r (fun t => (g₂ t : ℂ)) θ‖ +
        ‖abelProj r (fun t => (g₃ t : ℂ)) θ‖ + ‖abelProj r (fun t => (g₄ t : ℂ)) θ‖ := by
      rw [hdecomp θ]
      calc
        ‖(abelProj r (fun t => (g₁ t : ℂ)) θ - abelProj r (fun t => (g₂ t : ℂ)) θ) +
            Complex.I * (abelProj r (fun t => (g₃ t : ℂ)) θ - abelProj r (fun t => (g₄ t : ℂ)) θ)‖
            ≤ ‖abelProj r (fun t => (g₁ t : ℂ)) θ - abelProj r (fun t => (g₂ t : ℂ)) θ‖ +
              ‖Complex.I * (abelProj r (fun t => (g₃ t : ℂ)) θ - abelProj r (fun t => (g₄ t : ℂ)) θ)‖ :=
              norm_add_le _ _
        _ = ‖abelProj r (fun t => (g₁ t : ℂ)) θ - abelProj r (fun t => (g₂ t : ℂ)) θ‖ +
            ‖abelProj r (fun t => (g₃ t : ℂ)) θ - abelProj r (fun t => (g₄ t : ℂ)) θ‖ := by
              rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ (‖abelProj r (fun t => (g₁ t : ℂ)) θ‖ + ‖abelProj r (fun t => (g₂ t : ℂ)) θ‖) +
            (‖abelProj r (fun t => (g₃ t : ℂ)) θ‖ + ‖abelProj r (fun t => (g₄ t : ℂ)) θ‖) :=
              add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
        _ = _ := by ring
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    have h1 : ‖abelProj r (fun t => (g₁ t : ℂ)) θ‖ ≤ lam / 4 := by
      by_contra hc; push_neg at hc; exact hnot.1.1 ⟨hθ.1, hc⟩
    have h2 : ‖abelProj r (fun t => (g₂ t : ℂ)) θ‖ ≤ lam / 4 := by
      by_contra hc; push_neg at hc; exact hnot.1.2 ⟨hθ.1, hc⟩
    have h3 : ‖abelProj r (fun t => (g₃ t : ℂ)) θ‖ ≤ lam / 4 := by
      by_contra hc; push_neg at hc; exact hnot.2.1 ⟨hθ.1, hc⟩
    have h4 : ‖abelProj r (fun t => (g₄ t : ℂ)) θ‖ ≤ lam / 4 := by
      by_contra hc; push_neg at hc; exact hnot.2.2 ⟨hθ.1, hc⟩
    linarith [hθ.2]
  set Ig : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖g t‖
  have hlam4 : 0 < lam / 4 := by linarith
  have hb₁ : (volume S₁).toReal ≤ (8 / lam) * Ig := by
    calc
      (volume S₁).toReal ≤ (2 / (lam / 4)) * ∫ t in Icc (0 : ℝ) 1, g₁ t :=
        weak_type_abelProj_nonneg hg₁_int hg₁_nn hr0 hr1 hlam4
      _ ≤ (2 / (lam / 4)) * Ig :=
        mul_le_mul_of_nonneg_left (integral_mono hg₁_int hg.norm hg₁_le) (by positivity)
      _ = (8 / lam) * Ig := by ring
  have hb₂ : (volume S₂).toReal ≤ (8 / lam) * Ig := by
    calc
      (volume S₂).toReal ≤ (2 / (lam / 4)) * ∫ t in Icc (0 : ℝ) 1, g₂ t :=
        weak_type_abelProj_nonneg hg₂_int hg₂_nn hr0 hr1 hlam4
      _ ≤ (2 / (lam / 4)) * Ig :=
        mul_le_mul_of_nonneg_left (integral_mono hg₂_int hg.norm hg₂_le) (by positivity)
      _ = (8 / lam) * Ig := by ring
  have hb₃ : (volume S₃).toReal ≤ (8 / lam) * Ig := by
    calc
      (volume S₃).toReal ≤ (2 / (lam / 4)) * ∫ t in Icc (0 : ℝ) 1, g₃ t :=
        weak_type_abelProj_nonneg hg₃_int hg₃_nn hr0 hr1 hlam4
      _ ≤ (2 / (lam / 4)) * Ig :=
        mul_le_mul_of_nonneg_left (integral_mono hg₃_int hg.norm hg₃_le) (by positivity)
      _ = (8 / lam) * Ig := by ring
  have hb₄ : (volume S₄).toReal ≤ (8 / lam) * Ig := by
    calc
      (volume S₄).toReal ≤ (2 / (lam / 4)) * ∫ t in Icc (0 : ℝ) 1, g₄ t :=
        weak_type_abelProj_nonneg hg₄_int hg₄_nn hr0 hr1 hlam4
      _ ≤ (2 / (lam / 4)) * Ig :=
        mul_le_mul_of_nonneg_left (integral_mono hg₄_int hg.norm hg₄_le) (by positivity)
      _ = (8 / lam) * Ig := by ring
  have hS12 : S₁ ∪ S₂ ⊆ Icc (0 : ℝ) 1 := union_subset (fun _ h => h.1) (fun _ h => h.1)
  have hS34 : S₃ ∪ S₄ ⊆ Icc (0 : ℝ) 1 := union_subset (fun _ h => h.1) (fun _ h => h.1)
  have hunion : (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelProj r g θ‖}).toReal ≤
      (volume S₁).toReal + (volume S₂).toReal + (volume S₃).toReal + (volume S₄).toReal := by
    calc
      (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelProj r g θ‖}).toReal
          ≤ (volume ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄))).toReal :=
            volume_toReal_mono_Icc (union_subset hS12 hS34) hsub
      _ ≤ (volume (S₁ ∪ S₂)).toReal + (volume (S₃ ∪ S₄)).toReal :=
            volume_toReal_union_le_Icc hS12 hS34
      _ ≤ ((volume S₁).toReal + (volume S₂).toReal) +
          ((volume S₃).toReal + (volume S₄).toReal) :=
            add_le_add
              (volume_toReal_union_le_Icc (fun _ h => h.1) (fun _ h => h.1))
              (volume_toReal_union_le_Icc (fun _ h => h.1) (fun _ h => h.1))
      _ = _ := by ring
  have hsum4 : (8 / lam) * Ig + (8 / lam) * Ig + (8 / lam) * Ig + (8 / lam) * Ig =
      (32 / lam) * Ig := by ring
  linarith

/-!
### Section 6: Abel-weighted partial Fourier sums and limit as `r → 1⁻`
-/

noncomputable def abelPartialSum (N : ℕ) (r : ℝ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (2 * N + 1),
    (r : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ)) *
      echar ((((k : ℤ) - (N : ℤ)) : ℝ) * θ)

lemma fourierCoeff_echar_mul (f : ℝ → ℂ) (m : ℤ) (n : ℤ) :
    OMA.S_mo_389862.fourierCoeff (fun t => echar ((m : ℝ) * t) * f t) n =
      OMA.S_mo_389862.fourierCoeff f (n - m) := by
  unfold OMA.S_mo_389862.fourierCoeff
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [exp_neg_two_pi_I_mul_int, exp_neg_two_pi_I_mul_int]
  have hexp : echar ((m : ℝ) * t) * echar (-((n : ℝ) * t)) = echar (-(((n - m : ℤ) : ℝ) * t)) := by
    rw [← echar_add]
    congr 1
    push_cast
    ring
  calc
    echar ((m : ℝ) * t) * f t * echar (-((n : ℝ) * t))
        = f t * (echar ((m : ℝ) * t) * echar (-((n : ℝ) * t))) := by ring
    _ = f t * echar (-(((n - m : ℤ) : ℝ) * t)) := by rw [hexp]

lemma abelPartialSum_eq_sub_abelProj (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : ℝ → ℂ) (θ : ℝ) :
    abelPartialSum N r f θ =
      echar (-((N : ℝ) * θ)) * abelProj r (fun t => echar ((N : ℝ) * t) * f t) θ -
      (r : ℂ) ^ (2 * N + 1) * echar ((((N + 1 : ℕ) : ℝ) * θ)) *
        abelProj r (fun t => echar (-(((N + 1 : ℕ) : ℝ) * t)) * f t) θ := by
  let g₁ : ℝ → ℂ := fun t => echar ((N : ℝ) * t) * f t
  let g₂ : ℝ → ℂ := fun t => echar (-(((N + 1 : ℕ) : ℝ) * t)) * f t
  have hg₁_coeff : ∀ k : ℕ,
      OMA.S_mo_389862.fourierCoeff g₁ k = OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ)) := by
    intro k
    have h := fourierCoeff_echar_mul f (N : ℤ) (k : ℤ)
    simpa only [g₁, Int.cast_natCast] using h
  have hg₂_coeff : ∀ k : ℕ,
      OMA.S_mo_389862.fourierCoeff g₂ k =
        OMA.S_mo_389862.fourierCoeff f ((k : ℤ) + (N : ℤ) + 1) := by
    intro k
    let m : ℤ := -((N + 1 : ℕ) : ℤ)
    have h := fourierCoeff_echar_mul f m (k : ℤ)
    have hfun : g₂ = fun t => echar ((m : ℝ) * t) * f t := by
      ext t
      simp only [g₂, m]
      congr 2
      push_cast
      ring
    rw [hfun, h]
    congr 1
    try (simp only [m]; push_cast; ring)
  let u : ℕ → ℂ := fun k =>
    (r : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ)) *
      echar ((((k : ℤ) - (N : ℤ)) : ℝ) * θ)
  have hu_eq : ∀ k : ℕ,
      u k = echar (-((N : ℝ) * θ)) *
        ((r : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff g₁ k * echar ((k : ℝ) * θ)) := by
    intro k
    simp only [u, hg₁_coeff]
    have hexp : echar ((((k : ℤ) - (N : ℤ)) : ℝ) * θ) =
        echar (-((N : ℝ) * θ)) * echar ((k : ℝ) * θ) := by
      rw [← echar_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  have hu_sum : Summable u := by
    have h1 := (summable_abelProj_term g₁ hr0 hr1 θ).mul_left (echar (-((N : ℝ) * θ)))
    exact h1.congr fun k => (hu_eq k).symm
  have htsum_u : ∑' k : ℕ, u k = echar (-((N : ℝ) * θ)) * abelProj r g₁ θ := by
    unfold abelProj
    rw [← (summable_abelProj_term g₁ hr0 hr1 θ).tsum_mul_left (echar (-((N : ℝ) * θ)))]
    exact tsum_congr hu_eq
  have hshift : ∀ k : ℕ,
      u (k + (2 * N + 1)) =
        ((r : ℂ) ^ (2 * N + 1) * echar ((((N + 1 : ℕ) : ℝ) * θ))) *
          ((r : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff g₂ k * echar ((k : ℝ) * θ)) := by
    intro k
    simp only [u, hg₂_coeff]
    have hidx : (((k + (2 * N + 1) : ℕ) : ℤ) - (N : ℤ)) = (k : ℤ) + (N : ℤ) + 1 := by
      push_cast
      ring
    have hexp : echar (((((k + (2 * N + 1) : ℕ) : ℤ) - (N : ℤ)) : ℝ) * θ) =
        echar ((((N + 1 : ℕ) : ℝ) * θ)) * echar ((k : ℝ) * θ) := by
      rw [← echar_add]
      congr 1
      push_cast
      ring
    rw [hexp, hidx, pow_add]
    ring
  have htsum_tail : ∑' k : ℕ, u (k + (2 * N + 1)) =
      ((r : ℂ) ^ (2 * N + 1) * echar ((((N + 1 : ℕ) : ℝ) * θ))) * abelProj r g₂ θ := by
    unfold abelProj
    rw [← (summable_abelProj_term g₂ hr0 hr1 θ).tsum_mul_left
      ((r : ℂ) ^ (2 * N + 1) * echar ((((N + 1 : ℕ) : ℝ) * θ)))]
    exact tsum_congr hshift
  have hsplit := hu_sum.sum_add_tsum_nat_add (2 * N + 1)
  have hsum_eq : ∑ k ∈ Finset.range (2 * N + 1), u k = abelPartialSum N r f θ := rfl
  rw [hsum_eq, htsum_tail, htsum_u] at hsplit
  exact eq_sub_of_add_eq hsplit

lemma weak_type_abelPartialSum (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℝ → ℂ} (hf : IntegrableOn f (Icc (0 : ℝ) 1)) {lam : ℝ} (hlam : 0 < lam) :
    (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelPartialSum N r f θ‖}).toReal ≤
      (128 / lam) * ∫ t in Icc (0 : ℝ) 1, ‖f t‖ := by
  let g₁ : ℝ → ℂ := fun t => echar ((N : ℝ) * t) * f t
  let g₂ : ℝ → ℂ := fun t => echar (-(((N + 1 : ℕ) : ℝ) * t)) * f t
  have hg₁_int : IntegrableOn g₁ (Icc (0 : ℝ) 1) := integrableOn_echar_mul hf (N : ℝ)
  have hg₂_int : IntegrableOn g₂ (Icc (0 : ℝ) 1) := by
    have h := integrableOn_echar_mul hf (-((N + 1 : ℕ) : ℝ))
    refine h.congr (ae_of_all _ fun t => ?_)
    simp only [g₂, neg_mul]
  have hg₁_norm : ∫ t in Icc (0 : ℝ) 1, ‖g₁ t‖ = ∫ t in Icc (0 : ℝ) 1, ‖f t‖ := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [g₁, norm_mul, norm_echar, one_mul]
  have hg₂_norm : ∫ t in Icc (0 : ℝ) 1, ‖g₂ t‖ = ∫ t in Icc (0 : ℝ) 1, ‖f t‖ := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [g₂, norm_mul, norm_echar, one_mul]
  set S₁ := {θ ∈ Icc (0 : ℝ) 1 | lam / 2 < ‖abelProj r g₁ θ‖}
  set S₂ := {θ ∈ Icc (0 : ℝ) 1 | lam / 2 < ‖abelProj r g₂ θ‖}
  have hsub : {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelPartialSum N r f θ‖} ⊆ S₁ ∪ S₂ := by
    intro θ hθ
    have htri : ‖abelPartialSum N r f θ‖ ≤ ‖abelProj r g₁ θ‖ + ‖abelProj r g₂ θ‖ := by
      rw [abelPartialSum_eq_sub_abelProj N hr0.le hr1 f θ]
      calc
        ‖echar (-((N : ℝ) * θ)) * abelProj r g₁ θ -
            (r : ℂ) ^ (2 * N + 1) * echar ((((N + 1 : ℕ) : ℝ) * θ)) * abelProj r g₂ θ‖
            ≤ ‖echar (-((N : ℝ) * θ)) * abelProj r g₁ θ‖ +
              ‖(r : ℂ) ^ (2 * N + 1) * echar ((((N + 1 : ℕ) : ℝ) * θ)) * abelProj r g₂ θ‖ :=
              norm_sub_le _ _
        _ = ‖abelProj r g₁ θ‖ + r ^ (2 * N + 1) * ‖abelProj r g₂ θ‖ := by
              rw [norm_mul, norm_echar, one_mul, norm_mul, norm_mul, norm_pow,
                Complex.norm_of_nonneg hr0.le, norm_echar, mul_one]
        _ ≤ ‖abelProj r g₁ θ‖ + 1 * ‖abelProj r g₂ θ‖ := by
              gcongr
              exact pow_le_one₀ hr0.le hr1.le
        _ = ‖abelProj r g₁ θ‖ + ‖abelProj r g₂ θ‖ := by rw [one_mul]
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    have h1 : ‖abelProj r g₁ θ‖ ≤ lam / 2 := by
      by_contra hc; push_neg at hc; exact hnot.1 ⟨hθ.1, hc⟩
    have h2 : ‖abelProj r g₂ θ‖ ≤ lam / 2 := by
      by_contra hc; push_neg at hc; exact hnot.2 ⟨hθ.1, hc⟩
    linarith [hθ.2]
  set If : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖f t‖
  have hlam2 : 0 < lam / 2 := by linarith
  have hb₁ : (volume S₁).toReal ≤ (64 / lam) * If := by
    calc
      (volume S₁).toReal ≤ (32 / (lam / 2)) * ∫ t in Icc (0 : ℝ) 1, ‖g₁ t‖ :=
        weak_type_abelProj hg₁_int hr0 hr1 hlam2
      _ = (64 / lam) * If := by rw [hg₁_norm]; ring
  have hb₂ : (volume S₂).toReal ≤ (64 / lam) * If := by
    calc
      (volume S₂).toReal ≤ (32 / (lam / 2)) * ∫ t in Icc (0 : ℝ) 1, ‖g₂ t‖ :=
        weak_type_abelProj hg₂_int hr0 hr1 hlam2
      _ = (64 / lam) * If := by rw [hg₂_norm]; ring
  have hunion : (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelPartialSum N r f θ‖}).toReal ≤
      (volume S₁).toReal + (volume S₂).toReal := by
    calc
      (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelPartialSum N r f θ‖}).toReal
          ≤ (volume (S₁ ∪ S₂)).toReal :=
            volume_toReal_mono_Icc (union_subset (fun _ h => h.1) (fun _ h => h.1)) hsub
      _ ≤ (volume S₁).toReal + (volume S₂).toReal :=
            volume_toReal_union_le_Icc (fun _ h => h.1) (fun _ h => h.1)
  have hsum2 : (64 / lam) * If + (64 / lam) * If = (128 / lam) * If := by ring
  linarith

lemma abelPartialSum_one (N : ℕ) (f : ℝ → ℂ) (θ : ℝ) :
    abelPartialSum N 1 f θ = partialFourierSum N f θ := by
  unfold abelPartialSum partialFourierSum
  refine Finset.sum_nbij' (fun k : ℕ => (k : ℤ) - (N : ℤ))
    (fun n : ℤ => (n + (N : ℤ)).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    omega
  · intro k _
    rw [Complex.ofReal_one, one_pow, one_mul, exp_two_pi_I_mul_int]
    push_cast
    rfl

lemma exists_r_abelPartialSum_close (N : ℕ) (f : ℝ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ θ : ℝ, ‖abelPartialSum N r f θ - partialFourierSum N f θ‖ < ε := by
  let seq : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 2)
  have hseq_pos : ∀ j : ℕ, 0 < seq j := by
    intro j
    have hj : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hinv : 1 / ((j : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hj
    dsimp only [seq]
    linarith
  have hseq_lt : ∀ j : ℕ, seq j < 1 := by
    intro j
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    dsimp only [seq]
    linarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      refine ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 2)).congr fun j => ?_
      dsimp only [Function.comp_apply]
      push_cast
      rfl
    simpa [seq] using tendsto_const_nhds.sub hinv
  have hsum_tendsto : Tendsto
      (fun j : ℕ => ∑ k ∈ Finset.range (2 * N + 1),
        |seq j ^ k - 1| * ‖OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ))‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ k ∈ Finset.range (2 * N + 1), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum _ fun k _ => ?_
    have hk : Tendsto (fun j : ℕ => |seq j ^ k - 1|) atTop (𝓝 0) := by
      have hp : Tendsto (fun j : ℕ => seq j ^ k - 1) atTop (𝓝 ((1 : ℝ) ^ k - 1)) :=
        (hseq_tendsto.pow k).sub tendsto_const_nhds
      simpa [Function.comp_def] using (continuous_abs.tendsto _).comp hp
    simpa using hk.mul_const ‖OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ))‖
  have hev := hsum_tendsto.eventually (gt_mem_nhds hε)
  obtain ⟨j, hj⟩ := hev.exists
  refine ⟨seq j, hseq_pos j, hseq_lt j, fun θ => ?_⟩
  rw [← abelPartialSum_one N f θ]
  unfold abelPartialSum
  simp only [Complex.ofReal_one]
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ k ∈ Finset.range (2 * N + 1),
        ((seq j : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ)) *
            echar ((((k : ℤ) - (N : ℤ)) : ℝ) * θ) -
          (1 : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ)) *
            echar ((((k : ℤ) - (N : ℤ)) : ℝ) * θ))‖
        ≤ ∑ k ∈ Finset.range (2 * N + 1),
            ‖(seq j : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ)) *
                echar ((((k : ℤ) - (N : ℤ)) : ℝ) * θ) -
              (1 : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ)) *
                echar ((((k : ℤ) - (N : ℤ)) : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (2 * N + 1),
          |seq j ^ k - 1| * ‖OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ))‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hfact : (seq j : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ)) *
                echar ((((k : ℤ) - (N : ℤ)) : ℝ) * θ) -
              (1 : ℂ) ^ k * OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ)) *
                echar ((((k : ℤ) - (N : ℤ)) : ℝ) * θ) =
              (((seq j ^ k - 1 : ℝ) : ℂ)) * OMA.S_mo_389862.fourierCoeff f ((k : ℤ) - (N : ℤ)) *
                echar ((((k : ℤ) - (N : ℤ)) : ℝ) * θ) := by
            simp only [one_pow]
            push_cast
            ring
          rw [hfact, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_echar, mul_one]
    _ < ε := hj

lemma weak_type_partialFourierSum (f : ℝ → ℂ) (hf : IntegrableOn f (Icc (0 : ℝ) 1))
    (lam : ℝ) (hlam : 0 < lam) (N : ℕ) :
    (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖partialFourierSum N f θ‖}).toReal ≤
      (128 / lam) * ∫ t in Icc (0 : ℝ) 1, ‖f t‖ := by
  let A : ℕ → Set ℝ := fun m =>
    {θ ∈ Icc (0 : ℝ) 1 | lam + 1 / ((m : ℝ) + 1) < ‖partialFourierSum N f θ‖}
  have hA_mono : Monotone A := by
    intro m n hmn θ hθ
    refine ⟨hθ.1, ?_⟩
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    linarith [hθ.2]
  have hA_union : (⋃ m : ℕ, A m) = {θ ∈ Icc (0 : ℝ) 1 | lam < ‖partialFourierSum N f θ‖} := by
    ext θ
    simp only [mem_iUnion, A, mem_setOf_eq]
    constructor
    · rintro ⟨m, hθ1, hθ2⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨hθ1, by linarith⟩
    · rintro ⟨hθ1, hθ2⟩
      have hd : 0 < ‖partialFourierSum N f θ‖ - lam := sub_pos.mpr hθ2
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (‖partialFourierSum N f θ‖ - lam))
      refine ⟨m, hθ1, ?_⟩
      have hm1 : 1 / (‖partialFourierSum N f θ‖ - lam) < (m : ℝ) + 1 := by linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hdiv : 1 / ((m : ℝ) + 1) < ‖partialFourierSum N f θ‖ - lam := by
        rw [div_lt_iff₀ hm_pos]
        have h1 := (div_lt_iff₀ hd).mp hm1
        rwa [mul_comm]
      linarith
  have hA_bound : ∀ m : ℕ,
      (volume (A m)).toReal ≤ (128 / lam) * ∫ t in Icc (0 : ℝ) 1, ‖f t‖ := by
    intro m
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨r, hr0, hr1, hclose⟩ := exists_r_abelPartialSum_close N f hε
    have hsub : A m ⊆ {θ ∈ Icc (0 : ℝ) 1 | lam < ‖abelPartialSum N r f θ‖} := by
      intro θ hθ
      refine ⟨hθ.1, ?_⟩
      have hdiff := hclose θ
      have htri : ‖partialFourierSum N f θ‖ ≤
          ‖abelPartialSum N r f θ‖ + ‖abelPartialSum N r f θ - partialFourierSum N f θ‖ := by
        calc
          ‖partialFourierSum N f θ‖
              = ‖abelPartialSum N r f θ - (abelPartialSum N r f θ - partialFourierSum N f θ)‖ := by
                congr 1; ring
          _ ≤ ‖abelPartialSum N r f θ‖ + ‖abelPartialSum N r f θ - partialFourierSum N f θ‖ :=
                norm_sub_le _ _
      linarith [hθ.2]
    exact (volume_toReal_mono_Icc (fun _ h => h.1) hsub).trans
      (weak_type_abelPartialSum N hr0 hr1 hf hlam)
  have htend_enn : Tendsto (fun m : ℕ => volume (A m)) atTop
      (𝓝 (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖partialFourierSum N f θ‖})) := by
    rw [← hA_union]
    exact tendsto_measure_iUnion_atTop hA_mono
  have hne_top : volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖partialFourierSum N f θ‖} ≠ ∞ :=
    volume_ne_top_of_subset_Icc (fun _ h => h.1)
  have htend_real : Tendsto (fun m : ℕ => (volume (A m)).toReal) atTop
      (𝓝 (volume {θ ∈ Icc (0 : ℝ) 1 | lam < ‖partialFourierSum N f θ‖}).toReal) :=
    (ENNReal.continuousAt_toReal hne_top).tendsto.comp htend_enn
  exact le_of_tendsto' htend_real hA_bound

end OMA.S_mo_389862_proof

theorem OMA.solution : type_of% @OMA.S_mo_389862.main := by
  refine ⟨128, by norm_num, fun f hf lam hlam N => ?_⟩
  exact OMA.S_mo_389862_proof.weak_type_partialFourierSum f hf lam hlam N
