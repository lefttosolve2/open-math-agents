import OMAReductions.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1
-- Credit: @carterleffen

/-!
# Maynard one-dimensional product-sieve weight

Proves `OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1.H3`:
for all sufficiently large `r`, the truncated reciprocal weight
`g(u) = (1 + A * u)⁻¹ - M⁻¹` on `[0, T]` (and `0` outside), with `A = 16 * log r`,
`M = r ^ (1 / 4)`, and `T = (M - 1) / A`, is measurable, takes values in `[0, 1]`, is
antitone on `[0, ∞)`, vanishes outside `[0, r ^ (1 / 4)]`, and satisfies:

* `(32 * log r)⁻¹ ≤ γ`,
* `∫ u * g(u)^2 ≤ (1 / 4) * γ`,
* `∫ u^2 * g(u)^2 ≤ r ^ (1 / 2) * γ`, and
* `(1 / 1024) * log r * γ ≤ α ^ 2 ≤ (1 / 128) * log r * γ`,

where `γ = ∫ g(u)^2` and `α = ∫ g(u)`. All integrals are evaluated explicitly on `[0, T]` via the
Fundamental Theorem of Calculus.
-/

namespace Erdos687Thm5H3

open Filter Real MeasureTheory Set

private lemma integral_eq_intervalIntegral_of_supp {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hsupp : ∀ u, u ∉ Set.Icc 0 T → f u = 0) :
    ∫ u : ℝ, f u = ∫ u in (0 : ℝ)..T, f u := by
  rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => hsupp u hu).symm

private lemma hasDerivAt_log_linear {A u : ℝ} (hpos : 0 < 1 + A * u) :
    HasDerivAt (fun t => A⁻¹ * Real.log (1 + A * t)) (A⁻¹ * (A / (1 + A * u))) u := by
  have h0 : HasDerivAt (fun t : ℝ => A * t) A u := by
    simpa using (hasDerivAt_id u).const_mul A
  have h1 : HasDerivAt (fun t : ℝ => 1 + A * t) A u := h0.const_add 1
  have h2 : HasDerivAt (fun t => Real.log (1 + A * t)) (A / (1 + A * u)) u :=
    h1.log hpos.ne'
  exact h2.const_mul A⁻¹

private lemma hasDerivAt_inv_linear {A u : ℝ} (hpos : 0 < 1 + A * u) :
    HasDerivAt (fun t => -A⁻¹ * (1 + A * t)⁻¹) (A⁻¹ * (A / (1 + A * u) ^ 2)) u := by
  have h0 : HasDerivAt (fun t : ℝ => A * t) A u := by
    simpa using (hasDerivAt_id u).const_mul A
  have h1 : HasDerivAt (fun t : ℝ => 1 + A * t) A u := h0.const_add 1
  have h2 : HasDerivAt (fun t => (1 + A * t)⁻¹) (-A / (1 + A * u) ^ 2) u :=
    h1.inv hpos.ne'
  have h3 := h2.const_mul (-A⁻¹)
  have heq : -A⁻¹ * (-A / (1 + A * u) ^ 2) = A⁻¹ * (A / (1 + A * u) ^ 2) := by ring
  rwa [heq] at h3

private lemma integral_inv_linear {A M : ℝ} (hA : 0 < A) (hM : 1 ≤ M) :
    ∫ u in (0 : ℝ)..((M - 1) / A), (1 + A * u)⁻¹ = A⁻¹ * Real.log M := by
  set T : ℝ := (M - 1) / A
  have hT : 0 ≤ T := div_nonneg (by linarith) hA.le
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t => A⁻¹ * Real.log (1 + A * t)) (1 + A * u)⁻¹ u := by
    intro u hu
    rw [Set.uIcc_of_le hT] at hu
    have hpos : 0 < 1 + A * u := by nlinarith [hu.1, hA]
    convert hasDerivAt_log_linear (A := A) hpos using 1
    field_simp [hA.ne', hpos.ne']
  have hint : IntervalIntegrable (fun u => (1 + A * u)⁻¹) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    intro u hu
    have hpos : 0 < 1 + A * u := by nlinarith [hu.1, hA]
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
      hpos.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hAT : 1 + A * T = M := by
    dsimp only [T]; field_simp [hA.ne']; ring
  rw [hAT]
  simp

private lemma integral_inv_linear_sq {A M : ℝ} (hA : 0 < A) (hM : 1 ≤ M) :
    ∫ u in (0 : ℝ)..((M - 1) / A), ((1 + A * u)⁻¹) ^ 2 = A⁻¹ * (1 - M⁻¹) := by
  set T : ℝ := (M - 1) / A
  have hT : 0 ≤ T := div_nonneg (by linarith) hA.le
  have hMpos : 0 < M := by linarith
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t => -A⁻¹ * (1 + A * t)⁻¹) (((1 + A * u)⁻¹) ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hT] at hu
    have hpos : 0 < 1 + A * u := by nlinarith [hu.1, hA]
    convert hasDerivAt_inv_linear (A := A) hpos using 1
    field_simp [hA.ne', hpos.ne']
  have hint : IntervalIntegrable (fun u => ((1 + A * u)⁻¹) ^ 2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    intro u hu
    have hpos : 0 < 1 + A * u := by nlinarith [hu.1, hA]
    exact (((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
      hpos.ne').pow 2).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hAT : 1 + A * T = M := by
    dsimp only [T]; field_simp [hA.ne']; ring
  rw [hAT]
  field_simp [hA.ne', hMpos.ne']
  ring

private lemma integral_alpha_val {A M : ℝ} (hA : 0 < A) (hM : 1 ≤ M) :
    ∫ u in (0 : ℝ)..((M - 1) / A), ((1 + A * u)⁻¹ - M⁻¹) =
      A⁻¹ * (Real.log M - 1 + M⁻¹) := by
  set T : ℝ := (M - 1) / A
  have hT : 0 ≤ T := div_nonneg (by linarith) hA.le
  have hMpos : 0 < M := by linarith
  have hint1 : IntervalIntegrable (fun u => (1 + A * u)⁻¹) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    intro u hu
    have hpos : 0 < 1 + A * u := by nlinarith [hu.1, hA]
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
      hpos.ne').continuousWithinAt
  have hint2 : IntervalIntegrable (fun _ : ℝ => M⁻¹) volume 0 T := intervalIntegrable_const
  rw [intervalIntegral.integral_sub hint1 hint2, integral_inv_linear hA hM,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  dsimp only [T]
  field_simp [hA.ne', hMpos.ne']
  ring

private lemma integral_gamma_val {A M : ℝ} (hA : 0 < A) (hM : 1 ≤ M) :
    ∫ u in (0 : ℝ)..((M - 1) / A), ((1 + A * u)⁻¹ - M⁻¹) ^ 2 =
      A⁻¹ * (1 - 2 * Real.log M / M - (M⁻¹) ^ 2) := by
  set T : ℝ := (M - 1) / A
  have hT : 0 ≤ T := div_nonneg (by linarith) hA.le
  have hMpos : 0 < M := by linarith
  have hfun : (fun u : ℝ => ((1 + A * u)⁻¹ - M⁻¹) ^ 2) =
      fun u => (((1 + A * u)⁻¹) ^ 2 - 2 * M⁻¹ * (1 + A * u)⁻¹) + (M⁻¹) ^ 2 := by
    ext u; ring
  rw [hfun]
  have hint_sq : IntervalIntegrable (fun u => ((1 + A * u)⁻¹) ^ 2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    intro u hu
    have hpos : 0 < 1 + A * u := by nlinarith [hu.1, hA]
    exact (((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
      hpos.ne').pow 2).continuousWithinAt
  have hint_lin : IntervalIntegrable (fun u => (1 + A * u)⁻¹) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    intro u hu
    have hpos : 0 < 1 + A * u := by nlinarith [hu.1, hA]
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
      hpos.ne').continuousWithinAt
  have hint_c : IntervalIntegrable (fun _ : ℝ => (M⁻¹) ^ 2) volume 0 T := intervalIntegrable_const
  rw [intervalIntegral.integral_add (hint_sq.sub (hint_lin.const_mul _)) hint_c,
    intervalIntegral.integral_sub hint_sq (hint_lin.const_mul _),
    intervalIntegral.integral_const_mul,
    integral_inv_linear_sq hA hM, integral_inv_linear hA hM,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  dsimp only [T]
  field_simp [hA.ne', hMpos.ne']
  ring

private lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * √t := by
  have h1 : Real.log (√t) = Real.log t / 2 := Real.log_sqrt ht.le
  have h2 : Real.log (√t) ≤ √t - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  linarith

end Erdos687Thm5H3

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1.H3 := by
  refine ⟨1 / 1024, 1 / 128, by norm_num, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (100 ^ 4)] with r hr
  have hrR : (100 : ℝ) ^ 4 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  set M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ) with hM_def
  set A : ℝ := 16 * Real.log (r : ℝ) with hA_def
  set T : ℝ := (M - 1) / A with hT_def
  have hM100 : (100 : ℝ) ≤ M := by
    have h1 : ((100 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ M :=
      Real.rpow_le_rpow (by positivity) hrR (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)] at h1
    norm_num at h1
    exact h1
  have hMpos : 0 < M := by linarith only [hM100]
  have hM1 : 1 ≤ M := by linarith only [hM100]
  have hlogM_eq : Real.log M = (1 / 4 : ℝ) * Real.log (r : ℝ) := by
    dsimp only [M]; rw [Real.log_rpow hr_pos]
  have hlogM_ge4 : (4 : ℝ) ≤ Real.log M := by
    have hexp4 : Real.exp 4 ≤ 100 := by
      have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have h4 : (Real.exp 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4
      linarith only [h4]
    exact (Real.le_log_iff_exp_le hMpos).mpr (hexp4.trans hM100)
  have hlogr_pos : 0 < Real.log (r : ℝ) := by linarith only [hlogM_eq, hlogM_ge4]
  have hA_ge : (256 : ℝ) ≤ A := by linarith only [hA_def, hlogM_eq, hlogM_ge4]
  have hA_pos : 0 < A := by linarith only [hA_ge]
  have hT_nn : 0 ≤ T := div_nonneg (by linarith only [hM1]) hA_pos.le
  have hT_lt_M : T < M := by
    dsimp only [T]
    rw [div_lt_iff₀ hA_pos]
    nlinarith only [hM100, hA_ge]
  let g : ℝ → ℝ := fun u => if u ∈ Set.Icc 0 T then (1 + A * u)⁻¹ - M⁻¹ else 0
  have hg_meas : Measurable g := by
    have hfun : Measurable (fun u : ℝ => (1 + A * u)⁻¹ - M⁻¹) :=
      ((measurable_const.add (measurable_const.mul measurable_id)).inv).sub measurable_const
    exact hfun.ite measurableSet_Icc measurable_const
  have hg_01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := by
    intro u
    dsimp only [g]
    split_ifs with hu
    · have h1 : 1 ≤ 1 + A * u := by nlinarith only [hu.1, hA_pos]
      have h2 : 1 + A * u ≤ M := by
        have hAT : A * T = M - 1 := mul_div_cancel₀ (M - 1) hA_pos.ne'
        nlinarith only [hu.2, hA_pos, hAT]
      have hinv_ge : M⁻¹ ≤ (1 + A * u)⁻¹ := inv_anti₀ (by linarith only [h1]) h2
      have hinv_le : (1 + A * u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hMpos
      exact ⟨by linarith only [hinv_ge], by linarith only [hinv_le, hMinv_pos]⟩
    · exact ⟨le_refl 0, by norm_num⟩
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    intro u hu v hv huv
    have hu0 : 0 ≤ u := hu
    have hv0 : 0 ≤ v := hv
    dsimp only [g]
    split_ifs with hvT huT huT
    · have hpos : 0 < 1 + A * u := by nlinarith only [hu0, hA_pos]
      have hle : 1 + A * u ≤ 1 + A * v := by nlinarith only [huv, hA_pos]
      have hinv := inv_anti₀ hpos hle
      linarith only [hinv]
    · exfalso
      exact huT ⟨hu0, huv.trans hvT.2⟩
    · have h1 := (hg_01 u).1
      dsimp only [g] at h1
      rwa [if_pos huT] at h1
    · exact le_refl 0
  have hg_supp : ∀ u, u < 0 ∨ M ≤ u → g u = 0 := by
    intro u hu
    dsimp only [g]
    rw [if_neg]
    intro hmem
    rcases hu with hlt | hge
    · linarith [hmem.1]
    · linarith [hmem.2, hT_lt_M]
  have hα_eq : ∫ u : ℝ, g u = A⁻¹ * (Real.log M - 1 + M⁻¹) := by
    have h1 := Erdos687Thm5H3.integral_eq_intervalIntegral_of_supp hT_nn (f := g) (fun u hu => by
      dsimp only [g]; exact if_neg hu)
    rw [h1]
    have hcongr : ∫ u in (0 : ℝ)..T, g u = ∫ u in (0 : ℝ)..T, ((1 + A * u)⁻¹ - M⁻¹) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hT_nn] at hu
      dsimp only [g]
      exact if_pos hu
    rw [hcongr]
    exact Erdos687Thm5H3.integral_alpha_val hA_pos hM1
  have hγ_eq : ∫ u : ℝ, (g u) ^ 2 = A⁻¹ * (1 - 2 * Real.log M / M - (M⁻¹) ^ 2) := by
    have h1 := Erdos687Thm5H3.integral_eq_intervalIntegral_of_supp hT_nn
      (f := fun u => (g u) ^ 2) (fun u hu => by dsimp only [g]; rw [if_neg hu]; ring)
    rw [h1]
    have hcongr : ∫ u in (0 : ℝ)..T, (g u) ^ 2 =
        ∫ u in (0 : ℝ)..T, ((1 + A * u)⁻¹ - M⁻¹) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hT_nn] at hu
      dsimp only [g]
      rw [if_pos hu]
    rw [hcongr]
    exact Erdos687Thm5H3.integral_gamma_val hA_pos hM1
  set γ : ℝ := ∫ u : ℝ, (g u) ^ 2
  set α : ℝ := ∫ u : ℝ, g u
  have hsqrtM : (10 : ℝ) ≤ √M := by
    have h1 : (10 : ℝ) ^ 2 ≤ M := by linarith
    exact Real.le_sqrt_of_sq_le h1
  have hsqrtM_pos : 0 < √M := by linarith
  have hlogM_div_M : 2 * Real.log M / M ≤ 2 / 5 := by
    have h1 : Real.log M ≤ 2 * √M := Erdos687Thm5H3.log_le_two_sqrt hMpos
    have hsq : √M * √M = M := Real.mul_self_sqrt hMpos.le
    rw [div_le_iff₀ hMpos]
    nlinarith
  have hMinv_sq : (M⁻¹) ^ 2 ≤ 1 / 100 := by
    have h1 : M⁻¹ ≤ 1 / 10 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 10)]
      linarith
    have h2 : 0 ≤ M⁻¹ := inv_nonneg.mpr hMpos.le
    nlinarith
  have hγ_lo_A : (2 * A)⁻¹ ≤ γ := by
    rw [hγ_eq]
    have h1 : (1 / 2 : ℝ) ≤ 1 - 2 * Real.log M / M - (M⁻¹) ^ 2 := by linarith
    have h2 : A⁻¹ * (1 / 2 : ℝ) ≤ A⁻¹ * (1 - 2 * Real.log M / M - (M⁻¹) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hA_pos.le)
    have h3 : (2 * A)⁻¹ = A⁻¹ * (1 / 2 : ℝ) := by field_simp [hA_pos.ne']
    linarith
  have hγ_lo : (32 * Real.log (r : ℝ))⁻¹ ≤ γ := by
    have h32 : 32 * Real.log (r : ℝ) = 2 * A := by dsimp only [A]; ring
    rw [h32]
    exact hγ_lo_A
  have hγ_hi_A : γ ≤ A⁻¹ := by
    rw [hγ_eq]
    have h1 : 1 - 2 * Real.log M / M - (M⁻¹) ^ 2 ≤ 1 := by
      have hlm : 0 ≤ 2 * Real.log M / M := by positivity
      have hsq : 0 ≤ (M⁻¹) ^ 2 := sq_nonneg _
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hA_pos.le)
    linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo_A
  have hα_lo : (1 / 128 : ℝ) ≤ α := by
    rw [hα_eq]
    have h1 : (1 / 2 : ℝ) * Real.log M ≤ Real.log M - 1 + M⁻¹ := by
      have : 0 < M⁻¹ := inv_pos.mpr hMpos
      linarith
    have h2 : A⁻¹ * ((1 / 2 : ℝ) * Real.log M) ≤ A⁻¹ * (Real.log M - 1 + M⁻¹) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hA_pos.le)
    have h3 : A⁻¹ * ((1 / 2 : ℝ) * Real.log M) = 1 / 128 := by
      rw [hlogM_eq, hA_def]
      field_simp [hlogr_pos.ne']
      ring
    linarith
  have hα_hi : α ≤ 1 / 64 := by
    rw [hα_eq]
    have h1 : Real.log M - 1 + M⁻¹ ≤ Real.log M := by
      have : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hA_pos.le)
    have h3 : A⁻¹ * Real.log M = 1 / 64 := by
      rw [hlogM_eq, hA_def]
      field_simp [hlogr_pos.ne']
      ring
    linarith
  have hα_sq_lo : (1 / 1024 : ℝ) * Real.log (r : ℝ) * γ ≤ α ^ 2 := by
    have h1 : (1 / 1024 : ℝ) * Real.log (r : ℝ) * γ ≤ (1 / 1024 : ℝ) * Real.log (r : ℝ) * A⁻¹ :=
      mul_le_mul_of_nonneg_left hγ_hi_A (by positivity)
    have h2 : (1 / 1024 : ℝ) * Real.log (r : ℝ) * A⁻¹ = 1 / 16384 := by
      rw [hA_def]; field_simp [hlogr_pos.ne']; ring
    nlinarith
  have hα_sq_hi : α ^ 2 ≤ (1 / 128 : ℝ) * Real.log (r : ℝ) * γ := by
    have h1 : (1 / 128 : ℝ) * Real.log (r : ℝ) * (2 * A)⁻¹ ≤ (1 / 128 : ℝ) * Real.log (r : ℝ) * γ :=
      mul_le_mul_of_nonneg_left hγ_lo_A (by positivity)
    have h2 : (1 / 128 : ℝ) * Real.log (r : ℝ) * (2 * A)⁻¹ = 1 / 4096 := by
      rw [hA_def]; field_simp [hlogr_pos.ne']; ring
    have hα_nn : 0 ≤ α := by linarith
    nlinarith
  have hμ_hi : (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4 : ℝ) * γ := by
    have h1 := Erdos687Thm5H3.integral_eq_intervalIntegral_of_supp hT_nn
      (f := fun u => u * (g u) ^ 2) (fun u hu => by dsimp only [g]; rw [if_neg hu]; ring)
    rw [h1]
    have hint_lhs : IntervalIntegrable (fun u => u * (g u) ^ 2) MeasureTheory.volume 0 T := by
      apply IntervalIntegrable.congr (f := fun u => u * ((1 + A * u)⁻¹ - M⁻¹) ^ 2)
      · intro u hu
        rw [Set.uIoc_of_le hT_nn] at hu
        dsimp only [g]
        rw [if_pos ⟨hu.1.le, hu.2⟩]
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hT_nn]
        intro u hu
        have hpos : 0 < 1 + A * u := by nlinarith only [hu.1, hA_pos]
        exact (continuous_id.continuousAt.mul
          ((((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
            hpos.ne').sub continuousAt_const).pow 2)).continuousWithinAt
    have hint_rhs : IntervalIntegrable (fun u => A⁻¹ * (1 + A * u)⁻¹) MeasureTheory.volume 0 T := by
      apply IntervalIntegrable.const_mul
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hT_nn]
      intro u hu
      have hpos : 0 < 1 + A * u := by nlinarith only [hu.1, hA_pos]
      exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
        hpos.ne').continuousWithinAt
    have hle_int : ∫ u in (0 : ℝ)..T, u * (g u) ^ 2 ≤
        ∫ u in (0 : ℝ)..T, A⁻¹ * (1 + A * u)⁻¹ := by
      apply intervalIntegral.integral_mono_on hT_nn hint_lhs hint_rhs
      intro u hu
      have hpos : 0 < 1 + A * u := by nlinarith only [hu.1, hA_pos]
      have hgu_nn : 0 ≤ g u := (hg_01 u).1
      have hgu_le : g u ≤ (1 + A * u)⁻¹ := by
        dsimp only [g]; rw [if_pos hu]
        have : 0 < M⁻¹ := inv_pos.mpr hMpos
        linarith only [this]
      have hsq : (g u) ^ 2 ≤ ((1 + A * u)⁻¹) ^ 2 :=
        pow_le_pow_left₀ hgu_nn hgu_le 2
      have hu_div : u * ((1 + A * u)⁻¹) ^ 2 ≤ A⁻¹ * (1 + A * u)⁻¹ := by
        rw [sq, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hpos.le)
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]
        have hstep : u * A ≤ 1 + A * u := by linarith only []
        have hmul := mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hA_pos.le)
        have hL : u * A * A⁻¹ = u := by field_simp [hA_pos.ne']
        have hR : (1 + A * u) * A⁻¹ = A⁻¹ * (1 + A * u) := by ring
        linarith only [hmul, hL, hR]
      exact (mul_le_mul_of_nonneg_left hsq hu.1).trans hu_div
    rw [intervalIntegral.integral_const_mul, Erdos687Thm5H3.integral_inv_linear hA_pos hM1] at hle_int
    have hval : A⁻¹ * (A⁻¹ * Real.log M) = (1 / 32 : ℝ) * (2 * A)⁻¹ := by
      rw [hlogM_eq, hA_def]
      field_simp [hlogr_pos.ne']
      ring
    have hinv_pos : 0 < (2 * A)⁻¹ := inv_pos.mpr (by linarith only [hA_pos])
    linarith only [hle_int, hval, hγ_lo_A, hinv_pos]
  have hσ_hi : (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ := by
    have h1 := Erdos687Thm5H3.integral_eq_intervalIntegral_of_supp hT_nn
      (f := fun u => u ^ 2 * (g u) ^ 2) (fun u hu => by dsimp only [g]; rw [if_neg hu]; ring)
    rw [h1]
    have hint_lhs : IntervalIntegrable (fun u => u ^ 2 * (g u) ^ 2) MeasureTheory.volume 0 T := by
      apply IntervalIntegrable.congr (f := fun u => u ^ 2 * ((1 + A * u)⁻¹ - M⁻¹) ^ 2)
      · intro u hu
        rw [Set.uIoc_of_le hT_nn] at hu
        dsimp only [g]
        rw [if_pos ⟨hu.1.le, hu.2⟩]
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hT_nn]
        intro u hu
        have hpos : 0 < 1 + A * u := by nlinarith only [hu.1, hA_pos]
        exact ((continuous_id.continuousAt.pow 2).mul
          ((((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
            hpos.ne').sub continuousAt_const).pow 2)).continuousWithinAt
    have hint_rhs : IntervalIntegrable (fun _ : ℝ => (A⁻¹) ^ 2) MeasureTheory.volume 0 T :=
      intervalIntegrable_const
    have hle_int : ∫ u in (0 : ℝ)..T, u ^ 2 * (g u) ^ 2 ≤
        ∫ _u in (0 : ℝ)..T, (A⁻¹) ^ 2 := by
      apply intervalIntegral.integral_mono_on hT_nn hint_lhs hint_rhs
      intro u hu
      have hpos : 0 < 1 + A * u := by nlinarith only [hu.1, hA_pos]
      have hgu_nn : 0 ≤ g u := (hg_01 u).1
      have hgu_le : g u ≤ (1 + A * u)⁻¹ := by
        dsimp only [g]; rw [if_pos hu]
        have : 0 < M⁻¹ := inv_pos.mpr hMpos
        linarith only [this]
      have hug : u * g u ≤ A⁻¹ := by
        have h2 : u * g u ≤ u * (1 + A * u)⁻¹ := mul_le_mul_of_nonneg_left hgu_le hu.1
        have h3 : u * (1 + A * u)⁻¹ ≤ A⁻¹ := by
          rw [← div_eq_mul_inv, div_le_iff₀ hpos]
          have h4 : u * A ≤ 1 + A * u := by linarith only []
          have h5 := mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr hA_pos.le)
          have hL : u * A * A⁻¹ = u := by field_simp [hA_pos.ne']
          have hR : (1 + A * u) * A⁻¹ = A⁻¹ * (1 + A * u) := by ring
          linarith only [h5, hL, hR]
        exact h2.trans h3
      have hsq := pow_le_pow_left₀ (mul_nonneg hu.1 hgu_nn) hug 2
      rwa [mul_pow] at hsq
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
    have hMsq : M ^ 2 = (r : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [M]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
      norm_num
    have hbound : T * (A⁻¹) ^ 2 ≤ M ^ 2 * (2 * A)⁻¹ := by
      have h1 : T * (A⁻¹) ^ 2 ≤ M * (A⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right hT_lt_M.le (sq_nonneg _)
      have hinv : (A⁻¹) ^ 2 ≤ (2 * A)⁻¹ := by
        rw [sq, ← mul_inv]
        exact inv_anti₀ (by linarith only [hA_pos]) (by nlinarith only [hA_ge])
      have hMle : M ≤ M ^ 2 := by nlinarith only [hM100]
      have h2 : M * (A⁻¹) ^ 2 ≤ M ^ 2 * (2 * A)⁻¹ :=
        mul_le_mul hMle hinv (sq_nonneg _) (sq_nonneg _)
      exact h1.trans h2
    have hfinal : M ^ 2 * (2 * A)⁻¹ ≤ M ^ 2 * γ :=
      mul_le_mul_of_nonneg_left hγ_lo_A (sq_nonneg _)
    rw [← hMsq]
    linarith only [hle_int, hbound, hfinal]
  exact ⟨g, hg_meas, hg_01, hg_anti, hg_supp, hγ_lo, hμ_hi, hσ_hi, hα_sq_lo, hα_sq_hi⟩
