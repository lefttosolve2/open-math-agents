import OMAStatements.S_mo_486401
import Mathlib

open MeasureTheory Set Real Complex
open scoped FourierTransform

namespace OMA.P_mo_486401

private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def phi (x : ℝ) : ℝ := bump x + bump (-x)

private lemma phi_even (x : ℝ) : phi (-x) = phi x := by
  simp [phi, add_comm]

private lemma phi_nonneg (x : ℝ) : 0 ≤ phi x :=
  add_nonneg bump.nonneg bump.nonneg

private lemma phi_zero_pos : 0 < phi 0 := by
  have h0 : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  simp [phi, h0]

private lemma phi_eq_zero_of_abs_ge {x : ℝ} (hx : 1 / 4 ≤ |x|) : phi x = 0 := by
  have h1 : bump x = 0 := by
    apply bump.zero_of_le_dist
    simpa [bump, Real.dist_eq] using hx
  have h2 : bump (-x) = 0 := by
    apply bump.zero_of_le_dist
    simpa [bump, Real.dist_eq, abs_neg] using hx
  simp [phi, h1, h2]

private lemma phi_contDiff : ContDiff ℝ (⊤ : ℕ∞) phi :=
  bump.contDiff.add (bump.contDiff.comp contDiff_neg)

private lemma phi_hasCompactSupport : HasCompactSupport phi := by
  have hsub : Function.support phi ⊆ Icc (-1 / 4 : ℝ) (1 / 4) := by
    intro x hx
    by_contra hnot
    apply hx
    apply phi_eq_zero_of_abs_ge
    rw [mem_Icc] at hnot
    rw [le_abs]
    by_contra hlt
    push Not at hlt
    exact hnot ⟨by linarith, by linarith⟩
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub

private noncomputable def phiC (x : ℝ) : ℂ := (phi x : ℂ)

private lemma phiC_contDiff : ContDiff ℝ (⊤ : ℕ∞) phiC :=
  Complex.ofRealCLM.contDiff.comp phi_contDiff

private lemma phiC_hasCompactSupport : HasCompactSupport phiC :=
  phi_hasCompactSupport.comp_left Complex.ofReal_zero

private noncomputable def phiS : SchwartzMap ℝ ℂ :=
  phiC_hasCompactSupport.toSchwartzMap phiC_contDiff

private noncomputable def H_schwartz : SchwartzMap ℝ ℂ :=
  SchwartzMap.fourierTransformCLM ℂ phiS

private lemma H_apply (u : ℝ) : H_schwartz u = 𝓕 phiC u := by
  change (SchwartzMap.fourierTransformCLM ℂ phiS) u = 𝓕 phiC u
  rw [SchwartzMap.fourierTransformCLM_apply]
  rfl

private lemma H_real (u : ℝ) : ((H_schwartz u).re : ℂ) = H_schwartz u := by
  have hconj : star (H_schwartz u) = H_schwartz u := by
    rw [H_apply, Real.fourier_eq, Complex.star_def, ← integral_conj]
    have h1 : (fun v : ℝ => (starRingEnd ℂ) (Real.fourierChar (-inner ℝ v u) • phiC v)) =
        (fun v : ℝ => Real.fourierChar (-inner ℝ (-v) u) • phiC (-v)) := by
      ext v
      simp only [phiC, phi_even, Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal]
      congr 1
      rw [Real.fourierChar_apply, Real.fourierChar_apply]
      simp only [RCLike.inner_apply, conj_trivial, ← Complex.exp_conj, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal]
      congr 1
      push_cast
      ring
    rw [h1]
    exact MeasureTheory.integral_neg_eq_self (fun v : ℝ => Real.fourierChar (-inner ℝ v u) • phiC v) volume
  exact Complex.conj_eq_iff_re.mp hconj

private lemma H_zero_re_pos : 0 < (H_schwartz 0).re := by
  rw [H_apply, Real.fourier_eq]
  have hint : Integrable phi := phi_contDiff.continuous.integrable_of_hasCompactSupport phi_hasCompactSupport
  have h0 : (∫ v : ℝ, Real.fourierChar (-inner ℝ v (0 : ℝ)) • phiC v) = ((∫ v : ℝ, phi v : ℝ) : ℂ) := by
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, phiC]
    exact Complex.ofRealCLM.integral_comp_comm hint
  rw [h0, Complex.ofReal_re]
  exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero phi_contDiff.continuous hint phi_nonneg
    phi_zero_pos.ne'

private lemma fourierInv_phiC_eq_H (u : ℝ) : 𝓕⁻ phiC u = H_schwartz u := by
  rw [H_apply, Real.fourierInv_eq, Real.fourier_eq]
  have h1 : (fun v : ℝ => Real.fourierChar (inner ℝ v u) • phiC v) =
      (fun v : ℝ => Real.fourierChar (-inner ℝ (-v) u) • phiC (-v)) := by
    ext v
    simp only [inner_neg_left, neg_neg, phiC, phi_even]
  rw [h1]
  exact MeasureTheory.integral_neg_eq_self (fun v : ℝ => Real.fourierChar (-inner ℝ v u) • phiC v) volume

private noncomputable def g (u : ℝ) : ℝ := (H_schwartz u).re ^ 2

private lemma g_nonneg (u : ℝ) : 0 ≤ g u := sq_nonneg _

private lemma g_zero_pos : 0 < g 0 := pow_pos H_zero_re_pos 2

private lemma g_ofReal (u : ℝ) : (g u : ℂ) = H_schwartz u * H_schwartz u := by
  simp only [g, sq, Complex.ofReal_mul, H_real]

private lemma g_continuous : Continuous g := by
  have hre : Continuous (fun u : ℝ => (H_schwartz u).re) :=
    Complex.continuous_re.comp H_schwartz.continuous
  exact hre.pow 2

private lemma g_pow_integrable (n : ℕ) : Integrable (fun u : ℝ => u ^ n • (g u : ℂ)) := by
  let M : ℝ := ‖H_schwartz.toBoundedContinuousFunction‖
  have hM : ∀ u : ℝ, ‖H_schwartz u‖ ≤ M :=
    fun u => H_schwartz.toBoundedContinuousFunction.norm_coe_le_norm u
  have hS : Integrable (fun u : ℝ => ‖u‖ ^ n * ‖H_schwartz u‖) :=
    H_schwartz.integrable_pow_mul volume n
  have hdom : Integrable (fun u : ℝ => (‖u‖ ^ n * ‖H_schwartz u‖) * M) := hS.mul_const M
  refine hdom.mono' ?_ ?_
  · exact ((continuous_id.pow n).smul (Complex.continuous_ofReal.comp g_continuous)).aestronglyMeasurable
  · filter_upwards with u
    rw [g_ofReal, norm_smul, norm_pow, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM u) (norm_nonneg _)) (pow_nonneg (norm_nonneg _) _)

private noncomputable def psi (ξ : ℝ) : ℂ := ∫ y : ℝ, phiC y * phiC (ξ - y)

private lemma psi_eq_zero_of_abs_gt {ξ : ℝ} (hξ : 1 / 2 < |ξ|) : psi ξ = 0 := by
  unfold psi
  have hzero : ∀ y : ℝ, phiC y * phiC (ξ - y) = 0 := by
    intro y
    by_cases hy : 1 / 4 ≤ |y|
    · simp [phiC, phi_eq_zero_of_abs_ge hy]
    · push Not at hy
      have hxy : 1 / 4 ≤ |ξ - y| := by
        have htri : |ξ| ≤ |ξ - y| + |y| := by
          simpa [sub_add_cancel] using abs_add_le (ξ - y) y
        linarith
      simp [phiC, phi_eq_zero_of_abs_ge hxy]
  simp [hzero]

private lemma psi_continuous : Continuous psi := by
  unfold psi
  obtain ⟨C, hC⟩ := phiC_contDiff.continuous.bounded_above_of_compact_support phiC_hasCompactSupport
  refine MeasureTheory.continuous_of_dominated (bound := fun y => ‖phiC y‖ * C) ?_ ?_ ?_ ?_
  · intro ξ
    exact (phiC_contDiff.continuous.mul (phiC_contDiff.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro ξ
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (ξ - y)) (norm_nonneg _)
  · exact (phiC_contDiff.continuous.integrable_of_hasCompactSupport phiC_hasCompactSupport).norm.mul_const C
  · filter_upwards with y
    exact continuous_const.mul (phiC_contDiff.continuous.comp (continuous_id.sub continuous_const))

private lemma psi_hasCompactSupport : HasCompactSupport psi := by
  have hsub : Function.support psi ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro ξ hξ
    by_contra hnot
    apply hξ
    apply psi_eq_zero_of_abs_gt
    rw [mem_Icc] at hnot
    rw [lt_abs]
    by_contra hle
    push Not at hle
    exact hnot ⟨by linarith, by linarith⟩
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub

private lemma psi_integrable : Integrable psi :=
  psi_continuous.integrable_of_hasCompactSupport psi_hasCompactSupport

private lemma fourierInv_psi_eq (u : ℝ) : 𝓕⁻ psi u = (g u : ℂ) := by
  rw [g_ofReal, ← fourierInv_phiC_eq_H, Real.fourierInv_eq, Real.fourierInv_eq]
  let F : ℝ × ℝ → ℂ := fun p => Real.fourierChar (inner ℝ p.1 u) • (phiC p.2 * phiC (p.1 - p.2))
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun p : ℝ × ℝ => (Real.fourierChar (inner ℝ p.1 u) : ℂ)) :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        ((continuous_id.inner continuous_const).comp continuous_fst)))
    have h2 : Continuous (fun p : ℝ × ℝ => phiC p.2 * phiC (p.1 - p.2)) :=
      (phiC_contDiff.continuous.comp continuous_snd).mul
        (phiC_contDiff.continuous.comp (continuous_fst.sub continuous_snd))
    have hmul : Continuous (fun p : ℝ × ℝ =>
        (Real.fourierChar (inner ℝ p.1 u) : ℂ) * (phiC p.2 * phiC (p.1 - p.2))) :=
      Continuous.mul h1 h2
    convert hmul using 1
    ext p
    simp [F, Circle.smul_def]
  have hF_supp : HasCompactSupport F := by
    have hsub : Function.support F ⊆ (Icc (-1 / 2 : ℝ) (1 / 2)) ×ˢ (Icc (-1 / 4 : ℝ) (1 / 4)) := by
      intro p hp
      have hne : phiC p.2 * phiC (p.1 - p.2) ≠ 0 := by
        intro h0
        apply hp
        simp [F, h0]
      have hp2 : |p.2| < 1 / 4 := by
        by_contra hge
        push Not at hge
        exact hne (by simp [phiC, phi_eq_zero_of_abs_ge hge])
      have hp12 : |p.1 - p.2| < 1 / 4 := by
        by_contra hge
        push Not at hge
        exact hne (by simp [phiC, phi_eq_zero_of_abs_ge hge])
      have hp1 : |p.1| < 1 / 2 := by
        have htri : |p.1| ≤ |p.1 - p.2| + |p.2| := by
          simpa [sub_add_cancel] using abs_add_le (p.1 - p.2) p.2
        linarith
      exact ⟨⟨by linarith [(abs_lt.mp hp1).1], by linarith [(abs_lt.mp hp1).2]⟩,
             ⟨by linarith [(abs_lt.mp hp2).1], by linarith [(abs_lt.mp hp2).2]⟩⟩
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) hsub
  have hF_int : Integrable F (volume.prod volume) :=
    hF_cont.integrable_of_hasCompactSupport hF_supp
  have hstep1 : ∫ ξ : ℝ, Real.fourierChar (inner ℝ ξ u) • psi ξ =
      ∫ ξ : ℝ, ∫ y : ℝ, F (ξ, y) := by
    congr 1; ext ξ
    unfold psi
    simp only [F, Circle.smul_def, smul_eq_mul]
    rw [← MeasureTheory.integral_const_mul]
  rw [hstep1, MeasureTheory.integral_integral_swap hF_int]
  have hinner : ∀ y : ℝ, (∫ ξ : ℝ, F (ξ, y)) =
      (Real.fourierChar (inner ℝ y u) • phiC y) *
        ∫ z : ℝ, Real.fourierChar (inner ℝ z u) • phiC z := by
    intro y
    have hshift : (∫ ξ : ℝ, F (ξ, y)) = ∫ z : ℝ, F (z + y, y) :=
      (MeasureTheory.integral_add_right_eq_self (μ := volume) (fun ξ => F (ξ, y)) y).symm
    rw [hshift]
    have hrew : (fun z : ℝ => F (z + y, y)) =
        fun z : ℝ => (Real.fourierChar (inner ℝ y u) • phiC y) *
          (Real.fourierChar (inner ℝ z u) • phiC z) := by
      ext z
      simp only [F, add_sub_cancel_right, inner_add_left, AddChar.map_add_eq_mul,
        Circle.smul_def, Circle.coe_mul, smul_eq_mul]
      ring
    rw [hrew, MeasureTheory.integral_const_mul]
  simp_rw [hinner, MeasureTheory.integral_mul_const]

private lemma fourier_g_eq_psi : 𝓕 (fun u : ℝ => (g u : ℂ)) = psi := by
  have h_inv : 𝓕⁻ psi = fun u : ℝ => (g u : ℂ) := funext fourierInv_psi_eq
  rw [← h_inv]
  have hFpsi_int : Integrable (𝓕 psi) := by
    have h_eq : 𝓕 psi = fun u : ℝ => (g (-u) : ℂ) := by
      ext u
      rw [← fourierInv_psi_eq (-u), Real.fourierInv_eq, Real.fourier_eq]
      simp [inner_neg_right]
    rw [h_eq]
    have hg0 : Integrable (fun u : ℝ => (g u : ℂ)) := by
      simpa using g_pow_integrable 0
    exact hg0.comp_neg
  exact psi_continuous.fourier_fourierInv_eq psi_integrable hFpsi_int

private lemma fourier_const_smul (c : ℂ) (f0 : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun u : ℝ => c • f0 u) ξ = c • 𝓕 f0 ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← MeasureTheory.integral_smul]
  congr 1; ext u
  simp only [Circle.smul_def, smul_eq_mul]
  ring

private lemma fourier_sub {f1 f2 : ℝ → ℂ} (h1 : Integrable f1) (h2 : Integrable f2) (ξ : ℝ) :
    𝓕 (fun u : ℝ => f1 u - f2 u) ξ = 𝓕 f1 ξ - 𝓕 f2 ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hi1 : Integrable (fun v : ℝ => Real.fourierChar (-inner ℝ v ξ) • f1 v) :=
    (Real.fourierIntegral_convergent_iff ξ).mpr h1
  have hi2 : Integrable (fun v : ℝ => Real.fourierChar (-inner ℝ v ξ) • f2 v) :=
    (Real.fourierIntegral_convergent_iff ξ).mpr h2
  simp_rw [smul_sub]
  exact MeasureTheory.integral_sub hi1 hi2

private lemma fourier_sq_mul_g_eq_zero {ξ : ℝ} (hξ : 1 / 2 < |ξ|) :
    𝓕 (fun u : ℝ => ((u ^ 2 * g u : ℝ) : ℂ)) ξ = 0 := by
  have hiter := Real.iteratedDeriv_fourier (f := fun u : ℝ => (g u : ℂ)) (N := (2 : ℕ∞)) (n := 2)
    (fun k hk => g_pow_integrable k) le_rfl
  rw [fourier_g_eq_psi] at hiter
  have hscale : (fun u : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2 • (g u : ℂ)) =
      fun u : ℝ => (-4 * (Real.pi : ℂ) ^ 2) • ((u ^ 2 * g u : ℝ) : ℂ) := by
    ext u
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hI]
    ring
  rw [hscale] at hiter
  have hval := congrFun hiter ξ
  rw [fourier_const_smul] at hval
  have hzero : iteratedDeriv 2 psi ξ = 0 := by
    have hopen : IsOpen {x : ℝ | 1 / 2 < |x|} := isOpen_lt continuous_const continuous_abs
    have hev : psi =ᶠ[nhds ξ] 0 := by
      filter_upwards [hopen.mem_nhds hξ] with x hx
      exact psi_eq_zero_of_abs_gt hx
    rw [hev.iteratedDeriv_eq 2]
    simp [iteratedDeriv_const]
  rw [hzero, smul_eq_mul] at hval
  have hcne : (-4 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (mul_eq_zero.mp hval.symm).resolve_left hcne

private lemma fourier_shift_eq (f0 : ℝ → ℂ) (a ξ : ℝ) :
    𝓕 (fun t : ℝ => f0 (t - a)) ξ =
      Real.fourierChar (-inner ℝ a ξ) • 𝓕 f0 ξ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h1 : (∫ t : ℝ, Real.fourierChar (-inner ℝ t ξ) • f0 (t - a)) =
      ∫ u : ℝ, Real.fourierChar (-inner ℝ (u + a) ξ) • f0 u := by
    have := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun t : ℝ => Real.fourierChar (-inner ℝ t ξ) • f0 (t - a)) a
    simpa [add_sub_cancel_right] using this.symm
  rw [h1, Circle.smul_def, smul_eq_mul, ← MeasureTheory.integral_const_mul]
  congr 1; ext u
  simp only [inner_add_left, neg_add, AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul,
    smul_eq_mul]
  ring

end OMA.P_mo_486401

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486401.main) := by
  intro ⟨α, hα, h, hh_nonneg, hinterp⟩
  rcases hα with ⟨hα0, hα1⟩
  let g0 : ℝ → ℝ := fun u => (u ^ 2 - (α / 4) ^ 2) * OMA.P_mo_486401.g u
  let f : ℝ → ℝ := fun t => g0 (t - α / 2)
  have hf_cont : Continuous f := by
    have hg0_cont : Continuous g0 :=
      ((continuous_id.pow 2).sub continuous_const).mul OMA.P_mo_486401.g_continuous
    exact hg0_cont.comp (continuous_id.sub continuous_const)
  have hg_int0 : Integrable OMA.P_mo_486401.g := by
    have h0 := OMA.P_mo_486401.g_pow_integrable 0
    simp only [pow_zero, one_smul] at h0
    exact Complex.reCLM.integrable_comp h0
  have hg_int2 : Integrable (fun u : ℝ => u ^ 2 * OMA.P_mo_486401.g u) := by
    have h2 := OMA.P_mo_486401.g_pow_integrable 2
    have heq : (fun u : ℝ => u ^ 2 * OMA.P_mo_486401.g u) =
        fun u : ℝ => Complex.reCLM (u ^ 2 • (OMA.P_mo_486401.g u : ℂ)) := by
      ext u
      simp [Complex.reCLM_apply, Complex.real_smul, ← Complex.ofReal_pow]
    rw [heq]
    exact Complex.reCLM.integrable_comp h2
  have hg0_int : Integrable g0 := by
    have heq : g0 = fun u : ℝ => u ^ 2 * OMA.P_mo_486401.g u - (α / 4) ^ 2 * OMA.P_mo_486401.g u := by
      ext u; dsimp [g0]; ring
    rw [heq]
    exact hg_int2.sub (hg_int0.const_mul _)
  have hf_int : Integrable f := hg0_int.comp_sub_right (α / 2)
  have hf_supp : Function.support (𝓕 (fun t : ℝ => (f t : ℂ))) ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro ξ hξ
    by_contra hnot
    apply hξ
    have hgt : 1 / 2 < |ξ| := by
      rw [mem_Icc] at hnot
      rw [lt_abs]
      by_contra hle
      push Not at hle
      exact hnot ⟨by linarith, by linarith⟩
    change 𝓕 (fun t : ℝ => (g0 (t - α / 2) : ℂ)) ξ = 0
    rw [OMA.P_mo_486401.fourier_shift_eq (fun u : ℝ => (g0 u : ℂ)) (α / 2) ξ]
    have hg0_fourier : 𝓕 (fun u : ℝ => (g0 u : ℂ)) ξ = 0 := by
      have heq : (fun u : ℝ => (g0 u : ℂ)) =
          fun u : ℝ => ((u ^ 2 * OMA.P_mo_486401.g u : ℝ) : ℂ) -
            (((α / 4) ^ 2 : ℝ) : ℂ) • (OMA.P_mo_486401.g u : ℂ) := by
        ext u
        simp only [g0, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
        ring
      rw [heq]
      have hint1 : Integrable (fun u : ℝ => ((u ^ 2 * OMA.P_mo_486401.g u : ℝ) : ℂ)) :=
        Complex.ofRealCLM.integrable_comp hg_int2
      have hint2 : Integrable (fun u : ℝ => (((α / 4) ^ 2 : ℝ) : ℂ) • (OMA.P_mo_486401.g u : ℂ)) :=
        (Complex.ofRealCLM.integrable_comp hg_int0).smul (((α / 4) ^ 2 : ℝ) : ℂ)
      rw [OMA.P_mo_486401.fourier_sub hint1 hint2, OMA.P_mo_486401.fourier_const_smul,
        OMA.P_mo_486401.fourier_sq_mul_g_eq_zero hgt, OMA.P_mo_486401.fourier_g_eq_psi,
        OMA.P_mo_486401.psi_eq_zero_of_abs_gt hgt]
      simp
    simp [hg0_fourier]
  have heq_val := hinterp f hf_cont hf_int hf_supp (α / 2)
  have hf_neg : f (α / 2) < 0 := by
    have h1 : f (α / 2) = -((α / 4) ^ 2 * OMA.P_mo_486401.g 0) := by
      simp [f, g0]
    rw [h1]
    have hpos : 0 < (α / 4) ^ 2 * OMA.P_mo_486401.g 0 :=
      mul_pos (sq_pos_of_pos (by linarith)) OMA.P_mo_486401.g_zero_pos
    linarith
  have hf_nonneg : ∀ n : ℤ, 0 ≤ f (α * (n : ℝ)) := by
    intro n
    dsimp [f, g0]
    apply mul_nonneg _ (OMA.P_mo_486401.g_nonneg _)
    have hdist : α / 2 ≤ |α * (n : ℝ) - α / 2| := by
      have hfactor : α * (n : ℝ) - α / 2 = α * ((n : ℝ) - 1 / 2) := by ring
      rw [hfactor, abs_mul, abs_of_pos hα0]
      have hhalf : (1 / 2 : ℝ) ≤ |(n : ℝ) - 1 / 2| := by
        rcases le_or_gt n 0 with hn | hn
        · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hn1 : (1 : ℤ) ≤ n := hn
          have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          rw [abs_of_nonneg (by linarith)]
          linarith
      nlinarith
    have hsq : (α / 2) ^ 2 ≤ (α * (n : ℝ) - α / 2) ^ 2 := by
      rw [← sq_abs (α * (n : ℝ) - α / 2)]
      exact pow_le_pow_left₀ (by linarith) hdist 2
    nlinarith
  have hrhs_nonneg : 0 ≤ ∑' n : ℤ, h (α / 2 - α * (n : ℝ)) * f (α * (n : ℝ)) :=
    tsum_nonneg fun n => mul_nonneg (hh_nonneg _) (hf_nonneg n)
  linarith
