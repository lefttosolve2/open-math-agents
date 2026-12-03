import OMAReductions.R_Transcendental_transcendental_gamma_one_div_six_R2
import Mathlib

-- Credit: hexagonal lattice Weierstrass/Beta lemmas adapted from proofs/Bloch.landauConstant_upper_bound.lean (PR 10902 by @nijv) and proofs/Bloch.landauConstant_exact_value.R1.H1.lean (@LordMike)

open Complex Real Metric Set Filter Topology Function
open UpperHalfPlane hiding I
open ModularForm ModularGroup MatrixGroups EisensteinSeries Derivative PeriodPair

namespace TransGammaH2

noncomputable section

private def rhoC : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I

private lemma rhoC_re : rhoC.re = -1 / 2 := by
  simp [rhoC]

private lemma rhoC_im : rhoC.im = Real.sqrt 3 / 2 := by
  simp [rhoC]

private lemma rhoC_im_pos : 0 < rhoC.im := by
  rw [rhoC_im]
  positivity

private def rhoH : ℍ := ⟨rhoC, rhoC_im_pos⟩

private lemma rhoH_coe : (rhoH : ℂ) = rhoC := rfl

private lemma rhoC_sq_add_rhoC_add_one : rhoC ^ 2 + rhoC + 1 = 0 := by
  apply Complex.ext
  · simp [rhoC, sq]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [rhoC, sq]
    ring

private lemma rhoC_cube : rhoC ^ 3 = 1 := by
  linear_combination (rhoC - 1) * rhoC_sq_add_rhoC_add_one

private lemma rhoC_ne_zero : rhoC ≠ 0 := by
  intro h
  have := rhoC_cube
  rw [h] at this
  norm_num at this

private lemma conj_rhoC : starRingEnd ℂ rhoC = -1 - rhoC := by
  simp only [rhoC, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  apply Complex.ext
  · simp; ring
  · simp

private lemma rhoC_sub_conj : rhoC - starRingEnd ℂ rhoC = I * (Real.sqrt 3 : ℝ) := by
  rw [conj_rhoC]
  apply Complex.ext
  · simp [rhoC]; ring
  · simp [rhoC]

private lemma rhoC_ne_one : rhoC ≠ 1 := by
  intro h
  have := congr_arg Complex.im h
  simp [rhoC_im] at this

private lemma rhoC_sq_ne_one : rhoC ^ 2 ≠ 1 := by
  intro h
  have h1 : rhoC + 2 = 0 := by linear_combination rhoC_sq_add_rhoC_add_one - h
  have := congr_arg Complex.im h1
  simp [rhoC_im] at this

private lemma linearIndependent_one_rhoC : LinearIndependent ℝ ![(1 : ℂ), rhoC] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have ht : t = 0 := by simpa [rhoC_im] using congr_arg Complex.im hst
  subst ht
  have hre := congr_arg Complex.re hst
  simp at hre
  exact ⟨hre, rfl⟩

private def L0 : PeriodPair := ⟨1, rhoC, linearIndependent_one_rhoC⟩

private lemma one_mem_L0 : (1 : ℂ) ∈ L0.lattice := L0.ω₁_mem_lattice

private lemma rhoC_mem_L0 : rhoC ∈ L0.lattice := L0.ω₂_mem_lattice

private lemma mem_L0_iff {z : ℂ} : z ∈ L0.lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * rhoC = z := by
  simp [PeriodPair.mem_lattice, L0]

private lemma mul_rhoC_mem_L0 {l : ℂ} (hl : l ∈ L0.lattice) : rhoC * l ∈ L0.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_L0_iff.mp hl
  rw [mem_L0_iff]
  refine ⟨-n, m - n, ?_⟩
  push_cast
  linear_combination -(n : ℂ) * rhoC_sq_add_rhoC_add_one

private lemma conj_mem_L0 {l : ℂ} (hl : l ∈ L0.lattice) : starRingEnd ℂ l ∈ L0.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_L0_iff.mp hl
  rw [mem_L0_iff]
  refine ⟨m - n, -n, ?_⟩
  simp [conj_rhoC]
  ring

private def mulRhoEquiv : L0.lattice ≃ L0.lattice where
  toFun l := ⟨rhoC * l.1, mul_rhoC_mem_L0 l.2⟩
  invFun l := ⟨rhoC * (rhoC * l.1), mul_rhoC_mem_L0 (mul_rhoC_mem_L0 l.2)⟩
  left_inv l := by
    ext
    dsimp
    linear_combination l.1 * rhoC_cube
  right_inv l := by
    ext
    dsimp
    linear_combination l.1 * rhoC_cube

private def conjLatticeEquiv : L0.lattice ≃ L0.lattice where
  toFun l := ⟨starRingEnd ℂ l.1, conj_mem_L0 l.2⟩
  invFun l := ⟨starRingEnd ℂ l.1, conj_mem_L0 l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

private lemma L0_g2_eq_zero : L0.g₂ = 0 := by
  suffices h : L0.G 4 = 0 by simp [PeriodPair.g₂, h]
  have hG : L0.G 4 = (rhoC ^ 4)⁻¹ * L0.G 4 := by
    unfold PeriodPair.G
    conv_lhs => rw [← mulRhoEquiv.tsum_eq]
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp [mulRhoEquiv, mul_pow, mul_comm]
  have hr4 : rhoC ^ 4 = rhoC := by linear_combination rhoC * rhoC_cube
  rw [hr4] at hG
  have hG' : (rhoC - 1) * L0.G 4 = 0 := by
    have := congr_arg (rhoC * ·) hG
    simp [← mul_assoc, mul_inv_cancel₀ rhoC_ne_zero] at this
    linear_combination this
  exact (mul_eq_zero.mp hG').resolve_left (sub_ne_zero.mpr rhoC_ne_one)

private lemma E4_rhoH : ModularForm.E₄ rhoH = 0 := by
  let γ : SL(2, ℤ) := ModularGroup.S * ModularGroup.T
  have hγ_mem : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have hγ_act : γ • rhoH = rhoH := by
    rw [mul_smul, UpperHalfPlane.modular_T_smul, UpperHalfPlane.modular_S_smul]
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.coe_vadd, rhoH_coe]
    change (-(1 + rhoC))⁻¹ = rhoC
    exact inv_eq_of_mul_eq_one_right (by linear_combination -rhoC_sq_add_rhoC_add_one)
  have h10 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by decide
  have h11 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by decide
  have hdenom : UpperHalfPlane.denom γ rhoH = rhoC + 1 := by
    rw [UpperHalfPlane.denom]
    simp [h10, h11, rhoH_coe]
  have hsl := congr_fun (SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ hγ_mem) rhoH
  rw [show ((ModularForm.E₄ : ℍ → ℂ) ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ)) rhoH =
      ((ModularForm.E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ) rhoH from rfl,
    ModularForm.SL_slash_apply, hγ_act, hdenom] at hsl
  have hp4 : (rhoC + 1) ^ 4 = rhoC ^ 2 := by
    have h1 : rhoC + 1 = -rhoC ^ 2 := by linear_combination rhoC_sq_add_rhoC_add_one
    rw [h1]
    have : (-rhoC ^ 2) ^ 4 = rhoC ^ 8 := by ring
    rw [this]
    linear_combination (rhoC ^ 5 + rhoC ^ 2) * rhoC_cube
  have hne : rhoC + 1 ≠ 0 := by
    intro h; have := congr_arg Complex.im h; simp [rhoC_im] at this
  have hmul : ModularForm.E₄ rhoH * (rhoC ^ 2 - 1) = 0 := by
    have h2 : ModularForm.E₄ rhoH = ModularForm.E₄ rhoH * (rhoC + 1) ^ 4 := by
      have := congr_arg (· * (rhoC + 1) ^ 4) hsl
      rw [mul_assoc, ← zpow_natCast (rhoC + 1) 4, ← zpow_add₀ hne] at this
      simp at this
      exact this
    rw [hp4] at h2
    linear_combination -h2
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr rhoC_sq_ne_one)

private lemma E6_rhoH_sq : ModularForm.E₆ rhoH ^ 2 = -1728 * ModularForm.discriminant rhoH := by
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq rhoH
  rw [E4_rhoH] at h
  linear_combination 1728 * h

private lemma E6_rhoH_ne_zero : ModularForm.E₆ rhoH ≠ 0 := by
  intro h
  have hsq := E6_rhoH_sq
  rw [h] at hsq
  have hne : (-1728 : ℂ) * ModularForm.discriminant rhoH ≠ 0 :=
    mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero rhoH)
  exact hne (by simpa using hsq.symm)


private lemma L0_g3_eq : L0.g₃ = (8 * (Real.pi : ℂ) ^ 6 / 27) * ModularForm.E₆ rhoH := by
  have hG6 : L0.G 6 = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand 6 v rhoH := by
    unfold PeriodPair.G
    let e : (Fin 2 → ℤ) ≃ L0.lattice :=
      ((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).trans L0.latticeEquivProd.symm
    rw [← e.tsum_eq]
    refine tsum_congr fun v => ?_
    have hev : (e v : ℂ) = (v 0 : ℂ) * rhoC + (v 1 : ℂ) := by
      dsimp [e]
      rw [PeriodPair.latticeEquiv_symm_apply]
      simp [L0]
      ring
    simp [EisensteinSeries.eisSummand, hev, rhoH_coe, zpow_neg]
  have htsum := tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries (k := 6) (by norm_num) rhoH
  norm_num at htsum
  have hE6 : ModularForm.E₆ rhoH = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 6 rhoH := rfl
  rw [PeriodPair.g₃, hG6, htsum, OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.zeta_six, hE6]
  ring

private lemma L0_g3_ne_zero : L0.g₃ ≠ 0 := by
  rw [L0_g3_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hpi)) (by norm_num))
    E6_rhoH_ne_zero


private lemma conj_weierstrassP (z : ℂ) :
    starRingEnd ℂ (℘[L0] z) = ℘[L0] (starRingEnd ℂ z) := by
  have h1 := (L0.hasSum_weierstrassP z).map (starRingEnd ℂ) Complex.continuous_conj
  have h2 := conjLatticeEquiv.hasSum_iff.mpr (L0.hasSum_weierstrassP (starRingEnd ℂ z))
  refine h1.unique ?_
  convert h2 using 1
  ext l
  simp [conjLatticeEquiv]

private lemma conj_derivWeierstrassP (z : ℂ) :
    starRingEnd ℂ (℘'[L0] z) = ℘'[L0] (starRingEnd ℂ z) := by
  have h1 := (L0.hasSum_derivWeierstrassP z).map (starRingEnd ℂ) Complex.continuous_conj
  have h2 := conjLatticeEquiv.hasSum_iff.mpr (L0.hasSum_derivWeierstrassP (starRingEnd ℂ z))
  refine h1.unique ?_
  convert h2 using 1
  ext l
  simp [conjLatticeEquiv, map_ofNat]

private lemma weierstrassP_mul_rhoC (z : ℂ) : ℘[L0] (rhoC * z) = rhoC * ℘[L0] z := by
  have h1 := (L0.hasSum_weierstrassP z).mul_left rhoC
  have h2 := mulRhoEquiv.hasSum_iff.mpr (L0.hasSum_weierstrassP (rhoC * z))
  have heq : ((fun l : L0.lattice => 1 / (rhoC * z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2) ∘ mulRhoEquiv) =
      fun l : L0.lattice => rhoC * (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2) := by
    funext l
    have hinv : (rhoC ^ 2)⁻¹ = rhoC :=
      eq_inv_of_mul_eq_one_left (by linear_combination rhoC_cube) |>.symm
    change 1 / (rhoC * z - rhoC * l.1) ^ 2 - 1 / (rhoC * l.1) ^ 2 =
      rhoC * (1 / (z - l.1) ^ 2 - 1 / l.1 ^ 2)
    have hsub : rhoC * z - rhoC * l.1 = rhoC * (z - l.1) := by ring
    rw [hsub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv,
      ← mul_sub, hinv]
  rw [heq] at h2
  exact h2.unique h1

private def w1 : ℂ := I / (Real.sqrt 3 : ℝ)

private lemma w1_notMem_L0 : w1 ∉ L0.lattice := by
  intro hw
  obtain ⟨m, n, hmn⟩ := mem_L0_iff.mp hw
  have him := congr_arg Complex.im hmn
  simp [w1, rhoC_im] at him
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3n : (n : ℝ) * 3 = 2 := by
    have := congr_arg (· * (2 * Real.sqrt 3)) him
    field_simp [hpos.ne'] at this
    nlinarith [hsq]
  have h3n_int : n * 3 = 2 := by exact_mod_cast h3n
  omega

private lemma rhoC_mul_w1_sub_w1_mem_L0 : rhoC * w1 - w1 ∈ L0.lattice := by
  have h : rhoC * w1 - w1 = -1 - rhoC := by
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · simp [w1, rhoC]
      field_simp [hpos.ne']
      nlinarith [hsq]
    · simp [w1, rhoC]
      field_simp [hpos.ne']
      nlinarith [hsq]
  rw [h]
  exact sub_mem (neg_mem one_mem_L0) rhoC_mem_L0

private lemma weierstrassP_w1 : ℘[L0] w1 = 0 := by
  have h1 : ℘[L0] (rhoC * w1) = ℘[L0] w1 := by
    have heq : rhoC * w1 = w1 + (rhoC * w1 - w1) := by ring
    rw [heq]
    exact L0.weierstrassP_add_coe w1 ⟨rhoC * w1 - w1, rhoC_mul_w1_sub_w1_mem_L0⟩
  rw [weierstrassP_mul_rhoC] at h1
  have h2 : (rhoC - 1) * ℘[L0] w1 = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr rhoC_ne_one)

private lemma derivWeierstrassP_w1_sq : ℘'[L0] w1 ^ 2 = -L0.g₃ := by
  have h := L0.derivWeierstrassP_sq w1 w1_notMem_L0
  rw [weierstrassP_w1, L0_g2_eq_zero] at h
  simpa using h

private lemma derivWeierstrassP_w1_ne_zero : ℘'[L0] w1 ≠ 0 := by
  intro h
  have hsq := derivWeierstrassP_w1_sq
  rw [h] at hsq
  exact L0_g3_ne_zero (by linear_combination hsq)

private lemma deriv_derivWeierstrassP_eq (z : ℂ) (hz : z ∉ L0.lattice) :
    deriv ℘'[L0] z = 6 * ℘[L0] z ^ 2 := by
  let U : Set ℂ := (L0.lattice : Set ℂ)ᶜ
  have hU_open : IsOpen U := L0.isClosed_lattice.isOpen_compl
  have hU_conn : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (countable_of_Lindelof_of_discrete (X := L0.lattice))).isPreconnected
  have h_ana1 : AnalyticOnNhd ℂ (deriv ℘'[L0]) U := L0.analyticOnNhd_derivWeierstrassP.deriv
  have h_ana2 : AnalyticOnNhd ℂ (fun w => 6 * ℘[L0] w ^ 2) U := by
    intro w hw
    exact analyticAt_const.mul ((L0.analyticOnNhd_weierstrassP w hw).pow 2)
  have h_prod_zero : ∀ w ∈ U, 2 * ℘'[L0] w * (deriv ℘'[L0] w - 6 * ℘[L0] w ^ 2) = 0 := by
    intro w hw
    have hwp : HasDerivAt ℘[L0] (℘'[L0] w) w := by
      have hd := (L0.differentiableOn_weierstrassP.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
      rwa [L0.deriv_weierstrassP] at hd
    have hwp' : HasDerivAt ℘'[L0] (deriv ℘'[L0] w) w :=
      (L0.differentiableOn_derivWeierstrassP.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    have hL : HasDerivAt (fun x => ℘'[L0] x ^ 2) (2 * ℘'[L0] w * deriv ℘'[L0] w) w := by
      refine (hwp'.fun_pow 2).congr_deriv ?_
      ring
    have hR : HasDerivAt (fun x => 4 * ℘[L0] x ^ 3 - L0.g₃) (12 * ℘[L0] w ^ 2 * ℘'[L0] w) w := by
      refine (((hwp.fun_pow 3).const_mul (4 : ℂ)).sub_const L0.g₃).congr_deriv ?_
      ring
    have hev : (fun x => ℘'[L0] x ^ 2) =ᶠ[𝓝 w] (fun x => 4 * ℘[L0] x ^ 3 - L0.g₃) := by
      filter_upwards [hU_open.mem_nhds hw] with x hx
      simpa [L0_g2_eq_zero] using L0.derivWeierstrassP_sq x hx
    have hder := (hL.congr_of_eventuallyEq hev.symm).unique hR
    linear_combination hder
  have hev_eq : deriv ℘'[L0] =ᶠ[𝓝 w1] fun w => 6 * ℘[L0] w ^ 2 := by
    have hcont : ContinuousAt ℘'[L0] w1 :=
      (L0.differentiableOn_derivWeierstrassP.differentiableAt (hU_open.mem_nhds w1_notMem_L0)).continuousAt
    have hne : ∀ᶠ w in 𝓝 w1, ℘'[L0] w ≠ 0 :=
      hcont.eventually_ne derivWeierstrassP_w1_ne_zero
    filter_upwards [hU_open.mem_nhds w1_notMem_L0, hne] with w hw hwn
    have hp := h_prod_zero w hw
    have h2n : 2 * ℘'[L0] w ≠ 0 := mul_ne_zero (by norm_num) hwn
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left h2n)
  exact h_ana1.eqOn_of_preconnected_of_eventuallyEq h_ana2 hU_conn w1_notMem_L0 hev_eq hz

private lemma half_notMem_L0 : (1 / 2 : ℂ) ∉ L0.lattice := L0.ω₁_div_two_notMem_lattice

private lemma derivWeierstrassP_half : ℘'[L0] (1 / 2 : ℂ) = 0 := by
  have h1 : ℘'[L0] (1 / 2 : ℂ) = ℘'[L0] (-(1 / 2 : ℂ)) := by
    have : (1 / 2 : ℂ) = -(1 / 2 : ℂ) + (1 : ℂ) := by ring
    conv_lhs => rw [this]
    exact L0.derivWeierstrassP_add_coe (-(1 / 2 : ℂ)) ⟨1, one_mem_L0⟩
  rw [L0.derivWeierstrassP_neg] at h1
  linear_combination h1 / 2

private lemma weierstrassP_ofReal_im (x : ℝ) : (℘[L0] (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, conj_weierstrassP, Complex.conj_ofReal]

private lemma derivWeierstrassP_ofReal_im (x : ℝ) : (℘'[L0] (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, conj_derivWeierstrassP, Complex.conj_ofReal]

private def e1 : ℝ := (℘[L0] (1 / 2 : ℂ)).re

private lemma weierstrassP_half_eq : ℘[L0] (1 / 2 : ℂ) = (e1 : ℂ) := by
  apply Complex.ext
  · simp [e1]
  · simpa using weierstrassP_ofReal_im (1 / 2 : ℝ)

private lemma L0_g3_eq_four_e1_cube : L0.g₃ = 4 * (e1 : ℂ) ^ 3 := by
  have h := L0.derivWeierstrassP_sq (1 / 2 : ℂ) half_notMem_L0
  rw [derivWeierstrassP_half, weierstrassP_half_eq, L0_g2_eq_zero] at h
  linear_combination h

private lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have hg := L0_g3_eq_four_e1_cube
  rw [h] at hg
  exact L0_g3_ne_zero (by simpa using hg)

private lemma I_mul_notMem_L0 {y : ℝ} (hy0 : 0 < y) (hy1 : y < Real.sqrt 3) :
    I * (y : ℂ) ∉ L0.lattice := by
  intro hm
  obtain ⟨m, n, hmn⟩ := mem_L0_iff.mp hm
  have hre := congr_arg Complex.re hmn
  have him := congr_arg Complex.im hmn
  simp [rhoC_re, rhoC_im] at hre him
  have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by linarith
  have hn_int : n = 2 * m := by exact_mod_cast hn_eq
  rw [hn_int] at him
  push_cast at him
  have hm_eq : (m : ℝ) * Real.sqrt 3 = y := by linarith
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hm0 : (0 : ℝ) < m := by nlinarith
  have hm1 : (m : ℝ) < 1 := by nlinarith
  have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
  have hm1' : m < (1 : ℤ) := by exact_mod_cast hm1
  omega

private lemma e1_pos : 0 < e1 := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let h : ℝ → ℝ := fun y => (℘[L0] (I * (y : ℂ))).re
  let h' : ℝ → ℝ := fun y => (I * ℘'[L0] (I * (y : ℂ))).re
  have him_h : ∀ y : ℝ, (℘[L0] (I * (y : ℂ))).im = 0 := by
    intro y
    rw [← Complex.conj_eq_iff_im, conj_weierstrassP]
    simp [L0.weierstrassP_neg]
  have hh_deriv : ∀ y ∈ Ioo (0 : ℝ) (Real.sqrt 3), HasDerivAt h (h' y) y := by
    intro y hy
    have hnot : I * (y : ℂ) ∉ L0.lattice := I_mul_notMem_L0 hy.1 hy.2
    have hwp : HasDerivAt ℘[L0] (℘'[L0] (I * (y : ℂ))) (I * (y : ℂ)) := by
      have hd := (L0.differentiableOn_weierstrassP.differentiableAt
        (L0.isClosed_lattice.isOpen_compl.mem_nhds hnot)).hasDerivAt
      rwa [L0.deriv_weierstrassP] at hd
    have hlin : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul I
    have hcomp : HasDerivAt (fun t : ℝ => ℘[L0] (I * (t : ℂ))) (I * ℘'[L0] (I * (y : ℂ))) y := by
      refine (hwp.scomp y hlin).congr_deriv ?_
      simp [smul_eq_mul]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcomp
  have hh'_deriv : ∀ y ∈ Ioo (0 : ℝ) (Real.sqrt 3), HasDerivAt h' (-6 * h y ^ 2) y := by
    intro y hy
    have hnot : I * (y : ℂ) ∉ L0.lattice := I_mul_notMem_L0 hy.1 hy.2
    have hwp' : HasDerivAt ℘'[L0] (6 * ℘[L0] (I * (y : ℂ)) ^ 2) (I * (y : ℂ)) := by
      have hd := (L0.differentiableOn_derivWeierstrassP.differentiableAt
        (L0.isClosed_lattice.isOpen_compl.mem_nhds hnot)).hasDerivAt
      rwa [deriv_derivWeierstrassP_eq _ hnot] at hd
    have hlin : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul I
    have hcomp : HasDerivAt (fun t : ℝ => I * ℘'[L0] (I * (t : ℂ)))
        (-6 * ℘[L0] (I * (y : ℂ)) ^ 2) y := by
      refine ((hwp'.scomp y hlin).const_mul I).congr_deriv ?_
      simp only [smul_eq_mul]
      calc I * (I * (6 * ℘[L0] (I * ↑y) ^ 2))
          = (I * I) * (6 * ℘[L0] (I * ↑y) ^ 2) := by ring
        _ = -6 * ℘[L0] (I * ↑y) ^ 2 := by rw [Complex.I_mul_I]; ring
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcomp
    refine hre.congr_deriv ?_
    have hreal : ℘[L0] (I * (y : ℂ)) = (h y : ℂ) := by
      apply Complex.ext <;> simp [h, him_h y]
    simp only [Complex.reCLM_apply, hreal]
    norm_cast
  have hh'_anti : AntitoneOn h' (Ioo 0 (Real.sqrt 3)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.sqrt 3)) ?_ ?_ ?_
    · exact fun y hy => (hh'_deriv y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hh'_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hh'_deriv y (interior_subset hy)).deriv]
      nlinarith [sq_nonneg (h y)]
  have hmid_mem : Real.sqrt 3 / 2 ∈ Ioo (0 : ℝ) (Real.sqrt 3) := ⟨by positivity, by linarith⟩
  have hmid_eq : I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) + rhoC := by
    apply Complex.ext
    · simp [rhoC]; ring
    · simp [rhoC]
  have hh'_mid : h' (Real.sqrt 3 / 2) = 0 := by
    dsimp [h']
    rw [hmid_eq, L0.derivWeierstrassP_add_coe (1 / 2 : ℂ) ⟨rhoC, rhoC_mem_L0⟩,
      derivWeierstrassP_half, mul_zero, zero_re]
  have hh_mid : h (Real.sqrt 3 / 2) = e1 := by
    dsimp [h, e1]
    rw [hmid_eq, L0.weierstrassP_add_coe (1 / 2 : ℂ) ⟨rhoC, rhoC_mem_L0⟩]
  have hh_mono : MonotoneOn h (Ioc 0 (Real.sqrt 3 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.sqrt 3 / 2)) ?_ ?_ ?_
    · intro y hy
      exact (hh_deriv y ⟨hy.1, lt_of_le_of_lt hy.2 hmid_mem.2⟩).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioc] at hy
      exact (hh_deriv y ⟨hy.1, lt_trans hy.2 hmid_mem.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ioc] at hy
      have hy_mem : y ∈ Ioo (0 : ℝ) (Real.sqrt 3) := ⟨hy.1, lt_trans hy.2 hmid_mem.2⟩
      rw [(hh_deriv y hy_mem).deriv, ← hh'_mid]
      exact hh'_anti hy_mem hmid_mem hy.2.le
  have h13_le : 1 / Real.sqrt 3 ≤ Real.sqrt 3 / 2 := by
    rw [div_le_div_iff₀ hpos3 (by norm_num)]
    nlinarith [hsq3]
  have h13_mem : 1 / Real.sqrt 3 ∈ Ioc (0 : ℝ) (Real.sqrt 3 / 2) := ⟨by positivity, h13_le⟩
  have hmid_mem' : Real.sqrt 3 / 2 ∈ Ioc (0 : ℝ) (Real.sqrt 3 / 2) := ⟨by positivity, le_rfl⟩
  have h13_zero : h (1 / Real.sqrt 3) = 0 := by
    dsimp [h]
    have : I * ((1 / Real.sqrt 3 : ℝ) : ℂ) = w1 := by
      simp [w1, div_eq_mul_inv]
    rw [this, weierstrassP_w1, zero_re]
  have hle : 0 ≤ e1 := by
    rw [← h13_zero, ← hh_mid]
    exact hh_mono h13_mem hmid_mem' h13_le
  exact lt_of_le_of_ne hle e1_ne_zero.symm

private lemma real_notMem_L0 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : (x : ℂ) ∉ L0.lattice := by
  intro hm
  obtain ⟨m, n, hmn⟩ := mem_L0_iff.mp hm
  have hn : n = 0 := by simpa [rhoC_im] using congr_arg Complex.im hmn
  subst hn
  have hre := congr_arg Complex.re hmn
  simp at hre
  have hm0 : (0 : ℤ) < m := by exact_mod_cast (hre.symm ▸ hx0 : (0 : ℝ) < m)
  have hm1 : m < (1 : ℤ) := by exact_mod_cast (hre.symm ▸ hx1 : (m : ℝ) < 1)
  omega

private def wpR (x : ℝ) : ℝ := (℘[L0] (x : ℂ)).re
private def wpR' (x : ℝ) : ℝ := (℘'[L0] (x : ℂ)).re

private lemma wpR_coe (x : ℝ) : ℘[L0] (x : ℂ) = (wpR x : ℂ) := by
  apply Complex.ext <;> simp [wpR, weierstrassP_ofReal_im]

private lemma wpR'_coe (x : ℝ) : ℘'[L0] (x : ℂ) = (wpR' x : ℂ) := by
  apply Complex.ext <;> simp [wpR', derivWeierstrassP_ofReal_im]

private lemma hasDerivAt_wpR {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt wpR (wpR' x) x := by
  have hnot := real_notMem_L0 hx0 hx1
  have hwp : HasDerivAt ℘[L0] (℘'[L0] (x : ℂ)) (x : ℂ) := by
    have hd := (L0.differentiableOn_weierstrassP.differentiableAt
      (L0.isClosed_lattice.isOpen_compl.mem_nhds hnot)).hasDerivAt
    rwa [L0.deriv_weierstrassP] at hd
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hwp.comp_ofReal

private lemma hasDerivAt_wpR' {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt wpR' (6 * wpR x ^ 2) x := by
  have hnot := real_notMem_L0 hx0 hx1
  have hwp' : HasDerivAt ℘'[L0] (6 * ℘[L0] (x : ℂ) ^ 2) (x : ℂ) := by
    have hd := (L0.differentiableOn_derivWeierstrassP.differentiableAt
      (L0.isClosed_lattice.isOpen_compl.mem_nhds hnot)).hasDerivAt
    rwa [deriv_derivWeierstrassP_eq _ hnot] at hd
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hwp'.comp_ofReal
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, wpR_coe]
  norm_cast

private lemma wpR'_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    wpR' x ^ 2 = 4 * wpR x ^ 3 - 4 * e1 ^ 3 := by
  have h := L0.derivWeierstrassP_sq (x : ℂ) (real_notMem_L0 hx0 hx1)
  rw [wpR_coe, wpR'_coe, L0_g2_eq_zero, L0_g3_eq_four_e1_cube] at h
  norm_cast at h
  linarith

private lemma wpR_gt_e1_and_wpR'_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    e1 < wpR x ∧ wpR' x < 0 := by
  have hmono' : MonotoneOn wpR' (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun t ht => (hasDerivAt_wpR' ht.1 ht.2).continuousAt.continuousWithinAt
    · exact fun t ht => (hasDerivAt_wpR' (interior_subset ht).1 (interior_subset ht).2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hasDerivAt_wpR' (interior_subset ht).1 (interior_subset ht).2).deriv]
      positivity
  have hhalf_zero : wpR' (1 / 2) = 0 := by
    dsimp [wpR']
    norm_num [derivWeierstrassP_half]
  have hanti : AntitoneOn wpR (Ioc 0 (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2)) ?_ ?_ ?_
    · exact fun t ht => (hasDerivAt_wpR ht.1 (by linarith [ht.2])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hasDerivAt_wpR ht.1 (by linarith [ht.2])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_wpR ht.1 (by linarith [ht.2])).deriv, ← hhalf_zero]
      exact hmono' ⟨ht.1, by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ ht.2.le
  have hge_e1 : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), e1 ≤ wpR t := by
    intro t ht
    have h12 : wpR (1 / 2) = e1 := by simp [wpR, e1]
    rw [← h12]
    exact hanti ht ⟨by norm_num, le_rfl⟩ ht.2
  have hstrict' : StrictMonoOn wpR' (Ioc 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 2)) ?_ ?_
    · exact fun t ht => (hasDerivAt_wpR' ht.1 (by linarith [ht.2])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_wpR' ht.1 (by linarith [ht.2])).deriv]
      have := hge_e1 t ⟨ht.1, ht.2.le⟩
      nlinarith [e1_pos]
  have hwp'_neg : wpR' x < 0 := by
    rw [← hhalf_zero]
    exact hstrict' ⟨hx0, hx1.le⟩ ⟨by norm_num, le_rfl⟩ hx1
  have hstrict : StrictAntiOn wpR (Ioc 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (1 / 2)) ?_ ?_
    · exact fun t ht => (hasDerivAt_wpR ht.1 (by linarith [ht.2])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_wpR ht.1 (by linarith [ht.2])).deriv, ← hhalf_zero]
      exact hstrict' ⟨ht.1, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2
  have hwp_gt : e1 < wpR x := by
    have h12 : wpR (1 / 2) = e1 := by simp [wpR, e1]
    rw [← h12]
    exact hstrict ⟨hx0, hx1.le⟩ ⟨by norm_num, le_rfl⟩ hx1
  exact ⟨hwp_gt, hwp'_neg⟩

private lemma wpR'_eq_neg_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    wpR' x = -Real.sqrt (4 * wpR x ^ 3 - 4 * e1 ^ 3) := by
  have hsq := wpR'_sq hx0 (by linarith)
  have hneg := (wpR_gt_e1_and_wpR'_neg hx0 hx1).2
  have hnn : 0 ≤ 4 * wpR x ^ 3 - 4 * e1 ^ 3 := by nlinarith [sq_nonneg (wpR' x)]
  have h2 : (-wpR' x) ^ 2 = (Real.sqrt (4 * wpR x ^ 3 - 4 * e1 ^ 3)) ^ 2 := by
    rw [Real.sq_sqrt hnn]
    linarith
  have hpos1 : 0 ≤ -wpR' x := by linarith
  have hpos2 : 0 ≤ Real.sqrt (4 * wpR x ^ 3 - 4 * e1 ^ 3) := Real.sqrt_nonneg _
  have := (sq_eq_sq₀ hpos1 hpos2).mp h2
  linarith


private lemma betaIntegral_one_sixth_half_eq :
    Complex.betaIntegral (1 / 6) (1 / 2) = ((3 * Real.sqrt e1 : ℝ) : ℂ) := by
  have he1_pos : 0 < e1 := e1_pos
  let phi : ℝ → ℝ := fun x => if x = 0 then 0 else (e1 / wpR x) ^ 3
  let phi' : ℝ → ℝ := fun x =>
    6 * Real.sqrt e1 * phi x ^ (5 / 6 : ℝ) * (1 - phi x) ^ (1 / 2 : ℝ)
  let g : ℝ → ℝ := fun s => s ^ (-5 / 6 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ)
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hphi_half : phi (1 / 2) = 1 := by
    have h12 : wpR (1 / 2) = e1 := by simp [wpR, e1]
    dsimp only [phi]
    rw [if_neg (by norm_num : (1 / 2 : ℝ) ≠ 0), h12, div_self e1_ne_zero, one_pow]
  have hphi_Ioo : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), 0 < phi x ∧ phi x < 1 := by
    intro x hx
    have hgt := (wpR_gt_e1_and_wpR'_neg hx.1 hx.2).1
    have hwp_pos : 0 < wpR x := lt_trans he1_pos hgt
    have hne : x ≠ 0 := hx.1.ne'
    simp only [phi, if_neg hne]
    refine ⟨by positivity, ?_⟩
    have hlt1 : e1 / wpR x < 1 := (div_lt_one hwp_pos).mpr hgt
    have hnn : 0 ≤ e1 / wpR x := by positivity
    nlinarith [sq_nonneg (e1 / wpR x)]
  have hphi_cont : ContinuousOn phi (uIcc 0 (1 / 2)) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      let denomR : ℝ → ℝ := fun t => ((t : ℂ) ^ 2 * ℘[L0 - (0 : ℂ)] (t : ℂ) + 1).re
      have hdenom_cont : ContinuousAt denomR 0 := by
        have ha : ContinuousAt (fun z : ℂ => z ^ 2 * ℘[L0 - (0 : ℂ)] z + 1) 0 := by
          have h0 := (L0.analyticAt_weierstrassPExcept (0 : ℂ)).continuousAt
          exact ((continuous_pow 2).continuousAt.mul h0).add continuousAt_const
        have hcomp : ContinuousAt (fun t : ℝ => (t : ℂ) ^ 2 * ℘[L0 - (0 : ℂ)] (t : ℂ) + 1) 0 :=
          ContinuousAt.comp (g := fun z : ℂ => z ^ 2 * ℘[L0 - (0 : ℂ)] z + 1)
            ha Complex.continuous_ofReal.continuousAt
        exact Complex.continuous_re.continuousAt.comp hcomp
      have hdenom0 : denomR 0 = 1 := by simp [denomR]
      let aux : ℝ → ℝ := fun t => (e1 * t ^ 2 / denomR t) ^ 3
      have haux_cont : ContinuousAt aux 0 := by
        refine ((ContinuousAt.div ?_ hdenom_cont (by rw [hdenom0]; norm_num)).pow 3)
        fun_prop
      have heq_on : Set.EqOn phi aux (Icc 0 (1 / 2)) := by
        intro t ht
        by_cases ht0 : t = 0
        · simp [phi, aux, ht0]
        · have hadd := L0.weierstrassPExcept_add 0 (t : ℂ)
          have hmul : (t : ℂ) ^ 2 * ℘[L0] (t : ℂ) = (t : ℂ) ^ 2 * ℘[L0 - (0 : ℂ)] (t : ℂ) + 1 := by
            rw [← hadd]
            simp only [Submodule.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, div_zero, sub_zero]
            have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
            field_simp [htc]
          have hden_eq : denomR t = t ^ 2 * wpR t := by
            dsimp only [denomR, wpR]
            rw [← hmul, wpR_coe]
            norm_cast
          simp only [phi, aux, if_neg ht0, hden_eq]
          congr 1
          field_simp [ht0]
      exact (haux_cont.continuousWithinAt).congr heq_on (heq_on ⟨le_rfl, by norm_num⟩)
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hwp_cont : ContinuousAt wpR x := (hasDerivAt_wpR hx_pos (by linarith [hx.2])).continuousAt
      have hwp_ne : wpR x ≠ 0 := by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · have : wpR (1 / 2) = e1 := by simp [wpR, e1]
          rw [this]; exact e1_ne_zero
        · exact (lt_trans he1_pos (wpR_gt_e1_and_wpR'_neg hx_pos hlt).1).ne'
      have hcont : ContinuousAt (fun t => (e1 / wpR t) ^ 3) x :=
        (continuousAt_const.div hwp_cont hwp_ne).pow 3
      have hev : phi =ᶠ[𝓝 x] fun t => (e1 / wpR t) ^ 3 := by
        filter_upwards [isOpen_ne.mem_nhds hx0] with t ht
        simp [phi, ht]
      exact (hcont.congr hev.symm).continuousWithinAt
  have hphi_deriv : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt phi (phi' x) x := by
    intro x hx
    have hgt := (wpR_gt_e1_and_wpR'_neg hx.1 hx.2).1
    have hwp_pos : 0 < wpR x := lt_trans he1_pos hgt
    have hphi_val : phi x = (e1 / wpR x) ^ 3 := if_neg hx.1.ne'
    have h01 := hphi_Ioo x hx
    have hd1 : HasDerivAt (fun t => (e1 / wpR t) ^ 3)
        (-3 * e1 ^ 3 * wpR' x / wpR x ^ 4) x := by
      have hdiv : HasDerivAt (fun t => e1 / wpR t) (-(e1 * wpR' x) / wpR x ^ 2) x := by
        refine ((hasDerivAt_const x e1).fun_div (hasDerivAt_wpR hx.1 (by linarith [hx.2]))
          hwp_pos.ne').congr_deriv ?_
        ring
      refine (hdiv.fun_pow 3).congr_deriv ?_
      rw [div_pow]
      field_simp [hwp_pos.ne']
      ring
    have hev : phi =ᶠ[𝓝 x] fun t => (e1 / wpR t) ^ 3 := by
      filter_upwards [isOpen_ne.mem_nhds hx.1.ne'] with t ht
      simp [phi, ht]
    have hd2 : HasDerivAt phi (-3 * e1 ^ 3 * wpR' x / wpR x ^ 4) x :=
      hd1.congr_of_eventuallyEq hev
    refine hd2.congr_deriv ?_
    rw [wpR'_eq_neg_sqrt hx.1 hx.2]
    have hL_nn : 0 ≤ phi' x := by
      dsimp [phi']
      have h1 : 0 ≤ phi x ^ (5 / 6 : ℝ) := Real.rpow_nonneg h01.1.le _
      have h2 : 0 ≤ (1 - phi x) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr h01.2.le) _
      positivity
    have hR_nn : 0 ≤ -3 * e1 ^ 3 * -Real.sqrt (4 * wpR x ^ 3 - 4 * e1 ^ 3) / wpR x ^ 4 := by
      have : -3 * e1 ^ 3 * -Real.sqrt (4 * wpR x ^ 3 - 4 * e1 ^ 3) =
          3 * e1 ^ 3 * Real.sqrt (4 * wpR x ^ 3 - 4 * e1 ^ 3) := by ring
      rw [this]
      positivity
    refine (pow_left_inj₀ hR_nn hL_nn (by norm_num : 6 ≠ 0)).mp ?_
    have hcube_le : e1 ^ 3 ≤ wpR x ^ 3 := pow_le_pow_left₀ he1_pos.le hgt.le 3
    have hp1 : (phi x ^ (5 / 6 : ℝ)) ^ 6 = phi x ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h01.1.le]
      norm_num
    have hp2 : ((1 - phi x) ^ (1 / 2 : ℝ)) ^ 6 = (1 - phi x) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr h01.2.le)]
      norm_num
    have hp3 : (Real.sqrt e1) ^ 6 = e1 ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt he1_pos.le]
    have hp4 : (Real.sqrt (4 * wpR x ^ 3 - 4 * e1 ^ 3)) ^ 6 = (4 * wpR x ^ 3 - 4 * e1 ^ 3) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
    have hLHS6 : (-3 * e1 ^ 3 * -Real.sqrt (4 * wpR x ^ 3 - 4 * e1 ^ 3) / wpR x ^ 4) ^ 6 =
        (3 * e1 ^ 3) ^ 6 * (4 * wpR x ^ 3 - 4 * e1 ^ 3) ^ 3 / (wpR x ^ 4) ^ 6 := by
      rw [div_pow, show (-3 * e1 ^ 3 * -Real.sqrt (4 * wpR x ^ 3 - 4 * e1 ^ 3)) ^ 6 =
        (3 * e1 ^ 3) ^ 6 * (Real.sqrt (4 * wpR x ^ 3 - 4 * e1 ^ 3)) ^ 6 by ring, hp4]
    have hRHS6 : (phi' x) ^ 6 = 6 ^ 6 * e1 ^ 3 * (e1 ^ 3 / wpR x ^ 3) ^ 5 *
        (1 - e1 ^ 3 / wpR x ^ 3) ^ 3 := by
      dsimp [phi']
      rw [mul_pow, mul_pow, mul_pow, hp1, hp2, hp3, hphi_val, div_pow]
    rw [hLHS6, hRHS6]
    field_simp [hwp_pos.ne']
    ring
  have hphi'_nn : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ phi' x := by
    intro x hx
    have h01 := hphi_Ioo x hx
    dsimp [phi']
    have h1 : 0 ≤ phi x ^ (5 / 6 : ℝ) := Real.rpow_nonneg h01.1.le _
    have h2 : 0 ≤ (1 - phi x) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr h01.2.le) _
    positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    hphi_cont (by simpa [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hphi_deriv)
    (by simpa [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hphi'_nn)
  rw [hphi0, hphi_half] at hsub
  have hconst_int : (∫ x in (0 : ℝ)..(1 / 2), (g ∘ phi) x * phi' x) = 3 * Real.sqrt e1 := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / 2), (g ∘ phi) x * phi' x =
        ∫ x in (0 : ℝ)..(1 / 2), (6 * Real.sqrt e1) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne_ae : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (1 / 2 : ℝ) := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne_ae] with x hxne hx
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      have hx_oo : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩
      have h01 := hphi_Ioo x hx_oo
      simp only [Function.comp_apply, g, phi']
      have hp1 : phi x ^ (-5 / 6 : ℝ) * phi x ^ (5 / 6 : ℝ) = 1 := by
        rw [← Real.rpow_add h01.1]
        norm_num
      have hp2 : (1 - phi x) ^ (-1 / 2 : ℝ) * (1 - phi x) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add (sub_pos.mpr h01.2)]
        norm_num
      calc phi x ^ (-5 / 6 : ℝ) * (1 - phi x) ^ (-1 / 2 : ℝ) *
            (6 * Real.sqrt e1 * phi x ^ (5 / 6 : ℝ) * (1 - phi x) ^ (1 / 2 : ℝ))
          = 6 * Real.sqrt e1 * (phi x ^ (-5 / 6 : ℝ) * phi x ^ (5 / 6 : ℝ)) *
            ((1 - phi x) ^ (-1 / 2 : ℝ) * (1 - phi x) ^ (1 / 2 : ℝ)) := by ring
        _ = 6 * Real.sqrt e1 := by rw [hp1, hp2]; ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hreal_int : ∫ s in (0 : ℝ)..1, g s = 3 * Real.sqrt e1 := by
    rw [← hsub, hconst_int]
  rw [← hreal_int, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  refine intervalIntegral.integral_congr_ae ?_
  have hne_ae : ∀ᵐ s ∂MeasureTheory.volume, s ≠ (1 : ℝ) := by
    rw [MeasureTheory.ae_iff]; simp
  filter_upwards [hne_ae] with s hsne hs
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
  have hs1 : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hsne)
  simp only [g, Complex.ofReal_mul]
  rw [show (1 / 6 : ℂ) - 1 = ((-5 / 6 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow hs.1.le,
    show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hs1.le]

private lemma rho_coe_eq_rhoC : (UpperHalfPlane.ρ : ℂ) = rhoC := by
  apply Complex.ext <;> norm_num [UpperHalfPlane.ρ, rhoC]

private lemma linearIndependent_rho_one : LinearIndependent ℝ ![(UpperHalfPlane.ρ : ℂ), (1 : ℂ)] := by
  rw [rho_coe_eq_rhoC, LinearIndependent.pair_iff]
  intro s t hst
  have hs : s = 0 := by simpa [rhoC_im] using congr_arg Complex.im hst
  subst hs
  have hre := congr_arg Complex.re hst
  simp at hre
  exact ⟨rfl, hre⟩

private def L_target : PeriodPair := ⟨(UpperHalfPlane.ρ : ℂ), 1, linearIndependent_rho_one⟩

private lemma mem_L_target_iff_mem_L0 (z : ℂ) : z ∈ L_target.lattice ↔ z ∈ L0.lattice := by
  simp only [PeriodPair.mem_lattice, L_target, L0, rho_coe_eq_rhoC]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by ring⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by ring⟩

private def latTargetEquiv : L_target.lattice ≃ L0.lattice where
  toFun l := ⟨l.1, (mem_L_target_iff_mem_L0 l.1).mp l.2⟩
  invFun l := ⟨l.1, (mem_L_target_iff_mem_L0 l.1).mpr l.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma L_target_weierstrassP_eq (z : ℂ) : L_target.weierstrassP z = ℘[L0] z :=
  (L_target.hasSum_weierstrassP z).unique
    (latTargetEquiv.hasSum_iff.mpr (L0.hasSum_weierstrassP z))

end

end TransGammaH2

theorem OMA.solution : OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.H2 := by
  refine ⟨TransGammaH2.L_target, rfl, rfl, ?_⟩
  rw [TransGammaH2.L_target_weierstrassP_eq, TransGammaH2.weierstrassP_half_eq,
    OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.curve_period,
    TransGammaH2.betaIntegral_one_sixth_half_eq]
  have hdiv : (((3 * Real.sqrt TransGammaH2.e1 : ℝ) : ℂ) / 3) =
      (Real.sqrt TransGammaH2.e1 : ℂ) := by
    push_cast; ring
  rw [hdiv, ← Complex.ofReal_pow, Real.sq_sqrt TransGammaH2.e1_pos.le]
