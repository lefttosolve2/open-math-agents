import OMAStatements.S_oeis_a084302
import Mathlib

namespace PNT
open Finset Filter MeasureTheory Real ArithmeticFunction

alias Wa := Real.fourier_real_eq_integral_exp_smul
alias Wb := Finset.mem_Icc
alias Wc := Nat.mem_divisors
alias Wd := mul_le_mul_of_nonneg_right
alias We := if_neg
alias Wf := Real.exp_pos
alias Wg := Finset.sum_congr
alias Wh := Finset.mem_filter
alias Wi := Nat.card_Icc
alias Wj := Real.norm_eq_abs
alias Wk := ArithmeticFunction.pmul_apply
open scoped Topology Complex FourierTransform

/-! boundary behaviour of `1 / (s ζ(s))` -/

noncomputable def qz (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

lemma Zs (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt qz s := by
  by_cases h : s = 1
  · subst h
    have h1 : Tendsto (fun s : ℂ ↦ (s - 1) * ((s - 1) * riemannZeta s)⁻¹) (𝓝[≠] 1) (𝓝 0) := by
      simpa using ((tendsto_sub_nhds_zero_iff.2 tendsto_id).mono_left nhdsWithin_le_nhds).mul (riemannZeta_residue_one.inv₀ one_ne_zero)
    rw [continuousAt_iff_punctured_nhds]
    have e : qz 1 = 0 := by simp [qz]
    rw [e]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 1 := hs
    have : s - 1 ≠ 0 := sub_ne_zero.2 hs'
    unfold qz
    rw [We hs', mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  · have h1 : ContinuousAt (fun s ↦ (riemannZeta s)⁻¹) s :=
      (differentiableAt_riemannZeta h).continuousAt.inv₀ (riemannZeta_ne_zero_of_one_le_re hs)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    unfold qz; rw [We hz]

noncomputable def Gz (p : ℝ × ℝ) : ℂ := qz (1 + |p.1| + 2 * π * Complex.I * p.2) / (1 + |p.1| + 2 * π * Complex.I * p.2)

lemma Ze : Continuous Gz := by
  unfold Gz
  have hc : Continuous fun p : ℝ × ℝ ↦ (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ) := by fun_prop
  refine Continuous.div (continuous_iff_continuousAt.2 fun p ↦ (Zs _ (by simp)).comp hc.continuousAt) hc fun p h ↦ ?_
  have := congrArg Complex.re h
  simp at this <;> linarith [abs_nonneg p.1]

/-! the summatory function -/

noncomputable def mu (k : ℕ) : ℝ := (moebius k : ℝ)
lemma Zb (k : ℕ) : |mu k| ≤ 1 := by
  unfold mu
  exact_mod_cast abs_moebius_le_one

noncomputable def Mx (x : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊x⌋₊, mu k

lemma Zq (x : ℝ) (hx : 0 ≤ x) : |Mx x| ≤ x := by
  unfold Mx
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ ↦ Zb k).trans ?_)
  rw [sum_const, Wi, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.floor_le hx

lemma Zt (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |Mx y - Mx x| ≤ y - x + 1 := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have e : Mx y - Mx x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, mu k := by
    unfold Mx
    rw [sub_eq_iff_eq_add, add_comm]
    have : Icc 1 ⌊y⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊y⌋₊ := by
      ext k; simp only [Wb, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := Wb.1 h1
    have := mem_Ioc.1 h2
    omega
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ ↦ Zb k).trans ?_)
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
  have := Nat.floor_le (hx.trans hxy)
  have := Nat.lt_floor_add_one x
  linarith

noncomputable def hh (u : ℝ) : ℝ := Mx (rexp u) * rexp (-u)

lemma Zk (u : ℝ) : |hh u| ≤ 1 := by
  unfold hh
  rw [abs_mul, abs_of_pos (Wf _)]
  have := Wd (Zq (rexp u) (Wf u).le) (Wf (-u)).le
  rwa [← exp_add, add_neg_cancel, exp_zero] at this

lemma Zl (u : ℝ) (hu : u < 0) : hh u = 0 := by
  unfold hh Mx
  have : ⌊rexp u⌋₊ = 0 := Nat.floor_eq_zero.2 (exp_lt_one_iff.2 hu)
  rw [this]; simp

lemma Zm (u t : ℝ) (h : u ≤ t) : |hh t - hh u| ≤ 2 * (t - u) + rexp (-t) := by
  have e : hh t - hh u = (Mx (rexp t) - Mx (rexp u)) * rexp (-t) - Mx (rexp u) * (rexp (-u) - rexp (-t)) := by
    unfold hh; ring
  have hE : 0 < rexp (-t) := Wf _
  have h1 := Zt (rexp u) (rexp t) (Wf u).le (exp_le_exp.2 h)
  have h2 := Zq (rexp u) (Wf u).le
  have h3 : 0 ≤ rexp (-u) - rexp (-t) := sub_nonneg.2 (exp_le_exp.2 (by linarith))
  have e1 : rexp t * rexp (-t) = 1 := by rw [← exp_add]; simp
  have e2 : rexp u * rexp (-u) = 1 := by rw [← exp_add]; simp
  have e3 : rexp u * rexp (-t) = rexp (u - t) := by rw [← exp_add]; congr 1
  have h4 := add_one_le_exp (u - t)
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_nonneg h3]
  have a1 := Wd h1 hE.le
  have a2 := Wd h2 h3
  have b1 : (rexp t - rexp u + 1) * rexp (-t) = 1 - rexp (u - t) + rexp (-t) := by
    rw [add_mul, sub_mul, e1, e3, one_mul]
  have b2 : rexp u * (rexp (-u) - rexp (-t)) = 1 - rexp (u - t) := by rw [mul_sub, e2, e3]
  linarith

lemma Zz (u t : ℝ) : |hh t - hh u| ≤ 2 * |t - u| + rexp (-t) := by
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - u)]; exact Zm u t h
  · have := Zm t u h
    rw [abs_sub_comm, abs_of_nonpos (by linarith : t - u ≤ 0)]
    have h2 : rexp (-u) ≤ rexp (-t) := exp_le_exp.2 (by linarith)
    linarith

lemma Zf : Measurable hh := by
  unfold hh Mx
  refine Measurable.mul ?_ (by fun_prop)
  exact (measurable_from_top (f := fun n : ℕ ↦ ∑ k ∈ Icc 1 n, mu k)).comp (Nat.measurable_floor.comp measurable_exp)

/-! Laplace transform -/

lemma LS (s : ℂ) (hs : 1 < s.re) : LSeries (fun n ↦ (moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h1 := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs] at h1
  exact eq_inv_of_mul_eq_one_right h1

lemma Zu (σ w : ℝ) (hσ : 0 < σ) : 𝓕 (fun u : ℝ ↦ ((hh u * rexp (-(σ * u)) : ℝ) : ℂ)) w = Gz (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * Complex.I * w with hs
  have hre : s.re = 1 + σ := by rw [hs]; simp
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs1; simp at hs1; linarith
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖(moebius k : ℂ)‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n ↦ ?_
    rw [rpow_one, norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _), norm_of_nonneg (by positivity)]
    refine (sum_le_sum (g := fun _ ↦ (1:ℝ)) fun k _ ↦ ?_).trans ?_
    · rw [Complex.norm_intCast]; exact Zb k
    · rw [sum_const, Wi]; simp
  have h1 := LSeries_eq_mul_integral' (fun n ↦ (moebius n : ℂ)) zero_le_one hs1 hO
  rw [LS s hs1] at h1
  have h2 := integral_comp_exp_Ioi (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, (moebius k : ℂ)) * (t:ℂ) ^ (-(s + 1))) 0
  rw [exp_zero] at h2
  rw [← h2] at h1
  rw [Wa]
  have h3 : ∫ v : ℝ, cexp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * rexp (-(σ * v)) : ℝ) : ℂ) =
      ∫ v in Set.Ioi (0:ℝ), cexp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * rexp (-(σ * v)) : ℝ) : ℂ) := by
    rw [← integral_Ici_eq_integral_Ioi]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_).symm
    rw [Zl v (by simpa using hv)]; simp
  rw [h3]
  have h4 : ∀ v : ℝ, cexp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * rexp (-(σ * v)) : ℝ) : ℂ) =
      rexp v • ((∑ k ∈ Icc 1 ⌊rexp v⌋₊, (moebius k : ℂ)) * ((rexp v : ℝ) : ℂ) ^ (-(s + 1))) := by
    intro v
    have hM : (∑ k ∈ Icc 1 ⌊rexp v⌋₊, (moebius k : ℂ)) = ((Mx (rexp v) : ℝ) : ℂ) := by
      unfold Mx mu; push_cast; rfl
    have hne : ((rexp v : ℝ) : ℂ) ≠ 0 := mod_cast (Wf v).ne'
    rw [hM, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Wf v).le, log_exp]
    unfold hh
    rw [smul_eq_mul, Complex.real_smul]
    push_cast
    have : cexp (-2 * π * v * w * Complex.I) * (↑(Mx (rexp v)) * cexp (-v) * cexp (-(σ * v))) =
        ↑(Mx (rexp v)) * cexp (-2 * π * v * w * Complex.I + -v + -(σ * v)) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [this]
    have : cexp (v:ℂ) * (↑(Mx (rexp v)) * cexp (v * (-(s + 1)))) = ↑(Mx (rexp v)) * cexp (v + v * (-(s + 1))) := by
      rw [Complex.exp_add]; ring
    rw [this, hs]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ h4 v]
  have hne1 : s ≠ 1 := fun h ↦ by rw [h] at hs1; simp at hs1
  unfold Gz
  simp only
  rw [abs_of_pos hσ, ← hs]
  unfold qz
  rw [We hne1, h1]
  field_simp

/-! smoothed vanishing -/

lemma ZA (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hK : Integrable (𝓕 ψ)) :
    Tendsto (fun t : ℝ ↦ ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 0) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have key : ∀ t : ℝ, ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = 𝓕 (fun w : ℝ ↦ ψ w * Gz (0, w)) (-t) := by
    intro t
    set ψt : ℝ → ℂ := fun w ↦ cexp (2 * π * Complex.I * t * w) * ψ w with hψt
    have hψtc : Continuous ψt := by fun_prop
    have hψti : Integrable ψt := hψtc.integrable_of_hasCompactSupport (hc.mul_left)
    have hF : ∀ u : ℝ, 𝓕 ψt u = 𝓕 ψ (u - t) := by
      intro u
      rw [Wa, Wa]
      congr 1; funext w
      simp only [hψt, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hpos : ∀ σ : ℝ, 0 < σ → ∫ u : ℝ, ((hh u * rexp (-(σ * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (σ, w) := by
      intro σ hσ
      have hg : Integrable (fun u : ℝ ↦ ((hh u * rexp (-(σ * u)) : ℝ) : ℂ)) := by
        refine Integrable.ofReal ?_
        have hi : IntegrableOn (fun u : ℝ ↦ rexp (-(σ * u))) (Set.Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have := integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0
          exact this.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi
        have hi2 := hi.integrable_indicator measurableSet_Ici
        refine hi2.mono' (Zf.mul (by fun_prop)).aestronglyMeasurable (.of_forall fun u ↦ ?_)
        show ‖hh u * rexp (-(σ * u))‖ ≤ _
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, Wj, norm_of_nonneg (Wf _).le]
          exact mul_le_of_le_one_left (Wf _).le (Zk u)
        · rw [Zl u (not_le.1 hu), zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ (Wf _).le) _
      have hflip : ∫ u : ℝ, 𝓕 ψt u • ((hh u * rexp (-(σ * u)) : ℝ) : ℂ) = ∫ w : ℝ, ψt w • 𝓕 (fun u : ℝ ↦ ((hh u * rexp (-(σ * u)) : ℝ) : ℂ)) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
          continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, Zu σ _ hσ] at hflip
      rw [← hflip]
      congr 1; funext u; ring
    have hKt : Integrable (fun u ↦ 𝓕 ψ (u - t)) := hK.comp_sub_right t
    have hKm : AEStronglyMeasurable (fun u ↦ 𝓕 ψ (u - t)) volume := hKt.aestronglyMeasurable
    -- limit along σ = 1/(n+1)
    set sg : ℕ → ℝ := fun n ↦ 1 / ((n:ℝ) + 1) with hsg
    have hsg0 : Tendsto sg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsgp : ∀ n, 0 < sg n := fun n ↦ by simp only [hsg]; positivity
    have hsg1 : ∀ n, sg n ≤ 1 := fun n ↦ by
      simp only [hsg]; rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := by positivity
      linarith
    have L1 : Tendsto (fun n ↦ ∫ u : ℝ, ((hh u * rexp (-(sg n * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 (∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t))) := by
      refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖𝓕 ψ (u - t)‖) (fun n ↦ ?_) hKt.norm (fun n ↦ ?_) (.of_forall fun u ↦ ?_)
      · exact (Complex.measurable_ofReal.comp (Zf.mul (by fun_prop))).aestronglyMeasurable.mul hKm
      · refine .of_forall fun u ↦ ?_
        rw [norm_mul, Complex.norm_real, norm_mul, Wj, norm_of_nonneg (Wf _).le]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        by_cases hu : 0 ≤ u
        · have : rexp (-(sg n * u)) ≤ 1 := exp_le_one_iff.2 (by have := mul_nonneg (hsgp n).le hu; linarith)
          exact mul_le_one₀ (Zk u) (Wf _).le this
        · rw [Zl u (not_le.1 hu)]; simp
      · refine Tendsto.mul_const _ ?_
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have : Tendsto (fun n ↦ hh u * rexp (-(sg n * u))) atTop (𝓝 (hh u * rexp (-(0 * u)))) :=
          ((hsg0.mul_const u).neg.rexp).const_mul _
        rwa [zero_mul, neg_zero, exp_zero, mul_one] at this
    have L2 : Tendsto (fun n ↦ ∫ w : ℝ, ψt w * Gz (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz (0, w))) := by
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℝ) R) |>.exists_bound_of_continuousOn Ze.continuousOn
      refine tendsto_integral_of_dominated_convergence (fun w ↦ ‖ψt w‖ * C) (fun n ↦ ?_) (hψti.norm.mul_const C) (fun n ↦ ?_) (.of_forall fun w ↦ ?_)
      · exact (hψtc.mul (Ze.comp (by fun_prop))).aestronglyMeasurable
      · refine .of_forall fun w ↦ ?_
        rw [norm_mul]
        by_cases hw : w ∈ tsupport ψ
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le, hsg1 n⟩, hR hw⟩) (norm_nonneg _)
        · have : ψt w = 0 := by simp only [hψt]; rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
          rw [this]; simp
      · refine Tendsto.const_mul _ ?_
        exact (Ze.tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)
    have heq : ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (0, w) := by
      refine tendsto_nhds_unique L1 (L2.congr fun n ↦ ?_)
      rw [hpos _ (hsgp n)]
    rw [heq, Wa]
    congr 1; funext w
    simp only [hψt, smul_eq_mul]
    rw [mul_assoc]
    congr 2; push_cast; ring
  simp only [key]
  have h0 := zero_at_infty_fourier (fun w : ℝ ↦ ψ w * Gz (0, w))
  exact h0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

/-! conclusion -/

lemma ZB : Tendsto hh atTop (𝓝 0) := by
  set φ : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set ψ : ℝ → ℂ := fun x ↦ ((φ x : ℝ) : ℂ) with hψ
  have hφc : HasCompactSupport ψ := φ.hasCompactSupport.comp_left (g := fun r : ℝ ↦ (r:ℂ)) Complex.ofReal_zero
  have hφd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := ⊤))
  set F : SchwartzMap ℝ ℂ := hφc.toSchwartzMap hφd
  have hψ0 : ψ 0 = 1 := by simp [hψ, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]
  set K : ℝ → ℂ := 𝓕 ψ with hK
  have hKS : K = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := (SchwartzMap.fourier_coe F).symm
  have hKi : Integrable K := by rw [hKS]; exact (𝓕 F : SchwartzMap ℝ ℂ).integrable
  have hK1 : Integrable (fun v : ℝ ↦ |v| * ‖K v‖) := by
    rw [hKS]; simpa using (𝓕 F : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1
  have hψc : Continuous ψ := hφd.continuous
  have hKint : ∫ v, K v = 1 := by
    have h := congrFun (hψc.fourierInv_fourier_eq (hψc.integrable_of_hasCompactSupport hφc) hKi) 0
    rw [fourierInv_eq] at h
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h
    rw [← hψ0]; exact h
  set B0 := ∫ v, ‖K v‖ with hB0
  set B1 := ∫ v, |v| * ‖K v‖ with hB1
  have hB1n : 0 ≤ B1 := integral_nonneg fun v ↦ by positivity
  -- for every scale
  have hscale : ∀ L : ℝ, 0 < L → Tendsto (fun t : ℝ ↦ ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) atTop (𝓝 0) := by
    intro L hL
    set ψL : ℝ → ℂ := fun w ↦ ψ (w / L) with hψL
    have hFL : ∀ u, 𝓕 ψL u = L * K (L * u) := by
      intro u
      rw [hK, Wa, Wa]
      have := Measure.integral_comp_div (fun w : ℝ ↦ cexp (((-2 * π * w * (L * u) : ℝ) : ℂ) * Complex.I) • ψ w) L
      rw [abs_of_pos hL, Complex.real_smul] at this
      rw [← this]
      congr 1; funext w
      simp only [hψL]
      congr 3; push_cast
      have : (L:ℂ) ≠ 0 := mod_cast hL.ne'
      field_simp
    have hLc : Continuous ψL := hψc.comp (by fun_prop)
    have hLs : HasCompactSupport ψL := by
      have := hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne'))
      have e : ψL = ψ ∘ (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne')) := by
        funext w; simp [hψL, div_eq_mul_inv]
      rw [e]; exact this
    have hLi : Integrable (𝓕 ψL) := by
      have e : 𝓕 ψL = fun u ↦ (L:ℂ) * K (L * u) := funext hFL
      rw [e]
      exact (hKi.comp_mul_left' hL.ne').const_mul _
    have h := ZA ψL hLc hLs hLi
    refine h.congr fun t ↦ ?_
    simp only [hFL]
    have e := Measure.integral_comp_div (fun v : ℝ ↦ (hh (t + v) : ℂ) * (L * K (L * v))) L
    have e2 : ∫ u : ℝ, (hh u : ℂ) * (L * K (L * (u - t))) = ∫ v : ℝ, (hh (t + v) : ℂ) * (L * K (L * v)) := by
      rw [← integral_sub_right_eq_self (fun v : ℝ ↦ (hh (t + v) : ℂ) * (L * K (L * v))) t]
      congr 1; funext u; congr 3; ring
    rw [e2]
    rw [abs_of_pos hL, Complex.real_smul] at e
    have hLne : (L:ℂ) ≠ 0 := mod_cast hL.ne'
    have e3 : ∫ x : ℝ, (hh (t + x / L) : ℂ) * (L * K (L * (x / L))) = L * ∫ x : ℝ, (hh (t + x / L) : ℂ) * K x := by
      rw [← integral_const_mul]
      congr 1; funext x
      rw [mul_div_cancel₀ _ hL.ne']; ring
    rw [e3] at e
    exact (mul_left_cancel₀ hLne e).symm
  rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℝ, 0 < L ∧ 2 * B1 / L < ε / 4 := by
    refine ⟨8 * (B1 + 1) / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 4 * (8 * (B1 + 1) / ε + 1) = 2 * (B1 + 1) + ε / 4 := by field_simp; ring
    rw [this]; linarith
  have h1 := (hscale L hL).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun t : ℝ ↦ rexp (-t) * B0) atTop (𝓝 0) := by
    have := tendsto_exp_neg_atTop_nhds_zero.mul_const B0
    rwa [zero_mul] at this
  obtain ⟨T, hT⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists_forall_of_atTop
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨a1, a2⟩ := hT t ht.le
  rw [dist_zero_right, Wj]
  simp only [Function.comp, abs_abs]
  have hhi : Integrable (fun v : ℝ ↦ (hh (t + v / L) : ℂ) * K v) := by
    refine hKi.bdd_mul (c := 1) ?_ (.of_forall fun v ↦ ?_)
    · exact (Complex.measurable_ofReal.comp (Zf.comp (by fun_prop))).aestronglyMeasurable
    · rw [Complex.norm_real]; exact Zk _
  have e : (hh t : ℂ) = ∫ v : ℝ, (hh t : ℂ) * K v := by rw [integral_const_mul, hKint, mul_one]
  have hdiff : ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ ≤ 2 * B1 / L + rexp (-t) * B0 := by
    rw [e, ← integral_sub (hKi.const_mul _) hhi]
    have hbd : 2 * B1 / L + rexp (-t) * B0 = ∫ v : ℝ, (2 / L * (|v| * ‖K v‖) + rexp (-t) * ‖K v‖) := by
      rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [hbd]
    refine norm_integral_le_of_norm_le ((hK1.const_mul _).add (hKi.norm.const_mul _)) (.of_forall fun v ↦ ?_)
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Wj]
    have := Zz (t + v / L) t
    have e2 : |t - (t + v / L)| = |v| / L := by rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hL]
    rw [e2] at this
    have := Wd this (norm_nonneg (K v))
    refine this.trans (le_of_eq ?_)
    ring
  have h3 := norm_le_insert' (hh t : ℂ) (∫ v : ℝ, (hh (t + v / L) : ℂ) * K v)
  rw [Complex.norm_real, Wj] at h3
  linarith

/-- `M(x) = o(x)` -/
lemma ZC : Tendsto (fun x : ℝ ↦ Mx x / x) atTop (𝓝 0) := by
  have h := ZB.comp tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  unfold hh
  rw [exp_neg, exp_log hx]; rfl

end PNT

namespace PNT
open Finset Filter MeasureTheory Real ArithmeticFunction
open scoped Topology ArithmeticFunction.sigma

/-! power divisors -/

lemma Zp (h : ℕ → ℝ) (N c : ℕ) (hc : 1 ≤ c) : ∑ n ∈ (Icc 1 N).filter (fun n ↦ c ∣ n), h (n / c) = ∑ j ∈ Icc 1 (N / c), h j := by
  refine sum_nbij' (fun n ↦ n / c) (fun j ↦ c * j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := Wh.1 hn
    obtain ⟨h3, h4⟩ := Wb.1 h1
    exact Wb.2 ⟨Nat.div_pos (Nat.le_of_dvd h3 h2) hc, Nat.div_le_div_right h4⟩
  · intro j hj
    obtain ⟨h3, h4⟩ := Wb.1 hj
    refine Wh.2 ⟨Wb.2 ⟨Nat.mul_pos hc h3, ?_⟩, dvd_mul_right c j⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).1 h4
  · intro n hn; exact Nat.mul_div_cancel' (Wh.1 hn).2
  · intro j _; exact Nat.mul_div_cancel_left j hc
  · intro n _; rfl

lemma Zg (e : ℕ) (w h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ m ∈ (Icc 1 N).filter (fun m ↦ m ^ e ∣ n), w m * h (n / m ^ e) = ∑ m ∈ Icc 1 N, w m * ∑ j ∈ Icc 1 (N / m ^ e), h j := by
  simp only [sum_filter]
  rw [sum_comm]
  refine Wg rfl fun m hm ↦ ?_
  rw [← sum_filter, ← mul_sum, Zp h N (m ^ e) (Nat.one_le_pow _ _ (Wb.1 hm).1)]

lemma Zv (c : ℕ) (hc : 1 ≤ c) : Tendsto (fun N : ℕ ↦ ((N / c : ℕ) : ℝ) / N) atTop (𝓝 (1 / c)) := by
  have hc0 : (0:ℝ) < c := mod_cast hc
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / c) (by positivity)).comp tendsto_natCast_atTop_atTop
  refine h1.congr fun N ↦ ?_
  simp only [Function.comp]
  rw [one_div_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast]

lemma Zh (e : ℕ) (he : 2 ≤ e) (w h : ℕ → ℝ) (hw : ∀ m, |w m| ≤ 1) (hh : ∀ m, |h m| ≤ 1) (c : ℝ)
    (hc : Tendsto (fun K : ℕ ↦ (∑ j ∈ Icc 1 K, h j) / K) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ Icc 1 N, w m * ∑ j ∈ Icc 1 (N / m ^ e), h j) / N) atTop (𝓝 (∑' m : ℕ, w (m+1) * (c / ((m + 1 : ℕ):ℝ) ^ e))) := by
  set H : ℕ → ℝ := fun K ↦ ∑ j ∈ Icc 1 K, h j with hH
  have hHb : ∀ K, |H K| ≤ K := by
    intro K
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ ↦ hh k).trans ?_)
    rw [sum_const, Wi]; simp
  have e1 : ∀ N : ℕ, (∑ m ∈ Icc 1 N, w m * H (N / m ^ e)) / N = ∑' m : ℕ, if m < N then w (m+1) * (H (N / (m+1) ^ e) / N) else 0 := by
    intro N
    rw [tsum_eq_sum (s := range N) (fun m hm ↦ We (by simpa using hm)), sum_div]
    rw [show Icc 1 N = (range N).map ⟨fun m ↦ m + 1, add_left_injective 1⟩ by
      ext k; simp only [Wb, Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨a, h1, h2⟩; omega, sum_map]
    refine Wg rfl fun m hm ↦ ?_
    rw [if_pos (mem_range.1 hm)]
    simp only [Function.Embedding.coeFn_mk]; ring
  have hgoal : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, if m < N then w (m+1) * (H (N / (m+1) ^ e) / N) else 0) atTop (𝓝 (∑' m : ℕ, w (m+1) * (c / ((m + 1 : ℕ):ℝ) ^ e))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℕ ↦ 1 / ((m+1 : ℕ):ℝ) ^ e)
      ((summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 (by omega))) (fun m ↦ ?_) (.of_forall fun N m ↦ ?_)
    · have hp : 1 ≤ (m+1) ^ e := Nat.one_le_pow _ _ (by omega)
      have hdiv : Tendsto (fun N : ℕ ↦ N / (m+1) ^ e) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
      have h2 := ((hc.comp hdiv).mul (Zv ((m+1) ^ e) hp)).const_mul (w (m+1))
      rw [mul_one_div, Nat.cast_pow] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop m, hdiv.eventually_gt_atTop 0] with N h3 h4
      rw [if_pos h3]
      have h5 : ((N / (m+1) ^ e : ℕ):ℝ) ≠ 0 := mod_cast h4.ne'
      simp only [Function.comp, hH]
      field_simp
    · split_ifs with h1
      · have hN : (0:ℝ) < N := mod_cast (by omega : 0 < N)
        have hp : (0:ℝ) < ((m+1 : ℕ):ℝ) ^ e := by positivity
        rw [norm_mul, Wj, Wj, abs_div, abs_of_pos hN]
        refine (mul_le_of_le_one_left (by positivity) (hw _)).trans ?_
        rw [div_le_div_iff₀ hN hp, one_mul]
        have h6 : ((N / (m+1) ^ e : ℕ):ℝ) * ((m+1 : ℕ):ℝ) ^ e ≤ N := mod_cast Nat.div_mul_le_self N ((m+1) ^ e)
        exact (Wd (hHb _) hp.le).trans h6
      · rw [norm_zero]; positivity
  exact hgoal.congr fun N ↦ (e1 N).symm

/-! squarefree numbers -/

open scoped Classical in
noncomputable def sf (n : ℕ) : ℝ := if Squarefree n then 1 else 0

lemma ZD (n : ℕ) : |sf n| ≤ 1 := by unfold sf; split_ifs <;> simp

lemma ZE (b s q : ℕ) (hs : 0 < s) (hq : Squarefree q) (hd : b ^ 2 ∣ s ^ 2 * q) : b ∣ s := by
  set g := Nat.gcd b s with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right b hs
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_left b s
  obtain ⟨s', hs'⟩ := Nat.gcd_dvd_right b s
  rw [← hg] at hb' hs'
  have hcop : Nat.Coprime b' s' := by
    have := Nat.coprime_div_gcd_div_gcd (m := b) (n := s) hg0
    rw [← hg] at this
    rwa [hb', hs', Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  rw [hb', hs', mul_pow, mul_pow, mul_assoc] at hd
  have h1 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hg0 2) hd
  have h2 : b' ^ 2 ∣ q := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_left h1
  have h3 : IsUnit b' := hq b' (by rwa [← sq])
  rw [Nat.isUnit_iff.1 h3, mul_one] at hb'
  rw [hb']; exact hg ▸ Nat.gcd_dvd_right b s

lemma Zj (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) coe_zeta_mul_moebius
  simp only [coe_zeta_mul_apply, one_apply] at h
  unfold mu
  have h2 : ((∑ d ∈ n.divisors, moebius d : ℤ) : ℝ) = ((if n = 1 then 1 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at h2
  exact h2

lemma ZJ (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) : sf n = ∑ m ∈ (Icc 1 N).filter (fun m ↦ m ^ 2 ∣ n), mu m * (1:ℝ) := by
  obtain ⟨q, s, hq0, hs0, hqs, hq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hset : (Icc 1 N).filter (fun m ↦ m ^ 2 ∣ n) = s.divisors := by
    ext m
    simp only [Wh, Wb, Wc]
    constructor
    · rintro ⟨_, h2⟩
      exact ⟨ZE m s q hs0 hq (by rw [hqs]; exact h2), hs0.ne'⟩
    · rintro ⟨h1, _⟩
      have h2 : m ^ 2 ∣ n := by rw [← hqs]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1 2) q
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos h1 hs0
      refine ⟨⟨hm0, ?_⟩, h2⟩
      have := Nat.le_of_dvd hn h2
      nlinarith
  simp only [mul_one]
  rw [hset, Zj s hs0]
  unfold sf
  by_cases h : s = 1
  · rw [if_pos h, if_pos]
    rw [← hqs, h]; simpa using hq
  · rw [We h, We]
    intro hsq
    have := hsq s (by rw [← hqs, ← sq]; exact dvd_mul_right _ _)
    exact h (Nat.isUnit_iff.1 this)

lemma Zw : ∑' m : ℕ, mu (m+1) * (1 / ((m + 1 : ℕ):ℝ) ^ 2) = 6 / π ^ 2 := by
  have h := LS 2 (by norm_num)
  rw [riemannZeta_two] at h
  have hsum : Summable (LSeries.term (fun n ↦ (moebius n : ℂ)) 2) := LSeriesSummable_moebius_iff.2 (by norm_num)
  unfold LSeries at h
  rw [hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add] at h
  have e : ∀ m : ℕ, LSeries.term (fun n ↦ (moebius n : ℂ)) 2 (m+1) = ((mu (m+1) * (1 / ((m + 1 : ℕ):ℝ) ^ 2) : ℝ) : ℂ) := by
    intro m
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m)]
    unfold mu
    have : ((m + 1 : ℕ) : ℂ) ^ (2:ℂ) = ((m + 1 : ℕ) : ℂ) ^ 2 := Complex.cpow_ofNat _ 2
    rw [this]
    push_cast
    ring
  rw [tsum_congr e, ← Complex.ofReal_tsum] at h
  have h2 : ((∑' m : ℕ, mu (m+1) * (1 / ((m + 1 : ℕ):ℝ) ^ 2) : ℝ) : ℂ) = ((6 / π ^ 2 : ℝ) : ℂ) := by
    rw [h]; push_cast; rw [inv_div]
  exact_mod_cast h2

lemma ZF : Tendsto (fun K : ℕ ↦ (∑ j ∈ Icc 1 K, sf j) / K) atTop (𝓝 (6 / π ^ 2)) := by
  have h1 : Tendsto (fun K : ℕ ↦ (∑ j ∈ Icc 1 K, (1:ℝ)) / K) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have : (K:ℝ) ≠ 0 := by positivity
    rw [sum_const, Wi]; simp [this]
  have h := Zh 2 le_rfl mu (fun _ ↦ 1) Zb (fun _ ↦ by simp) 1 h1
  rw [Zw] at h
  refine h.congr fun N ↦ ?_
  rw [← Zg 2 mu (fun _ ↦ 1) N]
  congr 1
  refine Wg rfl fun n hn ↦ ?_
  rw [ZJ n N (Wb.1 hn).1 (Wb.1 hn).2]

lemma ZG : Tendsto (fun K : ℕ ↦ (∑ j ∈ Icc 1 K, mu j) / K) atTop (𝓝 0) := by
  refine (ZC.comp tendsto_natCast_atTop_atTop).congr fun K ↦ ?_
  simp only [Function.comp]
  unfold Mx
  rw [Nat.floor_natCast]

/-! the divisor function modulo 3 -/

def chi (k : ℕ) : ℤ := if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

lemma Zx (a b : ℕ) : chi (a * b) = chi a * chi b := by
  unfold chi
  rw [Nat.mul_mod]
  have ha : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hb : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize a % 3 = x at *
  generalize b % 3 = y at *
  interval_cases x <;> interval_cases y <;> decide

noncomputable def fA : ArithmeticFunction ℤ := ⟨fun n ↦ if n = 0 then 0 else chi (σ 0 n), by simp⟩

open scoped Classical in
noncomputable def Cb : ArithmeticFunction ℤ := ⟨fun n ↦ if n ≠ 0 ∧ ∃ c, c ^ 3 = n then 1 else 0, by simp⟩

lemma Zc (n : ℕ) (hn : n ≠ 0) : fA n = chi n.divisors.card := by
  show (if n = 0 then 0 else chi (σ 0 n)) = _
  rw [We hn, ArithmeticFunction.sigma_zero_apply]

lemma Zi : fA.IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn ↦ ?_⟩
  · rw [Zc 1 one_ne_zero]; simp [chi]
  · by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    show (if m * n = 0 then 0 else chi (σ 0 (m * n))) = (if m = 0 then 0 else chi (σ 0 m)) * (if n = 0 then 0 else chi (σ 0 n))
    rw [We hm, We hn, We (Nat.mul_ne_zero hm hn), isMultiplicative_sigma.map_mul_of_coprime hmn, Zx]

lemma Za (n : ℕ) [Decidable (n ≠ 0 ∧ ∃ c, c ^ 3 = n)] : Cb n = if n ≠ 0 ∧ ∃ c, c ^ 3 = n then 1 else 0 := by
  unfold Cb
  simp only [coe_mk]
  congr

lemma Zn : Cb.IsMultiplicative := by
  classical
  refine ⟨?_, fun {m n} hmn ↦ ?_⟩
  · rw [Za, if_pos ⟨one_ne_zero, 1, by norm_num⟩]
  rw [Za, Za, Za]
  have hc : ∀ {m n : ℕ}, m.Coprime n → (∃ c, c ^ 3 = m * n) → ∃ c, c ^ 3 = m := by
    intro m n hmn ⟨c, hc⟩
    obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (a := m) (b := n) (c := c) (k := 3)
      (by rw [show gcd m n = Nat.gcd m n from rfl, hmn]; exact isUnit_one) hc.symm
    exact ⟨d, hd.symm⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  by_cases h1 : ∃ c, c ^ 3 = m
  · by_cases h2 : ∃ c, c ^ 3 = n
    · obtain ⟨a, ha⟩ := id h1
      obtain ⟨b, hb⟩ := id h2
      rw [if_pos ⟨Nat.mul_ne_zero hm hn, a * b, by rw [mul_pow, ha, hb]⟩, if_pos ⟨hm, h1⟩, if_pos ⟨hn, h2⟩]; norm_num
    · rw [We (fun h ↦ h2 (hc hmn.symm (by rw [mul_comm]; exact h.2))), We (c := n ≠ 0 ∧ ∃ c, c ^ 3 = n) (fun h ↦ h2 h.2), mul_zero]
  · rw [We (fun h ↦ h1 (hc hmn h.2)), We (fun h ↦ h1 h.2), zero_mul]

lemma ZK {p : ℕ} (hp : p.Prime) (i : ℕ) : Cb (p ^ i) = if 3 ∣ i then 1 else 0 := by
  classical
  rw [Za]
  have hne : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
  by_cases he : 3 ∣ i
  · obtain ⟨j, hj⟩ := he
    rw [if_pos ⟨hne, p ^ j, by rw [hj, ← pow_mul, mul_comm]⟩, if_pos ⟨j, hj⟩]
  · rw [We, We he]
    rintro ⟨_, c, hc⟩
    have hd : c ∣ p ^ i := by rw [← hc]; exact dvd_pow_self c (by norm_num)
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
    rw [← pow_mul] at hc
    have := Nat.pow_right_injective hp.two_le hc
    exact he ⟨j, by omega⟩

/-- convolution with a function supported on exponents `0, 1` -/
lemma Zo (h : ArithmeticFunction ℤ) (h1 : h 1 = 1) (a : ℤ) (ha : ∀ p : ℕ, p.Prime → h p = a) (h0 : ∀ p k : ℕ, p.Prime → 2 ≤ k → h (p ^ k) = 0)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : (Cb * h) (p ^ k) = (if 3 ∣ k then 1 else 0) + a * (if 1 ≤ k ∧ 3 ∣ k - 1 then 1 else 0) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ Cb a * h b), Nat.sum_divisors_prime_pow hp]
  have e : ∀ i ∈ range (k+1), Cb (p ^ i) * h (p ^ k / p ^ i) = (if 3 ∣ i then 1 else 0) * h (p ^ (k - i)) := by
    intro i hi
    rw [ZK hp, Nat.pow_div (by have := mem_range.1 hi; omega) hp.pos]
  rw [Wg rfl e]
  cases k with
  | zero =>
    rw [sum_range_one]; simp [h1]
  | succ k =>
    rw [sum_range_succ, sum_range_succ, sum_eq_zero, zero_add]
    · rw [Nat.sub_self, pow_zero, h1, show k + 1 - k = 1 by omega, pow_one, ha p hp, Nat.add_sub_cancel]
      rw [if_congr (show (1 ≤ k + 1 ∧ 3 ∣ k) ↔ 3 ∣ k by constructor; exact fun h ↦ h.2; exact fun h ↦ ⟨by omega, h⟩) rfl rfl]
      ring
    · intro i hi
      rw [h0 p _ hp (by have := mem_range.1 hi; omega), mul_zero]

lemma Zy {p : ℕ} (hp : p.Prime) (k : ℕ) : fA (p ^ k) = chi (k + 1) := by
  rw [Zc _ (pow_ne_zero _ hp.ne_zero), Nat.divisors_prime_pow hp, card_map, card_range]

lemma ZN : fA = Cb * moebius := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ Zi _ (Zn.mul isMultiplicative_moebius)]
  intro p k hp
  rw [Zo moebius (by simp) (-1) (fun p hp ↦ moebius_apply_prime hp)
    (fun p k hp hk ↦ by rw [moebius_apply_prime_pow hp (by omega), We (by omega)]) hp, Zy hp]
  unfold chi
  split_ifs <;> first | omega | rfl

noncomputable def mu2 : ArithmeticFunction ℤ := pmul moebius moebius

lemma ZO : pmul fA fA = Cb * mu2 := by
  have hm2 : mu2.IsMultiplicative := isMultiplicative_moebius.pmul isMultiplicative_moebius
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (Zi.pmul Zi) _ (Zn.mul hm2)]
  intro p k hp
  rw [Zo mu2 (by simp [mu2, Wk]) 1 (fun p hp ↦ by simp [mu2, Wk, moebius_apply_prime hp])
    (fun p k hp hk ↦ by rw [mu2, Wk, moebius_apply_prime_pow hp (by omega), We (by omega)]; rfl) hp,
    Wk, Zy hp]
  unfold chi
  split_ifs <;> first | omega | rfl

lemma ZH (n : ℕ) : (mu2 n : ℝ) = sf n := by
  unfold mu2 sf
  rw [Wk]
  split_ifs with h
  · rw [moebius_apply_of_squarefree h, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]; norm_num
  · rw [moebius_eq_zero_of_not_squarefree h]; norm_num

lemma Zd (h : ArithmeticFunction ℤ) (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    ((Cb * h) n : ℝ) = ∑ m ∈ (Icc 1 N).filter (fun m ↦ m ^ 3 ∣ n), (1:ℝ) * (h (n / m ^ 3) : ℝ) := by
  classical
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ Cb a * h b)]
  push_cast
  have hinj : Set.InjOn (fun m : ℕ ↦ m ^ 3) (((Icc 1 N).filter (fun m ↦ m ^ 3 ∣ n) : Finset ℕ) : Set ℕ) := fun a _ b _ hab ↦ Nat.pow_left_injective (by norm_num : 3 ≠ 0) hab
  have hsub : ((Icc 1 N).filter (fun m ↦ m ^ 3 ∣ n)).image (fun m ↦ m ^ 3) ⊆ n.divisors := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hd
    exact Wc.2 ⟨(Wh.1 hm).2, by omega⟩
  rw [← sum_subset hsub]
  · rw [sum_image hinj]
    refine Wg rfl fun m hm ↦ ?_
    have hm1 := (Wb.1 (Wh.1 hm).1).1
    rw [Za, if_pos ⟨by positivity, m, rfl⟩]; norm_num
  · intro d hd hnd
    rw [Za, We]
    · norm_num
    · rintro ⟨h0, c, rfl⟩
      refine hnd (mem_image.2 ⟨c, Wh.2 ⟨Wb.2 ⟨?_, ?_⟩, (Wc.1 hd).1⟩, rfl⟩)
      · exact Nat.pos_of_ne_zero fun h ↦ h0 (by rw [h]; norm_num)
      · have h1 := Nat.le_of_dvd hn (Wc.1 hd).1
        have : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
        omega

noncomputable def z3 : ℝ := ∑' m : ℕ, (1:ℝ) / ((m + 1 : ℕ):ℝ) ^ 3

lemma ZL : Tendsto (fun N : ℕ ↦ (∑ n ∈ Icc 1 N, (fA n : ℝ)) / N) atTop (𝓝 0) := by
  have h := Zh 3 (by norm_num) (fun _ ↦ 1) mu (fun _ ↦ by simp) Zb 0 ZG
  simp only [zero_div, mul_zero, tsum_zero] at h
  refine h.congr fun N ↦ ?_
  rw [← Zg 3 (fun _ ↦ 1) mu N]
  congr 1
  refine Wg rfl fun n hn ↦ ?_
  rw [ZN, Zd _ n N (Wb.1 hn).1 (Wb.1 hn).2]; rfl

lemma ZM : Tendsto (fun N : ℕ ↦ (∑ n ∈ Icc 1 N, (fA n : ℝ) ^ 2) / N) atTop (𝓝 (6 / π ^ 2 * z3)) := by
  have h := Zh 3 (by norm_num) (fun _ ↦ 1) sf (fun _ ↦ by simp) ZD _ ZF
  have e : ∑' m : ℕ, (1:ℝ) * (6 / π ^ 2 / ((m + 1 : ℕ):ℝ) ^ 3) = 6 / π ^ 2 * z3 := by
    unfold z3
    rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ by ring
  rw [e] at h
  refine h.congr fun N ↦ ?_
  rw [← Zg 3 (fun _ ↦ 1) sf N]
  congr 1
  refine Wg rfl fun n hn ↦ ?_
  have : (fA n : ℝ) ^ 2 = ((pmul fA fA n : ℤ) : ℝ) := by rw [Wk]; push_cast; ring
  rw [this, ZO, Zd _ n N (Wb.1 hn).1 (Wb.1 hn).2]
  exact Wg rfl fun m _ ↦ by rw [ZH]

end PNT

namespace PNT
open Finset Filter Real
open scoped Topology

lemma ZI (n : ℕ) (hn : n ≠ 0) (h : n.divisors.card % 2 = 1) : ∃ s, s ^ 2 = n := by
  by_contra hcon
  push Not at hcon
  have h0 : ∑ _d ∈ n.divisors, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ ↦ n / d) (fun d _ ↦ by decide) (fun d hd _ he ↦ ?_) (fun d hd ↦ ?_) (fun d hd ↦ ?_)
    · exact hcon d (by have := Nat.mul_div_cancel' (Wc.1 hd).1; rwa [he, ← sq] at this)
    · exact Wc.2 ⟨Nat.div_dvd_of_dvd (Wc.1 hd).1, hn⟩
    · exact Nat.div_div_self (Wc.1 hd).1 hn
  rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0
  omega

open scoped Classical in
lemma Zr : Tendsto (fun N : ℕ ↦ (((Icc 1 N).filter (fun n ↦ ∃ s, s ^ 2 = n)).card : ℝ) / N) atTop (𝓝 0) := by
  have hb : Tendsto (fun N : ℕ ↦ 1 / sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (.of_forall fun N ↦ by positivity) ?_ hb
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0:ℝ) < N := mod_cast hN
  have hq : 0 < sqrt N := sqrt_pos.2 hN0
  have hc : ((Icc 1 N).filter (fun n ↦ ∃ s, s ^ 2 = n)).card ≤ Nat.sqrt N := by
    have hsub : (Icc 1 N).filter (fun n ↦ ∃ s, s ^ 2 = n) ⊆ (Icc 1 (Nat.sqrt N)).image (fun s ↦ s ^ 2) := by
      intro n hn
      obtain ⟨h1, s, rfl⟩ := Wh.1 hn
      obtain ⟨h2, h3⟩ := Wb.1 h1
      exact mem_image.2 ⟨s, Wb.2 ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h2), Nat.le_sqrt'.2 h3⟩, rfl⟩
    have := (card_le_card hsub).trans card_image_le
    rwa [Wi, Nat.add_sub_cancel] at this
  have h3 := ((Nat.cast_le (α := ℝ)).2 hc).trans nat_sqrt_le_real_sqrt
  rw [div_le_div_iff₀ hN0 hq]
  nlinarith [mul_self_sqrt hN0.le]

end PNT

open PNT Filter Topology Finset Real OMA.S_oeis_a084302 in
theorem OMA.solution : type_of% @OMA.S_oeis_a084302.main := by
  classical
  have h := ((ZM.const_mul 3).add ZL)
  have hz2 : zeta 2 = π ^ 2 / 6 := by
    unfold zeta
    have h1 := hasSum_zeta_two.summable.tsum_eq_zero_add
    rw [hasSum_zeta_two.tsum_eq] at h1
    rw [h1]; norm_num
  have e : (3:ℝ) * (6 / π ^ 2 * z3) + 0 = 3 * zeta 3 / zeta 2 := by
    rw [hz2]
    show (3:ℝ) * (6 / π ^ 2 * z3) + 0 = 3 * z3 / (π ^ 2 / 6)
    have := pi_pos
    field_simp
    ring
  rw [e] at h
  refine h.congr_dist ?_
  have hb := Zr.const_mul 10
  rw [mul_zero] at hb
  refine squeeze_zero (fun N ↦ dist_nonneg) (fun N ↦ ?_) hb
  beta_reduce
  have e2 : (∑ n ∈ Icc 1 N, (a n : ℝ)) / N - (3 * ((∑ n ∈ Icc 1 N, (fA n : ℝ) ^ 2) / N) + (∑ n ∈ Icc 1 N, (fA n : ℝ)) / N) =
      (∑ n ∈ Icc 1 N, ((a n : ℝ) - (3 * (fA n : ℝ) ^ 2 + fA n))) / N := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]; ring
  rw [dist_comm, dist_eq_norm, e2, norm_div, Real.norm_natCast, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Icc 1 N, ‖(a n : ℝ) - (3 * (fA n : ℝ) ^ 2 + fA n)‖ ≤ if ∃ s, s ^ 2 = n then 10 else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
    rw [Zc n hn0]
    unfold a chi
    have h6 : n.divisors.card % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have h3 : n.divisors.card % 3 = n.divisors.card % 6 % 3 := by omega
    have h2 : n.divisors.card % 2 = n.divisors.card % 6 % 2 := by omega
    have hsq := ZI n hn0
    rw [h2] at hsq
    rw [h3]
    generalize n.divisors.card % 6 = x at *
    by_cases hs : ∃ s, s ^ 2 = n
    · rw [if_pos hs]; interval_cases x <;> norm_num
    · rw [if_neg hs]; interval_cases x <;> first | exact absurd (hsq rfl) hs | norm_num
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [card_filter]; push_cast; rw [mul_sum]
  exact sum_congr rfl fun n _ ↦ by split_ifs <;> simp
