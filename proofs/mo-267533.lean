import OMAStatements.S_mo_267533
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.S_mo_267533

open Set Filter Topology

-- Part 1: Counterexample
private noncomputable def counterF (r : Parameter) (p : ℝ × ℝ) : ℝ :=
  p.2 - (r : ℝ)⁻¹ * p.2 ^ 2 - (r : ℝ)⁻¹ * p.1

private lemma part1 :
    ∃ F : Parameter → ℝ × ℝ → ℝ,
      (∀ r, ContDiff ℝ 1 (F r) ∧ F r (0, 0) = 0 ∧ partialY (F r) 0 0 = 1) ∧
      ¬ CommonDomains F := by
  refine ⟨counterF, ?_, ?_⟩
  · intro r
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.2) := contDiff_snd
      have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (r : ℝ)⁻¹ * p.2 ^ 2) :=
        contDiff_const.mul (contDiff_snd.pow 2)
      have h3 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (r : ℝ)⁻¹ * p.1) :=
        contDiff_const.mul contDiff_fst
      exact (h1.sub h2).sub h3
    · simp [counterF]
    · unfold partialY counterF
      have h1 : HasDerivAt (fun z : ℝ => z) 1 0 := hasDerivAt_id 0
      have h2 : HasDerivAt (fun z : ℝ => (r : ℝ)⁻¹ * z ^ 2) 0 0 := by
        have hsq : HasDerivAt (fun z : ℝ => z * z) (1 * 0 + 0 * 1) 0 :=
          (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
        simpa [sq] using hsq.const_mul (r : ℝ)⁻¹
      have h3 : HasDerivAt (fun _ : ℝ => (r : ℝ)⁻¹ * (0 : ℝ)) 0 0 := hasDerivAt_const 0 _
      have hd : HasDerivAt (fun z : ℝ => z - (r : ℝ)⁻¹ * z ^ 2 - (r : ℝ)⁻¹ * 0) (1 - 0 - 0) 0 :=
        (h1.sub h2).sub h3
      rw [hd.deriv]
      ring
  · rintro ⟨U, V, hU, -, h0U, -, hsol⟩
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    let rval : ℝ := min (1 / 2) (η / 2)
    have hr_pos : 0 < rval := lt_min (by norm_num) (by linarith)
    have hr_le_half : rval ≤ 1 / 2 := min_le_left _ _
    have hr_le_eta : rval ≤ η / 2 := min_le_right _ _
    have hr_mem : rval ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hr_pos, by linarith⟩
    let r : Parameter := ⟨rval, hr_mem⟩
    obtain ⟨f, -, -, -, hf⟩ := hsol r
    have hxU : rval / 2 ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hzero : counterF r (rval / 2, f (rval / 2)) = 0 := hf (rval / 2) hxU
    have hmul : rval * counterF r (rval / 2, f (rval / 2)) = 0 := by rw [hzero, mul_zero]
    have hcalc : rval * counterF r (rval / 2, f (rval / 2)) = rval * f (rval / 2) - (f (rval / 2)) ^ 2 - rval / 2 := by
      simp only [counterF, r]
      have hinv : rval * rval⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr_pos)
      calc rval * (f (rval / 2) - rval⁻¹ * f (rval / 2) ^ 2 - rval⁻¹ * (rval / 2))
          = rval * f (rval / 2) - (rval * rval⁻¹) * f (rval / 2) ^ 2 - (rval * rval⁻¹) * (rval / 2) := by ring
        _ = rval * f (rval / 2) - f (rval / 2) ^ 2 - rval / 2 := by rw [hinv]; ring
    rw [hcalc] at hmul
    have hsq : (f (rval / 2) - rval / 2) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith

-- Part 2: Uniform box gives CommonDomains
private lemma mono_bound {G : ℝ × ℝ → ℝ} {δ m x : ℝ}
    (hG : ContDiff ℝ 1 G) (hdy : ∀ y, |y| ≤ δ → m ≤ partialY G x y)
    {y₁ y₂ : ℝ} (h1 : |y₁| ≤ δ) (h2 : |y₂| ≤ δ) (hle : y₁ ≤ y₂) :
    m * (y₂ - y₁) ≤ G (x, y₂) - G (x, y₁) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · have hg : ContDiff ℝ 1 (fun z : ℝ => G (x, z)) :=
      hG.comp (contDiff_const.prodMk contDiff_id)
    have hdiff : ∀ z ∈ Ioo y₁ y₂, HasDerivAt (fun z : ℝ => G (x, z)) (deriv (fun z : ℝ => G (x, z)) z) z :=
      fun z _ => (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hcont : ContinuousOn (fun z : ℝ => G (x, z)) (Icc y₁ y₂) :=
      hg.continuous.continuousOn
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => G (x, z))
      (fun z => deriv (fun z : ℝ => G (x, z)) z) hlt hcont hdiff
    have hc_abs : |c| ≤ δ := by
      rw [abs_le] at h1 h2 ⊢
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hmc : m ≤ deriv (fun z : ℝ => G (x, z)) c := hdy c hc_abs
    have hpos : 0 < y₂ - y₁ := sub_pos.mpr hlt
    rw [hslope, le_div_iff₀ hpos] at hmc
    exact hmc

private lemma part2_single {G : ℝ × ℝ → ℝ} {ε δ m : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hm : 0 < m)
    (hG : ContDiff ℝ 1 G) (hG0 : G (0, 0) = 0)
    (h0 : ∀ x, |x| < ε → |G (x, 0)| < m * δ)
    (hdy : ∀ x y, |x| < ε → |y| ≤ δ → m ≤ partialY G x y) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Ioo (-ε) ε) ∧ MapsTo f (Ioo (-ε) ε) (Ioo (-δ) δ) ∧
      f 0 = 0 ∧ ∀ x ∈ Ioo (-ε) ε, G (x, f x) = 0 := by
  have hex : ∀ x ∈ Ioo (-ε) ε, ∃ y ∈ Ioo (-δ) δ, G (x, y) = 0 := by
    intro x hx
    have hxabs : |x| < ε := abs_lt.mpr hx
    have hpos : 0 < G (x, δ) := by
      have hb := mono_bound hG (fun y hy => hdy x y hxabs hy)
        (by rw [abs_zero]; exact le_of_lt hδ) (by rw [abs_of_pos hδ]) (le_of_lt hδ)
      have h0x := (abs_lt.mp (h0 x hxabs)).1
      linarith
    have hneg : G (x, -δ) < 0 := by
      have hb := mono_bound hG (fun y hy => hdy x y hxabs hy)
        (by rw [abs_neg, abs_of_pos hδ]) (by rw [abs_zero]; exact le_of_lt hδ) (by linarith)
      have h0x := (abs_lt.mp (h0 x hxabs)).2
      linarith
    have hcont : ContinuousOn (fun z : ℝ => G (x, z)) (Icc (-δ) δ) :=
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hmem : (0 : ℝ) ∈ Icc (G (x, -δ)) (G (x, δ)) := ⟨le_of_lt hneg, le_of_lt hpos⟩
    obtain ⟨y, hyIcc, hy0⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ) hcont hmem
    refine ⟨y, ?_, hy0⟩
    constructor
    · refine lt_of_le_of_ne hyIcc.1 ?_
      intro heq; rw [← heq] at hy0; linarith
    · refine lt_of_le_of_ne hyIcc.2 ?_
      intro heq; rw [heq] at hy0; linarith
  classical
  let f : ℝ → ℝ := fun x => if hx : x ∈ Ioo (-ε) ε then Classical.choose (hex x hx) else 0
  have hf_mem : ∀ x ∈ Ioo (-ε) ε, f x ∈ Ioo (-δ) δ := by
    intro x hx
    simp only [f, dif_pos hx]
    exact (Classical.choose_spec (hex x hx)).1
  have hf_zero : ∀ x ∈ Ioo (-ε) ε, G (x, f x) = 0 := by
    intro x hx
    simp only [f, dif_pos hx]
    exact (Classical.choose_spec (hex x hx)).2
  have hf_uniq : ∀ x ∈ Ioo (-ε) ε, ∀ y₁ y₂, |y₁| ≤ δ → |y₂| ≤ δ →
      G (x, y₁) = 0 → G (x, y₂) = 0 → y₁ = y₂ := by
    intro x hx y₁ y₂ h1 h2 hg1 hg2
    have hxabs : |x| < ε := abs_lt.mpr hx
    rcases le_total y₁ y₂ with hle | hle
    · have hb := mono_bound hG (fun y hy => hdy x y hxabs hy) h1 h2 hle
      rw [hg1, hg2, sub_self] at hb
      have : y₂ - y₁ ≤ 0 := by nlinarith
      linarith
    · have hb := mono_bound hG (fun y hy => hdy x y hxabs hy) h2 h1 hle
      rw [hg1, hg2, sub_self] at hb
      have : y₁ - y₂ ≤ 0 := by nlinarith
      linarith
  have hf0 : f 0 = 0 := by
    have h0U : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have hf0V : |f 0| ≤ δ := le_of_lt (abs_lt.mpr (hf_mem 0 h0U))
    exact hf_uniq 0 h0U (f 0) 0 hf0V (by simp [le_of_lt hδ]) (hf_zero 0 h0U) hG0
  -- Continuity of f at every x₀ ∈ Ioo (-ε) ε
  have hf_cont : ∀ x₀ ∈ Ioo (-ε) ε, ContinuousAt f x₀ := by
    intro x₀ hx₀
    rw [Metric.continuousAt_iff]
    intro τ hτ
    have hcontG : ContinuousAt (fun x : ℝ => G (x, f x₀)) x₀ :=
      (hG.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    rw [Metric.continuousAt_iff] at hcontG
    obtain ⟨ρ₁, hρ₁, hGclose⟩ := hcontG (m * τ) (mul_pos hm hτ)
    obtain ⟨ρ₂, hρ₂, hUball⟩ := Metric.isOpen_iff.mp isOpen_Ioo x₀ hx₀
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
    intro x hx
    have hxU : x ∈ Ioo (-ε) ε := hUball (lt_of_lt_of_le hx (min_le_right _ _))
    have hxabs : |x| < ε := abs_lt.mpr hxU
    have hGlt : |G (x, f x₀)| < m * τ := by
      have := hGclose (lt_of_lt_of_le hx (min_le_left _ _))
      rwa [Real.dist_eq, hf_zero x₀ hx₀, sub_zero] at this
    have hfx_le : |f x| ≤ δ := le_of_lt (abs_lt.mpr (hf_mem x hxU))
    have hfx0_le : |f x₀| ≤ δ := le_of_lt (abs_lt.mpr (hf_mem x₀ hx₀))
    have hdiff : m * |f x - f x₀| ≤ |G (x, f x₀)| := by
      rcases le_total (f x₀) (f x) with hle | hle
      · have hb := mono_bound hG (fun y hy => hdy x y hxabs hy) hfx0_le hfx_le hle
        rw [hf_zero x hxU, zero_sub] at hb
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [neg_le_abs (G (x, f x₀))]
      · have hb := mono_bound hG (fun y hy => hdy x y hxabs hy) hfx_le hfx0_le hle
        rw [hf_zero x hxU, sub_zero] at hb
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [le_abs_self (G (x, f x₀))]
    rw [Real.dist_eq]
    nlinarith
  -- HasDerivAt at every x₀ ∈ Ioo (-ε) ε
  let a : ℝ → ℝ := fun x => fderiv ℝ G (x, f x) (1, 0)
  let b : ℝ → ℝ := fun x => fderiv ℝ G (x, f x) (0, 1)
  have hb_eq : ∀ x ∈ Ioo (-ε) ε, b x = partialY G x (f x) := by
    intro x _
    have h1 : HasFDerivAt G (fderiv ℝ G (x, f x)) (x, f x) :=
      (hG.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun z : ℝ => (x, z)) (0, 1) (f x) :=
      (hasDerivAt_const (f x) x).prodMk (hasDerivAt_id (f x))
    have h3 : HasDerivAt (fun z : ℝ => G (x, z)) (fderiv ℝ G (x, f x) (0, 1)) (f x) :=
      h1.comp_hasDerivAt (f x) h2
    exact h3.deriv.symm
  have hb_ge : ∀ x ∈ Ioo (-ε) ε, m ≤ b x := by
    intro x hx
    rw [hb_eq x hx]
    exact hdy x (f x) (abs_lt.mpr hx) (le_of_lt (abs_lt.mpr (hf_mem x hx)))
  have hf_deriv : ∀ x₀ ∈ Ioo (-ε) ε, HasDerivAt f (-(a x₀) / b x₀) x₀ := by
    intro x₀ hx₀
    have hbpos : 0 < b x₀ := lt_of_lt_of_le hm (hb_ge x₀ hx₀)
    have hL : HasFDerivAt G (fderiv ℝ G (x₀, f x₀)) (x₀, f x₀) :=
      (hG.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hL_eval : ∀ h k : ℝ, fderiv ℝ G (x₀, f x₀) (h, k) = a x₀ * h + b x₀ * k := by
      intro h k
      have hdecomp : (h, k) = h • ((1 : ℝ), (0 : ℝ)) + k • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [a, b]
      ring
    have hlo : (fun p : ℝ × ℝ => G p - G (x₀, f x₀) - fderiv ℝ G (x₀, f x₀) (p - (x₀, f x₀))) =o[𝓝 (x₀, f x₀)]
        (fun p : ℝ × ℝ => p - (x₀, f x₀)) := hL.isLittleO
    -- First obtain a local Lipschitz bound for f at x₀
    have hlip : ∃ C > 0, ∀ᶠ x in 𝓝 x₀, |f x - f x₀| ≤ C * |x - x₀| := by
      have hbound := hlo.bound (show (0 : ℝ) < b x₀ / 2 by linarith)
      have hcomp : Tendsto (fun x : ℝ => (x, f x)) (𝓝 x₀) (𝓝 (x₀, f x₀)) :=
        continuousAt_id.prodMk (hf_cont x₀ hx₀)
      have hev1 : ∀ᶠ x in 𝓝 x₀, ‖G (x, f x) - G (x₀, f x₀) -
          fderiv ℝ G (x₀, f x₀) ((x, f x) - (x₀, f x₀))‖ ≤ (b x₀ / 2) * ‖(x, f x) - (x₀, f x₀)‖ :=
        hcomp.eventually hbound
      have hev2 : ∀ᶠ x in 𝓝 x₀, x ∈ Ioo (-ε) ε := isOpen_Ioo.mem_nhds hx₀
      refine ⟨(|a x₀| + b x₀ / 2) / (b x₀ / 2) + 1, by positivity, ?_⟩
      filter_upwards [hev1, hev2] with x hx1 hx2
      rw [hf_zero x hx2, hf_zero x₀ hx₀, sub_zero, zero_sub, norm_neg] at hx1
      have hlin : fderiv ℝ G (x₀, f x₀) ((x, f x) - (x₀, f x₀)) =
          a x₀ * (x - x₀) + b x₀ * (f x - f x₀) := hL_eval (x - x₀) (f x - f x₀)
      rw [hlin, Real.norm_eq_abs] at hx1
      have hnorm : ‖(x, f x) - (x₀, f x₀)‖ ≤ |x - x₀| + |f x - f x₀| := by
        rw [Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      have h1 : |a x₀ * (x - x₀) + b x₀ * (f x - f x₀)| ≤ (b x₀ / 2) * (|x - x₀| + |f x - f x₀|) :=
        hx1.trans (mul_le_mul_of_nonneg_left hnorm (by linarith))
      have htri : b x₀ * |f x - f x₀| - |a x₀| * |x - x₀| ≤ |a x₀ * (x - x₀) + b x₀ * (f x - f x₀)| := by
        have h2 := abs_sub_abs_le_abs_sub (b x₀ * (f x - f x₀)) (-(a x₀ * (x - x₀)))
        rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_mul, abs_of_pos hbpos] at h2
        exact h2
      have h3 : (b x₀ / 2) * |f x - f x₀| ≤ (|a x₀| + b x₀ / 2) * |x - x₀| := by linarith
      have h4 : |f x - f x₀| ≤ ((|a x₀| + b x₀ / 2) / (b x₀ / 2)) * |x - x₀| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (show (0 : ℝ) < b x₀ / 2 by linarith)]
        linarith
      nlinarith [abs_nonneg (x - x₀)]
    rcases hlip with ⟨C, hCpos, hCev⟩
    rw [hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let η : ℝ := c * b x₀ / (1 + C)
    have hη : 0 < η := div_pos (mul_pos hc hbpos) (by linarith)
    have hbound := hlo.bound hη
    have hcomp : Tendsto (fun x : ℝ => (x, f x)) (𝓝 x₀) (𝓝 (x₀, f x₀)) :=
      continuousAt_id.prodMk (hf_cont x₀ hx₀)
    have hev1 := hcomp.eventually hbound
    have hev2 : ∀ᶠ x in 𝓝 x₀, x ∈ Ioo (-ε) ε := isOpen_Ioo.mem_nhds hx₀
    filter_upwards [hev1, hev2, hCev] with x hx1 hx2 hxC
    rw [hf_zero x hx2, hf_zero x₀ hx₀, sub_zero, zero_sub, norm_neg] at hx1
    have hlin : fderiv ℝ G (x₀, f x₀) ((x, f x) - (x₀, f x₀)) =
        a x₀ * (x - x₀) + b x₀ * (f x - f x₀) := hL_eval (x - x₀) (f x - f x₀)
    rw [hlin, Real.norm_eq_abs] at hx1
    have hnorm : ‖(x, f x) - (x₀, f x₀)‖ ≤ (1 + C) * |x - x₀| := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      have : max |x - x₀| |f x - f x₀| ≤ |x - x₀| + |f x - f x₀| :=
        max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      linarith
    have h1 : |a x₀ * (x - x₀) + b x₀ * (f x - f x₀)| ≤ η * ((1 + C) * |x - x₀|) :=
      hx1.trans (mul_le_mul_of_nonneg_left hnorm (le_of_lt hη))
    have hηeq : η * ((1 + C) * |x - x₀|) = c * b x₀ * |x - x₀| := by
      dsimp only [η]
      field_simp [show (1 : ℝ) + C ≠ 0 by linarith]
    rw [hηeq] at h1
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hfactor : b x₀ * ((f x - f x₀) - (x - x₀) * (-(a x₀) / b x₀)) =
        a x₀ * (x - x₀) + b x₀ * (f x - f x₀) := by
      field_simp [ne_of_gt hbpos]
      ring
    have h2 : b x₀ * |(f x - f x₀) - (x - x₀) * (-(a x₀) / b x₀)| ≤ b x₀ * (c * |x - x₀|) := by
      calc b x₀ * |(f x - f x₀) - (x - x₀) * (-(a x₀) / b x₀)|
          = |b x₀| * |(f x - f x₀) - (x - x₀) * (-(a x₀) / b x₀)| := by rw [abs_of_pos hbpos]
        _ = |b x₀ * ((f x - f x₀) - (x - x₀) * (-(a x₀) / b x₀))| := (abs_mul _ _).symm
        _ = |a x₀ * (x - x₀) + b x₀ * (f x - f x₀)| := by rw [hfactor]
        _ ≤ b x₀ * (c * |x - x₀|) := by linarith
    nlinarith
  -- ContDiffOn ℝ 1 f (Ioo (-ε) ε)
  have hf_contDiff : ContDiffOn ℝ 1 f (Ioo (-ε) ε) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    have hf_contOn : ContinuousOn f (Ioo (-ε) ε) := fun x hx => (hf_cont x hx).continuousWithinAt
    refine ⟨fun x hx => (hf_deriv x hx).differentiableAt.differentiableWithinAt, ?_⟩
    have hderiv_eq : EqOn (derivWithin f (Ioo (-ε) ε)) (fun x => -(a x) / b x) (Ioo (-ε) ε) := by
      intro x hx
      rw [derivWithin_of_isOpen isOpen_Ioo hx, (hf_deriv x hx).deriv]
    refine ContinuousOn.congr ?_ hderiv_eq
    have hcf : ContinuousOn (fun x : ℝ => fderiv ℝ G (x, f x)) (Ioo (-ε) ε) :=
      (hG.continuous_fderiv one_ne_zero).comp_continuousOn (continuousOn_id.prodMk hf_contOn)
    have hca : ContinuousOn a (Ioo (-ε) ε) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hcf
    have hcb : ContinuousOn b (Ioo (-ε) ε) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hcf
    exact hca.neg.div hcb (fun x hx => ne_of_gt (lt_of_lt_of_le hm (hb_ge x hx)))
  exact ⟨f, hf_contDiff, hf_mem, hf0, hf_zero⟩

theorem w_main :
    (∃ F : Parameter → ℝ × ℝ → ℝ,
      (∀ r, ContDiff ℝ 1 (F r) ∧ F r (0, 0) = 0 ∧ partialY (F r) 0 0 = 1) ∧
      ¬ CommonDomains F) ∧
    (∀ (F : Parameter → ℝ × ℝ → ℝ) (ε δ m : ℝ),
      0 < ε → 0 < δ → 0 < m →
      (∀ r, ContDiff ℝ 1 (F r) ∧ F r (0, 0) = 0) →
      (∀ r x, |x| < ε → |F r (x, 0)| < m * δ) →
      (∀ r x y, |x| < ε → |y| ≤ δ → m ≤ partialY (F r) x y) →
      CommonDomains F) := by
  refine ⟨part1, ?_⟩
  intro F ε δ m hε hδ hm hF h0 hdy
  refine ⟨Ioo (-ε) ε, Ioo (-δ) δ, isOpen_Ioo, isOpen_Ioo, ⟨by linarith, hε⟩, ⟨by linarith, hδ⟩, ?_⟩
  intro r
  exact part2_single hε hδ hm (hF r).1 (hF r).2 (h0 r) (hdy r)

end OMA.S_mo_267533

theorem OMA.solution : type_of% @OMA.S_mo_267533.main := OMA.S_mo_267533.w_main
