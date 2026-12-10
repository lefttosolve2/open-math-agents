import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Layer 26 (`H1`): 1D Continuous Gallagher–Sobolev Inequality on 1-Separated Sets

Proves `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1` (`0 sorryAx`) via the Fundamental Theorem of Calculus applied to
`Φ_s(τ) = (s + 1 - τ) ‖G(τ)‖²` on the pairwise disjoint unit intervals `(s, s + 1] ⊆ (0, 4D + 1]`.
-/

open Complex Finset MeasureTheory
open scoped BigOperators

private lemma point_le_unit_right_integral
    (G G' : ℝ → ℂ)
    (hDeriv : ∀ τ : ℝ, HasDerivAt G (G' τ) τ)
    (hCont' : Continuous G')
    (s : ℝ) :
    ‖G s‖ ^ (2 : ℕ) ≤
      ∫ τ in Set.Ioc s (s + 1), (2 * ‖G τ‖ ^ (2 : ℕ) + ‖G' τ‖ ^ (2 : ℕ)) := by
  have hContG : Continuous G :=
    continuous_iff_continuousAt.mpr (fun τ => (hDeriv τ).continuousAt)
  let f : ℝ → ℝ := fun τ => ‖G τ‖ ^ (2 : ℕ)
  let f' : ℝ → ℝ := fun τ => 2 * ((G τ).re * (G' τ).re + (G τ).im * (G' τ).im)
  have hfEq : ∀ τ : ℝ, f τ = (G τ).re * (G τ).re + (G τ).im * (G τ).im := by
    intro τ
    dsimp only [f]
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hReDeriv : ∀ τ : ℝ, HasDerivAt (fun t => (G t).re) (G' τ).re τ :=
    fun τ => Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hDeriv τ)
  have hImDeriv : ∀ τ : ℝ, HasDerivAt (fun t => (G t).im) (G' τ).im τ :=
    fun τ => Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hDeriv τ)
  have hfDeriv : ∀ τ : ℝ, HasDerivAt f (f' τ) τ := by
    intro τ
    have hEqFun : f = fun t => (G t).re * (G t).re + (G t).im * (G t).im :=
      funext hfEq
    rw [hEqFun]
    exact (((hReDeriv τ).mul (hReDeriv τ)).add ((hImDeriv τ).mul (hImDeriv τ))).congr_deriv
      (by dsimp only [f']; ring)
  let Φ : ℝ → ℝ := fun τ => (s + 1 - τ) * f τ
  let Φ' : ℝ → ℝ := fun τ => (-1 : ℝ) * f τ + (s + 1 - τ) * f' τ
  have hPhiDeriv : ∀ τ : ℝ, HasDerivAt Φ (Φ' τ) τ := by
    intro τ
    have hLin : HasDerivAt (fun t => s + 1 - t) (-1 : ℝ) τ :=
      ((hasDerivAt_const τ (s + 1)).sub (hasDerivAt_id' τ)).congr_deriv (by ring)
    exact hLin.mul (hfDeriv τ)
  have hCont_f : Continuous f := Continuous.pow (Continuous.norm hContG) 2
  have hCont_f' : Continuous f' := by
    dsimp only [f']
    exact continuous_const.mul
      (((Complex.continuous_re.comp hContG).mul (Complex.continuous_re.comp hCont')).add
        ((Complex.continuous_im.comp hContG).mul (Complex.continuous_im.comp hCont')))
  have hContPhi' : Continuous Φ' := by
    dsimp only [Φ']
    exact (continuous_const.mul hCont_f).add
      ((continuous_const.sub continuous_id).mul hCont_f')
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := s) (b := s + 1) (fun τ _ => hPhiDeriv τ) (hContPhi'.intervalIntegrable (μ := volume) s (s + 1))
  have hBoundary : Φ (s + 1) - Φ s = -f s := by
    dsimp only [Φ]
    ring
  rw [hBoundary] at hFTC
  have hFsEq : f s = ∫ τ in s..(s + 1), (-Φ' τ) := by
    rw [intervalIntegral.integral_neg, hFTC, neg_neg]
  let g : ℝ → ℝ := fun τ => 2 * ‖G τ‖ ^ (2 : ℕ) + ‖G' τ‖ ^ (2 : ℕ)
  have hCont_g : Continuous g :=
    (continuous_const.mul hCont_f).add (Continuous.pow (Continuous.norm hCont') 2)
  have hPointwise : ∀ τ ∈ Set.Icc s (s + 1), -Φ' τ ≤ g τ := by
    intro τ hτ
    have h1 : 0 ≤ s + 1 - τ := by linarith [hτ.2]
    have h2 : s + 1 - τ ≤ 1 := by linarith [hτ.1]
    have hG'Sq : ‖G' τ‖ ^ (2 : ℕ) = (G' τ).re * (G' τ).re + (G' τ).im * (G' τ).im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hCauchy : -f' τ ≤ f τ + ‖G' τ‖ ^ (2 : ℕ) := by
      rw [hfEq τ, hG'Sq]
      dsimp only [f']
      nlinarith [sq_nonneg ((G τ).re + (G' τ).re), sq_nonneg ((G τ).im + (G' τ).im)]
    have hSumNN : 0 ≤ f τ + ‖G' τ‖ ^ (2 : ℕ) := by
      dsimp only [f]; positivity
    calc -Φ' τ = f τ + (s + 1 - τ) * (-f' τ) := by dsimp only [Φ']; ring
      _ ≤ f τ + (s + 1 - τ) * (f τ + ‖G' τ‖ ^ (2 : ℕ)) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hCauchy h1)
      _ ≤ f τ + 1 * (f τ + ‖G' τ‖ ^ (2 : ℕ)) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h2 hSumNN)
      _ = g τ := by dsimp only [f, g]; ring
  have hMono := intervalIntegral.integral_mono_on (by linarith : s ≤ s + 1)
    (hContPhi'.neg.intervalIntegrable (μ := volume) s (s + 1))
    (hCont_g.intervalIntegrable (μ := volume) s (s + 1))
    hPointwise
  have hSetEq := intervalIntegral.integral_of_le (μ := volume) (f := g) (by linarith : s ≤ s + 1)
  exact hFsEq.trans_le (hMono.trans_eq hSetEq)

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro D W₀ G G' hDNN hSep hIn hDeriv hCont'
  have hContG : Continuous G :=
    continuous_iff_continuousAt.mpr (fun τ => (hDeriv τ).continuousAt)
  let g : ℝ → ℝ := fun τ => 2 * ‖G τ‖ ^ (2 : ℕ) + ‖G' τ‖ ^ (2 : ℕ)
  have hCont_g : Continuous g :=
    (continuous_const.mul (Continuous.pow (Continuous.norm hContG) 2)).add
      (Continuous.pow (Continuous.norm hCont') 2)
  have hUpperNN : (0 : ℝ) ≤ 4 * D + 1 := by linarith
  have hIntBig : IntegrableOn g (Set.Ioc 0 (4 * D + 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hUpperNN).mp
      (hCont_g.intervalIntegrable (μ := volume) 0 (4 * D + 1))
  let S : ℝ → Set ℝ := fun s => Set.Ioc s (s + 1)
  have hSub : ∀ s ∈ W₀, S s ⊆ Set.Ioc 0 (4 * D + 1) := by
    intro s hs x hx
    obtain ⟨hs0, hs4D⟩ := hIn s hs
    exact ⟨lt_of_le_of_lt hs0 hx.1, le_trans hx.2 (by linarith)⟩
  have hDisj : (↑W₀ : Set ℝ).PairwiseDisjoint S := by
    intro s₁ hs₁ s₂ hs₂ h12
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have hDist : 1 ≤ |s₁ - s₂| := by
      have hd := hSep s₁ hs₁ s₂ hs₂ h12
      rwa [Real.dist_eq] at hd
    rcases le_or_gt s₁ s₂ with hle | hgt
    · have hAbs : |s₁ - s₂| = s₂ - s₁ := by
        rw [abs_of_nonpos (by linarith)]; ring
      linarith [hx1.2, hx2.1]
    · have hAbs : |s₁ - s₂| = s₁ - s₂ := abs_of_pos (by linarith)
      linarith [hx1.1, hx2.2]
  have hSumLe :
      (∑ s ∈ W₀, ‖G s‖ ^ (2 : ℕ)) ≤ ∑ s ∈ W₀, ∫ τ in S s, g τ :=
    Finset.sum_le_sum (fun s _ => point_le_unit_right_integral G G' hDeriv hCont' s)
  have hUnionEq :
      (∑ s ∈ W₀, ∫ τ in S s, g τ) = ∫ τ in (⋃ s ∈ W₀, S s), g τ :=
    (MeasureTheory.integral_biUnion_finset W₀
      (fun _ _ => measurableSet_Ioc) hDisj
      (fun s hs => hIntBig.mono_set (hSub s hs))).symm
  have hUnionSub : (⋃ s ∈ W₀, S s) ⊆ Set.Ioc 0 (4 * D + 1) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
    exact hSub s hs hxs
  have hSetMono :
      (∫ τ in (⋃ s ∈ W₀, S s), g τ) ≤ ∫ τ in Set.Ioc 0 (4 * D + 1), g τ :=
    MeasureTheory.setIntegral_mono_set hIntBig
      (Filter.Eventually.of_forall (fun τ => by dsimp only [g]; positivity))
      (LE.le.eventuallyLE hUnionSub)
  have hToInterval :
      (∫ τ in Set.Ioc 0 (4 * D + 1), g τ) =
        2 * (∫ τ in (0 : ℝ)..(4 * D + 1), ‖G τ‖ ^ (2 : ℕ)) +
          (∫ τ in (0 : ℝ)..(4 * D + 1), ‖G' τ‖ ^ (2 : ℕ)) := by
    rw [← intervalIntegral.integral_of_le hUpperNN]
    have hI1 : IntervalIntegrable (fun τ => ‖G τ‖ ^ (2 : ℕ)) volume 0 (4 * D + 1) :=
      (Continuous.pow (Continuous.norm hContG) 2).intervalIntegrable (μ := volume) 0 (4 * D + 1)
    have hI2 : IntervalIntegrable (fun τ => ‖G' τ‖ ^ (2 : ℕ)) volume 0 (4 * D + 1) :=
      (Continuous.pow (Continuous.norm hCont') 2).intervalIntegrable (μ := volume) 0 (4 * D + 1)
    dsimp only [g]
    rw [intervalIntegral.integral_add (hI1.const_mul 2) hI2,
      intervalIntegral.integral_const_mul]
  exact hSumLe.trans (hUnionEq.trans_le (hSetMono.trans_eq hToInterval))
