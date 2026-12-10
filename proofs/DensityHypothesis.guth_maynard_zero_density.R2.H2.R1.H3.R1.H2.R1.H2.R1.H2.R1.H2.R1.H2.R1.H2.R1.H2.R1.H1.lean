import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Phase-Centered Gallagher–Sobolev Discrete-to-Continuous Transfer

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
-/

open Complex Finset MeasureTheory Set
open scoped BigOperators

private lemma quadratic_sobolev_unit_interval (G G' : ℝ → ℂ)
    (hG : ∀ u : ℝ, HasDerivAt G (G' u) u) (hG'Cont : Continuous G') (t : ℝ) :
    ‖G t‖ ^ 2 ≤ ∫ u in (t - 1 / 2)..(t + 1 / 2), (2 * ‖G u‖ ^ 2 + ‖G' u‖ ^ 2) := by
  have hGCont : Continuous G := continuous_iff_continuousAt.mpr fun u => (hG u).continuousAt
  let F : ℝ → ℝ := fun u => (G u).re ^ 2 + (G u).im ^ 2
  let F' : ℝ → ℝ := fun u => 2 * (G u).re * (G' u).re + 2 * (G u).im * (G' u).im
  have hFEq : ∀ u : ℝ, F u = ‖G u‖ ^ 2 := by
    intro u
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (G u).re ^ 2 + (G u).im ^ 2 = (G u).re * (G u).re + (G u).im * (G u).im
    ring
  have hFDeriv : ∀ u : ℝ, HasDerivAt F (F' u) u := by
    intro u
    have hre : HasDerivAt (fun x => (G x).re) (G' u).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hG u)
    have him : HasDerivAt (fun x => (G x).im) (G' u).im u :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hG u)
    have hsum := (hre.pow 2).add (him.pow 2)
    have hEq : (2 : ℕ) * (G u).re ^ (2 - 1) * (G' u).re +
        (2 : ℕ) * (G u).im ^ (2 - 1) * (G' u).im = F' u := by
      change (2 : ℝ) * (G u).re ^ 1 * (G' u).re + (2 : ℝ) * (G u).im ^ 1 * (G' u).im =
        2 * (G u).re * (G' u).re + 2 * (G u).im * (G' u).im
      ring
    rwa [hEq] at hsum
  have hF'Cont : Continuous F' := by dsimp [F']; continuity
  let M_fn : ℝ → ℝ := fun v => ‖G v‖ ^ 2 + ‖G' v‖ ^ 2
  have hMCont : Continuous M_fn := by dsimp [M_fn]; continuity
  have hF'Bound : ∀ v : ℝ, |F' v| ≤ M_fn v := by
    intro v
    have h1 : 0 ≤ ((G v).re - (G' v).re) ^ 2 + ((G v).im - (G' v).im) ^ 2 := by positivity
    have h2 : 0 ≤ ((G v).re + (G' v).re) ^ 2 + ((G v).im + (G' v).im) ^ 2 := by positivity
    have hN1 : ‖G v‖ ^ 2 = (G v).re ^ 2 + (G v).im ^ 2 := (hFEq v).symm
    have hN2 : ‖G' v‖ ^ 2 = (G' v).re ^ 2 + (G' v).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [abs_le]
    dsimp [F', M_fn]
    constructor <;> linarith
  let C_int : ℝ := ∫ v in (t - 1 / 2)..(t + 1 / 2), M_fn v
  have hPointwise : ∀ u ∈ Set.Icc (t - 1 / 2) (t + 1 / 2), F t ≤ F u + C_int := by
    intro u hu
    simp only [Set.mem_Icc] at hu
    have hFTC : ∫ v in u..t, F' v = F t - F u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hFDeriv x) (hF'Cont.intervalIntegrable _ _)
    have hDiff : F t - F u ≤ |∫ v in u..t, F' v| := (le_abs_self _).trans_eq (by rw [hFTC])
    have hAbsInt : |∫ v in u..t, F' v| ≤ C_int := by
      rcases le_total u t with hut | htu
      · have hSub1 : Set.Ioc u t ⊆ Set.Ioc (t - 1 / 2) (t + 1 / 2) := fun v hv => by
          simp only [Set.mem_Ioc] at hv ⊢; exact ⟨by linarith, by linarith⟩
        calc
          |∫ v in u..t, F' v| ≤ ∫ v in u..t, |F' v| :=
            intervalIntegral.abs_integral_le_integral_abs hut
          _ ≤ ∫ v in u..t, M_fn v :=
            intervalIntegral.integral_mono_on hut (hF'Cont.abs.intervalIntegrable _ _)
              (hMCont.intervalIntegrable _ _) (fun x _ => hF'Bound x)
          _ ≤ ∫ v in (t - 1 / 2)..(t + 1 / 2), M_fn v := by
            rw [intervalIntegral.integral_of_le hut, intervalIntegral.integral_of_le (by linarith)]
            exact MeasureTheory.setIntegral_mono_set hMCont.integrableOn_Ioc
              (Filter.Eventually.of_forall fun v => by dsimp [M_fn]; positivity)
              (Filter.Eventually.of_forall hSub1)
      · have hSub2 : Set.Ioc t u ⊆ Set.Ioc (t - 1 / 2) (t + 1 / 2) := fun v hv => by
          simp only [Set.mem_Ioc] at hv ⊢; exact ⟨by linarith, by linarith⟩
        rw [intervalIntegral.integral_symm t u, abs_neg]
        calc
          |∫ v in t..u, F' v| ≤ ∫ v in t..u, |F' v| :=
            intervalIntegral.abs_integral_le_integral_abs htu
          _ ≤ ∫ v in t..u, M_fn v :=
            intervalIntegral.integral_mono_on htu (hF'Cont.abs.intervalIntegrable _ _)
              (hMCont.intervalIntegrable _ _) (fun x _ => hF'Bound x)
          _ ≤ ∫ v in (t - 1 / 2)..(t + 1 / 2), M_fn v := by
            rw [intervalIntegral.integral_of_le htu, intervalIntegral.integral_of_le (by linarith)]
            exact MeasureTheory.setIntegral_mono_set hMCont.integrableOn_Ioc
              (Filter.Eventually.of_forall fun v => by dsimp [M_fn]; positivity)
              (Filter.Eventually.of_forall hSub2)
    linarith
  have hFCont : Continuous F := by dsimp [F]; continuity
  have hAvg := intervalIntegral.integral_mono_on (by linarith : t - 1 / 2 ≤ t + 1 / 2)
    (intervalIntegrable_const (μ := volume))
    ((hFCont.add continuous_const).intervalIntegrable (μ := volume) _ _) hPointwise
  have hConstL : (∫ _u in (t - 1 / 2)..(t + 1 / 2), F t) = F t := by
    rw [intervalIntegral.integral_const]; simp; ring
  have hAddR :
      (∫ u in (t - 1 / 2)..(t + 1 / 2), (F u + C_int)) =
        (∫ u in (t - 1 / 2)..(t + 1 / 2), ‖G u‖ ^ 2) + C_int := by
    rw [intervalIntegral.integral_add (hFCont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp_rw [hFEq]; simp; ring
  have hG2Cont : Continuous (fun u : ℝ => ‖G u‖ ^ 2) := by continuity
  have hCombine :
      (∫ u in (t - 1 / 2)..(t + 1 / 2), ‖G u‖ ^ 2) + C_int =
        ∫ u in (t - 1 / 2)..(t + 1 / 2), (2 * ‖G u‖ ^ 2 + ‖G' u‖ ^ 2) := by
    dsimp [C_int, M_fn]
    rw [← intervalIntegral.integral_add (hG2Cont.intervalIntegrable (μ := volume) _ _)
      (hMCont.intervalIntegrable (μ := volume) _ _)]
    congr 1; ext u; ring
  rw [← hFEq t, ← hConstL]
  exact hAvg.trans_eq (hAddR.trans hCombine)

private lemma unit_interval_packing (f : ℝ → ℝ) (hfCont : Continuous f) (hfNN : ∀ u : ℝ, 0 ≤ f u)
    (T : ℝ) (_hT0 : 0 ≤ T) (W : Finset ℝ)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y)
    (hRange : ∀ x ∈ W, 0 ≤ x ∧ x ≤ T) :
    (∑ t ∈ W, ∫ u in (t - 1 / 2)..(t + 1 / 2), f u) ≤
      ∫ u in (-1 : ℝ)..(T + 1), f u := by
  have hDisj : (W : Set ℝ).PairwiseDisjoint (fun t : ℝ => Set.Ioc (t - 1 / 2) (t + 1 / 2)) := by
    intro x hx y hy hxy
    change Disjoint (Set.Ioc (x - 1 / 2) (x + 1 / 2)) (Set.Ioc (y - 1 / 2) (y + 1 / 2))
    rw [Set.disjoint_left]
    intro u hux huy
    simp only [Set.mem_Ioc] at hux huy
    have hdist : 1 ≤ |x - y| := by simpa [Real.dist_eq] using hSep x hx y hy hxy
    rcases le_or_gt x y with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at hdist; linarith
    · rw [abs_of_pos (by linarith)] at hdist; linarith
  have hSub : (⋃ t ∈ W, Set.Ioc (t - 1 / 2) (t + 1 / 2)) ⊆ Set.Ioc (-1 : ℝ) (T + 1) := by
    intro u hu
    simp only [Set.mem_iUnion, Set.mem_Ioc] at hu ⊢
    rcases hu with ⟨t, htW, hlo, hhi⟩
    have ht := hRange t htW
    exact ⟨by linarith, by linarith⟩
  calc
    (∑ t ∈ W, ∫ u in (t - 1 / 2)..(t + 1 / 2), f u)
      = ∑ t ∈ W, ∫ u in Set.Ioc (t - 1 / 2) (t + 1 / 2), f u := by
          apply Finset.sum_congr rfl; intro t _
          exact intervalIntegral.integral_of_le (by linarith)
    _ = ∫ u in (⋃ t ∈ W, Set.Ioc (t - 1 / 2) (t + 1 / 2)), f u := by
          rw [← MeasureTheory.integral_biUnion_finset W
            (fun _ _ => measurableSet_Ioc) hDisj (fun _ _ => hfCont.integrableOn_Ioc)]
    _ ≤ ∫ u in Set.Ioc (-1 : ℝ) (T + 1), f u :=
          MeasureTheory.setIntegral_mono_set hfCont.integrableOn_Ioc
            (Filter.Eventually.of_forall hfNN) (Filter.Eventually.of_forall hSub)
    _ = ∫ u in (-1 : ℝ)..(T + 1), f u := by
          rw [intervalIntegral.integral_of_le (by linarith)]

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N T K_cont W hN1 hT0 hKcont hSep hBase hContInt a
  let I := Finset.Ioc N (2 * N)
  have hNPosR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let L_n : ℕ → ℝ := fun n => Real.log ((n : ℝ) / (N : ℝ))
  let G : ℝ → ℂ := fun u =>
    ∑ n ∈ I, a n * Complex.exp (-((u : ℂ) * Complex.I * (L_n n : ℂ)))
  let G' : ℝ → ℂ := fun u =>
    ∑ n ∈ I, (-(Complex.I * (L_n n : ℂ)) * a n) *
      Complex.exp (-((u : ℂ) * Complex.I * (L_n n : ℂ)))
  have hTermDeriv : ∀ (u : ℝ) (n : ℕ),
      HasDerivAt (fun x : ℝ => a n * Complex.exp (-((x : ℂ) * Complex.I * (L_n n : ℂ))))
        ((-(Complex.I * (L_n n : ℂ)) * a n) *
          Complex.exp (-((u : ℂ) * Complex.I * (L_n n : ℂ)))) u := by
    intro u n
    have hLin : HasDerivAt (fun x : ℝ => -((x : ℂ) * Complex.I * (L_n n : ℂ)))
        (-(Complex.I * (L_n n : ℂ))) u := by
      have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have hm : HasDerivAt (fun x : ℝ => -((x : ℂ) * (Complex.I * (L_n n : ℂ))))
          (-(1 * (Complex.I * (L_n n : ℂ)))) u :=
        HasDerivAt.neg (hc.mul_const (Complex.I * (L_n n : ℂ)))
      have hEqF : (fun x : ℝ => -((x : ℂ) * Complex.I * (L_n n : ℂ))) =
          (fun x : ℝ => -((x : ℂ) * (Complex.I * (L_n n : ℂ)))) := by
        ext x; ring
      have hEqD : -(Complex.I * (L_n n : ℂ)) = -(1 * (Complex.I * (L_n n : ℂ))) := by ring
      rw [hEqF, hEqD]
      exact hm
    have hExp : HasDerivAt (fun x : ℝ => a n * Complex.exp (-((x : ℂ) * Complex.I * (L_n n : ℂ))))
        (a n * (Complex.exp (-((u : ℂ) * Complex.I * (L_n n : ℂ))) * (-(Complex.I * (L_n n : ℂ))))) u :=
      ((Complex.hasDerivAt_exp _).comp u hLin).const_mul (a n)
    have hEqD2 : (-(Complex.I * (L_n n : ℂ)) * a n) *
        Complex.exp (-((u : ℂ) * Complex.I * (L_n n : ℂ))) =
        a n * (Complex.exp (-((u : ℂ) * Complex.I * (L_n n : ℂ))) * (-(Complex.I * (L_n n : ℂ)))) := by
      ring
    rw [hEqD2]
    exact hExp
  have hGDeriv : ∀ u : ℝ, HasDerivAt G (G' u) u := by
    intro u
    have hFnEq : G = (∑ n ∈ I, fun x : ℝ =>
        a n * Complex.exp (-((x : ℂ) * Complex.I * (L_n n : ℂ)))) := by
      ext x
      simp only [G, Finset.sum_apply]
    rw [hFnEq]
    exact HasDerivAt.sum fun n _ => hTermDeriv u n
  have hGCont : Continuous G := continuous_iff_continuousAt.mpr fun u => (hGDeriv u).continuousAt
  have hG'Cont : Continuous G' := by
    dsimp [G']
    exact continuous_finsetSum I fun n _ =>
      continuous_const.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.mul continuous_const).mul continuous_const).neg))
  have hExpFactor : ∀ (u : ℝ) (n : ℕ), n ∈ I →
      Complex.exp (-((u : ℂ) * Complex.I * (L_n n : ℂ))) =
        Complex.exp ((u : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
          (n : ℂ) ^ (-((u : ℂ) * Complex.I)) := by
    intro u n hn
    have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn).1
    have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
    have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hnPos.ne'
    have hLogDiv : L_n n = Real.log (n : ℝ) - Real.log (N : ℝ) :=
      Real.log_div hnPosR.ne' hNPosR.ne'
    rw [Complex.cpow_def_of_ne_zero hnNe, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hnPosR.le, ← Complex.exp_add]
    congr 1
    rw [hLogDiv]
    push_cast
    ring
  have hUnitShift : ∀ u : ℝ,
      ‖Complex.exp ((u : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))‖ = 1 := by
    intro u
    rw [Complex.norm_exp]
    have hRe0 : ((u : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)).re = 0 := by
      have hEq : (u : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ) =
          ((u * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hEq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hRe0, Real.exp_zero]
  have hGNorm : ∀ u : ℝ,
      ‖G u‖ = ‖∑ n ∈ I, a n * (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ := by
    intro u
    have hEq : G u = Complex.exp ((u : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
        ∑ n ∈ I, a n * (n : ℂ) ^ (-((u : ℂ) * Complex.I)) := by
      dsimp [G]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [hExpFactor u n hn]
      ring
    rw [hEq, norm_mul, hUnitShift u, one_mul]
  let b_der : ℕ → ℂ := fun n => -(Complex.I * (L_n n : ℂ)) * a n
  have hG'Norm : ∀ u : ℝ,
      ‖G' u‖ = ‖∑ n ∈ I, b_der n * (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ := by
    intro u
    have hEq : G' u = Complex.exp ((u : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
        ∑ n ∈ I, b_der n * (n : ℂ) ^ (-((u : ℂ) * Complex.I)) := by
      dsimp [G', b_der]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [hExpFactor u n hn]
      ring
    rw [hEq, norm_mul, hUnitShift u, one_mul]
  have hBDerNormLe : ∑ n ∈ I, ‖b_der n‖ ^ 2 ≤ ∑ n ∈ I, ‖a n‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro n hn
    simp only [I, Finset.mem_Ioc] at hn
    have hRatioGe1 : (1 : ℝ) ≤ (n : ℝ) / (N : ℝ) := by
      rw [one_le_div hNPosR]; exact_mod_cast hn.1.le
    have hRatioLe2 : (n : ℝ) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hNPosR]; exact_mod_cast hn.2
    have hLnNN : 0 ≤ L_n n := Real.log_nonneg hRatioGe1
    have hLnLe1 : L_n n ≤ 1 := by
      have h1 : L_n n ≤ Real.log 2 :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one hRatioGe1) hRatioLe2
      have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      linarith
    have hNormB : ‖b_der n‖ = L_n n * ‖a n‖ := by
      dsimp [b_der]
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_of_nonneg hLnNN]
    rw [hNormB]
    have hProdLe : L_n n * ‖a n‖ ≤ 1 * ‖a n‖ :=
      mul_le_mul_of_nonneg_right hLnLe1 (norm_nonneg _)
    have hSq := pow_le_pow_left₀ (by positivity) hProdLe 2
    simpa using hSq
  let f_sob : ℝ → ℝ := fun u => 2 * ‖G u‖ ^ 2 + ‖G' u‖ ^ 2
  have hfCont : Continuous f_sob :=
    (continuous_const.mul (hGCont.norm.pow 2)).add (hG'Cont.norm.pow 2)
  have hfNN : ∀ u : ℝ, 0 ≤ f_sob u := fun u => by dsimp [f_sob]; positivity
  have hPack := unit_interval_packing f_sob hfCont hfNN T hT0 W hSep hBase
  have hSplitInt :
      (∫ u in (-1 : ℝ)..(T + 1), f_sob u) =
        2 * (∫ u in (-1 : ℝ)..(T + 1),
          ‖∑ n ∈ I, a n * (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ ^ 2) +
        (∫ u in (-1 : ℝ)..(T + 1),
          ‖∑ n ∈ I, b_der n * (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ ^ 2) := by
    have hInt1 : IntervalIntegrable (fun u : ℝ => 2 * ‖G u‖ ^ 2) volume (-1) (T + 1) :=
      (continuous_const.mul (hGCont.norm.pow 2)).intervalIntegrable _ _
    have hInt2 : IntervalIntegrable (fun u : ℝ => ‖G' u‖ ^ 2) volume (-1) (T + 1) :=
      (hG'Cont.norm.pow 2).intervalIntegrable _ _
    dsimp [f_sob]
    rw [intervalIntegral.integral_add hInt1 hInt2, intervalIntegral.integral_const_mul]
    simp_rw [hGNorm, hG'Norm]
  calc
    (∑ t ∈ W, ‖∑ n ∈ I, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2)
      = ∑ t ∈ W, ‖G t‖ ^ 2 := by simp_rw [← hGNorm]
    _ ≤ ∑ t ∈ W, ∫ u in (t - 1 / 2)..(t + 1 / 2), f_sob u :=
          Finset.sum_le_sum fun t _ => quadratic_sobolev_unit_interval G G' hGDeriv hG'Cont t
    _ ≤ ∫ u in (-1 : ℝ)..(T + 1), f_sob u := hPack
    _ = 2 * (∫ u in (-1 : ℝ)..(T + 1),
          ‖∑ n ∈ I, a n * (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ ^ 2) +
        (∫ u in (-1 : ℝ)..(T + 1),
          ‖∑ n ∈ I, b_der n * (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ ^ 2) := hSplitInt
    _ ≤ 2 * (K_cont * ∑ n ∈ I, ‖a n‖ ^ 2) + K_cont * ∑ n ∈ I, ‖b_der n‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hContInt a) (by norm_num)) (hContInt b_der)
    _ ≤ 2 * (K_cont * ∑ n ∈ I, ‖a n‖ ^ 2) + K_cont * ∑ n ∈ I, ‖a n‖ ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hBDerNormLe hKcont)
    _ = (3 * K_cont) * ∑ n ∈ I, ‖a n‖ ^ 2 := by ring
