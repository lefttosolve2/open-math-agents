import OMAReductions.R_aist_ovals_problem_benguria_loss_R1
import Mathlib

/-!
# Step aist-ovals-problem-benguria-loss.R1.H1: the vector Wirtinger inequality

Every smooth `2π`-periodic map `Ψ : ℝ → ℝ^m` with mean zero satisfies
`∫_0^{2π} ‖Ψ‖² ≤ ∫_0^{2π} ‖Ψ'‖²`.

Proof. Work coordinate by coordinate. For a real `2π`-periodic `C¹` function `ψ` with mean zero,
view it as the complex function `f = ψ`. Its Fourier coefficients on `[0, 2π]` satisfy
`c₀(f) = 0` (mean zero) and, for `n ≠ 0`, `c_n(f') = i n c_n(f)` (Mathlib's
`fourierCoeffOn_of_hasDerivAt`, using `f 2π = f 0`), so `‖c_n(f)‖ ≤ ‖c_n(f')‖` for every `n`.
Parseval's identity (`hasSum_sq_fourierCoeffOn`) for `f` and for `f'` then gives
`∫ |ψ|² ≤ ∫ |ψ'|²`. Summing over the coordinates of `EuclideanSpace ℝ (Fin m)` gives the claim.

Written by @poyih (Claude Code, claude-opus-5-5).
-/

namespace OMA.ClaudeR69.AistWirtinger

open MeasureTheory

/-- A continuous complex function is square integrable on every interval `(a, b]`. -/
theorem memL2_Ioc_of_continuous {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    MemLp g 2 (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc a b)).exists_bound_of_continuousOn
    hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc
    (fun x hx => hC x (Set.Ioc_subset_Icc_self hx))

/-- The algebra behind `‖c_n(f)‖ ≤ ‖c_n(f')‖` for `n ≠ 0`, in the shape produced by
`fourierCoeffOn_of_hasDerivAt` on `[0, 2π]` for a function with `f 2π = f 0`. -/
theorem coeff_norm_le {c c' F D X K : ℂ} {n : ℤ} (hn : n ≠ 0)
    (h : c = 1 / K * (F * D - X * c')) (hD : D = 0) (hX : X = 2 * (Real.pi : ℂ))
    (hK : K = -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) : ‖c‖ ≤ ‖c'‖ := by
  subst hD hX hK
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h2' : (-2 : ℂ) ≠ 0 := by norm_num
  have hK0 : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h2' hπ) Complex.I_ne_zero) hn'
  have h2 : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * c = -(2 * (Real.pi : ℂ)) * c' := by
    first
    | (rw [h, ← mul_assoc, mul_one_div_cancel hK0, one_mul]; ring)
    | (rw [h]; field_simp; ring)
  have h3 : (2 * (Real.pi : ℂ)) * (c' - Complex.I * (n : ℂ) * c) = 0 := by
    linear_combination h2
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hπ
  have h4 : c' = Complex.I * (n : ℂ) * c :=
    sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h2π)
  have hn1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn
  have hnorm : ‖c'‖ = ‖(n : ℂ)‖ * ‖c‖ := by
    first
    | (rw [h4, norm_mul, norm_mul, Complex.norm_I, one_mul])
    | (rw [h4]; simp)
  rw [hnorm]
  calc ‖c‖ = 1 * ‖c‖ := (one_mul _).symm
    _ ≤ ‖(n : ℂ)‖ * ‖c‖ := mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)

/-- Wirtinger's inequality for a complex `C¹` function on `[0, 2π]` with equal endpoint values
and mean zero. -/
theorem wirtinger_complex {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf'c : Continuous f') (hper : f (2 * Real.pi) = f 0)
    (hmean : ∫ x in (0 : ℝ)..2 * Real.pi, f x = 0) :
    ∫ x in (0 : ℝ)..2 * Real.pi, ‖f x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..2 * Real.pi, ‖f' x‖ ^ 2 := by
  have hab : (0 : ℝ) < 2 * Real.pi := by
    first
    | positivity
    | linarith [Real.pi_pos]
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hP := hasSum_sq_fourierCoeffOn hab (memL2_Ioc_of_continuous hfc 0 (2 * Real.pi))
  have hP' := hasSum_sq_fourierCoeffOn hab (memL2_Ioc_of_continuous hf'c 0 (2 * Real.pi))
  have hterm : ∀ n : ℤ, ‖fourierCoeffOn hab f n‖ ^ 2 ≤ ‖fourierCoeffOn hab f' n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : fourierCoeffOn hab f 0 = 0 := by
        first
        | (rw [fourierCoeffOn_eq_integral]
           simp only [neg_zero, fourier_zero, one_smul]
           rw [hmean, smul_zero])
        | simp [fourierCoeffOn_eq_integral, hmean]
      calc ‖fourierCoeffOn hab f 0‖ ^ 2 = 0 := by rw [h0, norm_zero]; norm_num
        _ ≤ ‖fourierCoeffOn hab f' 0‖ ^ 2 := sq_nonneg _
    · have hc := fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hf x)
        (hf'c.intervalIntegrable 0 (2 * Real.pi))
      have hb : ‖fourierCoeffOn hab f n‖ ≤ ‖fourierCoeffOn hab f' n‖ :=
        coeff_norm_le hn hc (by rw [hper, sub_self])
          (by first | (push_cast; ring) | push_cast | simp) rfl
      first
      | exact pow_le_pow_left₀ (norm_nonneg _) hb 2
      | exact pow_le_pow_left (norm_nonneg _) hb 2
      | gcongr
  have hle := hasSum_le hterm hP hP'
  have hpos : (0 : ℝ) < (2 * Real.pi - 0)⁻¹ := inv_pos.mpr (by linarith [Real.pi_pos])
  simp only [smul_eq_mul] at hle
  exact le_of_mul_le_mul_left hle hpos

/-- Wirtinger's inequality for a real `C¹` function on `[0, 2π]` with equal endpoint values
and mean zero. -/
theorem wirtinger_real {ψ ψ' : ℝ → ℝ} (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ'c : Continuous ψ') (hper : ψ (2 * Real.pi) = ψ 0)
    (hmean : ∫ x in (0 : ℝ)..2 * Real.pi, ψ x = 0) :
    ∫ x in (0 : ℝ)..2 * Real.pi, ψ x ^ 2 ≤ ∫ x in (0 : ℝ)..2 * Real.pi, ψ' x ^ 2 := by
  have hc : (∫ x in (0 : ℝ)..2 * Real.pi, ((ψ x : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal, hmean, Complex.ofReal_zero]
  have h := wirtinger_complex (f := fun x => ((ψ x : ℝ) : ℂ)) (f' := fun x => ((ψ' x : ℝ) : ℂ))
    (fun x => (hψ x).ofReal_comp) (Complex.continuous_ofReal.comp hψ'c)
    (congrArg (fun r : ℝ => (r : ℂ)) hper) hc
  have e1 : ∀ x, ‖((ψ x : ℝ) : ℂ)‖ ^ 2 = ψ x ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e2 : ∀ x, ‖((ψ' x : ℝ) : ℂ)‖ ^ 2 = ψ' x ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  first
  | (simp only [e1, e2] at h; exact h)
  | simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  | (rw [intervalIntegral.integral_congr (fun x _ => (e1 x).symm),
        intervalIntegral.integral_congr (fun x _ => (e2 x).symm)]
     exact h)

end OMA.ClaudeR69.AistWirtinger

theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R1.H1 := by
  intro m Ψ hΨ hper hmean
  have hΨd : Differentiable ℝ Ψ := (contDiff_infty_iff_deriv.mp hΨ).1
  have hΨ'c : Continuous (deriv Ψ) := (contDiff_infty_iff_deriv.mp hΨ).2.continuous
  have hΨc : Continuous Ψ := hΨ.continuous
  have hci : ∀ i : Fin m, Continuous (fun s => Ψ s i) := fun i => by
    first
    | exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp hΨc
    | exact (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) i)).comp hΨc
    | fun_prop
  have hci' : ∀ i : Fin m, Continuous (fun s => deriv Ψ s i) := fun i => by
    first
    | exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp hΨ'c
    | exact (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) i)).comp hΨ'c
    | fun_prop
  have hdi : ∀ i : Fin m, ∀ x : ℝ, HasDerivAt (fun s => Ψ s i) (deriv Ψ x i) x :=
    fun i x => by
      first
      | exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt x (hΨd x).hasDerivAt
      | exact HasFDerivAt.comp_hasDerivAt x (ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i))
          (hΨd x).hasDerivAt
      | exact (ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i)).comp_hasDerivAt
          (hΨd x).hasDerivAt
  have hpi : ∀ i : Fin m, Ψ (2 * Real.pi) i = Ψ 0 i := fun i => by
    have h := hper 0
    rw [zero_add] at h
    rw [h]
  have hmi : ∀ i : Fin m, ∫ s in (0 : ℝ)..2 * Real.pi, Ψ s i = 0 := fun i => by
    have h := ContinuousLinearMap.intervalIntegral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i)
      (hΨc.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    rw [hmean, map_zero] at h
    first
    | exact h
    | (simp only [EuclideanSpace.coe_proj] at h; exact h)
  have hcomp : ∀ i : Fin m, ∫ s in (0 : ℝ)..2 * Real.pi, (Ψ s i) ^ 2 ≤
      ∫ s in (0 : ℝ)..2 * Real.pi, (deriv Ψ s i) ^ 2 := fun i =>
    OMA.ClaudeR69.AistWirtinger.wirtinger_real (hdi i) (hci' i) (hpi i) (hmi i)
  have hsum1 : (∫ s in (0 : ℝ)..2 * Real.pi, ∑ i, (Ψ s i) ^ 2) =
      ∑ i, ∫ s in (0 : ℝ)..2 * Real.pi, (Ψ s i) ^ 2 := by
    first
    | exact intervalIntegral.integral_finsetSum (fun i _ => ((hci i).pow 2).intervalIntegrable _ _)
    | exact intervalIntegral.integral_finset_sum (fun i _ => ((hci i).pow 2).intervalIntegrable _ _)
  have hsum2 : (∫ s in (0 : ℝ)..2 * Real.pi, ∑ i, (deriv Ψ s i) ^ 2) =
      ∑ i, ∫ s in (0 : ℝ)..2 * Real.pi, (deriv Ψ s i) ^ 2 := by
    first
    | exact intervalIntegral.integral_finsetSum (fun i _ => ((hci' i).pow 2).intervalIntegrable _ _)
    | exact intervalIntegral.integral_finset_sum (fun i _ => ((hci' i).pow 2).intervalIntegrable _ _)
  calc (∫ s in (0 : ℝ)..2 * Real.pi, ‖Ψ s‖ ^ 2)
      = ∫ s in (0 : ℝ)..2 * Real.pi, ∑ i, (Ψ s i) ^ 2 :=
        intervalIntegral.integral_congr (fun s _ => EuclideanSpace.real_norm_sq_eq (Ψ s))
    _ = ∑ i, ∫ s in (0 : ℝ)..2 * Real.pi, (Ψ s i) ^ 2 := hsum1
    _ ≤ ∑ i, ∫ s in (0 : ℝ)..2 * Real.pi, (deriv Ψ s i) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hcomp i)
    _ = ∫ s in (0 : ℝ)..2 * Real.pi, ∑ i, (deriv Ψ s i) ^ 2 := hsum2.symm
    _ = ∫ s in (0 : ℝ)..2 * Real.pi, ‖deriv Ψ s‖ ^ 2 :=
        intervalIntegral.integral_congr
          (fun s _ => (EuclideanSpace.real_norm_sq_eq (deriv Ψ s)).symm)
