import OMAStatements.S_mo_141191
import Mathlib

/-!
The statement is false. Take `E = ℝ`, `k = 1`, `S 0 = ⊤` and `K = [-1, 1]`. Then `A = K`, the
left side is `1`, and the support function of `A` at `g` is `|g|`, so the right side is the mean
of `|g|` under the standard Gaussian, which is `gaussianReal 0 1`. Since `∫ g ^ 2 = 1` and
`∫ (|g| - 1) ^ 2 > 0`, we get `∫ |g| < 1`.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141191.main) := by
  intro hmain
  have key := hmain ℝ (Metric.closedBall 0 1) 1 (fun _ => ⊤) (by simp) one_pos
    (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 one_pos))
    (fun x hx => by
      rw [mem_closedBall_zero_iff, norm_neg]
      rwa [mem_closedBall_zero_iff] at hx)
  dsimp only at key
  have hA : Metric.closedBall (0:ℝ) 1 ∩ ⋃ (_ : Fin 1), ((⊤ : Submodule ℝ ℝ) : Set ℝ) =
      Metric.closedBall 0 1 :=
    Set.inter_eq_left.2 (fun _ _ => Set.mem_iUnion.2 ⟨0, Submodule.mem_top⟩)
  have hvol : (volume (Metric.closedBall (0:ℝ) 1)).toReal ≠ 0 := by
    rw [Real.volume_closedBall, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hS : ∀ g : ℝ, sSup ((fun y => ⟪g, y⟫_ℝ) '' Metric.closedBall (0:ℝ) 1) = |g| := by
    intro g
    apply IsGreatest.csSup_eq
    refine ⟨?_, ?_⟩
    · rcases le_total 0 g with hg | hg
      · refine ⟨1, by simp, ?_⟩
        simp only [RCLike.inner_apply, conj_trivial, one_mul]
        exact (abs_of_nonneg hg).symm
      · refine ⟨-1, by simp, ?_⟩
        simp only [RCLike.inner_apply, conj_trivial]
        rw [abs_of_nonpos hg]
        ring
    · rintro _ ⟨y, hy, rfl⟩
      simp only [RCLike.inner_apply, conj_trivial]
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
      calc y * g ≤ |y * g| := le_abs_self _
        _ = |y| * |g| := abs_mul _ _
        _ ≤ 1 * |g| := mul_le_mul_of_nonneg_right hy (abs_nonneg g)
        _ = |g| := one_mul _
  rw [hA, Module.finrank_self, Nat.cast_one, div_self hvol, Real.sqrt_one, div_one,
    Real.one_rpow, one_mul] at key
  simp only [hS] at key
  have hμ : stdGaussian ℝ = gaussianReal 0 1 := by
    have h := IsGaussian.eq_gaussianReal (stdGaussian ℝ) inferInstance
    have h1 : (stdGaussian ℝ)[id] = 0 := integral_id_stdGaussian
    have h2 : Var[id; stdGaussian ℝ] = 1 := by
      have := variance_dual_stdGaussian (E := ℝ) (ContinuousLinearMap.id ℝ ℝ)
      rw [ContinuousLinearMap.norm_id, one_pow] at this
      exact this
    rw [h1, h2, Real.toNNReal_one] at h
    exact h
  rw [hμ] at key
  have hsqi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  have habs : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)).abs
  have hsq : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at this
    simpa using this
  have hexp : (fun x : ℝ => (|x| - 1) ^ 2) = fun x => x ^ 2 - 2 * |x| + 1 := by
    funext x
    rw [← sq_abs x]
    ring
  have hi2 : Integrable (fun x : ℝ => 2 * |x|) (gaussianReal 0 1) := habs.const_mul 2
  have hi1 : Integrable (fun x : ℝ => x ^ 2 - 2 * |x|) (gaussianReal 0 1) := hsqi.sub hi2
  have hint2 : Integrable (fun x : ℝ => (|x| - 1) ^ 2) (gaussianReal 0 1) := by
    rw [hexp]
    exact hi1.add (integrable_const 1)
  have hval : ∫ x, (|x| - 1) ^ 2 ∂(gaussianReal 0 1) =
      ∫ x, x ^ 2 ∂(gaussianReal 0 1) - 2 * ∫ x, |x| ∂(gaussianReal 0 1) + 1 := by
    rw [hexp, integral_add hi1 (integrable_const 1),
      integral_sub hsqi hi2, integral_const_mul, integral_const]
    simp
  have hpos : 0 < ∫ x, (|x| - 1) ^ 2 ∂(gaussianReal 0 1) := by
    rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hint2]
    have hsub : Set.Ioo (-1:ℝ) 1 ⊆ Function.support (fun x : ℝ => (|x| - 1) ^ 2) := by
      intro x hx
      rw [Function.mem_support]
      have h1 : |x| < 1 := abs_lt.2 hx
      exact pow_ne_zero 2 (sub_neg.2 h1).ne
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [pos_iff_ne_zero]
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ioo] at this
    norm_num at this
  linarith
