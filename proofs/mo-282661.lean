import OMAStatements.S_mo_282661
import Mathlib

/-!
# Proof of non-uniqueness of stationary measure for cubic ODE (`mo-282661`)

The explicit solution to `y'(t) = y(t) - y(t)^3` with `y(0) = x` is
`y(x, t) = x / √(x^2 + (1 - x^2) * exp(-2 t))`.
For any `0 < c ≤ 1/10`, the update `f(x) = y(x, 1) + c` satisfies `f(1) > 1`,
`f(2) < 2`, `f(-1) > -1`, and `f(-1/2) < -1/2`, so the intermediate value
theorem produces distinct fixed points `p₁ ∈ [1, 2]` and `p₂ ∈ [-1, -1/2]`.
Their Dirac measures `δ_{p₁}` and `δ_{p₂}` are distinct invariant probability
measures for `f`.
-/

namespace OMA.P_mo_282661

open MeasureTheory

private noncomputable def D (x t : ℝ) : ℝ :=
  x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * t)

private noncomputable def y0 (x t : ℝ) : ℝ :=
  x / Real.sqrt (D x t)

private lemma D_pos (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < D x t := by
  unfold D
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : 0 ≤ x ^ 2 * (1 - Real.exp (-2 * t)) :=
    mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hexp_le)
  linarith

private lemma y0_zero (x : ℝ) : y0 x 0 = x := by
  simp [y0, D]

private lemma y0_hasDerivAt (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (y0 x) (y0 x t - (y0 x t) ^ 3) t := by
  have hD_pos : 0 < D x t := D_pos x ht
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    simpa [mul_comm] using hlin.exp
  have hD : HasDerivAt (D x) (-2 * (1 - x ^ 2) * Real.exp (-2 * t)) t := by
    have h2 :
        HasDerivAt (fun s : ℝ => (1 - x ^ 2) * Real.exp (-2 * s))
          ((1 - x ^ 2) * (-2 * Real.exp (-2 * t))) t :=
      hexp.const_mul (1 - x ^ 2)
    change HasDerivAt (fun s : ℝ => x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * s)) _ t
    exact ((hasDerivAt_const t (x ^ 2)).add h2).congr_deriv (by ring)
  have hsqrt :
      HasDerivAt (fun s : ℝ => Real.sqrt (D x s))
        ((-2 * (1 - x ^ 2) * Real.exp (-2 * t)) / (2 * Real.sqrt (D x t))) t :=
    hD.sqrt (ne_of_gt hD_pos)
  have hs_pos : 0 < Real.sqrt (D x t) := Real.sqrt_pos.mpr hD_pos
  have hs_ne : Real.sqrt (D x t) ≠ 0 := ne_of_gt hs_pos
  have hdiv :
      HasDerivAt (y0 x)
        ((0 * Real.sqrt (D x t) -
          x * ((-2 * (1 - x ^ 2) * Real.exp (-2 * t)) / (2 * Real.sqrt (D x t)))) /
          (Real.sqrt (D x t)) ^ 2) t :=
    (hasDerivAt_const t x).div hsqrt hs_ne
  refine hdiv.congr_deriv ?_
  have hs2 : Real.sqrt (D x t) ^ 2 = D x t := Real.sq_sqrt hD_pos.le
  unfold y0
  field_simp [hs_ne]
  rw [hs2]
  unfold D
  ring

private lemma exp_neg_two_lt : Real.exp (-2) < 1 / 4 := by
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have hadd : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [hadd]
    nlinarith
  rw [Real.exp_neg]
  exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)).mpr (by linarith)

private lemma solve_main :
    ∃ y : ℝ → ℝ → ℝ,
      (∀ x, y x 0 = x) ∧
      (∀ x t, 0 ≤ t → HasDerivAt (y x) (y x t - (y x t)^3) t) ∧
      ∀ ε > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ c < ε ∧
        ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
          μ.map (fun x => y x 1 + c) = μ ∧ ν.map (fun x => y x 1 + c) = ν := by
  refine ⟨y0, y0_zero, fun x t ht => y0_hasDerivAt x ht, ?_⟩
  intro ε hε
  let c : ℝ := min (ε / 2) (1 / 10)
  have hc_pos : 0 < c := lt_min (half_pos hε) (by norm_num)
  have hc_lt : c < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hc_le : c ≤ 1 / 10 := min_le_right _ _
  let f : ℝ → ℝ := fun x => y0 x 1 + c
  let g : ℝ → ℝ := fun x => f x - x
  have hD_cont : Continuous (fun x : ℝ => D x 1) := by
    unfold D
    continuity
  have hsqrt_ne : ∀ x : ℝ, Real.sqrt (D x 1) ≠ 0 :=
    fun x => ne_of_gt (Real.sqrt_pos.mpr (D_pos x zero_le_one))
  have hf_cont : Continuous f :=
    (continuous_id.div (hD_cont.sqrt) hsqrt_ne).add continuous_const
  have hg_cont : Continuous g := hf_cont.sub continuous_id
  have hg1 : 0 < g 1 := by
    have hD1 : D 1 1 = 1 := by simp [D]
    simp [g, f, y0, hD1, hc_pos]
  have hg2 : g 2 < 0 := by
    have hD2_gt : (9 / 4 : ℝ) < D 2 1 := by
      have hexp := exp_neg_two_lt
      unfold D
      linarith
    have hsqrt2 : (3 / 2 : ℝ) < Real.sqrt (D 2 1) := by
      have hsq : (3 / 2 : ℝ) ^ 2 < D 2 1 := by linarith
      exact Real.lt_sqrt_of_sq_lt hsq
    have hy2 : y0 2 1 < 4 / 3 := by
      unfold y0
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (D_pos 2 zero_le_one))]
      linarith
    dsimp [g, f]
    linarith
  have hgm1 : 0 < g (-1) := by
    have hDm1 : D (-1) 1 = 1 := by simp [D]
    simp only [g, f, y0, hDm1, Real.sqrt_one, div_one]
    linarith
  have hgmhalf : g (-1 / 2) < 0 := by
    have hD_pos : 0 < D (-1 / 2) 1 := D_pos (-1 / 2) zero_le_one
    have hD_lt : D (-1 / 2) 1 < 9 / 16 := by
      have hexp := exp_neg_two_lt
      unfold D
      linarith
    have hsqrt_lt : Real.sqrt (D (-1 / 2) 1) < 3 / 4 := by
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      linarith
    have hs_pos : 0 < Real.sqrt (D (-1 / 2) 1) := Real.sqrt_pos.mpr hD_pos
    have hy_lt : y0 (-1 / 2) 1 < -2 / 3 := by
      unfold y0
      rw [div_lt_iff₀ hs_pos]
      linarith
    dsimp [g, f]
    linarith
  obtain ⟨p₁, hp₁_mem, hp₁_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hg_cont.continuousOn ⟨hg2.le, hg1.le⟩
  obtain ⟨p₂, hp₂_mem, hp₂_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ -1 / 2) hg_cont.continuousOn
      ⟨hgmhalf.le, hgm1.le⟩
  have hp₁_fix : f p₁ = p₁ := sub_eq_zero.mp hp₁_zero
  have hp₂_fix : f p₂ = p₂ := sub_eq_zero.mp hp₂_zero
  have hp_ne : p₁ ≠ p₂ := by
    have h1 := hp₁_mem.1
    have h2 := hp₂_mem.2
    linarith
  have hdir_fix : ∀ p : ℝ, f p = p → (Measure.dirac p).map f = Measure.dirac p := by
    intro p hp
    ext s hs
    rw [Measure.map_apply hf_cont.measurable hs,
      Measure.dirac_apply' _ (hs.preimage hf_cont.measurable),
      Measure.dirac_apply' _ hs]
    by_cases hmem : p ∈ s
    · have hpre : p ∈ f ⁻¹' s := by simpa [Set.mem_preimage, hp] using hmem
      rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hmem]
    · have hnpre : p ∉ f ⁻¹' s := by simpa [Set.mem_preimage, hp] using hmem
      rw [Set.indicator_of_notMem hnpre, Set.indicator_of_notMem hmem]
  refine ⟨c, hc_pos, hc_lt, Measure.dirac p₁, Measure.dirac p₂,
    inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro hdir
    have hpt : (Measure.dirac p₁ : Measure ℝ) {p₁} = (Measure.dirac p₂ : Measure ℝ) {p₁} :=
      congrArg (fun m : Measure ℝ => m {p₁}) hdir
    simp only [Measure.dirac_apply' _ (MeasurableSet.singleton p₁), Set.indicator_apply,
      Set.mem_singleton_iff, ↓reduceIte, hp_ne.symm] at hpt
    exact one_ne_zero hpt
  · exact hdir_fix p₁ hp₁_fix
  · exact hdir_fix p₂ hp₂_fix

end OMA.P_mo_282661

theorem OMA.solution : type_of% @OMA.S_mo_282661.main :=
  OMA.P_mo_282661.solve_main
