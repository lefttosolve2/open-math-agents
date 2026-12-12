import OMAStatements.S_mo_194231
open MeasureTheory FourierTransform Filter Topology OMA.S_mo_194231
noncomputable section
namespace MomentProof

lemma compat (f : H) (hf : Integrable (f : Plane → ℂ)) :
    (𝓕 f : H) =ᵐ[volume] 𝓕 (f : Plane → ℂ) := by
  have hc : Continuous (𝓕 (f : Plane → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g hg hgc
  let φ := (hgc.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have he := congrArg (fun T => T φ) (Lp.fourier_toTemperedDistribution_eq f).symm
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.fourier_coe] at he
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (φ.integrable (μ := volume)) hf
  have hflip : (innerₛₗ ℝ (E := Plane)).flip =
      (innerₛₗ ℝ (E := Plane)) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  rw [hflip] at hs
  simp only [Complex.real_smul]
  exact he.trans hs

def ball (n : ℕ) := Metric.closedBall (0 : Plane) (n : ℝ)

lemma series (a b t : ℝ) (hf : MemLp (signal a b t) 2 volume)
    (n : ℕ) (w : Plane) :
    HasSum (moment a b t n w)
      (∫ x in ball n, Complex.exp (-((inner ℝ x w : ℝ) : ℂ) * Complex.I) * signal a b t x) := by
  let z : Plane → ℂ := fun x => -((inner ℝ x w : ℝ) : ℂ) * Complex.I
  have hz : Continuous z := by unfold z; fun_prop
  have hk : IsCompact (ball n) := isCompact_closedBall _ _
  have hi : IntegrableOn (signal a b t) (ball n) :=
    (hf.locallyIntegrable (by norm_num)).integrableOn_isCompact hk
  let F := fun (k : ℕ) (x : Plane) => z x ^ k / (k.factorial : ℂ) * signal a b t x
  let B := fun (k : ℕ) (x : Plane) => ‖z x‖ ^ k / (k.factorial : ℝ) * ‖signal a b t x‖
  have hb (x : Plane) : HasSum (fun k => B k x) (Real.exp ‖z x‖ * ‖signal a b t x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖z x‖).mul_right _
  apply hasSum_integral_of_dominated_convergence (F := F) B
  · intro k
    exact (show Continuous (fun x => z x ^ k / (k.factorial : ℂ)) by fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  · intro k
    filter_upwards with x
    simp [F, B, norm_pow]
  · exact Eventually.of_forall fun x => (hb x).summable
  · simp_rw [fun x => (hb x).tsum_eq]
    simp_rw [mul_comm (Real.exp _)]
    exact IntegrableOn.mul_continuousOn hi.norm (hz.norm.rexp.continuousOn) hk
  · filter_upwards with x
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (z x)).mul_right _

lemma energy (g : H) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

lemma tail (f : Plane → ℂ) (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ x in (ball n)ᶜ, ‖f x‖ ^ 2) atTop (𝓝 0) := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
    simpa using hf
  have he : (⋂ n : ℕ, (ball n)ᶜ) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact (Set.mem_iInter.mp hx n) (by simpa [ball, Metric.mem_closedBall] using hn.le)
  have h := tendsto_setIntegral_of_antitone (s := fun n => (ball n)ᶜ)
    (fun n => measurableSet_closedBall.compl)
    (fun i j hij => Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall
      (Nat.cast_le.mpr hij))) ⟨0, hi.integrableOn⟩
  rw [he, setIntegral_empty] at h
  exact h

end MomentProof
open MomentProof

theorem OMA.solution : type_of% @OMA.S_mo_194231.main := by
  intro a b t _ _ _ hf
  let f := signal a b t
  have hm (n : ℕ) : MeasurableSet (ball n) := measurableSet_closedBall
  let g : ℕ → H := fun n => (hf.indicator (hm n)).toLp ((ball n).indicator f)
  have hg (n : ℕ) : (g n : Plane → ℂ) =ᵐ[volume] (ball n).indicator f :=
    (hf.indicator (hm n)).coeFn_toLp
  let U := Lp.fourierTransformₗᵢ Plane ℂ
  let F := hf.toLp f
  have err (n : ℕ) : ‖U (g n) - U F‖ ^ 2 = ∫ x in (ball n)ᶜ, ‖f x‖ ^ 2 := by
    rw [← map_sub, U.norm_map, energy, ← integral_indicator (hm n).compl]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (g n) F, hg n, hf.coeFn_toLp] with x hx hy hw
    change F x = f x at hw
    rw [hx, Pi.sub_apply, hy, hw]
    by_cases h : x ∈ ball n <;> simp [h]
  refine ⟨fun n w => (series a b t hf n w).summable, fun n => U (g n), ?_, err, ?_⟩
  · intro n
    have hi : IntegrableOn f (ball n) :=
      (hf.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall _ _)
    have hgi : Integrable (g n : Plane → ℂ) :=
      (hi.integrable_indicator (hm n)).congr (hg n).symm
    filter_upwards [compat (g n) hgi] with ξ hξ
    change (𝓕 (g n) : H) ξ = _
    rw [hξ, Real.fourier_eq', (series a b t hf n _).tsum_eq, ← integral_indicator (hm n)]
    apply integral_congr_ae
    filter_upwards [hg n] with x hx
    rw [hx]
    by_cases h : x ∈ ball n
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, real_inner_smul_right, show -(2 : ℝ) * Real.pi * inner ℝ x ξ =
      -(2 * Real.pi * inner ℝ x ξ) by ring, Complex.ofReal_neg]
      rfl
    · simp [h]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := tail f hf
    simp_rw [← err] at h
    change Tendsto (fun n => ‖U (g n) - U F‖) atTop (𝓝 0)
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt
