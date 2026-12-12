import OMAStatements.S_mo_156318

/-!
# A covariance operator without a realizing probability measure

Credit: @deepqntm

Use the dual of an `ℓ¹` space with its topology of compact convergence. The operator is a
Gram operator with two families of coordinates. The countable, repeated prefix probes
separate the predual and give a dense separable subspace of the covariance range.
The remaining coordinates include every finitely supported unit direction of an
uncountable-dimensional Hilbert space.

A realizing measure would send these directions into `L²` by evaluating differences
of independent samples. The probe contributions have a common absolutely summable
pointwise bound. After subtracting them, boundedness on a countable measurable cover
forces all but countably many coordinate directions to have zero variance, a contradiction.
-/

section

open Set Filter Topology ContinuousLinearMap
open scoped CompactConvergenceCLM UniformConvergence

namespace CovarianceDual

noncomputable section

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev X := E →L_c[ℝ] ℝ

instance : CompleteSpace (X E) :=
  UniformConvergenceCLM.completeSpace (σ := RingHom.id ℝ) (F := ℝ) (E := E)
    CompactlyCoherentSpace.isCoherentWith sUnion_isCompact_eq_univ

instance : LocallyConvexSpace ℝ (X E) :=
  UniformConvergenceCLM.locallyConvexSpace ℝ {s : Set E | IsCompact s}
    ⟨∅, isCompact_empty⟩ (directedOn_of_sup_mem fun _ _ => IsCompact.union)

def fromNorm : StrongDual ℝ E →L[ℝ] X E where
  __ := (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
    {s : Set E | IsCompact s}).toLinearMap
  cont := ContinuousLinearMap.toUniformConvergenceCLM_continuous (RingHom.id ℝ) ℝ
    _ (fun _ hs => hs.isVonNBounded ℝ)

def eval (a : E) : StrongDual ℝ (X E) where
  toFun x := x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const a

omit [CompleteSpace E] in
@[simp] theorem eval_apply (a : E) (x : X E) : eval E a x = x a := rfl

private def weakEval : E →L[ℝ] WeakDual ℝ (StrongDual ℝ E) where
  __ := StrongDual.toWeakDual.toLinearMap.comp (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap
  cont := WeakDual.continuous_of_continuous_eval fun x => x.continuous

set_option maxHeartbeats 1500000 in
theorem eval_surjective : Function.Surjective (eval E) := by
  intro φ
  have hn : φ ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : X E) := φ.continuous.continuousAt.preimage_mem_nhds
    (by simpa using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨⟨C, ε⟩, ⟨hC, hε⟩, hsmall⟩ :=
    (CompactConvergenceCLM.hasBasis_nhds_zero_of_basis
      (Metric.nhds_basis_ball (x := (0 : ℝ)))).mem_iff.mp hn
  let D := closedAbsConvexHull ℝ (insert 0 C)
  have hcD : IsCompact D :=
    isCompact_closedAbsConvexHull_of_totallyBounded (hC.insert 0).totallyBounded
  have hD₀ : (0 : E) ∈ D := subset_closedAbsConvexHull (by simp)
  have hD : AbsConvex ℝ D := absConvex_convexClosedHull
  let A : E →ₗ[ℝ] WeakDual ℝ (StrongDual ℝ E) :=
    ε⁻¹ • (weakEval E).toLinearMap
  let w : WeakDual ℝ (StrongDual ℝ E) := StrongDual.toWeakDual (φ.comp (fromNorm E))
  suffices w ∈ A '' D by
    obtain ⟨a, _, ha⟩ := this
    refine ⟨ε⁻¹ • a, DFunLike.ext _ _ fun x => ?_⟩
    let x' := (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
      {s : Set E | IsCompact s}).symm x
    have hx : fromNorm E x' = x := LinearEquiv.apply_symm_apply _ _
    have ht := congrArg (fun q : WeakDual ℝ (StrongDual ℝ E) => q x') ha
    change ε⁻¹ * x' a = φ (fromNorm E x') at ht
    change x (ε⁻¹ • a) = φ x
    rw [map_smul, smul_eq_mul]
    exact ht.trans (congrArg φ hx)
  by_contra! hw
  have hCompact : IsCompact (A '' D) := hcD.image ((weakEval E).continuous.const_smul ε⁻¹)
  have : LocallyConvexSpace ℝ (WeakDual ℝ (StrongDual ℝ E)) := by
    change LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ (StrongDual ℝ E)))
    exact WeakBilin.locallyConvexSpace (𝕜 := ℝ) (E := StrongDual ℝ (StrongDual ℝ E))
      (F := StrongDual ℝ E) (B := topDualPairing ℝ (StrongDual ℝ E))
  obtain ⟨f, c, hfc, hcw⟩ :=
    geometric_hahn_banach_closed_point (hD.2.linear_image A) hCompact.isClosed hw
  have hrep : Function.Surjective (WeakBilin.eval (topDualPairing ℝ (StrongDual ℝ E))) :=
    LinearMap.dualEmbedding_surjective (𝕜 := ℝ)
      (E := StrongDual ℝ (StrongDual ℝ E)) (F := StrongDual ℝ E)
      (topDualPairing ℝ (StrongDual ℝ E))
  let hf : StrongDual ℝ (WeakBilin (topDualPairing ℝ (StrongDual ℝ E))) := f
  obtain ⟨x, hx⟩ := hrep hf
  have he (v : WeakDual ℝ (StrongDual ℝ E)) : f v = v x := by
    have h := congrArg (fun q : StrongDual ℝ (WeakBilin (topDualPairing ℝ (StrongDual ℝ E))) => q v) hx
    calc
      f v = hf v := rfl
      _ = (WeakBilin.eval (topDualPairing ℝ (StrongDual ℝ E)) x) v := h.symm
      _ = v x := rfl
  rw [he] at hcw
  change c < φ (fromNorm E x) at hcw
  have hc : 0 < c := by
    have h := hfc (A 0) ⟨0, hD₀, rfl⟩
    rw [he] at h
    change ε⁻¹ * x 0 < c at h
    simpa only [map_zero, mul_zero] using h
  let y := c⁻¹ • fromNorm E x
  have hy : y ∈ φ ⁻¹' Metric.ball 0 1 := hsmall (by
    intro a ha
    have haD : a ∈ D := subset_closedAbsConvexHull (mem_insert_of_mem _ ha)
    have hnaD : -a ∈ D := by
      simpa only [neg_one_smul] using hD.1 (-1 : ℝ) (by norm_num) (smul_mem_smul_set haD)
    have hpos := hfc (A a) ⟨a, haD, rfl⟩
    have hneg := hfc (A (-a)) ⟨-a, hnaD, rfl⟩
    rw [he] at hpos hneg
    change ε⁻¹ * x a < c at hpos
    change ε⁻¹ * x (-a) < c at hneg
    rw [map_neg] at hneg
    have hlt : |x a| < ε * c := by
      rw [abs_lt]
      constructor
      · have := (inv_mul_lt_iff₀ hε).mp hneg
        linarith
      · exact (inv_mul_lt_iff₀ hε).mp hpos
    change c⁻¹ * x a ∈ Metric.ball 0 ε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hc)]
    apply (inv_mul_lt_iff₀ hc).mpr
    simpa [mul_comm] using hlt)
  have hbad : 1 < φ y := by
    change 1 < φ (c⁻¹ • fromNorm E x)
    rw [map_smul, smul_eq_mul, lt_inv_mul_iff₀ hc, mul_one]
    exact hcw
  have hy' : |φ y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
  exact hbad.not_ge ((le_abs_self _).trans hy'.le)


def evalLinear : E →ₗ[ℝ] StrongDual ℝ (X E) where
  toFun := eval E
  map_add' a b := by
    apply DFunLike.ext
    intro x
    change x (a + b) = x a + x b
    exact map_add x a b
  map_smul' c a := by
    apply DFunLike.ext
    intro x
    change x (c • a) = c • x a
    exact map_smul x c a

omit [CompleteSpace E] in
theorem eval_injective : Function.Injective (eval E) := by
  intro a b hab
  apply (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).injective
  exact DFunLike.ext _ _ fun x => congrArg (fun z : StrongDual ℝ (X E) => z (fromNorm E x)) hab

def predual : StrongDual ℝ (X E) ≃ₗ[ℝ] E :=
  (LinearEquiv.ofBijective (evalLinear E) ⟨eval_injective E, eval_surjective E⟩).symm

@[simp] theorem eval_predual (x : StrongDual ℝ (X E)) : eval E (predual E x) = x :=
  (predual E).symm_apply_apply x

theorem continuous_predual : Continuous (predual E) := by
  apply (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).isometry.isEmbedding.isInducing.continuous_iff.mpr
  have heq : (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ) ∘ (predual E) =
      (fromNorm E).precomp ℝ := by
    funext a
    apply DFunLike.ext
    intro x
    exact congrArg (fun z : StrongDual ℝ (X E) => z (fromNorm E x)) (eval_predual E a)
  rw [heq]
  exact ((fromNorm E).precomp ℝ).continuous


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def covariance (L : E →L[ℝ] H) : StrongDual ℝ (X E) →L[ℝ] X E :=
  (fromNorm E).comp
    (((L.precomp ℝ).comp ((innerSL ℝ).comp L)).comp
      ⟨(predual E).toLinearMap, continuous_predual E⟩)

@[simp] theorem eval_covariance (L : E →L[ℝ] H) (a b : E) :
    eval E b (covariance E L (eval E a)) = inner ℝ (L a) (L b) := by
  have ha : predual E (eval E a) = a := (predual E).apply_symm_apply a
  change inner ℝ (L (predual E (eval E a))) (L b) = _
  rw [ha]

end

end CovarianceDual

end

section

open Filter Function
open scoped Topology

namespace CovarianceProbes

abbrev Probe := Σ n : ℕ, Fin n → Bool

def agrees {I : Type} (t : I → ℕ → Bool) (p : Probe) (i : I) : Prop :=
  ∀ k : Fin p.1, t i k = p.2 k

instance {I : Type} (t : I → ℕ → Bool) (p : Probe) (i : I) : Decidable (agrees t p i) :=
  inferInstanceAs (Decidable (∀ k : Fin p.1, t i k = p.2 k))

/-- Countably many finite prefixes separate absolutely summable signed coefficients.
Repeating each probe excludes cancellation by a summable family of auxiliary coordinates. -/
theorem eq_zero_of_repeated_probes {I : Type} {t : I → ℕ → Bool} (ht : Injective t)
    (a : I → ℝ) (b : Probe → ℕ → ℝ) (ha : Summable (fun i => ‖a i‖))
    (hb : ∀ p, Summable (b p))
    (h : ∀ p m, b p m + (∑' i, if agrees t p i then a i else 0) = 0) :
    a = 0 ∧ b = 0 := by
  classical
  let sums (p : Probe) := ∑' i, if agrees t p i then a i else 0
  have zeroSums (p : Probe) : sums p = 0 := by
    have hc : b p = fun _ => -sums p :=
      funext fun m => eq_neg_of_add_eq_zero_left (h p m)
    have hlim := (hb p).tendsto_atTop_zero
    rw [hc] at hlim
    have hh := tendsto_nhds_unique (tendsto_const_nhds (x := -sums p) (f := atTop)) hlim
    exact neg_eq_zero.mp hh
  refine ⟨funext (fun i => ?_), funext (fun p => funext (fun m => ?_))⟩
  · let p (n : ℕ) : Probe := ⟨n, fun k => t i k⟩
    let terms (n : ℕ) (j : I) := if agrees t (p n) j then a j else 0
    have hlim (j : I) : Tendsto (fun n => terms n j) atTop (𝓝 (if j = i then a j else 0)) := by
      by_cases hj : j = i
      · subst j
        simp [terms, agrees, p]
      · obtain ⟨k, hk⟩ : ∃ k, t j k ≠ t i k := by
          by_contra! hji
          exact hj (ht (funext hji))
        have hev : ∀ᶠ n in atTop, terms n j = 0 := by
          filter_upwards [eventually_ge_atTop (k + 1)] with n hn
          apply if_neg
          intro hprefix
          exact hk (hprefix ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) hn⟩)
        rw [if_neg hj]
        exact tendsto_const_nhds.congr' (hev.mono fun _ eq => eq.symm)
    have htsum := tendsto_tsum_of_dominated_convergence ha hlim
      (Eventually.of_forall fun n j => by
        dsimp only [terms]
        split <;> simp)
    have hsum : (fun n => ∑' j, terms n j) = fun _ => 0 :=
      funext fun n => zeroSums (p n)
    rw [hsum] at htsum
    have hval := tendsto_nhds_unique htsum
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
    simpa [tsum_ite_eq] using hval
  · have hs := h p m
    change b p m + sums p = 0 at hs
    simpa [zeroSums p] using hs

end CovarianceProbes

end

section

open MeasureTheory Set Filter Function Topology
open scoped ENNReal BigOperators

namespace CovarianceObstruction

/-- On an almost-everywhere countable cover, uniformly bounded rational combinations
force the squares to have bounded finite sums on each member of the cover. -/
theorem impossible {ι Ω : Type} [Uncountable ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ι → Ω → ℝ)
    (B : ℕ → Set Ω) (C : ℕ → ℝ)
    (hr : ∀ i, Measurable (r i)) (hB : ∀ n, MeasurableSet (B n))
    (hcover : ∀ᵐ ω ∂μ, ∃ n, ω ∈ B n)
    (hunit : ∀ i, (∫⁻ ω, ENNReal.ofReal ((r i ω)^2) ∂μ) ≠ 0)
    (hcomb : ∀ (n : ℕ) (s : Finset ι) (q : s → ℚ), ∀ᵐ ω ∂μ, ω ∈ B n →
      (∑ j : s, (q j : ℝ) * r j ω)^2 ≤ (C n)^2 * ∑ j : s, (q j : ℝ)^2) :
    False := by
  classical
  have squareBound (n : ℕ) (s : Finset ι) :
      ∀ᵐ ω ∂μ, ω ∈ B n → ∑ i ∈ s, (r i ω)^2 ≤ (C n)^2 := by
    have qall : ∀ᵐ ω ∂μ, ∀ q : s → ℚ, ω ∈ B n →
        (∑ j : s, (q j : ℝ) * r j ω)^2 ≤ (C n)^2 * ∑ j : s, (q j : ℝ)^2 :=
      ae_all_iff.2 (hcomb n s)
    filter_upwards [qall] with ω hq hω
    let a : s → ℝ := fun i => r i ω
    have hd : DenseRange (fun q : s → ℚ => fun i : s => (q i : ℝ)) :=
      DenseRange.piMap (fun _ : s => (Rat.denseRange_cast (𝕜 := ℝ)))
    have hrq : (∑ i : s, a i * a i)^2 ≤ (C n)^2 * ∑ i : s, (a i)^2 :=
      hd.induction_on (p := fun v =>
        (∑ i : s, v i * a i)^2 ≤ (C n)^2 * ∑ i : s, (v i)^2) a
        (isClosed_le (by fun_prop) (by fun_prop)) (fun q => hq q hω)
    let S : ℝ := ∑ i : s, (a i)^2
    have hs : S^2 ≤ (C n)^2 * S := by simpa [S, pow_two] using hrq
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb : S ≤ (C n)^2 := by
      rcases hS.eq_or_lt with h | h
      · rw [← h]
        exact sq_nonneg _
      · rw [pow_two] at hs
        exact (mul_le_mul_iff_right₀ h).mp (by simpa [mul_comm ((C n)^2) S] using hs)
    rw [← Finset.sum_coe_sort s (fun i => (r i ω)^2)]
    exact hb
  let f (n : ℕ) (i : ι) := ∫⁻ ω in B n, ENNReal.ofReal ((r i ω)^2) ∂μ
  have hm (i : ι) : Measurable (fun ω => ENNReal.ofReal ((r i ω)^2)) := by
    fun_prop (disch := exact hr i)
  have fsum (n : ℕ) (s : Finset ι) : ∑ i ∈ s, f n i ≤ ENNReal.ofReal ((C n)^2) := calc
    ∑ i ∈ s, f n i =
        ∫⁻ ω, ∑ i ∈ s, ENNReal.ofReal ((r i ω)^2) ∂μ.restrict (B n) :=
      (lintegral_finsetSum s (fun i _ => hm i)).symm
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal ((C n)^2) ∂μ.restrict (B n) := by
      apply lintegral_mono_ae
      filter_upwards [(ae_restrict_iff' (hB n)).mpr (squareBound n s)] with ω hω
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hω
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal ((C n)^2) ∂μ :=
      setLIntegral_le_lintegral _ _
    _ = _ := by simp
  have hcount (n : ℕ) : (support (f n)).Countable := by
    apply Summable.countable_support_ennreal
    rw [ENNReal.tsum_eq_iSup_sum]
    exact ((iSup_le (fsum n)).trans_lt ENNReal.ofReal_lt_top).ne
  have hU : (⋃ n, support (f n)).Countable := Set.countable_iUnion hcount
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ⋃ n, support (f n) := by
    by_contra! contra
    exact (Set.not_countable_univ (α := ι)) (hU.mono fun i _ => contra i)
  have hz (n : ℕ) : f n i = 0 := by
    simpa [Function.mem_support] using
      (show i ∉ support (f n) from fun hn => hi (Set.mem_iUnion_of_mem n hn))
  have hone (n : ℕ) : ∀ᵐ ω ∂μ, ω ∈ B n → ENNReal.ofReal ((r i ω)^2) = 0 :=
    (setLIntegral_eq_zero_iff (hB n) (hm i)).mp (hz n)
  have hzero : (fun ω => ENNReal.ofReal ((r i ω)^2)) =ᵐ[μ] 0 := by
    filter_upwards [ae_all_iff.mpr hone, hcover] with ω hall hex
    obtain ⟨n, hn⟩ := hex
    exact hall n hn
  exact hunit i ((lintegral_eq_zero_iff (hm i)).2 hzero)

end CovarianceObstruction

end

section

open Set Filter Function Cardinal ContinuousLinearMap
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace

namespace CovarianceFeatures

noncomputable section

open scoped Classical

abbrev Aux := CovarianceProbes.Probe × ℕ
abbrev Hilbert := lp (fun _ : ℝ ⊕ Aux => ℝ) 2

def axis (j : ℝ ⊕ Aux) : Hilbert := lp.single 2 j 1

@[simp] theorem norm_axis (j : ℝ ⊕ Aux) : ‖axis j‖ = 1 := by
  simp [axis, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

theorem orthonormal_axis : Orthonormal ℝ axis := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [axis, lp.inner_single_left]
  by_cases h : i = j
  · subst j
    simp [axis]
  · simp [axis, h]

def embed : (ℝ →₀ ℝ) →ₗ[ℝ] Hilbert :=
  Finsupp.linearCombination ℝ (fun j => axis (.inl j))

abbrev Direction := {v : ℝ →₀ ℝ // ‖embed v‖ = 1}
abbrev Index := Aux ⊕ Direction
abbrev E := lp (fun _ : Index => ℝ) 1

def basisDir (j : ℝ) : Direction :=
  ⟨Finsupp.single j 1, by simp [embed, Finsupp.linearCombination_single]⟩

@[simp] theorem embed_basisDir (j : ℝ) : embed (basisDir j).val = axis (.inl j) := by
  simp [basisDir, embed, Finsupp.linearCombination_single]

def unitDir (v : ℝ →₀ ℝ) (hv : ‖embed v‖ ≠ 0) : Direction :=
  ⟨‖embed v‖⁻¹ • v, by simp [norm_smul, hv]⟩

@[simp] theorem embed_unitDir (v : ℝ →₀ ℝ) (hv : ‖embed v‖ ≠ 0) :
    embed (unitDir v hv).val = ‖embed v‖⁻¹ • embed v :=
  map_smul _ _ _

theorem exists_code : ∃ t : Direction → ℕ → Bool, Injective t := by
  have hc : #Direction ≤ #(ℕ → Bool) := calc
    #Direction ≤ #(ℝ →₀ ℝ) := Cardinal.mk_subtype_le _
    _ = 𝔠 := by rw [mk_finsupp_of_infinite, max_self, mk_real]
    _ = #(ℕ → Bool) := by rw [← power_def, mk_bool, mk_nat, two_power_aleph0]
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hc
  exact ⟨f, f.injective⟩

def code : Direction → ℕ → Bool := Classical.choose exists_code

theorem code_injective : Injective code := Classical.choose_spec exists_code

def hasPrefix (p : Aux) (i : Direction) : Prop := CovarianceProbes.agrees code p.1 i

instance (p : Aux) (i : Direction) : Decidable (hasPrefix p i) :=
  inferInstanceAs (Decidable (CovarianceProbes.agrees code p.1 i))

local instance auxEncoding : Encodable Aux := Encodable.ofCountable Aux

def weight (p : Aux) : ℝ := (1 / 2) ^ Encodable.encode p

theorem weight_pos (p : Aux) : 0 < weight p := by
  unfold weight
  positivity

theorem summable_weight : Summable weight := by
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 : ℝ) / 2)
    (by norm_num)).comp_injective (Encodable.encode_injective (α := Aux))

def probe (p : Aux) : Hilbert := weight p • axis (.inr p)

@[simp] theorem norm_probe (p : Aux) : ‖probe p‖ = weight p := by
  simp [probe, norm_smul, abs_of_pos (weight_pos p)]

def term (i : Direction) (p : Aux) : Hilbert := if hasPrefix p i then probe p else 0

theorem norm_term_le (i : Direction) (p : Aux) : ‖term i p‖ ≤ weight p := by
  unfold term
  split <;> simp [le_of_lt (weight_pos p)]

theorem summable_term (i : Direction) : Summable (term i) :=
  Summable.of_norm_bounded summable_weight (norm_term_le i)

def tests (i : Direction) : Hilbert := ∑' p, term i p

def feature : Index → Hilbert :=
  Sum.elim probe (fun i => embed i.val + tests i)

theorem norm_feature_le (i : Index) : ‖feature i‖ ≤ 1 + ∑' p, weight p := by
  cases i with
  | inl p =>
    change ‖probe p‖ ≤ 1 + ∑' p, weight p
    rw [norm_probe]
    exact (summable_weight.le_tsum p (fun q _ => (weight_pos q).le)).trans (by linarith)
  | inr i =>
    change ‖embed i.val + tests i‖ ≤ 1 + ∑' p, weight p
    have hs := summable_weight.of_nonneg_of_le (fun p => norm_nonneg (term i p)) (norm_term_le i)
    calc
      ‖embed i.val + tests i‖ ≤ ‖embed i.val‖ + ‖tests i‖ := norm_add_le _ _
      _ ≤ 1 + ∑' p, weight p := by
        rw [i.property]
        apply add_le_add_right
        exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (norm_term_le i) summable_weight)

def synthesis : E →L[ℝ] Hilbert :=
  (lp.tsumCLM ℝ Index Hilbert).comp (lp.mapCLM 1
    (fun i => toSpanSingleton ℝ (feature i))
    (show 0 ≤ 1 + ∑' p, weight p from
      add_nonneg zero_le_one (tsum_nonneg fun p => (weight_pos p).le))
    (by simpa only [norm_toSpanSingleton] using norm_feature_le))

theorem synthesis_apply (a : E) : synthesis a = ∑' i, a i • feature i := rfl

theorem summable_norm (a : E) : Summable (fun i => ‖a i‖) := by
  simpa using (lp.memℓp a).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)

theorem summable_synthesis (a : E) : Summable (fun i => a i • feature i) := by
  apply Summable.of_norm_bounded ((summable_norm a).mul_right (1 + ∑' p, weight p))
  intro i
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_feature_le i) (norm_nonneg _)

def coordinate (i : Index) : E := lp.single 1 i 1

@[simp] theorem norm_coordinate (i : Index) : ‖coordinate i‖ = 1 := by
  simp [coordinate, lp.norm_single]

@[simp] theorem synthesis_coordinate (i : Index) : synthesis (coordinate i) = feature i := by
  rw [synthesis_apply]
  classical
  have h : (fun j => coordinate i j • feature j) = fun j => if j = i then feature j else 0 := by
    funext j
    by_cases h : j = i <;> simp [h, coordinate]
  rw [h, tsum_ite_eq]

@[simp] theorem eval_hilbert (j : ℝ ⊕ Aux) (v : Hilbert) :
    lp.evalCLM (𝕜 := ℝ) (fun _ : ℝ ⊕ Aux => ℝ) 2 j v = v j :=
  rfl

@[simp] theorem embed_aux (v : ℝ →₀ ℝ) (p : Aux) : embed v (.inr p) = 0 := by
  have h : (lp.evalCLM (𝕜 := ℝ) (fun _ : ℝ ⊕ Aux => ℝ) 2 (.inr p)).toLinearMap.comp embed = 0 := by
    ext j
    simp [embed, Finsupp.linearCombination_single, axis]
  exact DFunLike.congr_fun h v

theorem probe_aux (p q : Aux) : probe q (.inr p) = if q = p then weight p else 0 := by
  by_cases h : q = p
  · subst q
    simp [probe, axis]
  · have hn : (Sum.inr p : ℝ ⊕ Aux) ≠ .inr q := fun he => h (Sum.inr.inj he.symm)
    change weight q * lp.single 2 (E := fun _ : ℝ ⊕ Aux => ℝ) (.inr q) 1 (.inr p) = _
    rw [lp.single_apply_ne 2 _ _ hn, mul_zero, if_neg h]

theorem tests_aux (i : Direction) (p : Aux) :
    tests i (.inr p) = if hasPrefix p i then weight p else 0 := by
  let e := lp.evalCLM (𝕜 := ℝ) (fun _ : ℝ ⊕ Aux => ℝ) 2 (Sum.inr p)
  change e (∑' q, term i q) = _
  rw [e.map_tsum (summable_term i)]
  have h : (fun q => e (term i q)) = fun q => if q = p then
      (if hasPrefix q i then weight q else 0) else 0 := by
    funext q
    by_cases h : q = p
    · subst q
      by_cases hm : hasPrefix p i <;> simp [e, term, hm, probe_aux]
    · by_cases hm : hasPrefix q i <;> simp [e, term, hm, probe_aux, h]
  rw [h, tsum_ite_eq]

theorem synthesis_aux (a : E) (p : Aux) :
    synthesis a (.inr p) = weight p *
      (a (.inl p) + ∑' i, if hasPrefix p i then a (.inr i) else 0) := by
  let e := lp.evalCLM (𝕜 := ℝ) (fun _ : ℝ ⊕ Aux => ℝ) 2 (Sum.inr p)
  change e (synthesis a) = _
  rw [synthesis_apply, e.map_tsum (summable_synthesis a)]
  let f : Index → ℝ := fun z => e (a z • feature z)
  have hs : Summable f := ((summable_synthesis a).hasSum.map e e.continuous).summable
  have hsplit := Summable.tsum_sum (f := f)
    (hs.comp_injective Sum.inl_injective) (hs.comp_injective Sum.inr_injective)
  have hl : (∑' q : Aux, e (a (.inl q) • feature (.inl q))) = a (.inl p) * weight p := by
    have h : (fun q : Aux => e (a (.inl q) • feature (.inl q))) =
        fun q => if q = p then a (.inl q) * weight q else 0 := by
      funext q
      by_cases h : q = p <;> simp [e, feature, probe_aux, h]
    rw [h, tsum_ite_eq]
  have hr : (fun i : Direction => e (a (.inr i) • feature (.inr i))) =
      fun i => weight p * (if hasPrefix p i then a (.inr i) else 0) := by
    funext i
    change a (.inr i) * (embed i.val (.inr p) + tests i (.inr p)) = _
    rw [embed_aux, zero_add, tests_aux]
    split <;> simp [mul_comm]
  refine hsplit.trans ?_
  change ((∑' q : Aux, e (a (.inl q) • feature (.inl q))) +
      ∑' i : Direction, e (a (.inr i) • feature (.inr i))) = _
  rw [hl, hr, tsum_mul_left, mul_add, mul_comm (weight p) (a (.inl p))]

theorem eq_zero_of_aux (a : E) (h : ∀ p : Aux, synthesis a (.inr p) = 0) : a = 0 := by
  have hl (p : CovarianceProbes.Probe) : Summable (fun m => a (.inl (p, m))) :=
    (Summable.of_norm (summable_norm a)).comp_injective
      (fun _ _ he => congrArg Prod.snd (Sum.inl.inj he))
  have hr : Summable (fun i : Direction => ‖a (.inr i)‖) :=
    (summable_norm a).comp_injective Sum.inr_injective
  obtain ⟨h₁, h₂⟩ := CovarianceProbes.eq_zero_of_repeated_probes code_injective
    (fun i => a (.inr i)) (fun p m => a (.inl (p, m))) hr hl (by
      intro p m
      have hh := h (p, m)
      rw [synthesis_aux, mul_eq_zero] at hh
      exact hh.resolve_left (weight_pos _).ne')
  ext i
  cases i with
  | inl p => exact congrFun (congrFun h₂ p.1) p.2
  | inr v => exact congrFun h₁ v

theorem dense_synthesis : DenseRange synthesis := by
  let S := (LinearMap.range synthesis.toLinearMap).topologicalClosure
  have hS : IsClosed (S : Set Hilbert) := Submodule.isClosed_topologicalClosure _
  have memS (a : E) : synthesis a ∈ S := Submodule.le_topologicalClosure _ ⟨a, rfl⟩
  have probeS (p : Aux) : probe p ∈ S := by
    simpa [feature] using memS (coordinate (.inl p))
  have testS (i : Direction) : tests i ∈ S := by
    refine hS.mem_of_tendsto (summable_term i).hasSum (Eventually.of_forall fun s =>
      S.sum_mem fun p _ => ?_)
    by_cases h : hasPrefix p i
    · simpa [term, h] using probeS p
    · simp [term, h]
  have axisS (j : ℝ ⊕ Aux) : axis j ∈ S := by
    cases j with
    | inl j =>
      have h := memS (coordinate (.inr (basisDir j)))
      rw [synthesis_coordinate] at h
      change embed (basisDir j).val + tests (basisDir j) ∈ S at h
      simpa using S.sub_mem h (testS (basisDir j))
    | inr p =>
      simpa [probe, smul_smul, (weight_pos p).ne'] using S.smul_mem (weight p)⁻¹ (probeS p)
  intro x
  change x ∈ S
  refine hS.mem_of_tendsto (lp.hasSum_single (E := fun _ : ℝ ⊕ Aux => ℝ)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) x) ?_
  exact Eventually.of_forall fun s => S.sum_mem (fun j _ => by
      simpa only [axis, ← lp.single_smul, smul_eq_mul, mul_one] using S.smul_mem (x j) (axisS j))

end

end CovarianceFeatures

end

section

open Set Filter Function TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace CovarianceOperator

noncomputable section

open CovarianceDual CovarianceFeatures OMA.S_mo_156318

def operatorMap : StrongDual ℝ (X E) →L[ℝ] X E := covariance E synthesis

theorem isCovarianceOperator : IsCovarianceOperator operatorMap := by
  constructor
  · intro φ ψ
    obtain ⟨a, rfl⟩ := eval_surjective E φ
    obtain ⟨b, rfl⟩ := eval_surjective E ψ
    simp only [operatorMap, eval_covariance]
    exact real_inner_comm _ _
  · intro φ
    obtain ⟨a, rfl⟩ := eval_surjective E φ
    simp only [operatorMap, eval_covariance]
    exact real_inner_self_nonneg

def auxiliaryImage (p : Aux) : X E := operatorMap (eval E (coordinate (.inl p)))

theorem dense_auxiliaryImage : Dense (Submodule.span ℝ (range auxiliaryImage) : Set (X E)) := by
  classical
  let S := (Submodule.span ℝ (range auxiliaryImage)).topologicalClosure
  intro x
  change x ∈ S
  by_contra hx
  obtain ⟨f, c, hsep, hxc⟩ :=
    geometric_hahn_banach_closed_point S.convex (Submodule.isClosed_topologicalClosure _) hx
  have vanish (y : X E) (hy : y ∈ S) : f y = 0 := by
    by_contra hne
    have hh := hsep ((c / f y) • y) (S.smul_mem _ hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hh
    exact (lt_irrefl _ hh)
  obtain ⟨a, rfl⟩ := eval_surjective E f
  have ha (p : Aux) : synthesis a (.inr p) = 0 := by
    have h := vanish (auxiliaryImage p) (Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_range_self p)))
    change eval E a (covariance E synthesis (eval E (coordinate (.inl p)))) = 0 at h
    rw [eval_covariance, synthesis_coordinate] at h
    change inner ℝ (probe p) (synthesis a) = 0 at h
    rw [probe, real_inner_smul_left, axis, lp.inner_single_left, Real.inner_apply, one_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (weight_pos p).ne'
  have ha0 := eq_zero_of_aux a ha
  have h0 := hsep 0 (S.zero_mem)
  subst a
  change eval E 0 0 < c at h0
  change c < x 0 at hxc
  simp only [map_zero] at h0 hxc
  exact hxc.not_gt h0

theorem separable_range : SeparableSpace (LinearMap.range operatorMap.toLinearMap) := by
  let R := LinearMap.range operatorMap.toLinearMap
  let g (p : Aux) : R := ⟨auxiliaryImage p, ⟨eval E (coordinate (.inl p)), rfl⟩⟩
  let S := Submodule.span ℝ (range g)
  have heq : S.map R.subtype = Submodule.span ℝ (range auxiliaryImage) := by
    rw [show S = Submodule.span ℝ (range g) from rfl, Submodule.map_span, ← Set.range_comp]
    rfl
  have hd : Dense ((↑) '' (S : Set R) : Set (X E)) := by
    change Dense ((S.map R.subtype : Submodule ℝ (X E)) : Set (X E))
    rw [heq]
    exact dense_auxiliaryImage
  have hs : Dense (S : Set R) := by
    intro x
    rw [closure_subtype]
    exact hd x.val
  have hsep : IsSeparable (closure (S : Set R)) := (Set.countable_range g).isSeparable.span.closure
  rw [hs.closure_eq] at hsep
  exact isSeparable_univ_iff.mp hsep

end

end CovarianceOperator

end

section

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace CovarianceMoments

noncomputable section

open CovarianceDual OMA.S_mo_156318

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace (X E)] [BorelSpace (X E)]

/-- Evaluations of the difference of two sample points, before passing to equivalence classes. -/
def difference (a : E) (z : X E × X E) : ℝ := z.1 a - z.2 a

def centered (P : Measure (X E)) (a : E) (x : X E) : ℝ :=
  x a - ∫ y, y a ∂P

variable {P : Measure (X E)} [IsProbabilityMeasure P] {L : E →L[ℝ] H}
  (hP : HasCovariance P (covariance E L))

omit [CompleteSpace E] in
theorem measurable_centered (P : Measure (X E)) (a : E) : Measurable (centered P a) :=
  (eval E a).continuous.measurable.sub measurable_const

include hP

omit [IsProbabilityMeasure P] in
theorem memLp_centered (a : E) : MemLp (centered P a) 2 P := by
  apply (memLp_two_iff_integrable_sq (measurable_centered P a).aestronglyMeasurable).2
  simpa only [centered, pow_two, CovarianceDual.eval_apply] using hP.2.1 (eval E a) (eval E a)

omit [BorelSpace (X E)] in
theorem integral_centered (a : E) : ∫ x, centered P a x ∂P = 0 := by
  have ha : Integrable (fun x : X E => x a) P := by
    simpa only [CovarianceDual.eval_apply] using hP.1 (eval E a)
  unfold centered
  rw [integral_sub ha (integrable_const _)]
  simp

omit [BorelSpace (X E)] [IsProbabilityMeasure P] in
theorem integral_sq_centered (a : E) : ∫ x, (centered P a x)^2 ∂P = ‖L a‖^2 := by
  have h := hP.2.2 (eval E a) (eval E a)
  rw [eval_covariance, real_inner_self_eq_norm_sq] at h
  simpa only [centered, pow_two, CovarianceDual.eval_apply] using h.symm

theorem memLp_difference (a : E) : MemLp (difference a) 2 (P.prod P) := by
  have hc := memLp_centered hP a
  have h₁ := hc.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))
  have h₂ := hc.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P))
  convert h₁.sub h₂ using 1
  funext z
  simp only [difference, Function.comp_apply, Pi.sub_apply, centered]
  ring

theorem integral_sq_difference (a : E) :
    ∫ z, (difference a z)^2 ∂P.prod P = 2 * ‖L a‖^2 := by
  let f := centered P a
  have hc := memLp_centered hP a
  have h₁ : Integrable (fun z : X E × X E => (f z.1)^2) (P.prod P) :=
    (hc.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))).integrable_sq
  have h₂ : Integrable (fun z : X E × X E => (f z.2)^2) (P.prod P) :=
    (hc.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P))).integrable_sq
  have hi : Integrable f P := hc.integrable (by norm_num)
  have hcProd := hi.mul_prod hi
  have hsq : (fun z : X E × X E => (difference a z)^2) =
      fun z => ((f z.1)^2 + (f z.2)^2) - 2 * (f z.1 * f z.2) := by
    funext z
    dsimp [difference, f, centered]
    ring
  rw [hsq]
  calc
    _ = (∫ z : X E × X E, ((f z.1)^2 + (f z.2)^2) ∂P.prod P) -
        (∫ z : X E × X E, 2 * (f z.1 * f z.2) ∂P.prod P) :=
      integral_sub (h₁.add h₂) (hcProd.const_mul 2)
    _ = _ := by
      rw [integral_add h₁ h₂, integral_const_mul,
        integral_fun_fst (fun x : X E => (f x)^2),
        integral_fun_snd (fun x : X E => (f x)^2), integral_prod_mul f f]
      simp [f, integral_centered hP, integral_sq_centered hP, two_mul]

def sampleLinear : E →ₗ[ℝ] Lp ℝ 2 (P.prod P) where
  toFun a := (memLp_difference hP a).toLp (difference a)
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(memLp_difference hP (a + b)).coeFn_toLp,
      (memLp_difference hP a).coeFn_toLp, (memLp_difference hP b).coeFn_toLp,
      Lp.coeFn_add ((memLp_difference hP a).toLp (difference a))
        ((memLp_difference hP b).toLp (difference b))] with z hz ha hb hadd
    rw [hz, hadd, Pi.add_apply, ha, hb]
    simp only [difference, map_add]
    ring
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(memLp_difference hP (c • a)).coeFn_toLp,
      (memLp_difference hP a).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_difference hP a).toLp (difference a))] with z hz ha hsmul
    rw [hz, RingHom.id_apply, hsmul, Pi.smul_apply, ha]
    simp only [difference, map_smul, smul_eq_mul, mul_sub]

theorem norm_sq_sampleLinear (a : E) :
    ‖sampleLinear hP a‖^2 = 2 * ‖L a‖^2 := calc
  ‖sampleLinear hP a‖^2 = ∫ z, (difference a z)^2 ∂P.prod P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_difference hP a).coeFn_toLp] with z hz
    change inner ℝ (((memLp_difference hP a).toLp (difference a)) z)
        (((memLp_difference hP a).toLp (difference a)) z) = _
    rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  _ = _ := integral_sq_difference hP a

/-- The covariance identity extends the sample difference map from the dense Hilbert-space
range to the whole Hilbert space, scaling norms by the square root of two. -/
theorem exists_realization (hL : DenseRange L) :
    ∃ T : H →L[ℝ] Lp ℝ 2 (P.prod P),
      (∀ v, ‖T v‖ = Real.sqrt 2 * ‖v‖) ∧
      ∀ a, ⇑(T (L a)) =ᵐ[P.prod P] difference a := by
  have hn (a : E) : ‖sampleLinear hP a‖ = Real.sqrt 2 * ‖L a‖ := by
    have hs := congrArg Real.sqrt (norm_sq_sampleLinear hP a)
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num)]
      using hs
  have hd : DenseRange L.toLinearMap := hL
  have hb : ∃ C : ℝ, ∀ a, ‖sampleLinear hP a‖ ≤ C * ‖L.toLinearMap a‖ :=
    ⟨Real.sqrt 2, fun a => (hn a).le⟩
  let T := (sampleLinear hP).extendOfNorm L.toLinearMap
  have hT (a : E) : T (L a) = sampleLinear hP a :=
    LinearMap.extendOfNorm_eq hd hb a
  refine ⟨T, ?_, fun a => ?_⟩
  · intro v
    apply hL.induction_on (p := fun v => ‖T v‖ = Real.sqrt 2 * ‖v‖) v
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro a
      rw [hT, hn]
  · rw [hT]
    exact (memLp_difference hP a).coeFn_toLp

end

end CovarianceMoments

end

section

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace CovarianceFinish

noncomputable section

open CovarianceDual CovarianceFeatures CovarianceOperator CovarianceMoments OMA.S_mo_156318

local instance : MeasurableSpace (X E) := borel (X E)
local instance : BorelSpace (X E) := ⟨rfl⟩

abbrev Sample := X E × X E

/-- Each sample point is bounded on the coordinate vectors in the norm of the predual.
The bounds are closed conditions for the compact-convergence topology. -/
def boundBall (n : ℕ) : Set (X E) :=
  {x | ∀ i : Index, ‖x (coordinate i)‖ ≤ (n : ℝ)}

theorem isClosed_boundBall (n : ℕ) : IsClosed (boundBall n) := by
  have h : boundBall n = ⋂ i : Index, {x : X E | ‖x (coordinate i)‖ ≤ (n : ℝ)} := by
    ext x
    simp [boundBall]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le ((eval E (coordinate i)).continuous.norm) continuous_const

theorem exists_boundBall (x : X E) : ∃ n, x ∈ boundBall n := by
  let x' : StrongDual ℝ E := (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ)
    ℝ {s : Set E | IsCompact s}).symm x
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x'‖
  refine ⟨n, fun i => ?_⟩
  change ‖x' (coordinate i)‖ ≤ _
  exact (x'.le_opNorm _).trans (by simpa using hn)

theorem boundBall_mono {m n : ℕ} (hmn : m ≤ n) : boundBall m ⊆ boundBall n :=
  fun _ hx i => (hx i).trans (Nat.cast_le.mpr hmn)

section RandomVariables

variable {P : Measure (X E)}
variable (T : Hilbert →L[ℝ] Lp ℝ 2 (P.prod P))
  (hnorm : ∀ v, ‖T v‖ = Real.sqrt 2 * ‖v‖)

def probeMagnitude (z : Sample) : ℝ := ∑' p, ‖(T (probe p)) z‖

theorem measurable_probeMagnitude : Measurable (probeMagnitude T) :=
  Measurable.tsum fun _ => (Lp.stronglyMeasurable _).measurable.norm

include hnorm in
theorem summable_norm_of_probes : Summable (fun p => ‖T (probe p)‖) := by
  simpa only [hnorm, norm_probe] using summable_weight.mul_left (Real.sqrt 2)

include hnorm in
theorem ae_summable_probes : ∀ᵐ z ∂P.prod P, Summable (fun p => ‖(T (probe p)) z‖) := by
  refine summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun p => Lp.aestronglyMeasurable (T (probe p))) ?_
  simpa only [Lp.enorm_def] using
    tsum_enorm_ne_top_iff_summable_norm.mpr (summable_norm_of_probes T hnorm)

include hnorm in
theorem ae_tests_le_probeMagnitude (i : Direction) :
    ∀ᵐ z ∂P.prod P, ‖(T (tests i)) z‖ ≤ probeMagnitude T z := by
  have hnorms : Summable (fun p => ‖T (term i p)‖) := by
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg (T (term i p))) ?_
      (summable_norm_of_probes T hnorm)
    intro p
    rw [hnorm, hnorm, norm_probe]
    exact mul_le_mul_of_nonneg_left (norm_term_le i p) (Real.sqrt_nonneg _)
  have hpoint (p : Aux) :
      ∀ᵐ z ∂P.prod P, ‖(T (term i p)) z‖ ≤ ‖(T (probe p)) z‖ := by
    by_cases h : hasPrefix p i
    · simp [term, h]
    · rw [term, if_neg h, map_zero]
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P.prod P)] with z hz
      exact ((congrArg norm hz).trans (norm_zero (E := ℝ))).le.trans (norm_nonneg _)
  rw [tests, T.map_tsum (summable_term i)]
  filter_upwards [Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hnorms),
    ae_all_iff.mpr hpoint, ae_summable_probes T hnorm] with z hz hdom hsum
  rw [hz]
  have hsum' := Summable.of_nonneg_of_le (fun p => norm_nonneg ((T (term i p)) z)) hdom hsum
  exact (norm_tsum_le_tsum_norm hsum').trans (hsum'.tsum_le_tsum hdom hsum)

def cover (n : ℕ) : Set Sample :=
  (boundBall n ×ˢ boundBall n) ∩ {z | probeMagnitude T z ≤ (n : ℝ)}

theorem measurableSet_cover (n : ℕ) : MeasurableSet (cover T n) :=
  ((isClosed_boundBall n).measurableSet.prod (isClosed_boundBall n).measurableSet).inter
    (measurableSet_le (measurable_probeMagnitude T) measurable_const)

theorem exists_cover (z : Sample) : ∃ n, z ∈ cover T n := by
  obtain ⟨l, hl⟩ := exists_boundBall z.1
  obtain ⟨m, hm⟩ := exists_boundBall z.2
  obtain ⟨k, hk⟩ := exists_nat_ge (probeMagnitude T z)
  refine ⟨max l (max m k), ⟨boundBall_mono (le_max_left _ _) hl,
    boundBall_mono ((le_max_left m k).trans (le_max_right l _)) hm⟩, ?_⟩
  exact hk.trans (Nat.cast_le.mpr ((le_max_right m k).trans (le_max_right l _)))

variable (hsample : ∀ a : E, ⇑(T (synthesis a)) =ᵐ[P.prod P] difference a)

include hnorm hsample in
theorem ae_directions_bound (n : ℕ) (i : Direction) :
    ∀ᵐ z ∂P.prod P, z ∈ cover T n → ‖(T (embed i.val)) z‖ ≤ 3 * (n : ℝ) := by
  have h := hsample (coordinate (.inr i))
  rw [synthesis_coordinate] at h
  change ⇑(T (embed i.val + tests i)) =ᵐ[P.prod P] difference (coordinate (.inr i)) at h
  rw [map_add] at h
  filter_upwards [h, Lp.coeFn_add (T (embed i.val)) (T (tests i)),
    ae_tests_le_probeMagnitude T hnorm i] with z hz hadd htests hm
  have hleft := hm.1.1 (.inr i)
  have hright := hm.1.2 (.inr i)
  have hdiff : ‖difference (coordinate (.inr i)) z‖ ≤ (n : ℝ) + n :=
    (norm_sub_le _ _).trans (add_le_add hleft hright)
  have ht : ‖(T (tests i)) z‖ ≤ (n : ℝ) := htests.trans hm.2
  have heq : (T (embed i.val)) z =
      difference (coordinate (.inr i)) z - (T (tests i)) z := by
    change ((T (embed i.val) + T (tests i)) : Lp ℝ 2 (P.prod P)) z =
      (T (embed i.val)) z + (T (tests i)) z at hadd
    linarith
  rw [heq]
  exact (norm_sub_le _ _).trans (by linarith)

include hnorm hsample in
theorem ae_finiteVector_bound (n : ℕ) (v : ℝ →₀ ℝ) :
    ∀ᵐ z ∂P.prod P, z ∈ cover T n →
      ‖(T (embed v)) z‖ ≤ (3 * (n : ℝ)) * ‖embed v‖ := by
  by_cases hv : ‖embed v‖ = 0
  · have hv' := norm_eq_zero.mp hv
    rw [hv', map_zero, norm_zero, mul_zero]
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P.prod P)] with z hz _
    exact ((congrArg norm hz).trans (norm_zero (E := ℝ))).le
  · let i := unitDir v hv
    have heq : ‖embed v‖ • embed i.val = embed v := by
      simp [i, smul_smul, hv]
    have hmap : ‖embed v‖ • T (embed i.val) = T (embed v) := by
      rw [← map_smul, heq]
    filter_upwards [ae_directions_bound T hnorm hsample n i,
      Lp.coeFn_smul ‖embed v‖ (T (embed i.val))] with z hbound hsmul hm
    rw [hmap] at hsmul
    rw [hsmul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖embed v‖ * ‖(T (embed i.val)) z‖ ≤ ‖embed v‖ * (3 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound hm) (norm_nonneg _)
      _ = _ := mul_comm _ _

theorem lintegral_sq_ne_zero (f : Lp ℝ 2 (P.prod P)) (hf : f ≠ 0) :
    (∫⁻ z, ENNReal.ofReal ((f z)^2) ∂P.prod P) ≠ 0 := by
  intro h
  apply hf
  apply Lp.ext
  have hm : Measurable (fun z => ENNReal.ofReal ((f z)^2)) :=
    (Lp.stronglyMeasurable f).measurable.pow_const 2 |>.ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff hm).mp h,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P.prod P)] with z hz hzero
  rw [hzero]
  exact sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (sq_nonneg _))

include hnorm hsample in
/-- The nonseparable Hilbert coordinates would have to be pointwise bounded on each member
of a countable measurable cover, which contradicts their nonzero variances. -/
theorem impossible_realization [IsProbabilityMeasure P] : False := by
  classical
  let r (j : ℝ) : Sample → ℝ := T (axis (.inl j))
  refine CovarianceObstruction.impossible (P.prod P) r (cover T)
    (fun n => 3 * (n : ℝ)) (fun j => (Lp.stronglyMeasurable _).measurable)
    (measurableSet_cover T) (Eventually.of_forall (exists_cover T)) ?_ ?_
  · intro j
    apply lintegral_sq_ne_zero
    intro hz
    have h := hnorm (axis (.inl j))
    rw [hz, norm_zero, norm_axis, mul_one] at h
    exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne' h.symm
  · intro n s q
    let v : ℝ →₀ ℝ := ∑ j : s, Finsupp.single (j : ℝ) (q j : ℝ)
    have he : embed v = ∑ j : s, (q j : ℝ) • axis (.inl j.val) := by
      simp only [v, map_sum, embed, Finsupp.linearCombination_single]
    have hsq : ‖embed v‖^2 = ∑ j : s, (q j : ℝ)^2 := by
      have hortho : Orthonormal ℝ (fun j : s => axis (.inl j.val)) :=
        orthonormal_axis.comp (fun j : s => Sum.inl j.val)
          (Sum.inl_injective.comp Subtype.val_injective)
      rw [he, ← real_inner_self_eq_norm_sq]
      simpa [pow_two] using
        hortho.inner_sum (fun j => (q j : ℝ)) (fun j => (q j : ℝ)) Finset.univ
    have hexpr : ⇑(T (embed v)) =ᵐ[P.prod P] fun z => ∑ j : s, (q j : ℝ) * r j z := by
      rw [he, map_sum]
      simp only [map_smul]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : s =>
        (q j : ℝ) • T (axis (.inl j.val))), ae_all_iff.mpr (fun j : s =>
          Lp.coeFn_smul (q j : ℝ) (T (axis (.inl j.val))))] with z hz hj
      exact hz.trans (Finset.sum_congr rfl fun j _ => hj j)
    filter_upwards [ae_finiteVector_bound T hnorm hsample n v, hexpr] with z hb hex hz
    have h := hb hz
    rw [hex, Real.norm_eq_abs] at h
    have hsq' := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa only [sq_abs, mul_pow, hsq] using hsq'

end RandomVariables

theorem no_covariance (P : Measure (X E)) [IsProbabilityMeasure P]
    (hP : HasCovariance P operatorMap) : False := by
  obtain ⟨T, hn, hs⟩ := exists_realization hP dense_synthesis
  exact impossible_realization T hn hs

end

end CovarianceFinish

open CovarianceDual CovarianceFeatures in
/-- The weighted probe family makes the covariance range separable, while the independent
Hilbert directions prevent any Borel probability measure from realizing it. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156318.main) := by
  intro h
  let _ : MeasurableSpace (X E) := borel (X E)
  let _ : BorelSpace (X E) := ⟨rfl⟩
  obtain ⟨P, hProb, hCov⟩ := h _ CovarianceOperator.operatorMap
    CovarianceOperator.isCovarianceOperator CovarianceOperator.separable_range
  let _ : IsProbabilityMeasure P := hProb
  exact CovarianceFinish.no_covariance P hCov

end
