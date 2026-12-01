import OMAStatements.S_mo_121036
import Mathlib

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal BoundedContinuousFunction

namespace Mo121036Work

open OMA.S_mo_121036 (HasDiscreteSpectrum)

/-! ### Part 1: Basic lemmas -/

private lemma isometry_iterate {α : Type*} [PseudoEMetricSpace α] {f : α → α}
    (hf : Isometry f) (n : ℕ) : Isometry (f^[n]) := by
  induction n with
  | zero => exact isometry_id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp hf

private lemma isometry_compact_measurableEmbedding {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {R : K → K} (hR : Isometry R) :
    MeasurableEmbedding R := by
  have hclosed : IsClosed (Set.range R) := by
    simpa [Set.image_univ] using (isCompact_univ.image hR.continuous).isClosed
  have hemb : Topology.IsClosedEmbedding R :=
    ⟨⟨hR.isUniformInducing.isInducing, hR.injective⟩, hclosed⟩
  exact hemb.measurableEmbedding

private lemma ergodic_hitting {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → α} (hf : Ergodic f ν)
    {A B : Set α} (_hA : MeasurableSet A) (hB : MeasurableSet B)
    (hApos : 0 < ν A) (hBpos : 0 < ν B) :
    ∃ n : ℕ, (A ∩ f^[n] ⁻¹' B).Nonempty := by
  let U : Set α := ⋃ n : ℕ, f^[n] ⁻¹' B
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun n => (hf.measurable.iterate n) hB
  have hU_sub : f ⁻¹' U ⊆ U := by
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
    exact Set.mem_iUnion.2 ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩
  have hB_sub : B ⊆ U := fun x hx => Set.mem_iUnion.2 ⟨0, hx⟩
  let V : Set α := ⋂ m : ℕ, f^[m] ⁻¹' U
  have hV_meas : MeasurableSet V :=
    MeasurableSet.iInter fun m => (hf.measurable.iterate m) hU_meas
  have hV_anti : Antitone fun m : ℕ => f^[m] ⁻¹' U := by
    refine antitone_nat_of_succ_le fun m x hx => ?_
    rw [Set.mem_preimage, Function.iterate_succ_apply'] at hx
    exact hU_sub hx
  have hV_pre : f ⁻¹' V = V := by
    ext x
    simp only [V, Set.mem_preimage, Set.mem_iInter]
    constructor
    · intro hx m
      cases m with
      | zero => exact hU_sub (by simpa using hx 0)
      | succ k => simpa [Function.iterate_succ_apply] using hx k
    · intro hx m
      simpa [Function.iterate_succ_apply] using hx (m + 1)
  have hV_meas_eq : ν V = ν U := by
    have hfin : ∃ m, ν (f^[m] ⁻¹' U) ≠ ∞ := ⟨0, measure_ne_top ν _⟩
    rw [hV_anti.measure_iInter (fun m => ((hf.measurable.iterate m) hU_meas).nullMeasurableSet) hfin]
    have hconst : ∀ m : ℕ, ν (f^[m] ⁻¹' U) = ν U := fun m =>
      (hf.toMeasurePreserving.iterate m).measure_preimage hU_meas.nullMeasurableSet
    simp [hconst]
  have hV_pos : 0 < ν V := by
    rw [hV_meas_eq]
    exact lt_of_lt_of_le hBpos (measure_mono hB_sub)
  have hV_compl : ν Vᶜ = 0 := by
    rcases hf.ae_empty_or_univ hV_meas hV_pre with h0 | h1
    · exfalso; exact hV_pos.ne' (ae_eq_empty.1 h0)
    · simpa [ae_eq_univ] using h1
  have hU_compl : ν Uᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 fun x hx => Set.mem_iInter.1 hx 0) hV_compl
  have hAU_pos : 0 < ν (A ∩ U) := by
    have hsplit : ν (A ∩ U) + ν (A \ U) = ν A := measure_inter_add_sdiff A hU_meas
    have hdiff0 : ν (A \ U) = 0 :=
      measure_mono_null (fun x hx => hx.2) hU_compl
    rw [hdiff0, add_zero] at hsplit
    rw [hsplit]
    exact hApos
  by_contra hnone
  push Not at hnone
  have hnull : ν (A ∩ U) = 0 := by
    have heq : A ∩ U = ⋃ n : ℕ, A ∩ f^[n] ⁻¹' B := by
      ext x; simp [U]
    rw [heq]
    refine measure_iUnion_null fun n => ?_
    rw [hnone n, measure_empty]
  exact hAU_pos.ne' hnull

private lemma compact_isometry_surjective {α : Type*} [MetricSpace α] [CompactSpace α]
    {f : α → α} (hf : Isometry f) : Function.Surjective f := by
  intro y
  by_contra hy
  have hclosed : IsClosed (Set.range f) := by
    simpa [Set.image_univ] using (isCompact_univ.image hf.continuous).isClosed
  have hmem : y ∈ (Set.range f)ᶜ := hy
  rcases Metric.isOpen_iff.1 hclosed.isOpen_compl y hmem with ⟨δ, hδpos, hball⟩
  have hdist : ∀ z : α, δ ≤ dist y (f z) := by
    intro z
    by_contra hlt
    push Not at hlt
    have hfz : f z ∈ Metric.ball y δ := by rwa [Metric.mem_ball, dist_comm]
    exact hball hfz ⟨z, rfl⟩
  let a : ℕ → α := fun n => f^[n] y
  obtain ⟨x, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (a n))
  have hcauchy : CauchySeq (a ∘ φ) := hφ_tend.cauchySeq
  rcases Metric.cauchySeq_iff.1 hcauchy δ hδpos with ⟨N, hN⟩
  have hlt : dist (a (φ N)) (a (φ (N + 1))) < δ := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hlt_idx : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, φ (N + 1) = φ N + (k + 1) :=
    ⟨φ (N + 1) - φ N - 1, by omega⟩
  have hdist_eq : dist (a (φ N)) (a (φ (N + 1))) = dist y (f (f^[k] y)) := by
    dsimp only [a]
    rw [hk, Function.iterate_add_apply]
    rw [(isometry_iterate hf (φ N)).dist_eq, Function.iterate_succ_apply']
  linarith [hdist (f^[k] y)]

/-! ### Part 2: Finite-dimensional unitary diagonalization -/

private lemma finrank_unitary_span_eigenvectors {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) :
    ∀ n : ℕ, ∀ W : Submodule ℂ H, [FiniteDimensional ℂ W] →
      Module.finrank ℂ W = n → (∀ w ∈ W, U w ∈ W) →
      W ≤ Submodule.span ℂ {f : H | ∃ lam : ℂ, U f = lam • f} := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W hfin hdim hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hbot : W = ⊥ := (Submodule.finrank_eq_zero).1 hdim
      rw [hbot]; exact bot_le
    · have hpos : 0 < Module.finrank ℂ W := by omega
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      let UW : Module.End ℂ W := U.toLinearMap.restrict hinv
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue UW
      obtain ⟨v, hv_mem, hv_ne⟩ := hlam.exists_hasEigenvector
      have hv_eq : U (v : H) = lam • (v : H) := by
        have h1 : UW v = lam • v := Module.End.mem_eigenspace_iff.1 hv_mem
        exact congrArg Subtype.val h1
      have hv_ne0 : (v : H) ≠ 0 := by
        intro h0; exact hv_ne (Subtype.ext h0)
      have hlam_ne0 : lam ≠ 0 := by
        intro h0
        have h1 : U (v : H) = 0 := by rw [hv_eq, h0, zero_smul]
        have h2 : ‖(v : H)‖ = 0 := by rw [← U.norm_map (v : H), h1, norm_zero]
        exact hv_ne0 (norm_eq_zero.1 h2)
      let W' : Submodule ℂ H := W ⊓ (Submodule.span ℂ {(v : H)})ᗮ
      have hW'_le : W' ≤ W := inf_le_left
      have hW'_inv : ∀ w ∈ W', U w ∈ W' := by
        intro w hw
        refine ⟨hinv w hw.1, ?_⟩
        change U w ∈ (Submodule.span ℂ {(v : H)})ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        have hw_orth : ⟪w, (v : H)⟫_ℂ = 0 := by
          have hw2 : w ∈ (Submodule.span ℂ {(v : H)})ᗮ := hw.2
          exact (Submodule.mem_orthogonal_singleton_iff_inner_left).1 hw2
        have hstep : lam * ⟪U w, (v : H)⟫_ℂ = 0 := by
          calc lam * ⟪U w, (v : H)⟫_ℂ = ⟪U w, lam • (v : H)⟫_ℂ := (inner_smul_right _ _ _).symm
            _ = ⟪U w, U (v : H)⟫_ℂ := by rw [hv_eq]
            _ = ⟪w, (v : H)⟫_ℂ := U.inner_map_map w (v : H)
            _ = 0 := hw_orth
        exact (mul_eq_zero.1 hstep).resolve_left hlam_ne0
      have hW'_lt : W' < W := by
        refine lt_of_le_of_ne hW'_le ?_
        intro heq
        have hvW' : (v : H) ∈ W' := heq.symm ▸ v.2
        have hv2 : (v : H) ∈ (Submodule.span ℂ {(v : H)})ᗮ := hvW'.2
        have hv_orth : ⟪(v : H), (v : H)⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal_singleton_iff_inner_left).1 hv2
        exact hv_ne0 (inner_self_eq_zero.1 hv_orth)
      have : FiniteDimensional ℂ W' := FiniteDimensional.of_injective
        (Submodule.inclusion hW'_le) (Submodule.inclusion_injective hW'_le)
      have hdim_lt : Module.finrank ℂ W' < n := by
        rw [← hdim]
        exact Submodule.finrank_lt_finrank_of_lt hW'_lt
      have hW'_span : W' ≤ Submodule.span ℂ {f : H | ∃ lam : ℂ, U f = lam • f} :=
        ih (Module.finrank ℂ W') hdim_lt W' rfl hW'_inv
      intro w hw
      let c : ℂ := ⟪(v : H), w⟫_ℂ / ⟪(v : H), (v : H)⟫_ℂ
      have hv_inner_ne : ⟪(v : H), (v : H)⟫_ℂ ≠ 0 := fun h => hv_ne0 (inner_self_eq_zero.1 h)
      have hrem_mem : w - c • (v : H) ∈ W' := by
        refine ⟨W.sub_mem hw (W.smul_mem c v.2), ?_⟩
        change w - c • (v : H) ∈ (Submodule.span ℂ {(v : H)})ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        rw [inner_sub_right, inner_smul_right]
        dsimp only [c]
        rw [div_mul_cancel₀ _ hv_inner_ne, sub_self]
      have hv_in_span : (v : H) ∈ Submodule.span ℂ {f : H | ∃ lam : ℂ, U f = lam • f} :=
        Submodule.subset_span ⟨lam, hv_eq⟩
      have hsum : w = c • (v : H) + (w - c • (v : H)) := by abel
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.smul_mem _ c hv_in_span) (hW'_span hrem_mem)

/-! ### Part 3: Compact self-adjoint kernel operators on compact minimal isometry -/

section CompactKernel

private def ker {K : Type} [MetricSpace K] (n : ℕ) (x y : K) : ℝ :=
  max 0 (1 - (n : ℝ) * dist x y)

private lemma ker_nonneg {K : Type} [MetricSpace K] (n : ℕ) (x y : K) : 0 ≤ ker n x y :=
  le_max_left _ _

private lemma ker_le_one {K : Type} [MetricSpace K] (n : ℕ) (x y : K) : ker n x y ≤ 1 := by
  unfold ker
  refine max_le zero_le_one ?_
  have : 0 ≤ (n : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
  linarith

private lemma ker_comm {K : Type} [MetricSpace K] (n : ℕ) (x y : K) : ker n x y = ker n y x := by
  simp [ker, dist_comm]

private lemma ker_iso {K : Type} [MetricSpace K] {R : K → K} (hR_iso : Isometry R)
    (n : ℕ) (x y : K) : ker n (R x) (R y) = ker n x y := by
  simp [ker, hR_iso.dist_eq]

private lemma ker_lipschitz {K : Type} [MetricSpace K] (n : ℕ) (x x' y : K) :
    |ker n x y - ker n x' y| ≤ (n : ℝ) * dist x x' := by
  have h1 : |(1 - (n : ℝ) * dist x y) - (1 - (n : ℝ) * dist x' y)| ≤ (n : ℝ) * dist x x' := by
    have hsub : (1 - (n : ℝ) * dist x y) - (1 - (n : ℝ) * dist x' y) =
        (n : ℝ) * (dist x' y - dist x y) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x' x y |>.trans_eq (dist_comm x' x))
      (Nat.cast_nonneg n)
  calc |ker n x y - ker n x' y|
      = |max (1 - (n : ℝ) * dist x y) 0 - max (1 - (n : ℝ) * dist x' y) 0| := by
          simp [ker, max_comm]
    _ ≤ |(1 - (n : ℝ) * dist x y) - (1 - (n : ℝ) * dist x' y)| := abs_max_sub_max_le_abs _ _ _
    _ ≤ (n : ℝ) * dist x x' := h1

private lemma continuous_ker {K : Type} [MetricSpace K] (n : ℕ) :
    Continuous (fun p : K × K => ker n p.1 p.2) := by
  unfold ker
  fun_prop

private lemma integrable_ker_real {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    (n : ℕ) (x : K) : Integrable (fun y : K => ker n x y) ν :=
  ((continuous_ker n).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma norm_integral_le_L2_norm {K : Type} [MeasurableSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] (f : Lp ℂ 2 ν) :
    ∫ y : K, ‖f y‖ ∂ν ≤ ‖f‖ := by
  have hf_mem : MemLp f 2 ν := Lp.memLp f
  have hf_mem1 : MemLp f 1 ν := hf_mem.mono_exponent one_le_two
  have h1 : ∫ y : K, ‖f y‖ ∂ν = (eLpNorm f 1 ν).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hf_mem1.aestronglyMeasurable]
  have h2 : eLpNorm f 1 ν ≤ eLpNorm f 2 ν := by
    have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := f) (p := 1) (q := 2)
      one_le_two hf_mem.aestronglyMeasurable
    simpa [measure_univ] using hle
  rw [h1, Lp.norm_def]
  exact ENNReal.toReal_mono (hf_mem.eLpNorm_lt_top.ne) h2

private lemma norm_bcf_toLp_le {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (g : K →ᵇ ℂ) : ‖BoundedContinuousFunction.toLp 2 ν ℂ g‖ ≤ ‖g‖ := by
  rw [Lp.norm_def]
  have hle : eLpNorm (BoundedContinuousFunction.toLp 2 ν ℂ g) 2 ν ≤
      ENNReal.ofReal ‖g‖ := by
    have hae : ∀ᵐ x ∂ν, ‖(BoundedContinuousFunction.toLp 2 ν ℂ g : K → ℂ) x‖ ≤ ‖g‖ := by
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 ν ℂ g] with x hx
      rw [hx]
      exact g.norm_coe_le_norm x
    have h1 := eLpNorm_le_of_ae_bound (p := 2) (μ := ν) hae
    simpa [measure_univ] using h1
  calc (eLpNorm (BoundedContinuousFunction.toLp 2 ν ℂ g) 2 ν).toReal
      ≤ (ENNReal.ofReal ‖g‖).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = ‖g‖ := ENNReal.toReal_ofReal (norm_nonneg g)

private lemma integrable_ker_mul {K : Type} [MetricSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) (x : K) (f : Lp ℂ 2 ν) :
    Integrable (fun y : K => (ker n x y : ℂ) * f y) ν := by
  have hf_int : Integrable (fun y : K => f y) ν := (Lp.memLp f).integrable one_le_two
  refine hf_int.norm.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp ((continuous_ker n).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)
  · filter_upwards with y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ker_nonneg n x y)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ker_le_one n x y)

private noncomputable def opFun {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) (f : Lp ℂ 2 ν) : K →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => ∫ y : K, (ker n x y : ℂ) * f y ∂ν, by
      refine continuous_iff_continuousAt.2 fun x => ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / ((n : ℝ) * ‖f‖ + 1), div_pos hε (by positivity), fun x' hx' => ?_⟩
      rw [dist_eq_norm, ← integral_sub (integrable_ker_mul ν n x' f) (integrable_ker_mul ν n x f)]
      have hle : ‖∫ y, ((ker n x' y : ℂ) * f y - (ker n x y : ℂ) * f y) ∂ν‖ ≤
          ∫ y, (n : ℝ) * dist x' x * ‖f y‖ ∂ν := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ?_ fun y => ?_)
        · exact ((integrable_ker_mul ν n x' f).sub (integrable_ker_mul ν n x f)).norm
        · exact ((Lp.memLp f).integrable one_le_two).norm.const_mul _
        · rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (ker_lipschitz n x' x y) (norm_nonneg _)
      rw [integral_const_mul] at hle
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hle2 : (n : ℝ) * dist x' x * ∫ y, ‖f y‖ ∂ν ≤ (n : ℝ) * ‖f‖ * dist x' x :=
        calc (n : ℝ) * dist x' x * ∫ y, ‖f y‖ ∂ν
            ≤ (n : ℝ) * dist x' x * ‖f‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_L2_norm ν f) (mul_nonneg hnn dist_nonneg)
          _ = (n : ℝ) * ‖f‖ * dist x' x := by ring
      have hpos : (0 : ℝ) < (n : ℝ) * ‖f‖ + 1 := by positivity
      have hlt : (n : ℝ) * ‖f‖ * dist x' x < ((n : ℝ) * ‖f‖ + 1) * (ε / ((n : ℝ) * ‖f‖ + 1)) := by
        nlinarith [mul_nonneg hnn (norm_nonneg f), dist_nonneg (x := x') (y := x)]
      rw [mul_div_cancel₀ _ hpos.ne'] at hlt
      exact lt_of_le_of_lt (hle.trans hle2) hlt⟩
    (2 * ‖f‖)
    (fun x x' => by
      have hb : ∀ z : K, ‖∫ y : K, (ker n z y : ℂ) * f y ∂ν‖ ≤ ‖f‖ := fun z => by
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ y, ‖(ker n z y : ℂ) * f y‖ ∂ν
            ≤ ∫ y, ‖f y‖ ∂ν := integral_mono (integrable_ker_mul ν n z f).norm
                ((Lp.memLp f).integrable one_le_two).norm fun y => by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ker_nonneg n z y)]
                  exact mul_le_of_le_one_left (norm_nonneg _) (ker_le_one n z y)
          _ ≤ ‖f‖ := norm_integral_le_L2_norm ν f
      calc dist (∫ y, (ker n x y : ℂ) * f y ∂ν) (∫ y, (ker n x' y : ℂ) * f y ∂ν)
          ≤ ‖∫ y, (ker n x y : ℂ) * f y ∂ν‖ + ‖∫ y, (ker n x' y : ℂ) * f y ∂ν‖ := dist_le_norm_add_norm _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (hb x) (hb x')
        _ = 2 * ‖f‖ := (two_mul _).symm)

private lemma opFun_apply {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) (f : Lp ℂ 2 ν) (x : K) :
    opFun ν n f x = ∫ y : K, (ker n x y : ℂ) * f y ∂ν := rfl

private lemma opFun_norm_apply_le {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) (f : Lp ℂ 2 ν) (x : K) :
    ‖opFun ν n f x‖ ≤ ‖f‖ := by
  rw [opFun_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y, ‖(ker n x y : ℂ) * f y‖ ∂ν
      ≤ ∫ y, ‖f y‖ ∂ν := integral_mono (integrable_ker_mul ν n x f).norm
          ((Lp.memLp f).integrable one_le_two).norm fun y => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ker_nonneg n x y)]
            exact mul_le_of_le_one_left (norm_nonneg _) (ker_le_one n x y)
    _ ≤ ‖f‖ := norm_integral_le_L2_norm ν f

private lemma opFun_dist_le {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) (f : Lp ℂ 2 ν) (x x' : K) :
    dist (opFun ν n f x) (opFun ν n f x') ≤ (n : ℝ) * ‖f‖ * dist x x' := by
  rw [opFun_apply, opFun_apply, dist_eq_norm,
    ← integral_sub (integrable_ker_mul ν n x f) (integrable_ker_mul ν n x' f)]
  have hle : ‖∫ y, ((ker n x y : ℂ) * f y - (ker n x' y : ℂ) * f y) ∂ν‖ ≤
      ∫ y, (n : ℝ) * dist x x' * ‖f y‖ ∂ν := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ?_ fun y => ?_)
    · exact ((integrable_ker_mul ν n x f).sub (integrable_ker_mul ν n x' f)).norm
    · exact ((Lp.memLp f).integrable one_le_two).norm.const_mul _
    · rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ker_lipschitz n x x' y) (norm_nonneg _)
  rw [integral_const_mul] at hle
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hle2 : (n : ℝ) * dist x x' * ∫ y, ‖f y‖ ∂ν ≤ (n : ℝ) * ‖f‖ * dist x x' :=
    calc (n : ℝ) * dist x x' * ∫ y, ‖f y‖ ∂ν
        ≤ (n : ℝ) * dist x x' * ‖f‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_L2_norm ν f) (mul_nonneg hnn dist_nonneg)
      _ = (n : ℝ) * ‖f‖ * dist x x' := by ring
  exact hle.trans hle2

private lemma opFun_add {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) (f g : Lp ℂ 2 ν) :
    opFun ν n (f + g) = opFun ν n f + opFun ν n g := by
  ext x
  simp only [opFun_apply, BoundedContinuousFunction.coe_add, Pi.add_apply]
  have hae : (fun y => (ker n x y : ℂ) * (f + g) y) =ᵐ[ν]
      (fun y => (ker n x y : ℂ) * f y + (ker n x y : ℂ) * g y) := by
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy, Pi.add_apply, mul_add]
  rw [integral_congr_ae hae, integral_add (integrable_ker_mul ν n x f) (integrable_ker_mul ν n x g)]

private lemma opFun_smul {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) (c : ℂ) (f : Lp ℂ 2 ν) :
    opFun ν n (c • f) = c • opFun ν n f := by
  ext x
  simp only [opFun_apply, BoundedContinuousFunction.coe_smul, smul_eq_mul]
  have hae : (fun y => (ker n x y : ℂ) * (c • f) y) =ᵐ[ν]
      (fun y => c * ((ker n x y : ℂ) * f y)) := by
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hae, integral_const_mul]

private noncomputable def kernelOp {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.toLp 2 ν ℂ (opFun ν n f)
      map_add' := fun f g => by rw [opFun_add, map_add]
      map_smul' := fun c f => by simp [opFun_smul] }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hnorm : ‖opFun ν n f‖ ≤ ‖f‖ :=
        (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 (opFun_norm_apply_le ν n f)
      exact (norm_bcf_toLp_le ν (opFun ν n f)).trans hnorm)

private lemma kernelOp_apply {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) (f : Lp ℂ 2 ν) :
    kernelOp ν n f = BoundedContinuousFunction.toLp 2 ν ℂ (opFun ν n f) := rfl

private lemma kernelOp_coeFn {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) (f : Lp ℂ 2 ν) :
    (kernelOp ν n f : K → ℂ) =ᵐ[ν] fun x => opFun ν n f x :=
  BoundedContinuousFunction.coeFn_toLp 2 ν ℂ (opFun ν n f)

private lemma kernelOp_isCompact {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) : IsCompactOperator (kernelOp ν n) := by
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 zero_lt_one, ?_⟩
  let A : Set (K →ᵇ ℂ) := opFun ν n '' Metric.closedBall 0 1
  have hA_comp : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) 1)
      (isCompact_closedBall 0 1) A ?_ ?_
    · rintro _ x ⟨f, hf, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (opFun_norm_apply_le ν n f x).trans (by simpa using hf)
    · intro x U hU
      rcases Metric.mem_uniformity_dist.1 hU with ⟨ε, hε, hεU⟩
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      filter_upwards [Metric.ball_mem_nhds x (div_pos hε hpos)] with x' hx' g
      rcases g.2 with ⟨f, hf, hfg⟩
      refine hεU ?_
      rw [← hfg]
      have hf1 : ‖f‖ ≤ 1 := by simpa using hf
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hdx : dist x x' < ε / ((n : ℝ) + 1) := by rwa [Metric.mem_ball, dist_comm] at hx'
      have h1 : dist (opFun ν n f x) (opFun ν n f x') ≤ (n : ℝ) * ‖f‖ * dist x x' :=
        opFun_dist_le ν n f x x'
      have h2 : (n : ℝ) * ‖f‖ * dist x x' ≤ (n : ℝ) * dist x x' :=
        calc (n : ℝ) * ‖f‖ * dist x x'
            ≤ (n : ℝ) * 1 * dist x x' :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf1 hnn) dist_nonneg
          _ = (n : ℝ) * dist x x' := by ring
      have h3 : (n : ℝ) * dist x x' < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := by
        nlinarith [hnn, dist_nonneg (x := x) (y := x')]
      rw [mul_div_cancel₀ _ hpos.ne'] at h3
      exact lt_of_le_of_lt (h1.trans h2) h3
  refine ⟨(BoundedContinuousFunction.toLp 2 ν ℂ) '' closure A,
    hA_comp.image (BoundedContinuousFunction.toLp 2 ν ℂ).continuous, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨opFun ν n f, subset_closure ⟨f, hf, rfl⟩, rfl⟩

private lemma kernelOp_isSymmetric {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (n : ℕ) : (kernelOp ν n).IsSymmetric := by
  intro f g
  change ⟪kernelOp ν n f, g⟫_ℂ = ⟪f, kernelOp ν n g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun x => ⟪(kernelOp ν n f : K → ℂ) x, g x⟫_ℂ) =ᵐ[ν]
      (fun x => ⟪opFun ν n f x, g x⟫_ℂ) := by
    filter_upwards [kernelOp_coeFn ν n f] with x hx
    rw [hx]
  have h2 : (fun y => ⟪f y, (kernelOp ν n g : K → ℂ) y⟫_ℂ) =ᵐ[ν]
      (fun y => ⟪f y, opFun ν n g y⟫_ℂ) := by
    filter_upwards [kernelOp_coeFn ν n g] with y hy
    rw [hy]
  rw [integral_congr_ae h1, integral_congr_ae h2]
  have hlhs : ∀ x, ⟪opFun ν n f x, g x⟫_ℂ =
      ∫ y, (ker n x y : ℂ) * (starRingEnd ℂ (f y) * g x) ∂ν := by
    intro x
    rw [opFun_apply, RCLike.inner_apply, ← integral_conj, ← integral_const_mul]
    congr 1; ext y
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have hrhs : ∀ y, ⟪f y, opFun ν n g y⟫_ℂ =
      ∫ x, (ker n x y : ℂ) * (starRingEnd ℂ (f y) * g x) ∂ν := by
    intro y
    rw [opFun_apply, RCLike.inner_apply, ← integral_mul_const]
    congr 1; ext x
    rw [ker_comm n x y]
    ring
  simp_rw [hlhs, hrhs]
  refine MeasureTheory.integral_integral_swap ?_
  have hf_int : Integrable (fun y : K => ‖f y‖) ν := ((Lp.memLp f).integrable one_le_two).norm
  have hg_int : Integrable (fun x : K => ‖g x‖) ν := ((Lp.memLp g).integrable one_le_two).norm
  refine (hg_int.mul_prod hf_int).mono' ?_ ?_
  · have hker : AEStronglyMeasurable (fun p : K × K => (ker n p.1 p.2 : ℂ)) (ν.prod ν) :=
      (Complex.continuous_ofReal.comp (continuous_ker n)).aestronglyMeasurable
    have hfy : AEStronglyMeasurable (fun p : K × K => starRingEnd ℂ (f p.2)) (ν.prod ν) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f)).comp_snd
    have hgx : AEStronglyMeasurable (fun p : K × K => g p.1) (ν.prod ν) :=
      (Lp.aestronglyMeasurable g).comp_fst
    exact hker.mul (hfy.mul hgx)
  · filter_upwards with p
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ker_nonneg n p.1 p.2),
      RCLike.norm_conj]
    calc ker n p.1 p.2 * (‖f p.2‖ * ‖g p.1‖)
        ≤ 1 * (‖f p.2‖ * ‖g p.1‖) := mul_le_mul_of_nonneg_right (ker_le_one n p.1 p.2) (by positivity)
      _ = ‖g p.1‖ * ‖f p.2‖ := by ring

private lemma kernelOp_comm_koopman {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (R : K → K) (hR_iso : Isometry R) (hR_mp : MeasurePreserving R ν ν)
    (n : ℕ) (f : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving R hR_mp (kernelOp ν n f) =
      kernelOp ν n (Lp.compMeasurePreserving R hR_mp f) := by
  have hR_emb : MeasurableEmbedding R := isometry_compact_measurableEmbedding hR_iso
  apply Lp.ext_iff.2
  have h1 := Lp.coeFn_compMeasurePreserving (kernelOp ν n f) hR_mp
  have h2 := hR_mp.quasiMeasurePreserving.ae_eq_comp (kernelOp_coeFn ν n f)
  have h3 := kernelOp_coeFn ν n (Lp.compMeasurePreserving R hR_mp f)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  simp only [Function.comp_apply, opFun_apply]
  have hcomp : ∫ y, (ker n (R x) y : ℂ) * f y ∂ν =
      ∫ y, (ker n (R x) (R y) : ℂ) * f (R y) ∂ν :=
    (hR_mp.integral_comp hR_emb (fun y => (ker n (R x) y : ℂ) * f y)).symm
  rw [hcomp]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f hR_mp] with y hy
  rw [ker_iso hR_iso n x y, hy, Function.comp_apply]

private lemma ker_weight_const {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (R : K → K) (hR_iso : Isometry R) (hR_mp : MeasurePreserving R ν ν)
    (hR_min : ∀ y : K, DenseRange fun m : ℕ => R^[m] y)
    (hν_pos : ∀ (y : K) (r : ℝ), 0 < r → 0 < ν (Metric.ball y r))
    (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : K, ∫ y : K, ker n x y ∂ν = c := by
  have hR_emb : MeasurableEmbedding R := isometry_compact_measurableEmbedding hR_iso
  have : Nonempty K := by
    by_contra h
    have hempty : IsEmpty K := not_nonempty_iff.1 h
    have h0 : ν Set.univ = 0 := by rw [Set.univ_eq_empty_iff.2 hempty, measure_empty]
    have h1 : ν Set.univ = 1 := measure_univ
    rw [h0] at h1
    exact zero_ne_one h1
  let x₀ : K := Classical.arbitrary K
  let w : K → ℝ := fun x => ∫ y : K, ker n x y ∂ν
  have hw_cont : Continuous w := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / ((n : ℝ) + 1), div_pos hε (by positivity), fun x' hx' => ?_⟩
    rw [Real.dist_eq, ← integral_sub (integrable_ker_real ν n x') (integrable_ker_real ν n x)]
    have hle : |∫ y, (ker n x' y - ker n x y) ∂ν| ≤ ∫ y, (n : ℝ) * dist x' x ∂ν := by
      refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun y => ?_)
      · exact ((integrable_ker_real ν n x').sub (integrable_ker_real ν n x)).abs
      · exact integrable_const _
      · exact ker_lipschitz n x' x y
    rw [integral_const, smul_eq_mul] at hle
    have hm : ν.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    rw [hm, one_mul] at hle
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlt : (n : ℝ) * dist x' x < ε := by
      have : (n : ℝ) * dist x' x < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := by
        nlinarith [hnn, dist_nonneg (x := x') (y := x)]
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    exact lt_of_le_of_lt hle hlt
  have hw_inv : ∀ x, w (R x) = w x := by
    intro x
    dsimp only [w]
    rw [← hR_mp.integral_comp hR_emb (fun y => ker n (R x) y)]
    congr 1; ext y
    exact ker_iso hR_iso n x y
  have hw_iter : ∀ m : ℕ, w (R^[m] x₀) = w x₀ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hw_inv, ih]
  have hw_const : ∀ x : K, w x = w x₀ := by
    have hclosed : IsClosed {x : K | w x = w x₀} := isClosed_eq hw_cont continuous_const
    have hsub : Set.range (fun m : ℕ => R^[m] x₀) ⊆ {x : K | w x = w x₀} := by
      rintro _ ⟨m, rfl⟩; exact hw_iter m
    have huniv : {x : K | w x = w x₀} = Set.univ :=
      Set.eq_univ_of_subset (hclosed.closure_subset_iff.2 hsub) (hR_min x₀).closure_eq
    intro x
    have hx : x ∈ {x : K | w x = w x₀} := huniv.symm ▸ Set.mem_univ x
    exact hx
  refine ⟨w x₀, ?_, hw_const⟩
  let r : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hr : 0 < r := by positivity
  have hball_pos : 0 < ν.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (hν_pos x₀ r hr).ne' (measure_ne_top ν _)
  have hge : (1 / 2 : ℝ) * ν.real (Metric.ball x₀ r) ≤ w x₀ := by
    have hint_ker : Integrable (fun y => ker n x₀ y) ν := integrable_ker_real ν n x₀
    have hint_ind : Integrable ((Metric.ball x₀ r).indicator (fun _ => (1 / 2 : ℝ))) ν :=
      (integrable_const _).indicator measurableSet_ball
    calc (1 / 2 : ℝ) * ν.real (Metric.ball x₀ r)
        = ∫ y, (Metric.ball x₀ r).indicator (fun _ => (1 / 2 : ℝ)) y ∂ν := by
            rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y, ker n x₀ y ∂ν := integral_mono hint_ind hint_ker fun y => by
            by_cases hy : y ∈ Metric.ball x₀ r
            · rw [Set.indicator_of_mem hy]
              rw [Metric.mem_ball, dist_comm] at hy
              unfold ker
              refine le_trans ?_ (le_max_right _ _)
              have hprod : (n : ℝ) * dist x₀ y ≤ 1 / 2 := by
                have h1 : (n : ℝ) * dist x₀ y ≤ ((n : ℝ) + 1) * r := by
                  have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
                  nlinarith [dist_nonneg (x := x₀) (y := y)]
                have h2 : ((n : ℝ) + 1) * r = 1 / 2 := by
                  dsimp only [r]; field_simp
                linarith
              linarith
            · rw [Set.indicator_of_notMem hy]
              exact ker_nonneg n x₀ y
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hball_pos]

private lemma common_kernel_trivial {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (R : K → K) (hR_iso : Isometry R) (hR_mp : MeasurePreserving R ν ν)
    (hR_min : ∀ y : K, DenseRange fun m : ℕ => R^[m] y)
    (hν_pos : ∀ (y : K) (r : ℝ), 0 < r → 0 < ν (Metric.ball y r))
    (f : Lp ℂ 2 ν) (hf : ∀ n : ℕ, kernelOp ν n f = 0) :
    f = 0 := by
  have horth : ∀ g : K →ᵇ ℂ, ⟪BoundedContinuousFunction.toLp 2 ν ℂ g, f⟫_ℂ = 0 := by
    intro g
    choose c hc_pos hc_eq using fun n : ℕ => ker_weight_const ν R hR_iso hR_mp hR_min hν_pos n
    have htend_bcf : Tendsto (fun n : ℕ => ((c n : ℂ)⁻¹ • opFun ν n (BoundedContinuousFunction.toLp 2 ν ℂ g)))
        atTop (𝓝 g) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
      rcases Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε) with ⟨δ, hδpos, hδ⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (lt_trans (one_div_pos.2 hδpos) hN) (Nat.cast_le.2 hn)
      have hinv_lt : (1 : ℝ) / (n : ℝ) < δ := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.2 hn)
        have h2 := (div_lt_iff₀ hδpos).1 h1
        linarith
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_) (half_lt_self hε)
      simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
        Pi.sub_apply, smul_eq_mul, opFun_apply]
      have hae : (fun y => (ker n x y : ℂ) * (BoundedContinuousFunction.toLp 2 ν ℂ g) y) =ᵐ[ν]
          (fun y => (ker n x y : ℂ) * g y) := by
        filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 ν ℂ g] with y hy
        rw [hy]
      rw [integral_congr_ae hae]
      have hgx : g x = (c n : ℂ)⁻¹ * ∫ y, (ker n x y : ℂ) * g x ∂ν := by
        rw [integral_mul_const]
        have hcast : ∫ y, (ker n x y : ℂ) ∂ν = (c n : ℂ) := by
          have hclm := Complex.ofRealCLM.integral_comp_comm (integrable_ker_real ν n x)
          simpa [hc_eq n x] using hclm
        rw [hcast, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (hc_pos n).ne')]
      conv_lhs => rw [hgx]
      rw [← mul_sub, ← integral_sub]
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hc_pos n).le]
        have hle_int : ‖∫ y, ((ker n x y : ℂ) * g y - (ker n x y : ℂ) * g x) ∂ν‖ ≤
            ∫ y, ker n x y * (ε / 2) ∂ν := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ?_ fun y => ?_)
          · exact (((Complex.continuous_ofReal.comp ((continuous_ker n).comp (continuous_const.prodMk continuous_id))).mul g.continuous).sub
              ((Complex.continuous_ofReal.comp ((continuous_ker n).comp (continuous_const.prodMk continuous_id))).mul continuous_const)).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · exact (integrable_ker_real ν n x).mul_const _
          · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ker_nonneg n x y)]
            by_cases hk0 : ker n x y = 0
            · simp [hk0]
            · have hkpos : 0 < ker n x y := lt_of_le_of_ne (ker_nonneg n x y) (Ne.symm hk0)
              have hd_lt : dist x y < δ := by
                have h1 : 0 < 1 - (n : ℝ) * dist x y := by
                  unfold ker at hkpos
                  by_contra hle; push Not at hle
                  rw [max_eq_left hle] at hkpos
                  exact lt_irrefl 0 hkpos
                have h2 : dist x y < 1 / (n : ℝ) := by
                  rw [lt_div_iff₀ hn_pos]; linarith
                exact lt_trans h2 hinv_lt
              have hg_lt : ‖g y - g x‖ ≤ ε / 2 := by
                rw [← dist_eq_norm]
                exact (hδ (by rwa [dist_comm])).le
              exact mul_le_mul_of_nonneg_left hg_lt (ker_nonneg n x y)
        rw [integral_mul_const, hc_eq n x] at hle_int
        calc (c n)⁻¹ * ‖∫ y, ((ker n x y : ℂ) * g y - (ker n x y : ℂ) * g x) ∂ν‖
            ≤ (c n)⁻¹ * (c n * (ε / 2)) := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.2 (hc_pos n).le)
          _ = ε / 2 := inv_mul_cancel_left₀ (hc_pos n).ne' _
      · exact ((Complex.continuous_ofReal.comp ((continuous_ker n).comp (continuous_const.prodMk continuous_id))).mul g.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact ((Complex.continuous_ofReal.comp ((continuous_ker n).comp (continuous_const.prodMk continuous_id))).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have htend_lp : Tendsto (fun n : ℕ => ((c n : ℂ)⁻¹ • kernelOp ν n (BoundedContinuousFunction.toLp 2 ν ℂ g)))
        atTop (𝓝 (BoundedContinuousFunction.toLp 2 ν ℂ g)) := by
      have h1 := (BoundedContinuousFunction.toLp 2 ν ℂ).continuous.continuousAt.tendsto.comp htend_bcf
      simpa only [Function.comp_def, map_smul, kernelOp_apply] using h1
    have htend_inner : Tendsto (fun n : ℕ => ⟪(c n : ℂ)⁻¹ • kernelOp ν n (BoundedContinuousFunction.toLp 2 ν ℂ g), f⟫_ℂ)
        atTop (𝓝 ⟪BoundedContinuousFunction.toLp 2 ν ℂ g, f⟫_ℂ) :=
      (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp htend_lp
    have hzero : ∀ n : ℕ, ⟪(c n : ℂ)⁻¹ • kernelOp ν n (BoundedContinuousFunction.toLp 2 ν ℂ g), f⟫_ℂ = 0 := by
      intro n
      rw [inner_smul_left]
      have hsymm : ⟪kernelOp ν n (BoundedContinuousFunction.toLp 2 ν ℂ g), f⟫_ℂ =
          ⟪BoundedContinuousFunction.toLp 2 ν ℂ g, kernelOp ν n f⟫_ℂ :=
        kernelOp_isSymmetric ν n _ _
      rw [hsymm, hf n, inner_zero_right, mul_zero]
    simp_rw [hzero] at htend_inner
    exact tendsto_nhds_unique htend_inner tendsto_const_nhds
  have hdense : DenseRange (BoundedContinuousFunction.toLp 2 ν ℂ : (K →ᵇ ℂ) →L[ℂ] Lp ℂ 2 ν) :=
    BoundedContinuousFunction.toLp_denseRange ℂ ν ℂ (by simp)
  have hinner0 : ⟪f, f⟫_ℂ = 0 := by
    have hclosed : IsClosed {h : Lp ℂ 2 ν | ⟪h, f⟫_ℂ = 0} :=
      isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
    have hsub : Set.range (BoundedContinuousFunction.toLp 2 ν ℂ) ⊆ {h : Lp ℂ 2 ν | ⟪h, f⟫_ℂ = 0} := by
      rintro _ ⟨g, rfl⟩; exact horth g
    have huniv : {h : Lp ℂ 2 ν | ⟪h, f⟫_ℂ = 0} = Set.univ :=
      Set.eq_univ_of_subset (hclosed.closure_subset_iff.2 hsub) hdense.closure_eq
    have : f ∈ {h : Lp ℂ 2 ν | ⟪h, f⟫_ℂ = 0} := huniv.symm ▸ Set.mem_univ f
    exact this
  exact inner_self_eq_zero.1 hinner0

private lemma hasDiscreteSpectrum_compact {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (R : K → K) (hR_iso : Isometry R) (hR_mp : MeasurePreserving R ν ν)
    (hR_min : ∀ y : K, DenseRange fun m : ℕ => R^[m] y)
    (hν_pos : ∀ (y : K) (r : ℝ), 0 < r → 0 < ν (Metric.ball y r)) :
    HasDiscreteSpectrum hR_mp := by
  let U : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
    { toLinearMap := Lp.compMeasurePreservingₗ ℂ R hR_mp
      norm_map' := fun f => Lp.norm_compMeasurePreserving f hR_mp }
  let E : Set (Lp ℂ 2 ν) := {f : Lp ℂ 2 ν | ∃ lam : ℂ, Lp.compMeasurePreserving R hR_mp f = lam • f}
  let M : Submodule ℂ (Lp ℂ 2 ν) := (Submodule.span ℂ E).topologicalClosure
  change M = ⊤
  have hM_closed : IsClosed (M : Set (Lp ℂ 2 ν)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM_closed.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff]
  rw [Submodule.eq_bot_iff]
  intro f hf
  refine common_kernel_trivial ν R hR_iso hR_mp hR_min hν_pos f fun n => ?_
  have hM_inv : ∀ m ∈ M, kernelOp ν n m ∈ M := by
    have hspan_inv : Submodule.span ℂ E ≤ M.comap (kernelOp ν n).toLinearMap := by
      rw [Submodule.span_le]
      rintro v ⟨lam, hlam⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨lam, ?_⟩)
      change Lp.compMeasurePreserving R hR_mp (kernelOp ν n v) = lam • kernelOp ν n v
      rw [kernelOp_comm_koopman ν R hR_iso hR_mp n v, hlam, map_smul]
    have hclosed : IsClosed (M.comap (kernelOp ν n).toLinearMap : Set (Lp ℂ 2 ν)) :=
      hM_closed.preimage (kernelOp ν n).continuous
    have hle : M ≤ M.comap (kernelOp ν n).toLinearMap := by
      intro x hx
      exact (hclosed.closure_subset_iff.2 hspan_inv) hx
    intro m hm; exact hle hm
  have hM_orth_inv : ∀ g ∈ Mᗮ, kernelOp ν n g ∈ Mᗮ := by
    intro g hg
    rw [Submodule.mem_orthogonal] at hg ⊢
    intro m hm
    have hsymm : ⟪kernelOp ν n m, g⟫_ℂ = ⟪m, kernelOp ν n g⟫_ℂ :=
      kernelOp_isSymmetric ν n m g
    rw [← hsymm]
    exact hg (kernelOp ν n m) (hM_inv m hm)
  let B : Mᗮ →L[ℂ] Mᗮ := (kernelOp ν n).restrict hM_orth_inv
  have hB_comp : IsCompactOperator B := (kernelOp_isCompact ν n).restrict' hM_orth_inv
  have hB_symm : B.IsSymmetric := (kernelOp_isSymmetric ν n).restrict_invariant hM_orth_inv
  have hB_eig : ∀ μ : ℂ, Module.End.HasEigenvalue (B : Module.End ℂ Mᗮ) μ → μ = 0 := by
    intro μ hμ
    by_contra hμ0
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv_eq : kernelOp ν n (v : Lp ℂ 2 ν) = μ • (v : Lp ℂ 2 ν) :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hv_mem)
    let W := Module.End.eigenspace (kernelOp ν n).toLinearMap μ
    have : FiniteDimensional ℂ W :=
      ContinuousLinearMap.finite_dimensional_eigenspace (kernelOp_isCompact ν n) μ hμ0
    have hW_inv : ∀ w ∈ W, U w ∈ W := by
      intro w hw
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      have hw' : kernelOp ν n w = μ • w := hw
      change kernelOp ν n (Lp.compMeasurePreserving R hR_mp w) =
        μ • Lp.compMeasurePreserving R hR_mp w
      rw [← kernelOp_comm_koopman ν R hR_iso hR_mp n w, hw']
      exact (Lp.compMeasurePreservingₗ ℂ R hR_mp).map_smul μ w
    have hW_le : W ≤ M := by
      have hle1 := finrank_unitary_span_eigenvectors U (Module.finrank ℂ W) W rfl hW_inv
      exact hle1.trans (Submodule.le_topologicalClosure _)
    have hv_in_W : (v : Lp ℂ 2 ν) ∈ W := Module.End.mem_eigenspace_iff.2 hv_eq
    have hv_in_M : (v : Lp ℂ 2 ν) ∈ M := hW_le hv_in_W
    have hv_zero : (v : Lp ℂ 2 ν) = 0 := by
      have hinner : ⟪(v : Lp ℂ 2 ν), (v : Lp ℂ 2 ν)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).1 v.2 (v : Lp ℂ 2 ν) hv_in_M
      exact inner_self_eq_zero.1 hinner
    exact hv_ne (Subtype.ext hv_zero)
  have hB_zero : B = 0 :=
    (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hB_comp hB_symm).1 hB_eig
  have hBf : B ⟨f, hf⟩ = 0 := by rw [hB_zero]; rfl
  exact congrArg Subtype.val hBf

end CompactKernel

/-! ### Part 4: Discrete spectrum transfer -/

private lemma transfer_discrete_spectrum
    {X K : Type} [MeasurableSpace X] [MeasurableSpace K]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure K} [IsProbabilityMeasure ν]
    {T : X → X} {R : K → K} {π : X → K} {S : Set X}
    (hT_mp : MeasurePreserving T μ μ) (hR_mp : MeasurePreserving R ν ν)
    (hπ_mp : MeasurePreserving π μ ν)
    (hS_compl : μ Sᶜ = 0)
    (hπ_equiv : ∀ x ∈ S, π (T x) = R (π x))
    (hπ_alg : ∀ E : Set X, MeasurableSet E → ∃ F : Set K, MeasurableSet F ∧ E =ᵐ[μ] π ⁻¹' F)
    (hDS_K : HasDiscreteSpectrum hR_mp) :
    HasDiscreteSpectrum hT_mp := by
  let Φ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
    LinearMap.mkContinuous (Lp.compMeasurePreservingₗ ℂ π hπ_mp) 1
      (fun g => by simp [Lp.norm_compMeasurePreserving])
  have hΦ_apply : ∀ g : Lp ℂ 2 ν, Φ g = Lp.compMeasurePreserving π hπ_mp g := fun _ => rfl
  have hΦ_intertwine : ∀ g : Lp ℂ 2 ν,
      Lp.compMeasurePreserving T hT_mp (Φ g) =
        Φ (Lp.compMeasurePreserving R hR_mp g) := by
    intro g
    apply Lp.ext_iff.2
    have h1 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving π hπ_mp g) hT_mp
    have h2 := hT_mp.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving g hπ_mp)
    have h3 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving R hR_mp g) hπ_mp
    have h4 := hπ_mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g hR_mp)
    have hS_ae : ∀ᵐ x ∂μ, x ∈ S := by rwa [ae_iff]
    filter_upwards [h1, h2, h3, h4, hS_ae] with x hx1 hx2 hx3 hx4 hxS
    change (Lp.compMeasurePreserving T hT_mp (Lp.compMeasurePreserving π hπ_mp g) : X → ℂ) x =
      (Lp.compMeasurePreserving π hπ_mp (Lp.compMeasurePreserving R hR_mp g) : X → ℂ) x
    rw [hx1, hx3]
    change (Lp.compMeasurePreserving π hπ_mp g : X → ℂ) (T x) =
      (Lp.compMeasurePreserving R hR_mp g : K → ℂ) (π x)
    have hx2' : (Lp.compMeasurePreserving π hπ_mp g : X → ℂ) (T x) = (g : K → ℂ) (π (T x)) := hx2
    have hx4' : (Lp.compMeasurePreserving R hR_mp g : K → ℂ) (π x) = (g : K → ℂ) (R (π x)) := hx4
    rw [hx2', hx4', hπ_equiv x hxS]
  let MX := (Submodule.span ℂ
    {f : Lp ℂ 2 μ | ∃ lam : ℂ, Lp.compMeasurePreserving T hT_mp f = lam • f}).topologicalClosure
  change MX = ⊤
  have hMX_closed : IsClosed (MX : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have hΦ_maps : ∀ g : Lp ℂ 2 ν, Φ g ∈ MX := by
    have hspan_sub : Submodule.span ℂ
        {g : Lp ℂ 2 ν | ∃ lam : ℂ, Lp.compMeasurePreserving R hR_mp g = lam • g} ≤
        MX.comap Φ.toLinearMap := by
      rw [Submodule.span_le]
      rintro g ⟨lam, hlam⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨lam, ?_⟩)
      change Lp.compMeasurePreserving T hT_mp (Φ g) = lam • Φ g
      rw [hΦ_intertwine g, hlam, map_smul]
    have hclosed : IsClosed (MX.comap Φ.toLinearMap : Set (Lp ℂ 2 ν)) :=
      hMX_closed.preimage Φ.continuous
    have hle : (Submodule.span ℂ
        {g : Lp ℂ 2 ν | ∃ lam : ℂ, Lp.compMeasurePreserving R hR_mp g = lam • g}).topologicalClosure ≤
        MX.comap Φ.toLinearMap := fun x hx => (hclosed.closure_subset_iff.2 hspan_sub) hx
    rw [hDS_K] at hle
    intro g; exact hle trivial
  rw [eq_top_iff]
  intro f _
  refine MeasureTheory.Lp.induction (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun f : Lp ℂ 2 μ => f ∈ MX) ?_ ?_ hMX_closed f
  · intro c E hE hEfin
    obtain ⟨F, hF, hEF⟩ := hπ_alg E hE
    have heq : (Lp.simpleFunc.indicatorConst 2 hE hEfin.ne c : Lp ℂ 2 μ) =
        Φ (indicatorConstLp 2 hF (measure_ne_top ν F) c) := by
      apply Lp.ext_iff.2
      have h1 := indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hEfin.ne) (c := c)
      have h2 := Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hF (measure_ne_top ν F) c) hπ_mp
      have h3 := hπ_mp.quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (p := 2) (hs := hF) (hμs := measure_ne_top ν F) (c := c))
      filter_upwards [h1, h2, h3, hEF] with x hx1 hx2 hx3 hxEF
      change (indicatorConstLp 2 hE hEfin.ne c : X → ℂ) x =
        (Lp.compMeasurePreserving π hπ_mp (indicatorConstLp 2 hF (measure_ne_top ν F) c) : X → ℂ) x
      rw [hx1, hx2]
      have hx3' : (indicatorConstLp 2 hF (measure_ne_top ν F) c : K → ℂ) (π x) =
          F.indicator (fun _ => c) (π x) := hx3
      change E.indicator (fun _ => c) x =
        (indicatorConstLp 2 hF (measure_ne_top ν F) c : K → ℂ) (π x)
      rw [hx3']
      have hiff : x ∈ E ↔ π x ∈ F := eq_iff_iff.1 hxEF
      by_cases hxE : x ∈ E
      · have hxF : π x ∈ F := hiff.mp hxE
        simp [Set.indicator_of_mem hxE, Set.indicator_of_mem hxF]
      · have hxF : π x ∉ F := fun h => hxE (hiff.mpr h)
        simp [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hxF]
    rw [heq]
    exact hΦ_maps _
  · intro f₁ f₂ _ _ _ hf₁ hf₂
    exact MX.add_mem hf₁ hf₂

/-! ### Part 5: Completion and topological support -/

private lemma completion_support_compact
    {Y : Type} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μhat : Measure Y) [IsProbabilityMeasure μhat]
    (That : Y → Y) (hThat_iso : Isometry That) (hThat_erg : Ergodic That μhat) :
    let Kset : Set Y := {y : Y | ∀ r : ℝ, 0 < r → 0 < μhat (Metric.ball y r)}
    IsClosed Kset ∧ μhat Ksetᶜ = 0 ∧ Kset.Nonempty ∧ Set.MapsTo That Kset Kset ∧ IsCompact Kset := by
  classical
  intro Kset
  have hK_closed : IsClosed Kset := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro y hy
    simp only [Kset, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hy
    rcases hy with ⟨r, hr, hμ0⟩
    refine ⟨r / 2, half_pos hr, fun z hz => ?_⟩
    simp only [Kset, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt]
    refine ⟨r / 2, half_pos hr, ?_⟩
    have hsub : Metric.ball z (r / 2) ⊆ Metric.ball y r := fun w hw => by
      rw [Metric.mem_ball] at hw hz ⊢
      linarith [dist_triangle w z y]
    exact le_trans (measure_mono hsub) hμ0
  have hK_compl : μhat Ksetᶜ = 0 := by
    let Kc : Set Y := Ksetᶜ
    have hex : ∀ y : Kc, ∃ r : ℝ, 0 < r ∧ μhat (Metric.ball y.1 r) = 0 := by
      intro y
      have hy : y.1 ∉ Kset := y.2
      simp only [Kset, Set.mem_ofPred_eq, not_forall, not_lt] at hy
      rcases hy with ⟨r, hr, hle⟩
      exact ⟨r, hr, le_antisymm hle zero_le⟩
    choose r hr_pos hr_zero using hex
    have hcov : Kc = ⋃ y : Kc, Metric.ball y.1 (r y) := by
      refine Set.Subset.antisymm ?_ ?_
      · intro y hy
        exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
      · refine Set.iUnion_subset fun y z hz => ?_
        have hopen : IsOpen (Metric.ball y.1 (r y)) := Metric.isOpen_ball
        rcases Metric.isOpen_iff.1 hopen z hz with ⟨ρ, hρ, hsub⟩
        change z ∉ Kset
        simp only [Kset, Set.mem_ofPred_eq, not_forall, not_lt]
        exact ⟨ρ, hρ, le_trans (measure_mono hsub) (hr_zero y).le⟩
    change μhat Kc = 0
    rw [hcov]
    obtain ⟨t, ht_cnt, ht_eq⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun y : Kc => Metric.ball y.1 (r y))
        (fun _ => Metric.isOpen_ball)
    rw [← ht_eq, measure_biUnion_null_iff ht_cnt]
    intro y _
    exact hr_zero y
  have hK_nonempty : Kset.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : μhat Ksetᶜ = 1 := by simp [hemp, measure_univ]
    rw [hK_compl] at h1
    exact zero_ne_one h1
  have hK_maps : Set.MapsTo That Kset Kset := by
    intro y hy r hr
    have hsub : Metric.ball y r ⊆ That ⁻¹' Metric.ball (That y) r := fun z hz => by
      rw [Set.mem_preimage, Metric.mem_ball, hThat_iso.dist_eq]
      exact hz
    have hpre := hThat_erg.toMeasurePreserving.measure_preimage
      (s := Metric.ball (That y) r) (Metric.isOpen_ball.measurableSet.nullMeasurableSet)
    rw [← hpre]
    exact lt_of_lt_of_le (hy r hr) (measure_mono hsub)
  have hK_compact : IsCompact Kset := by
    rw [isCompact_iff_totallyBounded_isComplete]
    refine ⟨?_, hK_closed.isComplete⟩
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨y₀, hy₀⟩ := hK_nonempty
    let c := μhat (Metric.ball y₀ (ε / 6))
    have hc_pos : 0 < c := hy₀ (ε / 6) (by linarith)
    have hball_lb : ∀ y ∈ Kset, c ≤ μhat (Metric.ball y (ε / 2)) := by
      intro y hy
      obtain ⟨n, z, hzA, hzB⟩ := ergodic_hitting hThat_erg
        Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
        hc_pos (hy (ε / 6) (by linarith))
      have hsub : Metric.ball y₀ (ε / 6) ⊆ That^[n] ⁻¹' Metric.ball y (ε / 2) := by
        intro w hw
        rw [Set.mem_preimage, Metric.mem_ball]
        rw [Metric.mem_ball] at hw hzA
        rw [Set.mem_preimage, Metric.mem_ball] at hzB
        have h1 : dist (That^[n] w) (That^[n] z) = dist w z :=
          (isometry_iterate hThat_iso n).dist_eq w z
        have h2 : dist w z ≤ dist w y₀ + dist z y₀ := by
          rw [dist_comm z y₀]; exact dist_triangle w y₀ z
        linarith [dist_triangle (That^[n] w) (That^[n] z) y]
      have hpre := (hThat_erg.toMeasurePreserving.iterate n).measure_preimage
        (s := Metric.ball y (ε / 2)) Metric.isOpen_ball.measurableSet.nullMeasurableSet
      rw [← hpre]
      exact measure_mono hsub
    by_contra hnot
    push Not at hnot
    have hex_next : ∀ t : Finset Y, ∃ y ∈ Kset, ∀ x ∈ t, ε ≤ dist y x := by
      intro t
      have hne := hnot t t.finite_toSet
      rw [Set.not_subset] at hne
      rcases hne with ⟨y, hyK, hyU⟩
      refine ⟨y, hyK, fun x hx => ?_⟩
      by_contra hlt; push Not at hlt
      exact hyU (Set.mem_biUnion hx (by simpa [Metric.mem_ball] using hlt))
    let seq : ℕ → Y := Nat.strongRec fun n rec =>
      Classical.choose (hex_next (Finset.image (fun i : Fin n => rec i.1 i.2) Finset.univ))
    have hseq_spec : ∀ n, seq n ∈ Kset ∧ ∀ i < n, ε ≤ dist (seq n) (seq i) := by
      intro n
      have hspec := Classical.choose_spec
        (hex_next (Finset.image (fun i : Fin n => seq i.1) Finset.univ))
      have hdef : seq n = Classical.choose
          (hex_next (Finset.image (fun i : Fin n => seq i.1) Finset.univ)) := by
        dsimp only [seq]
        rw [Nat.strongRec]
      rw [hdef]
      refine ⟨hspec.1, fun i hi => hspec.2 (seq i) ?_⟩
      exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    have hpair : Pairwise fun i j : ℕ => Disjoint (Metric.ball (seq i) (ε / 2)) (Metric.ball (seq j) (ε / 2)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro z hzi hzj
      rw [Metric.mem_ball] at hzi hzj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := (hseq_spec j).2 i hlt
        linarith [dist_triangle (seq j) z (seq i), dist_comm z (seq j)]
      · have := (hseq_spec i).2 j hgt
        linarith [dist_triangle (seq i) z (seq j), dist_comm z (seq i)]
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hc_pos.ne' (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    have hsum_le : (N : ℝ≥0∞) * c ≤ 1 := by
      calc (N : ℝ≥0∞) * c
          = ∑ _i ∈ Finset.range N, c := by simp
        _ ≤ ∑ i ∈ Finset.range N, μhat (Metric.ball (seq i) (ε / 2)) :=
            Finset.sum_le_sum fun i _ => hball_lb (seq i) (hseq_spec i).1
        _ = μhat (⋃ i ∈ Finset.range N, Metric.ball (seq i) (ε / 2)) :=
            (measure_biUnion_finset (fun i _ j _ hij => hpair hij)
              (fun _ _ => Metric.isOpen_ball.measurableSet)).symm
        _ ≤ μhat Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact not_lt_of_ge hsum_le hN
  exact ⟨hK_closed, hK_compl, hK_nonempty, hK_maps, hK_compact⟩

private lemma main_from_completion
    {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hErg : Ergodic T μ)
    (ι : X → Y) (hι_iso : Isometry ι)
    (That : Y → Y) (hThat_iso : Isometry That)
    (hThat_coe : ∀ x : X, That (ι x) = ι (T x)) :
    HasDiscreteSpectrum hErg.toMeasurePreserving ∧
    ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K)
      (ν : Measure K) (_ : IsProbabilityMeasure ν)
      (R : K → K),
      Isometry R ∧ Function.Surjective R ∧
      (∀ y : K, DenseRange (fun n : ℕ => R^[n] y)) ∧
      ∃ (π : X → K) (S : Set X),
        MeasurableSet S ∧ μ Sᶜ = 0 ∧
        MeasurePreserving π μ ν ∧
        Set.InjOn π S ∧
        (∀ x ∈ S, π (T x) = R (π x)) ∧
        (∀ E : Set X, MeasurableSet E → ∃ F : Set K, MeasurableSet F ∧ E =ᵐ[μ] π ⁻¹' F) := by
  have hι_meas : Measurable ι := hι_iso.continuous.measurable
  let μhat : Measure Y := μ.map ι
  have : IsProbabilityMeasure μhat := Measure.isProbabilityMeasure_map hι_meas.aemeasurable
  have hThat_mp : MeasurePreserving That μhat μhat := by
    refine ⟨hThat_iso.continuous.measurable, ?_⟩
    change (μ.map ι).map That = μ.map ι
    rw [Measure.map_map hThat_iso.continuous.measurable hι_meas]
    have hcomp : That ∘ ι = ι ∘ T := funext hThat_coe
    rw [hcomp, ← Measure.map_map hι_meas hErg.measurable, hErg.map_eq]
  have hThat_erg : Ergodic That μhat := by
    refine ⟨hThat_mp, ⟨fun s hs hpre => ?_⟩⟩
    rw [eventuallyConst_set']
    have hsX : MeasurableSet (ι ⁻¹' s) := hι_meas hs
    have hpreX : T ⁻¹' (ι ⁻¹' s) = ι ⁻¹' s := by
      ext x; simp only [Set.mem_preimage]
      rw [← hThat_coe x]
      exact Set.ext_iff.1 hpre (ι x)
    rcases hErg.ae_empty_or_univ hsX hpreX with h0 | h1
    · left
      rw [ae_eq_empty]
      change μhat s = 0
      rw [Measure.map_apply hι_meas hs]
      exact ae_eq_empty.1 h0
    · right
      rw [ae_eq_univ]
      change μhat sᶜ = 0
      rw [Measure.map_apply hι_meas hs.compl]
      simpa [ae_eq_univ] using h1
  let Kset : Set Y := {y : Y | ∀ r : ℝ, 0 < r → 0 < μhat (Metric.ball y r)}
  obtain ⟨hK_closed, hK_compl, hK_nonempty, hK_maps, hK_compact⟩ :=
    completion_support_compact μhat That hThat_iso hThat_erg
  let K : Type := Kset
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_compact
  let ν : Measure K := μhat.comap Subtype.val
  have hval_img_meas : ∀ s : Set K, MeasurableSet s → MeasurableSet (Subtype.val '' s) :=
    fun s hs => hK_closed.measurableSet.subtype_image hs
  have hν_apply : ∀ s : Set K, MeasurableSet s → ν s = μhat (Subtype.val '' s) :=
    fun s hs => Measure.comap_apply Subtype.val Subtype.val_injective hval_img_meas μhat hs
  have : IsProbabilityMeasure ν := by
    constructor
    rw [hν_apply Set.univ MeasurableSet.univ, Subtype.coe_image_univ]
    have hsplit := measure_add_measure_compl hK_closed.measurableSet (μ := μhat)
    rw [hK_compl, add_zero, measure_univ] at hsplit
    exact hsplit
  let R : K → K := fun y => ⟨That y.1, hK_maps y.2⟩
  have hR_iso : Isometry R := isometry_iff_dist_eq.2 fun a b => hThat_iso.dist_eq a.1 b.1
  have hR_surj : Function.Surjective R := compact_isometry_surjective hR_iso
  have hR_iter : ∀ (m : ℕ) (y : K), (R^[m] y).1 = That^[m] y.1 := by
    intro m y
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hR_min : ∀ y : K, DenseRange fun m : ℕ => R^[m] y := by
    intro y
    rw [Metric.denseRange_iff]
    intro z ε hε
    obtain ⟨m, w, hw1, hw2⟩ := ergodic_hitting hThat_erg
      Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
      (y.2 (ε / 2) (half_pos hε)) (z.2 (ε / 2) (half_pos hε))
    refine ⟨m, ?_⟩
    change dist z.1 (R^[m] y).1 < ε
    rw [hR_iter, dist_comm]
    rw [Metric.mem_ball] at hw1
    rw [Set.mem_preimage, Metric.mem_ball] at hw2
    have h1 : dist (That^[m] y.1) (That^[m] w) = dist y.1 w :=
      (isometry_iterate hThat_iso m).dist_eq y.1 w
    rw [dist_comm w y.1] at hw1
    linarith [dist_triangle (That^[m] y.1) (That^[m] w) z.1]
  have hR_mp : MeasurePreserving R ν ν := by
    refine ⟨hR_iso.continuous.measurable, ?_⟩
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hR_iso.continuous.measurable hA,
      hν_apply (R ⁻¹' A) (hR_iso.continuous.measurable hA), hν_apply A hA]
    have heq : Subtype.val '' (R ⁻¹' A) = That ⁻¹' (Subtype.val '' A) ∩ Kset := by
      ext z
      constructor
      · rintro ⟨⟨z, hz⟩, hmem, rfl⟩
        exact ⟨⟨R ⟨z, hz⟩, hmem, rfl⟩, hz⟩
      · rintro ⟨⟨⟨w, hw⟩, hwA, hzw⟩, hz⟩
        refine ⟨⟨z, hz⟩, ?_, rfl⟩
        have : R ⟨z, hz⟩ = ⟨w, hw⟩ := Subtype.ext hzw.symm
        simpa [Set.mem_preimage, this] using hwA
    rw [heq]
    have hmeasA : MeasurableSet (Subtype.val '' A) := hval_img_meas A hA
    have hdiff : μhat (That ⁻¹' (Subtype.val '' A) ∩ Kset) =
        μhat (That ⁻¹' (Subtype.val '' A)) := by
      have hsp := measure_inter_add_sdiff (That ⁻¹' (Subtype.val '' A))
        hK_closed.measurableSet (μ := μhat)
      have hd0 : μhat (That ⁻¹' (Subtype.val '' A) \ Kset) = 0 :=
        measure_mono_null (fun _ h => h.2) hK_compl
      rw [hd0, add_zero] at hsp
      exact hsp
    rw [hdiff, hThat_mp.measure_preimage hmeasA.nullMeasurableSet]
  have hν_pos : ∀ (y : K) (r : ℝ), 0 < r → 0 < ν (Metric.ball y r) := by
    intro y r hr
    rw [hν_apply (Metric.ball y r) Metric.isOpen_ball.measurableSet]
    have heq : Subtype.val '' Metric.ball y r = Metric.ball y.1 r ∩ Kset := by
      ext z
      constructor
      · rintro ⟨⟨z, hz⟩, hmem, rfl⟩
        exact ⟨hmem, hz⟩
      · rintro ⟨hmem, hz⟩
        exact ⟨⟨z, hz⟩, hmem, rfl⟩
    rw [heq]
    have hsp := measure_inter_add_sdiff (Metric.ball y.1 r) hK_closed.measurableSet (μ := μhat)
    have hd0 : μhat (Metric.ball y.1 r \ Kset) = 0 :=
      measure_mono_null (fun _ h => h.2) hK_compl
    rw [hd0, add_zero] at hsp
    rw [hsp]
    exact y.2 r hr
  let S : Set X := ι ⁻¹' Kset
  have hS_meas : MeasurableSet S := hι_meas hK_closed.measurableSet
  have hS_compl : μ Sᶜ = 0 := by
    have h1 : μhat Ksetᶜ = μ (ι ⁻¹' Ksetᶜ) :=
      Measure.map_apply hι_meas hK_closed.measurableSet.compl
    change μ (ι ⁻¹' Ksetᶜ) = 0
    rw [← h1]
    exact hK_compl
  let k₀ : K := ⟨Classical.choose hK_nonempty, Classical.choose_spec hK_nonempty⟩
  classical
  let π : X → K := fun x => if hx : ι x ∈ Kset then ⟨ι x, hx⟩ else k₀
  have hπ_meas : Measurable π := by
    have hval : Measurable (fun x : X => (π x).1) := by
      have hfun : (fun x => (π x).1) = S.piecewise ι (fun _ => k₀.1) := by
        ext x
        by_cases hx : ι x ∈ Kset <;> simp [π, S, Set.piecewise, hx]
      rw [hfun]
      exact hι_meas.piecewise hS_meas measurable_const
    exact hval.subtype_mk
  have hπ_mp : MeasurePreserving π μ ν := by
    refine ⟨hπ_meas, ?_⟩
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hπ_meas hA, hν_apply A hA]
    have hmeasB : MeasurableSet (Subtype.val '' A) := hval_img_meas A hA
    rw [Measure.map_apply hι_meas hmeasB]
    have hae : (π ⁻¹' A : Set X) =ᵐ[μ] ι ⁻¹' (Subtype.val '' A) := by
      have hS_ae : ∀ᵐ x ∂μ, x ∈ S := by rwa [ae_iff]
      filter_upwards [hS_ae] with x hx
      have hxK : ι x ∈ Kset := hx
      refine eq_iff_iff.2 ?_
      change π x ∈ A ↔ ι x ∈ Subtype.val '' A
      have hπx : π x = ⟨ι x, hxK⟩ := dif_pos hxK
      rw [hπx]
      constructor
      · intro h; exact ⟨⟨ι x, hxK⟩, h, rfl⟩
      · rintro ⟨⟨w, hw⟩, hwA, hwx⟩
        have : (⟨ι x, hxK⟩ : K) = ⟨w, hw⟩ := Subtype.ext hwx.symm
        rwa [this]
    exact measure_congr hae
  have hπ_inj : Set.InjOn π S := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 : (π x₁).1 = ι x₁ := by simp [π, show ι x₁ ∈ Kset from hx₁]
    have h2 : (π x₂).1 = ι x₂ := by simp [π, show ι x₂ ∈ Kset from hx₂]
    exact hι_iso.injective (by rw [← h1, ← h2, heq])
  have hπ_equiv : ∀ x ∈ S, π (T x) = R (π x) := by
    intro x hx
    have hxK : ι x ∈ Kset := hx
    have hTxK : ι (T x) ∈ Kset := by rw [← hThat_coe x]; exact hK_maps hxK
    apply Subtype.ext
    simp [π, R, dif_pos hxK, dif_pos hTxK, hThat_coe x]
  have hπ_alg : ∀ E : Set X, MeasurableSet E → ∃ F : Set K, MeasurableSet F ∧ E =ᵐ[μ] π ⁻¹' F := by
    intro E hE
    have hind : Topology.IsInducing ι := hι_iso.isUniformInducing.isInducing
    have hborel_eq : ‹MeasurableSpace X› = (‹MeasurableSpace Y›).comap ι := by
      rw [BorelSpace.measurable_eq (α := X), BorelSpace.measurable_eq (α := Y),
        hind.eq_induced, borel_comap]
    have hE' : @MeasurableSet X ((‹MeasurableSpace Y›).comap ι) E := hborel_eq ▸ hE
    rcases hE' with ⟨B, hB, rfl⟩
    refine ⟨Subtype.val ⁻¹' B, measurable_subtype_coe hB, ?_⟩
    have hS_ae : ∀ᵐ x ∂μ, x ∈ S := by rwa [ae_iff]
    filter_upwards [hS_ae] with x hx
    have hxK : ι x ∈ Kset := hx
    refine eq_iff_iff.2 ?_
    change ι x ∈ B ↔ (π x).1 ∈ B
    have hπx : (π x).1 = ι x := by simp [π, hxK]
    rw [hπx]
  have hDS_K : HasDiscreteSpectrum hR_mp :=
    hasDiscreteSpectrum_compact ν R hR_iso hR_mp hR_min hν_pos
  have hDS_X : HasDiscreteSpectrum hErg.toMeasurePreserving :=
    transfer_discrete_spectrum hErg.toMeasurePreserving hR_mp hπ_mp hS_compl hπ_equiv hπ_alg hDS_K
  exact ⟨hDS_X, K, inferInstance, inferInstance, inferInstance, inferInstance,
    ν, inferInstance, R, hR_iso, hR_surj, hR_min, π, S, hS_meas, hS_compl,
    hπ_mp, hπ_inj, hπ_equiv, hπ_alg⟩

private lemma isometry_completion_map {X : Type} [MetricSpace X] {T : X → X}
    (hIso : Isometry T) : Isometry (UniformSpace.Completion.map T) := by
  refine Isometry.of_dist_eq fun a b => ?_
  induction a, b using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      (continuous_dist.comp₂ (UniformSpace.Completion.continuous_map.comp continuous_fst)
        (UniformSpace.Completion.continuous_map.comp continuous_snd))
      (by fun_prop)
  | ih x y =>
    rw [UniformSpace.Completion.map_coe hIso.uniformContinuous,
      UniformSpace.Completion.map_coe hIso.uniformContinuous,
      UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq, hIso.dist_eq]

theorem main_proof :
    ∀ (X : Type) [MetricSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ]
      (T : X → X) (_ : Isometry T) (hErg : Ergodic T μ),
      HasDiscreteSpectrum hErg.toMeasurePreserving ∧
      ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K)
        (_ : MeasurableSpace K) (_ : BorelSpace K)
        (ν : Measure K) (_ : IsProbabilityMeasure ν)
        (R : K → K),
        Isometry R ∧ Function.Surjective R ∧
        (∀ y : K, DenseRange (fun n : ℕ => R^[n] y)) ∧
        ∃ (π : X → K) (S : Set X),
          MeasurableSet S ∧ μ Sᶜ = 0 ∧
          MeasurePreserving π μ ν ∧
          Set.InjOn π S ∧
          (∀ x ∈ S, π (T x) = R (π x)) ∧
          (∀ E : Set X, MeasurableSet E → ∃ F : Set K, MeasurableSet F ∧ E =ᵐ[μ] π ⁻¹' F) := by
  intro X _ _ _ _ μ _ T hIso hErg
  have : TopologicalSpace.SeparableSpace (UniformSpace.Completion X) :=
    UniformSpace.Completion.denseRange_coe.separableSpace
      (UniformSpace.Completion.continuous_coe X)
  have : SecondCountableTopology (UniformSpace.Completion X) :=
    UniformSpace.secondCountable_of_separable (UniformSpace.Completion X)
  let : MeasurableSpace (UniformSpace.Completion X) := borel (UniformSpace.Completion X)
  have : BorelSpace (UniformSpace.Completion X) := ⟨rfl⟩
  have hι_iso : Isometry (UniformSpace.Completion.coe' : X → UniformSpace.Completion X) :=
    isometry_iff_dist_eq.2 UniformSpace.Completion.dist_eq
  have hThat_coe : ∀ x : X,
      UniformSpace.Completion.map T (x : UniformSpace.Completion X) = ((T x : X) : UniformSpace.Completion X) :=
    fun x => UniformSpace.Completion.map_coe hIso.uniformContinuous x
  exact main_from_completion μ T hErg UniformSpace.Completion.coe' hι_iso
    (UniformSpace.Completion.map T) (isometry_completion_map hIso) hThat_coe

end Mo121036Work

theorem OMA.solution : type_of% @OMA.S_mo_121036.main :=
  Mo121036Work.main_proof
