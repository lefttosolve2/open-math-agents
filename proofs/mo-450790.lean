import OMAStatements.S_mo_450790
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Disproof of MathOverflow 450790

We construct an explicit counterexample with `(Ω, μ)` equal to `[0, 1]` under completed Lebesgue
probability measure and `M = B(ℓ²(ℕ, ℂ))`. Suppose a pointwise unital `ℂ`-linear multiplicative
`*`-lifting `ρ` existed. Since `ℕ⁴` is countable, matrix-coefficient agreement almost everywhere on
constant fiber operators yields a single point `ω₀ ∈ Ω` at which `π x = (ρ x) ω₀` is a unital
`*`-homomorphism `L^∞(Ω, μ) \overline{⊗} B(ℓ²) → B(ℓ²)` fixing every matrix unit `E_{i, j}`.
Commutation with `{E_{j, 0}}` forces `π` to send every measurable indicator `1_E ⊗ 1` to `χ(E) • 1`
for a finitely additive `{0, 1}`-valued map `χ` vanishing on `μ`-null sets with `χ([0, 1]) = 1`.
Repeated dyadic bisection produces nested closed intervals `J_k ⊆ [0, 1]` of length `2^{-k}` with
`χ(J_k) = 1`; the disjoint sets `A_k = J_k \ J_{k + 1}` cover `[0, 1]` up to the null intersection
`⋂_k J_k` and satisfy `χ(A_k) = 0`. For the measurable row operator `r(ω) = E_{0, k}` on `A_k`, we
have `r * (1 ⊗ E_{k, k}) = (1_{A_k} ⊗ 1) * (1 ⊗ E_{0, k})`, giving `(π r) e_k = 0` for all `k` and
hence `π r = 0` by continuity, contradicting `r * r* = 1 ⊗ E_{0, 0}` and `π r * (π r)* = E_{0, 0}`.
-/

open MeasureTheory Filter Topology OMA.S_mo_450790

/-! ### Complete probability space `([0, 1], Lebesgue)` -/

private def I01 : Set ℝ := Set.Icc (0 : ℝ) 1

private noncomputable def baseMeas : Measure ℝ := volume.restrict I01

private abbrev Omega : Type := NullMeasurableSpace ℝ baseMeas

private noncomputable def mu : Measure Omega := baseMeas.completion

private def ofOmega (ω : Omega) : ℝ := ω

private def oSet (E : Set ℝ) : Set Omega := E

private lemma mu_oSet (E : Set ℝ) : mu (oSet E) = baseMeas E := rfl

private lemma mu_isProbability : IsProbabilityMeasure mu := by
  refine ⟨?_⟩
  change baseMeas Set.univ = 1
  rw [baseMeas, Measure.restrict_apply_univ, I01, Real.volume_Icc]
  norm_num

private lemma mu_isComplete : mu.IsComplete :=
  Measure.completion.isComplete (μ := baseMeas)

private lemma oSet_measurableSet {E : Set ℝ} (hE : MeasurableSet E) :
    MeasurableSet (oSet E) :=
  hE.nullMeasurableSet

private lemma mu_oSet_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    mu (oSet (Set.Icc a b)) = ENNReal.ofReal (b - a) := by
  rw [mu_oSet, baseMeas, I01, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb), Real.volume_Icc]

private lemma mu_oSet_singleton (t : ℝ) : mu (oSet {t}) = 0 := by
  rw [mu_oSet, baseMeas, Measure.restrict_apply (measurableSet_singleton t)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private lemma mu_oSet_compl_I01 : mu (oSet I01ᶜ) = 0 := by
  rw [mu_oSet, baseMeas, I01, Measure.restrict_apply measurableSet_Icc.compl,
    Set.compl_inter_self, measure_empty]

private lemma ind_measurable {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (fun ω : Omega => E.indicator (fun _ : ℝ => (1 : ℂ)) (ofOmega ω)) := by
  change Measurable ((oSet E).indicator (fun _ : Omega => (1 : ℂ)))
  exact measurable_const.indicator (oSet_measurableSet hE)

private lemma norm_ind_le (E : Set ℝ) (x : ℝ) :
    ‖E.indicator (fun _ : ℝ => (1 : ℂ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, norm_one]
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact zero_le_one

/-! ### Separable complex Hilbert space `ℓ²(ℕ, ℂ)` and full von Neumann algebra `B(ℓ²)` -/

private abbrev Hilb : Type := lp (fun _ : ℕ => ℂ) 2

private noncomputable def basisVec (k : ℕ) : Hilb :=
  lp.single 2 k (1 : ℂ)

private lemma inner_basisVec_left (k : ℕ) (v : Hilb) :
    @inner ℂ Hilb _ (basisVec k) v = v k := by
  rw [basisVec, lp.inner_single_left]
  simp

private lemma inner_basisVec_self (j k : ℕ) :
    @inner ℂ Hilb _ (basisVec j) (basisVec k) = if j = k then 1 else 0 := by
  rw [inner_basisVec_left, basisVec, lp.single_apply]
  by_cases h : j = k
  · subst h
    simp
  · rw [if_neg h, Pi.single_eq_of_ne h]

private lemma inner_basisVec_zero :
    @inner ℂ Hilb _ (basisVec 0) (basisVec 0) = 1 := by
  rw [inner_basisVec_self, if_pos rfl]

private lemma norm_basisVec (k : ℕ) : ‖basisVec k‖ = 1 := by
  have hp : (0 : ENNReal) < 2 := by norm_num
  rw [basisVec, lp.norm_single hp, norm_one]

private lemma eq_zero_of_forall_inner_basisVec {v : Hilb}
    (h : ∀ k : ℕ, @inner ℂ Hilb _ (basisVec k) v = 0) : v = 0 := by
  ext k
  simpa [inner_basisVec_left] using h k

private lemma clm_eq_of_forall_basisVec {S T : Hilb →L[ℂ] Hilb}
    (h : ∀ q : ℕ, S (basisVec q) = T (basisVec q)) : S = T := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h2ne : (2 : ENNReal) ≠ ⊤ := by norm_num
  have hv : HasSum (fun q : ℕ => v q • basisVec q) v := by
    refine (lp.hasSum_single h2ne v).congr_fun fun q => ?_
    ext n
    by_cases hnq : n = q
    · subst hnq
      simp [basisVec]
    · simp [basisVec, Pi.single_eq_of_ne hnq]
  have hS : HasSum (fun q : ℕ => v q • S (basisVec q)) (S v) := by
    simpa only [Function.comp_def, map_smul] using hv.mapL S
  have hT : HasSum (fun q : ℕ => v q • T (basisVec q)) (T v) := by
    simpa only [Function.comp_def, map_smul] using hv.mapL T
  have heq : (fun q : ℕ => v q • S (basisVec q)) = fun q : ℕ => v q • T (basisVec q) :=
    funext fun q => by rw [h q]
  rw [heq] at hS
  exact hS.unique hT

private lemma clm_eq_of_matrix {S T : Hilb →L[ℂ] Hilb}
    (h : ∀ p q : ℕ,
      @inner ℂ Hilb _ (basisVec p) (S (basisVec q)) =
        @inner ℂ Hilb _ (basisVec p) (T (basisVec q))) : S = T := by
  refine clm_eq_of_forall_basisVec fun q => sub_eq_zero.mp ?_
  refine eq_zero_of_forall_inner_basisVec fun p => ?_
  rw [inner_sub_right, h p q, sub_self]

private noncomputable def matUnit (i j : ℕ) : Hilb →L[ℂ] Hilb :=
  ContinuousLinearMap.smulRight (innerSL ℂ (basisVec j)) (basisVec i)

private lemma matUnit_apply (i j : ℕ) (v : Hilb) :
    matUnit i j v = (@inner ℂ Hilb _ (basisVec j) v) • basisVec i := rfl

private lemma norm_matUnit_le (i j : ℕ) : ‖matUnit i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [matUnit_apply, norm_smul, norm_basisVec, mul_one, one_mul]
  calc
    ‖@inner ℂ Hilb _ (basisVec j) v‖ ≤ ‖basisVec j‖ * ‖v‖ := norm_inner_le_norm _ _
    _ = ‖v‖ := by rw [norm_basisVec, one_mul]

private lemma matUnit_basisVec (i j k : ℕ) :
    matUnit i j (basisVec k) = if j = k then basisVec i else 0 := by
  rw [matUnit_apply, inner_basisVec_self]
  split_ifs <;> simp

private lemma matUnit_mul (i j k l : ℕ) :
    matUnit i j * matUnit k l = if j = k then matUnit i l else 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change matUnit i j (matUnit k l v) = (if j = k then matUnit i l else 0) v
  rw [matUnit_apply, matUnit_apply, inner_smul_right, inner_basisVec_self]
  by_cases h : j = k
  · rw [if_pos h, if_pos h, mul_one, matUnit_apply]
  · rw [if_neg h, if_neg h, mul_zero, zero_smul]
    rfl

private lemma star_matUnit (i j : ℕ) : star (matUnit i j) = matUnit j i := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  change @inner ℂ Hilb _ u (ContinuousLinearMap.adjoint (matUnit i j) v) =
    @inner ℂ Hilb _ u (matUnit j i v)
  rw [ContinuousLinearMap.adjoint_inner_right, matUnit_apply, matUnit_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

private lemma eq_smul_one_of_comm_matUnit {T : Hilb →L[ℂ] Hilb}
    (h : ∀ j : ℕ, T * matUnit j 0 = matUnit j 0 * T) :
    T = (@inner ℂ Hilb _ (basisVec 0) (T (basisVec 0))) • (1 : Hilb →L[ℂ] Hilb) := by
  refine clm_eq_of_forall_basisVec fun j => ?_
  have hj : matUnit j 0 (basisVec 0) = basisVec j := by rw [matUnit_basisVec, if_pos rfl]
  have hcomm : T (matUnit j 0 (basisVec 0)) = matUnit j 0 (T (basisVec 0)) :=
    congrArg (fun S : Hilb →L[ℂ] Hilb => S (basisVec 0)) (h j)
  rw [hj, matUnit_apply] at hcomm
  exact hcomm

private noncomputable def fullVNA : VonNeumannAlgebra Hilb where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    ext T
    have hmem : T ∈ (⊤ : StarSubalgebra ℂ (Hilb →L[ℂ] Hilb)).carrier := trivial
    refine ⟨fun _ => hmem, fun _ => ?_⟩
    rw [Set.mem_centralizer_iff]
    intro Z hZ
    have hZc : Z = (@inner ℂ Hilb _ (basisVec 0) (Z (basisVec 0))) • (1 : Hilb →L[ℂ] Hilb) :=
      eq_smul_one_of_comm_matUnit fun j => (hZ (matUnit j 0) trivial).symm
    rw [hZc, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-! ### Concrete operators in `L^∞(Omega, mu) \overline{⊗} B(ℓ²)` -/

private abbrev L2H : Type := Lp Hilb 2 mu

private noncomputable abbrev TVNA : StarSubalgebra ℂ (L2H →L[ℂ] L2H) :=
  (tensorVonNeumannAlgebra mu fullVNA).toStarSubalgebra

private lemma mem_TVNA_of_gen {T : L2H →L[ℂ] L2H} (hT : T ∈ tensorGenerators mu fullVNA) :
    T ∈ TVNA := by
  change T ∈ (tensorVonNeumannAlgebra mu fullVNA : Set (L2H →L[ℂ] L2H))
  rw [tensorVonNeumannAlgebra, VonNeumannAlgebra.coe_commutant, Set.mem_centralizer_iff]
  intro Z hZ
  have hZ' : Z ∈ Set.centralizer
      (tensorGenerators mu fullVNA ∪ star (tensorGenerators mu fullVNA)) := hZ
  exact (Set.mem_centralizer_iff.mp hZ' T (Or.inl hT)).symm

private lemma mem_TVNA_of_sot_tendsto {F : ℕ → L2H →L[ℂ] L2H} {T : L2H →L[ℂ] L2H}
    (hF : ∀ n, F n ∈ TVNA) (hlim : ∀ ξ : L2H, Tendsto (fun n => F n ξ) atTop (nhds (T ξ))) :
    T ∈ TVNA := by
  change T ∈ (tensorVonNeumannAlgebra mu fullVNA : Set (L2H →L[ℂ] L2H))
  rw [tensorVonNeumannAlgebra, VonNeumannAlgebra.coe_commutant, Set.mem_centralizer_iff]
  intro Z hZ
  refine ContinuousLinearMap.ext fun ξ => ?_
  change Z (T ξ) = T (Z ξ)
  have hcomm : ∀ n, Z (F n ξ) = F n (Z ξ) := fun n => by
    have hn : F n ∈ (tensorVonNeumannAlgebra mu fullVNA : Set (L2H →L[ℂ] L2H)) := hF n
    rw [tensorVonNeumannAlgebra, VonNeumannAlgebra.coe_commutant, Set.mem_centralizer_iff] at hn
    exact congrArg (fun S : L2H →L[ℂ] L2H => S ξ) (hn Z hZ)
  have h1 : Tendsto (fun n => Z (F n ξ)) atTop (nhds (Z (T ξ))) :=
    (Z.continuous.tendsto (T ξ)).comp (hlim ξ)
  have h2 : Tendsto (fun n => Z (F n ξ)) atTop (nhds (T (Z ξ))) := by
    simpa only [hcomm] using hlim (Z ξ)
  exact tendsto_nhds_unique h1 h2

private lemma pointwise_memLp (Φ : Omega → Hilb →L[ℂ] Hilb)
    (hbound : ∀ ω : Omega, ‖Φ ω‖ ≤ 1)
    (hmeas : ∀ ξ : L2H, AEStronglyMeasurable (fun ω => Φ ω ((ξ : Omega → Hilb) ω)) mu)
    (ξ : L2H) :
    MemLp (fun ω => Φ ω ((ξ : Omega → Hilb) ω)) 2 mu :=
  (Lp.memLp ξ).norm.mono' (hmeas ξ) (Eventually.of_forall fun ω =>
    calc
      ‖Φ ω ((ξ : Omega → Hilb) ω)‖ ≤ ‖Φ ω‖ * ‖(ξ : Omega → Hilb) ω‖ := (Φ ω).le_opNorm _
      _ ≤ 1 * ‖(ξ : Omega → Hilb) ω‖ :=
        mul_le_mul_of_nonneg_right (hbound ω) (norm_nonneg _)
      _ = ‖(ξ : Omega → Hilb) ω‖ := one_mul _)

private noncomputable def mkPointwiseCLM (Φ : Omega → Hilb →L[ℂ] Hilb)
    (hbound : ∀ ω : Omega, ‖Φ ω‖ ≤ 1)
    (hmeas : ∀ ξ : L2H, AEStronglyMeasurable (fun ω => Φ ω ((ξ : Omega → Hilb) ω)) mu) :
    L2H →L[ℂ] L2H :=
  LinearMap.mkContinuous
    { toFun := fun ξ =>
        (pointwise_memLp Φ hbound hmeas ξ).toLp (fun ω => Φ ω ((ξ : Omega → Hilb) ω))
      map_add' := fun ξ η => by
        rw [Lp.ext_iff]
        filter_upwards [(pointwise_memLp Φ hbound hmeas (ξ + η)).coeFn_toLp,
          (pointwise_memLp Φ hbound hmeas ξ).coeFn_toLp,
          (pointwise_memLp Φ hbound hmeas η).coeFn_toLp,
          Lp.coeFn_add ξ η,
          Lp.coeFn_add ((pointwise_memLp Φ hbound hmeas ξ).toLp _)
            ((pointwise_memLp Φ hbound hmeas η).toLp _)] with ω h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
      map_smul' := fun c ξ => by
        rw [Lp.ext_iff]
        filter_upwards [(pointwise_memLp Φ hbound hmeas (c • ξ)).coeFn_toLp,
          (pointwise_memLp Φ hbound hmeas ξ).coeFn_toLp,
          Lp.coeFn_smul c ξ,
          Lp.coeFn_smul c ((pointwise_memLp Φ hbound hmeas ξ).toLp _)] with ω h1 h2 h3 h4
        dsimp only [RingHom.id_apply]
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul] }
    1 fun ξ => by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top ξ) ?_
      calc
        eLpNorm (((pointwise_memLp Φ hbound hmeas ξ).toLp
            (fun ω => Φ ω ((ξ : Omega → Hilb) ω)) : L2H) : Omega → Hilb) 2 mu
            = eLpNorm (fun ω => Φ ω ((ξ : Omega → Hilb) ω)) 2 mu :=
          eLpNorm_congr_ae (pointwise_memLp Φ hbound hmeas ξ).coeFn_toLp
        _ ≤ eLpNorm (ξ : Omega → Hilb) 2 mu :=
          eLpNorm_mono_ae (Eventually.of_forall fun ω => by
            calc
              ‖Φ ω ((ξ : Omega → Hilb) ω)‖
                  ≤ ‖Φ ω‖ * ‖(ξ : Omega → Hilb) ω‖ := (Φ ω).le_opNorm _
              _ ≤ 1 * ‖(ξ : Omega → Hilb) ω‖ :=
                mul_le_mul_of_nonneg_right (hbound ω) (norm_nonneg _)
              _ = ‖(ξ : Omega → Hilb) ω‖ := one_mul _)

private lemma mkPointwiseCLM_coeFn (Φ : Omega → Hilb →L[ℂ] Hilb)
    (hbound : ∀ ω : Omega, ‖Φ ω‖ ≤ 1)
    (hmeas : ∀ ξ : L2H, AEStronglyMeasurable (fun ω => Φ ω ((ξ : Omega → Hilb) ω)) mu)
    (ξ : L2H) :
    (mkPointwiseCLM Φ hbound hmeas ξ : Omega → Hilb) =ᵐ[mu]
      fun ω => Φ ω ((ξ : Omega → Hilb) ω) :=
  (pointwise_memLp Φ hbound hmeas ξ).coeFn_toLp

private noncomputable def fiberCLM (a : Hilb →L[ℂ] Hilb) : L2H →L[ℂ] L2H :=
  ContinuousLinearMap.compLpL 2 mu a

private lemma fiberCLM_coeFn (a : Hilb →L[ℂ] Hilb) (ξ : L2H) :
    (fiberCLM a ξ : Omega → Hilb) =ᵐ[mu] fun ω => a ((ξ : Omega → Hilb) ω) :=
  ContinuousLinearMap.coeFn_compLpL a ξ

private noncomputable def fiberElem (a : Hilb →L[ℂ] Hilb) : TVNA :=
  ⟨fiberCLM a, mem_TVNA_of_gen (Or.inr ⟨⟨a, trivial⟩, fiberCLM_coeFn a⟩)⟩

private noncomputable def indCLM (E : Set ℝ) (hE : MeasurableSet E) : L2H →L[ℂ] L2H :=
  mkPointwiseCLM
    (fun ω => (E.indicator (fun _ : ℝ => (1 : ℂ)) (ofOmega ω)) • (1 : Hilb →L[ℂ] Hilb))
    (fun ω => by
      have hid : ‖(1 : Hilb →L[ℂ] Hilb)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; rfl
      rw [norm_smul]
      calc
        ‖E.indicator (fun _ : ℝ => (1 : ℂ)) (ofOmega ω)‖ * ‖(1 : Hilb →L[ℂ] Hilb)‖
            ≤ 1 * 1 := mul_le_mul (norm_ind_le E (ofOmega ω)) hid (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
    (fun ξ => (ind_measurable hE).aestronglyMeasurable.smul (Lp.aestronglyMeasurable ξ))

private lemma indCLM_coeFn (E : Set ℝ) (hE : MeasurableSet E) (ξ : L2H) :
    (indCLM E hE ξ : Omega → Hilb) =ᵐ[mu]
      fun ω => (E.indicator (fun _ : ℝ => (1 : ℂ)) (ofOmega ω)) • (ξ : Omega → Hilb) ω :=
  mkPointwiseCLM_coeFn _ _ _ ξ

private noncomputable def indElem (E : Set ℝ) (hE : MeasurableSet E) : TVNA :=
  ⟨indCLM E hE, mem_TVNA_of_gen (Or.inl
    ⟨fun ω : Omega => E.indicator (fun _ : ℝ => (1 : ℂ)) (ofOmega ω), 1,
      ind_measurable hE, fun ω => norm_ind_le E (ofOmega ω), indCLM_coeFn E hE⟩)⟩

private lemma indElem_mul_self (E : Set ℝ) (hE : MeasurableSet E) :
    indElem E hE * indElem E hE = indElem E hE := by
  apply Subtype.ext
  refine ContinuousLinearMap.ext fun ξ => Lp.ext_iff.mpr ?_
  change (indCLM E hE (indCLM E hE ξ) : Omega → Hilb) =ᵐ[mu] (indCLM E hE ξ : Omega → Hilb)
  filter_upwards [indCLM_coeFn E hE (indCLM E hE ξ), indCLM_coeFn E hE ξ] with ω h1 h2
  rw [h1, h2]
  by_cases hω : ofOmega ω ∈ E
  · simp [Set.indicator_of_mem hω]
  · simp [Set.indicator_of_notMem hω]

private lemma indElem_univ : indElem Set.univ MeasurableSet.univ = 1 := by
  apply Subtype.ext
  refine ContinuousLinearMap.ext fun ξ => Lp.ext_iff.mpr ?_
  change (indCLM Set.univ MeasurableSet.univ ξ : Omega → Hilb) =ᵐ[mu] (ξ : Omega → Hilb)
  filter_upwards [indCLM_coeFn Set.univ MeasurableSet.univ ξ] with ω hω
  rw [hω, Set.indicator_univ, one_smul]

private lemma indElem_union {E₁ E₂ : Set ℝ} (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂)
    (hd : Disjoint E₁ E₂) :
    indElem (E₁ ∪ E₂) (h₁.union h₂) = indElem E₁ h₁ + indElem E₂ h₂ := by
  apply Subtype.ext
  refine ContinuousLinearMap.ext fun ξ => Lp.ext_iff.mpr ?_
  change (indCLM (E₁ ∪ E₂) (h₁.union h₂) ξ : Omega → Hilb) =ᵐ[mu]
    ((indCLM E₁ h₁ ξ + indCLM E₂ h₂ ξ : L2H) : Omega → Hilb)
  filter_upwards [indCLM_coeFn (E₁ ∪ E₂) (h₁.union h₂) ξ, indCLM_coeFn E₁ h₁ ξ,
    indCLM_coeFn E₂ h₂ ξ, Lp.coeFn_add (indCLM E₁ h₁ ξ) (indCLM E₂ h₂ ξ)] with ω hu h1 h2 ha
  rw [hu, ha, Pi.add_apply, h1, h2, Set.indicator_union_of_disjoint hd]
  exact add_smul _ _ _

private lemma indElem_of_null {E : Set ℝ} (hE : MeasurableSet E) (h0 : mu (oSet E) = 0) :
    indElem E hE = 0 := by
  apply Subtype.ext
  refine ContinuousLinearMap.ext fun ξ => Lp.ext_iff.mpr ?_
  change (indCLM E hE ξ : Omega → Hilb) =ᵐ[mu] ((0 : L2H) : Omega → Hilb)
  have hnot : ∀ᵐ ω : Omega ∂mu, ofOmega ω ∉ E := by
    rw [ae_iff]
    have hset : {ω : Omega | ¬ofOmega ω ∉ E} = oSet E := Set.ext fun _ => not_not
    rw [hset]
    exact h0
  filter_upwards [indCLM_coeFn E hE ξ, Lp.coeFn_zero Hilb 2 mu, hnot] with ω h1 h2 h3
  rw [h1, h2, Pi.zero_apply, Set.indicator_of_notMem h3, zero_smul]

private lemma indElem_comm_fiber (E : Set ℝ) (hE : MeasurableSet E) (a : Hilb →L[ℂ] Hilb) :
    indElem E hE * fiberElem a = fiberElem a * indElem E hE := by
  apply Subtype.ext
  refine ContinuousLinearMap.ext fun ξ => Lp.ext_iff.mpr ?_
  change (indCLM E hE (fiberCLM a ξ) : Omega → Hilb) =ᵐ[mu]
    (fiberCLM a (indCLM E hE ξ) : Omega → Hilb)
  filter_upwards [indCLM_coeFn E hE (fiberCLM a ξ), fiberCLM_coeFn a ξ,
    fiberCLM_coeFn a (indCLM E hE ξ), indCLM_coeFn E hE ξ] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-! ### Row operator `ω ↦ E_{0, k(ω)}` on a measurable partition `{A_k}` -/

private noncomputable def rowFn (A : ℕ → Set ℝ) (x : ℝ) : Hilb →L[ℂ] Hilb :=
  open Classical in
  if h : ∃ k : ℕ, x ∈ A k then matUnit 0 (Classical.choose h) else 0

private lemma rowFn_of_mem {A : ℕ → Set ℝ} (hd : Pairwise (fun j k => Disjoint (A j) (A k)))
    {k : ℕ} {x : ℝ} (hx : x ∈ A k) : rowFn A x = matUnit 0 k := by
  have hex : ∃ n : ℕ, x ∈ A n := ⟨k, hx⟩
  rw [rowFn, dif_pos hex]
  have hch : Classical.choose hex = k := by
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (Classical.choose_spec hex) hx
  rw [hch]

private lemma rowFn_of_notMem {A : ℕ → Set ℝ} {x : ℝ} (hx : ∀ k : ℕ, x ∉ A k) :
    rowFn A x = 0 := by
  have hne : ¬∃ k : ℕ, x ∈ A k := fun ⟨k, hk⟩ => hx k hk
  rw [rowFn, dif_neg hne]

private lemma norm_rowFn_le (A : ℕ → Set ℝ) (x : ℝ) : ‖rowFn A x‖ ≤ 1 := by
  by_cases h : ∃ k : ℕ, x ∈ A k
  · rw [rowFn, dif_pos h]
    exact norm_matUnit_le 0 _
  · rw [rowFn, dif_neg h, norm_zero]
    exact zero_le_one

private noncomputable def rowPartFn (A : ℕ → Set ℝ) (N : ℕ) (x : ℝ) (v : Hilb) : Hilb :=
  ∑ k ∈ Finset.range N, (A k).indicator (fun _ : ℝ => (1 : ℂ)) x • matUnit 0 k v

private lemma rowPartFn_eq {A : ℕ → Set ℝ} (hd : Pairwise (fun j k => Disjoint (A j) (A k)))
    (N : ℕ) (x : ℝ) (v : Hilb) :
    rowPartFn A N x v =
      open Classical in if ∃ k < N, x ∈ A k then rowFn A x v else 0 := by
  classical
  by_cases hex : ∃ k < N, x ∈ A k
  · rcases hex with ⟨k₀, hk₀N, hxk₀⟩
    rw [if_pos ⟨k₀, hk₀N, hxk₀⟩, rowFn_of_mem hd hxk₀, rowPartFn,
      Finset.sum_eq_single k₀]
    · simp [Set.indicator_of_mem hxk₀]
    · intro j _ hjne
      have hnot : x ∉ A j := fun hj => Set.disjoint_left.mp (hd hjne) hj hxk₀
      simp [Set.indicator_of_notMem hnot]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk₀N) hnot
  · rw [if_neg hex, rowPartFn]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : x ∉ A j := fun hxj => hex ⟨j, Finset.mem_range.mp hj, hxj⟩
    simp [Set.indicator_of_notMem hnot]

private lemma norm_rowPartFn_sub_le {A : ℕ → Set ℝ}
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) (N : ℕ) (x : ℝ) (v : Hilb) :
    ‖rowPartFn A N x v - rowFn A x v‖ ≤ ‖v‖ := by
  classical
  rw [rowPartFn_eq hd]
  by_cases hex : ∃ k < N, x ∈ A k
  · rw [if_pos hex, sub_self, norm_zero]
    exact norm_nonneg v
  · rw [if_neg hex, zero_sub, norm_neg]
    calc
      ‖rowFn A x v‖ ≤ ‖rowFn A x‖ * ‖v‖ := (rowFn A x).le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (norm_rowFn_le A x) (norm_nonneg v)
      _ = ‖v‖ := one_mul _

private lemma tendsto_rowPartFn {A : ℕ → Set ℝ}
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) (x : ℝ) (v : Hilb) :
    Tendsto (fun N => rowPartFn A N x v) atTop (nhds (rowFn A x v)) := by
  classical
  refine tendsto_atTop_of_eventually_const (i₀ :=
    if h : ∃ k : ℕ, x ∈ A k then Classical.choose h + 1 else 0) fun N hN => ?_
  by_cases hex : ∃ k : ℕ, x ∈ A k
  · rw [dif_pos hex] at hN
    rw [rowPartFn_eq hd, if_pos ⟨Classical.choose hex, Nat.lt_of_succ_le hN,
      Classical.choose_spec hex⟩]
  · have hall : ∀ k, x ∉ A k := fun k hk => hex ⟨k, hk⟩
    rw [rowPartFn_eq hd, rowFn_of_notMem hall, if_neg]
    · rfl
    · rintro ⟨k, _, hk⟩
      exact hall k hk

private lemma rowAct_aestronglyMeasurable {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) (ξ : L2H) :
    AEStronglyMeasurable (fun ω : Omega => rowFn A (ofOmega ω) ((ξ : Omega → Hilb) ω)) mu := by
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun N (ω : Omega) => rowPartFn A N (ofOmega ω) ((ξ : Omega → Hilb) ω)) (fun N => ?_)
    (Eventually.of_forall fun ω => tendsto_rowPartFn hd (ofOmega ω) ((ξ : Omega → Hilb) ω))
  refine Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ => ?_
  exact (ind_measurable (hA k)).aestronglyMeasurable.smul
    ((matUnit 0 k).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ξ))

private noncomputable def rowCLM {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) : L2H →L[ℂ] L2H :=
  mkPointwiseCLM (fun ω : Omega => rowFn A (ofOmega ω)) (fun ω => norm_rowFn_le A (ofOmega ω))
    (rowAct_aestronglyMeasurable hA hd)

private lemma colAct_aestronglyMeasurable {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) (ξ : L2H) :
    AEStronglyMeasurable
      (fun ω : Omega => star (rowFn A (ofOmega ω)) ((ξ : Omega → Hilb) ω)) mu := by
  classical
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun N (ω : Omega) =>
      ∑ k ∈ Finset.range N,
        (A k).indicator (fun _ : ℝ => (1 : ℂ)) (ofOmega ω) •
          matUnit k 0 ((ξ : Omega → Hilb) ω))
    (fun N => Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ =>
      (ind_measurable (hA k)).aestronglyMeasurable.smul
        ((matUnit k 0).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ξ)))
    (Eventually.of_forall fun ω => ?_)
  refine tendsto_atTop_of_eventually_const
    (i₀ := if h : ∃ k : ℕ, ofOmega ω ∈ A k then Classical.choose h + 1 else 0) fun N hN => ?_
  by_cases hex : ∃ k : ℕ, ofOmega ω ∈ A k
  · rw [dif_pos hex] at hN
    let k₀ := Classical.choose hex
    have hk₀ : ofOmega ω ∈ A k₀ := Classical.choose_spec hex
    have hk₀N : k₀ < N := Nat.lt_of_succ_le hN
    rw [rowFn_of_mem hd hk₀, star_matUnit, Finset.sum_eq_single k₀]
    · simp [Set.indicator_of_mem hk₀]
    · intro j _ hjne
      have hnot : ofOmega ω ∉ A j := fun hj => Set.disjoint_left.mp (hd hjne) hj hk₀
      simp [Set.indicator_of_notMem hnot]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk₀N) hnot
  · have hall : ∀ k, ofOmega ω ∉ A k := fun k hk => hex ⟨k, hk⟩
    rw [rowFn_of_notMem hall, star_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Set.indicator_of_notMem (hall j)]

private lemma rowCLM_coeFn {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) (ξ : L2H) :
    (rowCLM hA hd ξ : Omega → Hilb) =ᵐ[mu]
      fun ω => rowFn A (ofOmega ω) ((ξ : Omega → Hilb) ω) :=
  mkPointwiseCLM_coeFn _ _ _ ξ

private noncomputable def colCLM {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) : L2H →L[ℂ] L2H :=
  mkPointwiseCLM (fun ω : Omega => star (rowFn A (ofOmega ω)))
    (fun ω => by
      by_cases h : ∃ k : ℕ, ofOmega ω ∈ A k
      · rw [rowFn, dif_pos h, star_matUnit]
        exact norm_matUnit_le _ 0
      · rw [rowFn, dif_neg h, star_zero, norm_zero]
        exact zero_le_one)
    (colAct_aestronglyMeasurable hA hd)

private lemma colCLM_coeFn {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) (ξ : L2H) :
    (colCLM hA hd ξ : Omega → Hilb) =ᵐ[mu]
      fun ω => star (rowFn A (ofOmega ω)) ((ξ : Omega → Hilb) ω) :=
  mkPointwiseCLM_coeFn _ _ _ ξ

private lemma rowPart_coeFn {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k)) (N : ℕ) (ξ : L2H) :
    (((∑ k ∈ Finset.range N, indCLM (A k) (hA k) * fiberCLM (matUnit 0 k)) ξ : L2H) :
      Omega → Hilb) =ᵐ[mu] fun ω => rowPartFn A N (ofOmega ω) ((ξ : Omega → Hilb) ω) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    filter_upwards [Lp.coeFn_zero Hilb 2 mu] with ω hω
    change ((0 : L2H) : Omega → Hilb) ω = rowPartFn A 0 (ofOmega ω) ((ξ : Omega → Hilb) ω)
    rw [hω, Pi.zero_apply, rowPartFn, Finset.sum_range_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    let S : L2H →L[ℂ] L2H :=
      ∑ k ∈ Finset.range n, indCLM (A k) (hA k) * fiberCLM (matUnit 0 k)
    let G : L2H →L[ℂ] L2H := indCLM (A n) (hA n) * fiberCLM (matUnit 0 n)
    change ((S ξ + G ξ : L2H) : Omega → Hilb) =ᵐ[mu] _
    filter_upwards [Lp.coeFn_add (S ξ) (G ξ), ih,
      indCLM_coeFn (A n) (hA n) (fiberCLM (matUnit 0 n) ξ),
      fiberCLM_coeFn (matUnit 0 n) ξ] with ω ha h1 h2 h3
    change ((S ξ + G ξ : L2H) : Omega → Hilb) ω =
      ∑ k ∈ Finset.range (n + 1),
        (A k).indicator (fun _ : ℝ => (1 : ℂ)) (ofOmega ω) •
          matUnit 0 k ((ξ : Omega → Hilb) ω)
    rw [ha, Pi.add_apply, h1, Finset.sum_range_succ]
    have hG : (G ξ : Omega → Hilb) ω =
        (A n).indicator (fun _ : ℝ => (1 : ℂ)) (ofOmega ω) •
          matUnit 0 n ((ξ : Omega → Hilb) ω) := by
      change (indCLM (A n) (hA n) (fiberCLM (matUnit 0 n) ξ) : Omega → Hilb) ω = _
      rw [h2, h3]
    rw [hG, rowPartFn]

private lemma rowCLM_mem_TVNA {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) :
    rowCLM hA hd ∈ TVNA := by
  let F : ℕ → L2H →L[ℂ] L2H := fun N =>
    ∑ k ∈ Finset.range N, indCLM (A k) (hA k) * fiberCLM (matUnit 0 k)
  refine mem_TVNA_of_sot_tendsto (F := F)
    (fun N => sum_mem fun k _ => mul_mem (indElem (A k) (hA k)).2 (fiberElem (matUnit 0 k)).2)
    fun ξ => ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  let p2 : ℝ := (2 : ENNReal).toReal
  have hp2 : p2 = 2 := by norm_num [p2]
  let d : ℕ → Omega → ENNReal := fun N ω =>
    ‖((F N ξ : Omega → Hilb) - (rowCLM hA hd ξ : Omega → Hilb)) ω‖ₑ ^ p2
  let bound : Omega → ENNReal := fun ω => ‖(ξ : Omega → Hilb) ω‖ₑ ^ p2
  have h20 : (2 : ENNReal) ≠ 0 := by norm_num
  have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
  have hlin : Tendsto (fun N => ∫⁻ ω, d N ω ∂mu) atTop
      (nhds (∫⁻ _ : Omega, (0 : ENNReal) ∂mu)) := by
    refine tendsto_lintegral_of_dominated_convergence' bound ?_ ?_ ?_ ?_
    · intro N
      have hsm : AEStronglyMeasurable
          ((F N ξ : Omega → Hilb) - (rowCLM hA hd ξ : Omega → Hilb)) mu :=
        (Lp.aestronglyMeasurable (F N ξ)).sub (Lp.aestronglyMeasurable (rowCLM hA hd ξ))
      exact hsm.enorm.pow_const p2
    · intro N
      filter_upwards [rowPart_coeFn hA N ξ, rowCLM_coeFn hA hd ξ] with ω h1 h2
      refine ENNReal.rpow_le_rpow ?_ (by linarith)
      change ‖(F N ξ : Omega → Hilb) ω - (rowCLM hA hd ξ : Omega → Hilb) ω‖ₑ ≤
        ‖(ξ : Omega → Hilb) ω‖ₑ
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [h1, h2]
      exact norm_rowPartFn_sub_le hd N (ofOmega ω) ((ξ : Omega → Hilb) ω)
    · have hlt : eLpNorm (ξ : Omega → Hilb) 2 mu < ⊤ := Lp.eLpNorm_lt_top ξ
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h20 h2top] at hlt
      intro htop
      change ∫⁻ ω, ‖(ξ : Omega → Hilb) ω‖ₑ ^ p2 ∂mu = ⊤ at htop
      have htop' : (∫⁻ ω, ‖(ξ : Omega → Hilb) ω‖ₑ ^ p2 ∂mu) ^ (1 / p2) = ⊤ := by
        rw [htop, hp2]
        exact ENNReal.top_rpow_of_pos (by norm_num)
      exact ne_of_lt hlt htop'
    · have hall : ∀ᵐ ω : Omega ∂mu,
          (∀ N, (F N ξ : Omega → Hilb) ω = rowPartFn A N (ofOmega ω) ((ξ : Omega → Hilb) ω)) ∧
          (rowCLM hA hd ξ : Omega → Hilb) ω = rowFn A (ofOmega ω) ((ξ : Omega → Hilb) ω) :=
        (eventually_countable_forall.mpr fun N => rowPart_coeFn hA N ξ).and
          (rowCLM_coeFn hA hd ξ)
      filter_upwards [hall] with ω ⟨h1, h2⟩
      have h0 : (0 : ENNReal) = (0 : ENNReal) ^ p2 := by
        rw [hp2, ENNReal.zero_rpow_of_pos (by norm_num)]
      rw [h0]
      refine ((ENNReal.continuous_rpow_const (y := p2)).tendsto 0).comp ?_
      have hsub : Tendsto (fun N =>
          rowPartFn A N (ofOmega ω) ((ξ : Omega → Hilb) ω) -
            rowFn A (ofOmega ω) ((ξ : Omega → Hilb) ω)) atTop (nhds 0) := by
        have ht := (tendsto_rowPartFn hd (ofOmega ω) ((ξ : Omega → Hilb) ω)).sub_const
          (rowFn A (ofOmega ω) ((ξ : Omega → Hilb) ω))
        rwa [sub_self] at ht
      have hen : Tendsto (fun N =>
          ‖rowPartFn A N (ofOmega ω) ((ξ : Omega → Hilb) ω) -
            rowFn A (ofOmega ω) ((ξ : Omega → Hilb) ω)‖ₑ) atTop (nhds 0) := by
        have ht := (continuous_enorm.tendsto (0 : Hilb)).comp hsub
        rwa [enorm_zero] at ht
      refine hen.congr fun N => ?_
      change _ = ‖(F N ξ : Omega → Hilb) ω - (rowCLM hA hd ξ : Omega → Hilb) ω‖ₑ
      rw [h1 N, h2]
  rw [lintegral_zero] at hlin
  have heq : (fun N => eLpNorm ((F N ξ : Omega → Hilb) - (rowCLM hA hd ξ : Omega → Hilb)) 2 mu) =
      fun N => (∫⁻ ω, d N ω ∂mu) ^ (1 / p2) := by
    funext N
    exact eLpNorm_eq_lintegral_rpow_enorm_toReal h20 h2top
  rw [heq]
  have h0 : (0 : ENNReal) = (0 : ENNReal) ^ (1 / p2) := by
    rw [hp2, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [h0]
  exact ((ENNReal.continuous_rpow_const (y := 1 / p2)).tendsto 0).comp hlin

private noncomputable def rowElem {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) : TVNA :=
  ⟨rowCLM hA hd, rowCLM_mem_TVNA hA hd⟩

private lemma star_rowCLM {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) :
    star (rowCLM hA hd) = colCLM hA hd := by
  refine ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => ?_
  change @inner ℂ L2H _ η (ContinuousLinearMap.adjoint (rowCLM hA hd) ξ) =
    @inner ℂ L2H _ η (colCLM hA hd ξ)
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rowCLM_coeFn hA hd η, colCLM_coeFn hA hd ξ] with ω h1 h2
  rw [h1, h2]
  exact (ContinuousLinearMap.adjoint_inner_right (rowFn A (ofOmega ω))
    ((η : Omega → Hilb) ω) ((ξ : Omega → Hilb) ω)).symm

private lemma rowElem_mul_star {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k)))
    (hcov : mu (oSet (⋃ k, A k)ᶜ) = 0) :
    rowElem hA hd * star (rowElem hA hd) = fiberElem (matUnit 0 0) := by
  apply Subtype.ext
  refine ContinuousLinearMap.ext fun ξ => Lp.ext_iff.mpr ?_
  change ((rowCLM hA hd * star (rowCLM hA hd)) ξ : Omega → Hilb) =ᵐ[mu]
    (fiberCLM (matUnit 0 0) ξ : Omega → Hilb)
  rw [star_rowCLM hA hd]
  change (rowCLM hA hd (colCLM hA hd ξ) : Omega → Hilb) =ᵐ[mu]
    (fiberCLM (matUnit 0 0) ξ : Omega → Hilb)
  have hae : ∀ᵐ ω : Omega ∂mu, ofOmega ω ∈ ⋃ k, A k := by
    rw [ae_iff]
    exact hcov
  filter_upwards [rowCLM_coeFn hA hd (colCLM hA hd ξ), colCLM_coeFn hA hd ξ,
    fiberCLM_coeFn (matUnit 0 0) ξ, hae] with ω h1 h2 h3 hmem
  rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
  rw [h1, h2, h3, rowFn_of_mem hd hk, star_matUnit]
  have hmul : matUnit 0 k * matUnit k 0 = matUnit 0 0 := by rw [matUnit_mul, if_pos rfl]
  exact congrArg (fun S : Hilb →L[ℂ] Hilb => S ((ξ : Omega → Hilb) ω)) hmul

private lemma rowElem_mul_diag {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (fun j k => Disjoint (A j) (A k))) (k : ℕ) :
    rowElem hA hd * fiberElem (matUnit k k) =
      indElem (A k) (hA k) * fiberElem (matUnit 0 k) := by
  apply Subtype.ext
  refine ContinuousLinearMap.ext fun ξ => Lp.ext_iff.mpr ?_
  change (rowCLM hA hd (fiberCLM (matUnit k k) ξ) : Omega → Hilb) =ᵐ[mu]
    (indCLM (A k) (hA k) (fiberCLM (matUnit 0 k) ξ) : Omega → Hilb)
  filter_upwards [rowCLM_coeFn hA hd (fiberCLM (matUnit k k) ξ),
    fiberCLM_coeFn (matUnit k k) ξ,
    indCLM_coeFn (A k) (hA k) (fiberCLM (matUnit 0 k) ξ),
    fiberCLM_coeFn (matUnit 0 k) ξ] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  by_cases hωk : ofOmega ω ∈ A k
  · rw [rowFn_of_mem hd hωk, Set.indicator_of_mem hωk, one_smul]
    have hmul : matUnit 0 k * matUnit k k = matUnit 0 k := by rw [matUnit_mul, if_pos rfl]
    exact congrArg (fun S : Hilb →L[ℂ] Hilb => S ((ξ : Omega → Hilb) ω)) hmul
  · rw [Set.indicator_of_notMem hωk, zero_smul]
    by_cases hex : ∃ j : ℕ, ofOmega ω ∈ A j
    · rcases hex with ⟨j, hj⟩
      have hjne : j ≠ k := fun heq => hωk (heq ▸ hj)
      rw [rowFn_of_mem hd hj]
      have hmul : matUnit 0 j * matUnit k k = 0 := by rw [matUnit_mul, if_neg hjne]
      exact congrArg (fun S : Hilb →L[ℂ] Hilb => S ((ξ : Omega → Hilb) ω)) hmul
    · rw [rowFn_of_notMem fun j hj => hex ⟨j, hj⟩]
      rfl

/-! ### Extracting a fiber point fixing all matrix units `E_{i, j}` -/

private noncomputable def vecFunc (p q : ℕ) : fullVNA.toStarSubalgebra →L[ℂ] ℂ :=
  (innerSL ℂ (basisVec p)).comp
    ((ContinuousLinearMap.apply ℂ Hilb (basisVec q)).comp
      fullVNA.toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL)

private lemma vecFunc_apply (p q : ℕ) (a : fullVNA.toStarSubalgebra) :
    vecFunc p q a = @inner ℂ Hilb _ (basisVec p) ((a : Hilb →L[ℂ] Hilb) (basisVec q)) := rfl

private lemma vecFunc_isInPredual (p q : ℕ) : IsInPredual fullVNA (vecFunc p q) := by
  refine ⟨fun n => if n = 0 then basisVec q else 0,
    fun n => if n = 0 then basisVec p else 0, ?_, ?_, fun a => ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hne : n ≠ 0 := Finset.notMem_singleton.mp hn
    simp [hne]
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hne : n ≠ 0 := Finset.notMem_singleton.mp hn
    simp [hne]
  · refine hasSum_single 0 fun n hne => ?_
    simp [hne]

private lemma ae_nonpos_of_setIntegral_zero {g : Omega → ℝ}
    (hgm : Measurable g) (hgi : Integrable g mu)
    (hint : ∀ E : Set Omega, MeasurableSet E → ∫ ω in E, g ω ∂mu = 0) :
    ∀ᵐ ω ∂mu, g ω ≤ 0 := by
  let Ep : Set Omega := {ω | 0 < g ω}
  have hEp : MeasurableSet Ep := measurableSet_lt measurable_const hgm
  have hnn : 0 ≤ᵐ[mu.restrict Ep] g :=
    (ae_restrict_mem hEp).mono fun _ hω => le_of_lt hω
  have hzero : g =ᵐ[mu.restrict Ep] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hgi.integrableOn).mp (hint Ep hEp)
  have hnull : mu Ep = 0 := by
    have hfalse : ∀ᵐ ω ∂mu.restrict Ep, False := by
      filter_upwards [hzero, ae_restrict_mem hEp] with ω h0 hpos
      exact ne_of_gt hpos h0
    have h1 : (mu.restrict Ep) Set.univ = 0 := by
      rw [← Set.compl_empty]
      exact ae_iff.mp hfalse
    rwa [Measure.restrict_apply_univ] at h1
  rw [ae_iff]
  simpa only [not_le] using hnull

private lemma ae_eq_zero_of_setIntegral_zero {g : Omega → ℂ}
    (hgm : Measurable g) (hgi : Integrable g mu)
    (hint : ∀ E : Set Omega, MeasurableSet E → ∫ ω in E, g ω ∂mu = 0) :
    g =ᵐ[mu] 0 := by
  have hre_int : ∀ E : Set Omega, MeasurableSet E → ∫ ω in E, (g ω).re ∂mu = 0 := fun E hE => by
    have hc : (∫ ω in E, g ω ∂mu).re = 0 := by rw [hint E hE, Complex.zero_re]
    exact (integral_re hgi.integrableOn).trans hc
  have him_int : ∀ E : Set Omega, MeasurableSet E → ∫ ω in E, (g ω).im ∂mu = 0 := fun E hE => by
    have hc : (∫ ω in E, g ω ∂mu).im = 0 := by rw [hint E hE, Complex.zero_im]
    exact (integral_im hgi.integrableOn).trans hc
  have hrm : Measurable (fun ω => (g ω).re) := Complex.measurable_re.comp hgm
  have him : Measurable (fun ω => (g ω).im) := Complex.measurable_im.comp hgm
  have hre_le := ae_nonpos_of_setIntegral_zero hrm hgi.re hre_int
  have hre_ge := ae_nonpos_of_setIntegral_zero (g := fun ω => -(g ω).re) hrm.neg hgi.re.neg
    fun E hE => by rw [integral_neg, hre_int E hE, neg_zero]
  have him_le := ae_nonpos_of_setIntegral_zero him hgi.im him_int
  have him_ge := ae_nonpos_of_setIntegral_zero (g := fun ω => -(g ω).im) him.neg hgi.im.neg
    fun E hE => by rw [integral_neg, him_int E hE, neg_zero]
  filter_upwards [hre_le, hre_ge, him_le, him_ge] with ω h1 h2 h3 h4
  exact Complex.ext (le_antisymm h1 (neg_nonpos.mp h2)) (le_antisymm h3 (neg_nonpos.mp h4))

private lemma norm_vecFunc_apply_le (p q : ℕ) (a : fullVNA.toStarSubalgebra) :
    ‖vecFunc p q a‖ ≤ ‖a‖ := by
  calc
    ‖@inner ℂ Hilb _ (basisVec p) ((a : Hilb →L[ℂ] Hilb) (basisVec q))‖
        ≤ ‖basisVec p‖ * ‖(a : Hilb →L[ℂ] Hilb) (basisVec q)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖(a : Hilb →L[ℂ] Hilb)‖ * ‖basisVec q‖) := by
      rw [norm_basisVec]
      exact mul_le_mul_of_nonneg_left ((a : Hilb →L[ℂ] Hilb).le_opNorm _) zero_le_one
    _ = ‖a‖ := by
      rw [norm_basisVec, mul_one, one_mul]
      rfl

private lemma ae_fiber_eq (f : WeakStarLinfty mu fullVNA) (a : Hilb →L[ℂ] Hilb)
    (hrep : Represents mu fullVNA f (fiberElem a)) (p q : ℕ) :
    ∀ᵐ ω : Omega ∂mu,
      @inner ℂ Hilb _ (basisVec p)
        (((f.1 ω : fullVNA.toStarSubalgebra) : Hilb →L[ℂ] Hilb) (basisVec q)) =
        @inner ℂ Hilb _ (basisVec p) (a (basisVec q)) := by
  have hprob : IsProbabilityMeasure mu := mu_isProbability
  let c₀ : ℂ := @inner ℂ Hilb _ (basisVec p) (a (basisVec q))
  let g : Omega → ℂ := fun ω => vecFunc p q (f.1 ω) - c₀
  have hfm : Measurable (fun ω : Omega => vecFunc p q (f.1 ω)) :=
    f.2.2 (vecFunc p q) (vecFunc_isInPredual p q)
  have hgm : Measurable g := hfm.sub measurable_const
  let B : ENNReal := essSup (fun ω : Omega => (‖f.1 ω‖₊ : ENNReal)) mu
  have hB : B ≠ ⊤ := ne_of_lt f.2.1
  have hle : ∀ᵐ ω : Omega ∂mu, ‖f.1 ω‖ ≤ B.toReal := by
    filter_upwards [ae_le_essSup (f := fun ω : Omega => (‖f.1 ω‖₊ : ENNReal)) (μ := mu)] with ω hω
    simpa only [ENNReal.coe_toReal, coe_nnnorm] using ENNReal.toReal_mono hB hω
  have hfi : Integrable (fun ω : Omega => vecFunc p q (f.1 ω)) mu := by
    refine Integrable.of_bound hfm.aestronglyMeasurable B.toReal ?_
    filter_upwards [hle] with ω hω
    exact le_trans (norm_vecFunc_apply_le p q (f.1 ω)) hω
  have hci : Integrable (fun _ : Omega => c₀) mu := integrable_const c₀
  have hgi : Integrable g mu := hfi.sub hci
  have hzero : g =ᵐ[mu] 0 := by
    refine ae_eq_zero_of_setIntegral_zero hgm hgi fun E hE => ?_
    let ξ : L2H := indicatorConstLp 2 hE (measure_ne_top mu E) (basisVec q)
    let η : L2H := indicatorConstLp 2 hE (measure_ne_top mu E) (basisVec p)
    have hξ : (ξ : Omega → Hilb) =ᵐ[mu] E.indicator (fun _ => basisVec q) :=
      indicatorConstLp_coeFn
    have hη : (η : Omega → Hilb) =ᵐ[mu] E.indicator (fun _ => basisVec p) :=
      indicatorConstLp_coeFn
    have heq := hrep ξ η
    rw [L2.inner_def] at heq
    have hlhs : ∫ ω, @inner ℂ Hilb _ ((η : Omega → Hilb) ω)
          (((fiberElem a : L2H →L[ℂ] L2H) ξ : Omega → Hilb) ω) ∂mu =
        ∫ _ in E, c₀ ∂mu := by
      rw [← integral_indicator hE]
      refine integral_congr_ae ?_
      filter_upwards [hη, fiberCLM_coeFn a ξ, hξ] with ω hηω haω hξω
      change @inner ℂ Hilb _ ((η : Omega → Hilb) ω) ((fiberCLM a ξ : Omega → Hilb) ω) =
        E.indicator (fun _ => c₀) ω
      rw [hηω, haω, hξω]
      by_cases hω : ω ∈ E
      · simp [Set.indicator_of_mem hω, c₀]
      · simp [Set.indicator_of_notMem hω]
    have hrhs : ∫ ω, @inner ℂ Hilb _ ((η : Omega → Hilb) ω)
          (((f.1 ω : fullVNA.toStarSubalgebra) : Hilb →L[ℂ] Hilb) ((ξ : Omega → Hilb) ω)) ∂mu =
        ∫ ω in E, vecFunc p q (f.1 ω) ∂mu := by
      rw [← integral_indicator hE]
      refine integral_congr_ae ?_
      filter_upwards [hη, hξ] with ω hηω hξω
      rw [hηω, hξω]
      by_cases hω : ω ∈ E
      · simp [Set.indicator_of_mem hω, vecFunc_apply]
      · simp [Set.indicator_of_notMem hω]
    rw [hlhs, hrhs] at heq
    change ∫ ω in E, (vecFunc p q (f.1 ω) - c₀) ∂mu = 0
    rw [integral_sub hfi.integrableOn hci.integrableOn, heq, sub_self]
  filter_upwards [hzero] with ω hω
  exact sub_eq_zero.mp hω

/-! ### Dyadic bisection for a finitely additive `{0, 1}`-valued character ignoring null sets -/

private noncomputable def bisect (χ : Set ℝ → ℂ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let p := bisect χ k
    let m := (p.1 + p.2) / 2
    open Classical in
    if χ (Set.Icc p.1 m) = 1 then (p.1, m) else (m, p.2)

private lemma bisect_spec {χ : Set ℝ → ℂ}
    (h01 : ∀ E, MeasurableSet E → χ E = 0 ∨ χ E = 1)
    (hadd : ∀ E₁ E₂, MeasurableSet E₁ → MeasurableSet E₂ → Disjoint E₁ E₂ →
      χ (E₁ ∪ E₂) = χ E₁ + χ E₂)
    (hnull : ∀ E, MeasurableSet E → mu (oSet E) = 0 → χ E = 0)
    (hI01 : χ I01 = 1) (k : ℕ) :
    0 ≤ (bisect χ k).1 ∧
      (bisect χ k).2 ≤ 1 ∧
      (bisect χ k).2 - (bisect χ k).1 = (1 / 2 : ℝ) ^ k ∧
      χ (Set.Icc (bisect χ k).1 (bisect χ k).2) = 1 := by
  induction k with
  | zero =>
    refine ⟨le_rfl, le_rfl, by norm_num [bisect], ?_⟩
    simpa [bisect, I01] using hI01
  | succ n ih =>
    rcases ih with ⟨ha, hb, hlen, hχ⟩
    let a : ℝ := (bisect χ n).1
    let b : ℝ := (bisect χ n).2
    have ha' : 0 ≤ a := ha
    have hb' : b ≤ 1 := hb
    have hlen' : b - a = (1 / 2 : ℝ) ^ n := hlen
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    have hab : a ≤ b := by linarith
    have ham : a ≤ (a + b) / 2 := by linarith
    have hmb : (a + b) / 2 ≤ b := by linarith
    by_cases hm : χ (Set.Icc a ((a + b) / 2)) = 1
    · have hstep : bisect χ (n + 1) = (a, (a + b) / 2) := by
        change (if χ (Set.Icc a ((a + b) / 2)) = 1 then (a, (a + b) / 2)
          else ((a + b) / 2, b)) = _
        rw [if_pos hm]
      rw [hstep]
      refine ⟨ha', le_trans hmb hb', ?_, hm⟩
      calc
        (a + b) / 2 - a = (b - a) / 2 := by ring
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [hlen', pow_succ]; ring
    · have hstep : bisect χ (n + 1) = ((a + b) / 2, b) := by
        change (if χ (Set.Icc a ((a + b) / 2)) = 1 then (a, (a + b) / 2)
          else ((a + b) / 2, b)) = _
        rw [if_neg hm]
      rw [hstep]
      let m : ℝ := (a + b) / 2
      have hm0 : χ (Set.Icc a m) = 0 := (h01 _ measurableSet_Icc).resolve_right hm
      have hsplit : Set.Icc a b = Set.Icc a m ∪ Set.Ioc m b :=
        (Set.Icc_union_Ioc_eq_Icc ham hmb).symm
      have hd1 : Disjoint (Set.Icc a m) (Set.Ioc m b) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx1.2 hx2.1
      have hIoc : χ (Set.Ioc m b) = 1 := by
        have hu := hadd _ _ measurableSet_Icc measurableSet_Ioc hd1
        rw [← hsplit, hχ, hm0, zero_add] at hu
        exact hu.symm
      have hsplit2 : Set.Icc m b = {m} ∪ Set.Ioc m b := by
        ext x
        simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ => (lt_or_eq_of_le h1).elim (fun hlt => Or.inr ⟨hlt, h2⟩)
            (fun heq => Or.inl heq.symm),
          fun h => h.elim (fun heq => ⟨le_of_eq heq.symm, heq.symm ▸ hmb⟩)
            fun ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩⟩
      have hd2 : Disjoint ({m} : Set ℝ) (Set.Ioc m b) :=
        Set.disjoint_singleton_left.mpr fun hx => lt_irrefl m hx.1
      have hmb1 : χ (Set.Icc m b) = 1 := by
        rw [hsplit2, hadd _ _ (measurableSet_singleton m) measurableSet_Ioc hd2,
          hnull _ (measurableSet_singleton m) (mu_oSet_singleton m), hIoc, zero_add]
      refine ⟨le_trans ha' ham, hb', ?_, hmb1⟩
      calc
        b - (a + b) / 2 = (b - a) / 2 := by ring
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [hlen', pow_succ]; ring

private lemma bisect_nested (χ : Set ℝ → ℂ) (k : ℕ)
    (hab : (bisect χ k).1 ≤ (bisect χ k).2) :
    Set.Icc (bisect χ (k + 1)).1 (bisect χ (k + 1)).2 ⊆
      Set.Icc (bisect χ k).1 (bisect χ k).2 := by
  let a : ℝ := (bisect χ k).1
  let b : ℝ := (bisect χ k).2
  have hab' : a ≤ b := hab
  by_cases hm : χ (Set.Icc a ((a + b) / 2)) = 1
  · have hstep : bisect χ (k + 1) = (a, (a + b) / 2) := by
      change (if χ (Set.Icc a ((a + b) / 2)) = 1 then (a, (a + b) / 2)
        else ((a + b) / 2, b)) = _
      rw [if_pos hm]
    rw [hstep]
    exact Set.Icc_subset_Icc le_rfl (by linarith)
  · have hstep : bisect χ (k + 1) = ((a + b) / 2, b) := by
      change (if χ (Set.Icc a ((a + b) / 2)) = 1 then (a, (a + b) / 2)
        else ((a + b) / 2, b)) = _
      rw [if_neg hm]
    rw [hstep]
    exact Set.Icc_subset_Icc (by linarith) le_rfl

/-! ### Main disproof -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450790.main) := by
  intro hmain
  have hprob : IsProbabilityMeasure mu := mu_isProbability
  have hcomp : mu.IsComplete := mu_isComplete
  rcases @hmain Omega _ mu hprob hcomp Hilb _ _ _ fullVNA with
    ⟨ρ, hrep, hlin, hmul, hone, hstar⟩
  have hae_all : ∀ᵐ ω : Omega ∂mu, ∀ i j p q : ℕ,
      @inner ℂ Hilb _ (basisVec p)
        ((((ρ (fiberElem (matUnit i j))).1 ω : fullVNA.toStarSubalgebra) : Hilb →L[ℂ] Hilb)
          (basisVec q)) =
        @inner ℂ Hilb _ (basisVec p) (matUnit i j (basisVec q)) :=
    eventually_countable_forall.mpr fun i =>
      eventually_countable_forall.mpr fun j =>
        eventually_countable_forall.mpr fun p =>
          eventually_countable_forall.mpr fun q =>
            ae_fiber_eq (ρ (fiberElem (matUnit i j))) (matUnit i j)
              (hrep (fiberElem (matUnit i j))) p q
  rcases hae_all.exists with ⟨ω₀, hω₀⟩
  let π : TVNA → Hilb →L[ℂ] Hilb :=
    fun x => (((ρ x).1 ω₀ : fullVNA.toStarSubalgebra) : Hilb →L[ℂ] Hilb)
  have hπ_add : ∀ x y : TVNA, π (x + y) = π x + π y := fun x y => by
    have h := hlin x y 1 ω₀
    rw [one_smul, one_smul] at h
    exact congrArg (fun z : fullVNA.toStarSubalgebra => (z : Hilb →L[ℂ] Hilb)) h
  have hπ_zero : π 0 = 0 := by
    have h := hπ_add 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hπ_mul : ∀ x y : TVNA, π (x * y) = π x * π y := fun x y =>
    congrArg (fun z : fullVNA.toStarSubalgebra => (z : Hilb →L[ℂ] Hilb)) (hmul x y ω₀)
  have hπ_one : π 1 = 1 :=
    congrArg (fun z : fullVNA.toStarSubalgebra => (z : Hilb →L[ℂ] Hilb)) (hone ω₀)
  have hπ_star : ∀ x : TVNA, π (star x) = star (π x) := fun x =>
    congrArg (fun z : fullVNA.toStarSubalgebra => (z : Hilb →L[ℂ] Hilb)) (hstar x ω₀)
  have hπ_mat : ∀ i j : ℕ, π (fiberElem (matUnit i j)) = matUnit i j := fun i j =>
    clm_eq_of_matrix fun p q => hω₀ i j p q
  have scalar_ext : ∀ c d : ℂ,
      c • (1 : Hilb →L[ℂ] Hilb) = d • (1 : Hilb →L[ℂ] Hilb) → c = d := fun c d h => by
    have hv := congrArg
      (fun S : Hilb →L[ℂ] Hilb => @inner ℂ Hilb _ (basisVec 0) (S (basisVec 0))) h
    change @inner ℂ Hilb _ (basisVec 0) (c • basisVec 0) =
      @inner ℂ Hilb _ (basisVec 0) (d • basisVec 0) at hv
    rw [inner_smul_right, inner_smul_right, inner_basisVec_zero, mul_one, mul_one] at hv
    exact hv
  let χ : Set ℝ → ℂ := fun E =>
    open Classical in
    if hE : MeasurableSet E then
      @inner ℂ Hilb _ (basisVec 0) (π (indElem E hE) (basisVec 0))
    else 0
  have hπ_ind : ∀ (E : Set ℝ) (hE : MeasurableSet E),
      π (indElem E hE) = χ E • (1 : Hilb →L[ℂ] Hilb) := fun E hE => by
    have hχE : χ E = @inner ℂ Hilb _ (basisVec 0) (π (indElem E hE) (basisVec 0)) :=
      dif_pos hE
    rw [hχE]
    refine eq_smul_one_of_comm_matUnit fun j => ?_
    rw [← hπ_mat j 0, ← hπ_mul, ← hπ_mul, indElem_comm_fiber]
  have hχ_01 : ∀ E : Set ℝ, MeasurableSet E → χ E = 0 ∨ χ E = 1 := fun E hE => by
    have hidem : π (indElem E hE) * π (indElem E hE) = π (indElem E hE) := by
      rw [← hπ_mul, indElem_mul_self]
    rw [hπ_ind E hE, smul_mul_smul_comm, mul_one] at hidem
    have hsq : χ E * χ E = χ E := scalar_ext _ _ hidem
    have hfac : χ E * (χ E - 1) = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp
  have hχ_add : ∀ E₁ E₂ : Set ℝ, MeasurableSet E₁ → MeasurableSet E₂ → Disjoint E₁ E₂ →
      χ (E₁ ∪ E₂) = χ E₁ + χ E₂ := fun E₁ E₂ h₁ h₂ hd => by
    have hu : π (indElem (E₁ ∪ E₂) (h₁.union h₂)) = π (indElem E₁ h₁) + π (indElem E₂ h₂) := by
      rw [indElem_union h₁ h₂ hd, hπ_add]
    rw [hπ_ind _ (h₁.union h₂), hπ_ind _ h₁, hπ_ind _ h₂, ← add_smul] at hu
    exact scalar_ext _ _ hu
  have hχ_null : ∀ E : Set ℝ, MeasurableSet E → mu (oSet E) = 0 → χ E = 0 :=
    fun E hE h0 => by
      have hz : π (indElem E hE) = (0 : ℂ) • (1 : Hilb →L[ℂ] Hilb) := by
        rw [indElem_of_null hE h0, hπ_zero, zero_smul]
      rw [hπ_ind E hE] at hz
      exact scalar_ext _ _ hz
  have hχ_univ : χ Set.univ = 1 := by
    have hu : π (indElem Set.univ MeasurableSet.univ) = (1 : ℂ) • (1 : Hilb →L[ℂ] Hilb) := by
      rw [indElem_univ, hπ_one, one_smul]
    rw [hπ_ind Set.univ MeasurableSet.univ] at hu
    exact scalar_ext _ _ hu
  have hχ_I01 : χ I01 = 1 := by
    have hu := hχ_add I01 I01ᶜ measurableSet_Icc measurableSet_Icc.compl disjoint_compl_right
    rw [Set.union_compl_self, hχ_univ, hχ_null I01ᶜ measurableSet_Icc.compl mu_oSet_compl_I01,
      add_zero] at hu
    exact hu.symm
  have hspec := bisect_spec hχ_01 hχ_add hχ_null hχ_I01
  let J : ℕ → Set ℝ := fun k => Set.Icc (bisect χ k).1 (bisect χ k).2
  have hJ_anti : Antitone J := antitone_nat_of_succ_le fun k => by
    have hlen := (hspec k).2.2.1
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    exact bisect_nested χ k (by linarith)
  let A : ℕ → Set ℝ := fun k => J k \ J (k + 1)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ => measurableSet_Icc.diff measurableSet_Icc
  have hA_disj : Pairwise (fun j k => Disjoint (A j) (A k)) := by
    have hsub : ∀ {j k : ℕ}, j < k → Disjoint (A j) (A k) := fun hjk =>
      Set.disjoint_left.mpr fun _ hx1 hx2 => hx1.2 (hJ_anti (Nat.succ_le_of_lt hjk) hx2.1)
    intro j k hne
    exact (lt_or_gt_of_ne hne).elim (fun hlt => hsub hlt) fun hgt => (hsub hgt).symm
  have hχ_A : ∀ k : ℕ, χ (A k) = 0 := fun k => by
    have hd : Disjoint (A k) (J (k + 1)) := disjoint_sdiff_self_left
    have hun : A k ∪ J (k + 1) = J k := Set.sdiff_union_of_subset (hJ_anti (Nat.le_succ k))
    have hu := hχ_add (A k) (J (k + 1)) (hA_meas k) measurableSet_Icc hd
    rw [hun, (hspec k).2.2.2, (hspec (k + 1)).2.2.2] at hu
    linear_combination -hu
  have hmu_inter : mu (oSet (⋂ k, J k)) = 0 := by
    have hle : ∀ k : ℕ, mu (oSet (⋂ n, J n)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k => by
      rcases hspec k with ⟨ha, hb, hlen, _⟩
      calc
        mu (oSet (⋂ n, J n)) ≤ mu (oSet (J k)) := measure_mono (Set.iInter_subset J k)
        _ = ENNReal.ofReal ((bisect χ k).2 - (bisect χ k).1) := mu_oSet_Icc ha hb
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by rw [hlen]
    have htend : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Eventually.of_forall hle))
  have hcov : mu (oSet (⋃ k, A k)ᶜ) = 0 := by
    refine measure_mono_null (t := oSet I01ᶜ ∪ oSet (⋂ k, J k)) (fun ω hω => ?_)
      (measure_union_null mu_oSet_compl_I01 hmu_inter)
    have hω' : ofOmega ω ∉ ⋃ k, A k := hω
    by_cases h0 : ofOmega ω ∈ I01
    · refine Or.inr (Set.mem_iInter.mpr fun k => ?_)
      induction k with
      | zero => exact h0
      | succ n ih =>
        by_contra hnot
        exact hω' (Set.mem_iUnion.mpr ⟨n, ih, hnot⟩)
    · exact Or.inl h0
  let r : TVNA := rowElem hA_meas hA_disj
  have hr_zero : π r = 0 := by
    refine clm_eq_of_forall_basisVec fun k => ?_
    have hdiag : π r * matUnit k k = 0 := by
      calc
        π r * matUnit k k = π (r * fiberElem (matUnit k k)) := by rw [hπ_mul, hπ_mat]
        _ = π (indElem (A k) (hA_meas k) * fiberElem (matUnit 0 k)) := by
          rw [rowElem_mul_diag]
        _ = (χ (A k) • (1 : Hilb →L[ℂ] Hilb)) * matUnit 0 k := by
          rw [hπ_mul, hπ_ind, hπ_mat]
        _ = 0 := by rw [hχ_A k, zero_smul, zero_mul]
    have hkk : matUnit k k (basisVec k) = basisVec k := by rw [matUnit_basisVec, if_pos rfl]
    have happ := congrArg (fun S : Hilb →L[ℂ] Hilb => S (basisVec k)) hdiag
    change π r (matUnit k k (basisVec k)) = 0 at happ
    rwa [hkk] at happ
  have he00 : matUnit 0 0 = 0 := by
    calc
      matUnit 0 0 = π (fiberElem (matUnit 0 0)) := (hπ_mat 0 0).symm
      _ = π (r * star r) := by rw [rowElem_mul_star hA_meas hA_disj hcov]
      _ = π r * star (π r) := by rw [hπ_mul, hπ_star]
      _ = 0 := by rw [hr_zero, zero_mul]
  have hb0 : basisVec 0 = 0 := by
    have h00 : matUnit 0 0 (basisVec 0) = basisVec 0 := by rw [matUnit_basisVec, if_pos rfl]
    have happ := congrArg (fun S : Hilb →L[ℂ] Hilb => S (basisVec 0)) he00
    change matUnit 0 0 (basisVec 0) = 0 at happ
    rwa [h00] at happ
  have h10 : (1 : ℝ) = 0 := by
    rw [← norm_basisVec 0, hb0, norm_zero]
  norm_num at h10
