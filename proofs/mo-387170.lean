import OMAStatements.S_mo_387170

/-!
# Proof of `OMA.S_mo_387170.main`

We derive `B * E S = E S * B` directly from the spectral resolution axioms:
1. Using complex polarization on `A.domain`, `A` preserves and commutes with every spectral
   projection `E S`, and on each bounded interval `Icc a b`, `A - c • I` has operator norm
   bounded by `(b - a) / 2` on `ran (E (Icc a b))`.
2. Since `A.domain` is dense (`E (Icc (-N) N) x → x`) and `A` is self-adjoint, `A` is closed.
   Riemann sums over uniform partitions of `[-N, N]` approximate the resolvent `(A - z I)⁻¹`
   for `z.im ≠ 0`, yielding `B (A - z I)⁻¹ = (A - z I)⁻¹ B` and the integral representation of
   `⟪u, (A - z I)⁻¹ y⟫_ℂ` in terms of the polarized scalar spectral measures.
3. Taking differences at `s ± iε` gives equality of the Poisson integrals of the polarized real
   measures, and Stieltjes-Poisson inversion (`arctan` limits + `Measure.ext_of_Ico`) forces
   the polarized spectral measures to agree, hence `B * E S = E S * B`.
-/

open OMA.S_mo_387170
open scoped InnerProductSpace MeasureTheory

section SpectralMeasureProps

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Set ℝ → (H →L[ℂ] H)} (hM : IsSpectralMeasure E)

include hM in
private lemma E_idem (S : Set ℝ) (hS : MeasurableSet S) (x : H) : E S (E S x) = E S x := by
  have hidem := congrArg (· x) (hM.proj S hS).isIdempotentElem
  simpa [ContinuousLinearMap.mul_def] using hidem

include hM in
private lemma E_adjoint (S : Set ℝ) (hS : MeasurableSet S) : (E S).adjoint = E S :=
  (hM.proj S hS).isSelfAdjoint

include hM in
private lemma E_inner_left (S : Set ℝ) (hS : MeasurableSet S) (x y : H) :
    ⟪E S x, y⟫_ℂ = ⟪x, E S y⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right (E S) x y
  rw [E_adjoint hM S hS] at h
  exact h.symm

include hM in
private lemma E_mul_apply (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T) (x : H) :
    E S (E T x) = E (S ∩ T) x := by
  have h := congrArg (· x) (hM.inter S T hS hT)
  simpa [ContinuousLinearMap.mul_def] using h.symm

include hM in
private lemma E_disjoint_inner (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hd : Disjoint S T) (x y : H) : ⟪E S x, E T y⟫_ℂ = 0 := by
  rw [E_inner_left hM S hS, E_mul_apply hM S T hS hT, hd.inter_eq, hM.empty]
  simp

include hM in
private lemma E_add (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hd : Disjoint S T) (x : H) : E (S ∪ T) x = E S x + E T x := by
  let f : ℕ → Set ℝ := fun n => if n = 0 then S else if n = 1 then T else ∅
  have hf : ∀ n, MeasurableSet (f n) := by
    intro n
    rcases n with _ | _ | _ <;> simp [f, hS, hT]
  have hdisj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    change Disjoint (f i) (f j)
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact (hij rfl).elim
    · exact hd
    · simp [f]
    · exact hd.symm
    · exact (hij rfl).elim
    · simp [f]
    · simp [f]
    · simp [f]
    · simp [f]
  have hunion : (⋃ n, f n) = S ∪ T := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      rcases n with _ | _ | _
      · exact Or.inl hn
      · exact Or.inr hn
      · simp [f] at hn
    · rintro (ht | ht)
      · exact ⟨0, ht⟩
      · exact ⟨1, ht⟩
  have hsum := hM.countAdd f hf hdisj x
  rw [hunion] at hsum
  have hfin : ∀ n ∉ ({0, 1} : Finset ℕ), E (f n) x = 0 := by
    intro n hn
    rcases n with _ | _ | n
    · simp at hn
    · simp at hn
    · simp [f, hM.empty]
  have hsum2 : HasSum (fun n => E (f n) x) (E S x + E T x) := by
    have h01 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hfin
    simpa [f] using h01
  exact hsum.unique hsum2

include hM in
private lemma E_finset_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (S : ι → Set ℝ)
    (hS : ∀ i ∈ s, MeasurableSet (S i)) (hdis : (s : Set ι).PairwiseDisjoint S) (x : H) :
    E (⋃ i ∈ s, S i) x = ∑ i ∈ s, E (S i) x := by
  induction s using Finset.induction_on with
  | empty => simp [hM.empty]
  | @insert a s ha ih =>
    have hS_a : MeasurableSet (S a) := hS a (Finset.mem_insert_self a s)
    have hS_s : ∀ i ∈ s, MeasurableSet (S i) := fun i hi =>
      hS i (Finset.mem_insert_of_mem hi)
    have hdis_s : (s : Set ι).PairwiseDisjoint S :=
      hdis.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdis_as : Disjoint (S a) (⋃ i ∈ s, S i) := by
      refine Set.disjoint_iUnion₂_right.mpr fun i hi => ?_
      exact hdis (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
    have hmeas_s : MeasurableSet (⋃ i ∈ s, S i) :=
      Finset.measurableSet_biUnion s hS_s
    have hun : (⋃ i ∈ insert a s, S i) = S a ∪ ⋃ i ∈ s, S i := by
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    rw [hun, E_add hM (S a) (⋃ i ∈ s, S i) hS_a hmeas_s hdis_as x,
      ih hS_s hdis_s, Finset.sum_insert ha]

include hM in
private lemma E_compl (S : Set ℝ) (hS : MeasurableSet S) (x : H) : E S x + E Sᶜ x = x := by
  rw [← E_add hM S Sᶜ hS hS.compl disjoint_compl_right x, Set.union_compl_self, hM.univ]
  rfl

include hM in
private lemma E_norm_sq_add_compl (S : Set ℝ) (hS : MeasurableSet S) (x : H) :
    ‖E S x‖ ^ 2 + ‖E Sᶜ x‖ ^ 2 = ‖x‖ ^ 2 := by
  have horth : ⟪E S x, E Sᶜ x⟫_ℂ = 0 :=
    E_disjoint_inner hM S Sᶜ hS hS.compl disjoint_compl_right x x
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (E S x) (E Sᶜ x) horth
  rw [E_compl hM S hS x] at h
  linarith

include hM in
private lemma E_norm_le (S : Set ℝ) (hS : MeasurableSet S) (x : H) : ‖E S x‖ ≤ ‖x‖ := by
  have hsq : ‖E S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := E_norm_sq_add_compl hM S hS x
    linarith [sq_nonneg ‖E Sᶜ x‖]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

private lemma spectralMeasure_apply (S : Set ℝ) (hS : MeasurableSet S) (x : H) :
    spectralMeasure hM x S = ENNReal.ofReal (‖E S x‖ ^ 2) :=
  MeasureTheory.Measure.ofMeasurable_apply S hS

private instance spectralMeasure_isFiniteMeasure (x : H) :
    MeasureTheory.IsFiniteMeasure (spectralMeasure hM x) := by
  refine ⟨?_⟩
  rw [spectralMeasure_apply hM Set.univ MeasurableSet.univ x]
  exact ENNReal.ofReal_lt_top

private lemma spectralMeasure_real (S : Set ℝ) (hS : MeasurableSet S) (x : H) :
    (spectralMeasure hM x).real S = ‖E S x‖ ^ 2 := by
  rw [MeasureTheory.Measure.real_def, spectralMeasure_apply hM S hS x,
    ENNReal.toReal_ofReal (sq_nonneg _)]

private lemma spectralMeasure_real_univ (x : H) :
    (spectralMeasure hM x).real Set.univ = ‖x‖ ^ 2 := by
  rw [spectralMeasure_real hM Set.univ MeasurableSet.univ x, hM.univ]
  simp

private lemma spectralMeasure_E_eq_restrict (T : Set ℝ) (hT : MeasurableSet T) (x : H) :
    spectralMeasure hM (E T x) = (spectralMeasure hM x).restrict T := by
  refine MeasureTheory.Measure.ext fun S hS => ?_
  rw [spectralMeasure_apply hM S hS (E T x), MeasureTheory.Measure.restrict_apply hS,
    spectralMeasure_apply hM (S ∩ T) (hS.inter hT) x, E_mul_apply hM S T hS hT x]

include hM in
private lemma inner_E_eq_polar (u w : H) (S : Set ℝ) (hS : MeasurableSet S) :
    4 * ⟪u, E S w⟫_ℂ =
      ((spectralMeasure hM (u + w)).real S : ℂ) -
      ((spectralMeasure hM (u - w)).real S : ℂ) -
      Complex.I * ((spectralMeasure hM (u + Complex.I • w)).real S : ℂ) +
      Complex.I * ((spectralMeasure hM (u - Complex.I • w)).real S : ℂ) := by
  rw [spectralMeasure_real hM S hS, spectralMeasure_real hM S hS,
    spectralMeasure_real hM S hS, spectralMeasure_real hM S hS]
  have hsq : ∀ z : H, ((‖z‖ ^ 2 : ℝ) : ℂ) = ⟪z, z⟫_ℂ := fun z => by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
  rw [hsq, hsq, hsq, hsq]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left, inner_smul_left,
    inner_add_right, inner_sub_right, inner_smul_right, Complex.conj_I]
  have h1 : ⟪E S u, E S w⟫_ℂ = ⟪u, E S w⟫_ℂ := by
    rw [E_inner_left hM S hS, E_idem hM S hS]
  have h2 : ⟪E S w, E S u⟫_ℂ = ⟪w, E S u⟫_ℂ := by
    rw [E_inner_left hM S hS, E_idem hM S hS]
  rw [h1, h2]
  linear_combination (⟪u, E S w⟫_ℂ * 2 + ⟪w, E S u⟫_ℂ * (-2)) * Complex.I_sq

include hM in
private lemma E_Icc_tendsto (x : H) :
    Filter.Tendsto (fun n : ℕ => E (Set.Icc (-(n : ℝ)) (n : ℝ)) x) Filter.atTop (nhds x) := by
  let D : ℕ → Set ℝ := fun n => match n with
    | 0 => Set.Icc (0 : ℝ) 0
    | k + 1 => Set.Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) \ Set.Icc (-(k : ℝ)) (k : ℝ)
  have hD_meas : ∀ n, MeasurableSet (D n) := by
    intro n
    cases n with
    | zero => exact measurableSet_Icc
    | succ k => exact measurableSet_Icc.diff measurableSet_Icc
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (D i) (D j) := by
      intro i j hij
      cases j with
      | zero => exact (Nat.not_lt_zero i hij).elim
      | succ k =>
        refine Set.disjoint_left.mpr fun t hti htj => ?_
        apply htj.2
        have hik : i ≤ k := Nat.lt_succ_iff.mp hij
        cases i with
        | zero =>
          simp only [D, Set.mem_Icc] at hti
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          constructor <;> linarith
        | succ m =>
          simp only [D, Set.mem_sdiff, Set.mem_Icc] at hti
          have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
          constructor <;> linarith [hti.1.1, hti.1.2]
    intro i j hij
    change Disjoint (D i) (D j)
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt_disj hlt
    · exact (hij rfl).elim
    · exact (hlt_disj hgt).symm
  have hD_union : (⋃ n, D n) = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    classical
    let P : ℕ → Prop := fun n => |t| ≤ (n : ℝ)
    have hEx : ∃ n, P n := exists_nat_ge |t|
    let n := Nat.find hEx
    have hn : P n := Nat.find_spec hEx
    cases h : n with
    | zero =>
      rw [h] at hn
      have ht0 : t = 0 := by
        have habs := abs_le.mp hn
        simp only [Nat.cast_zero, neg_zero] at habs
        linarith
      exact ⟨0, by simp [D, ht0]⟩
    | succ k =>
      have hk_not : ¬ P k := Nat.find_min hEx (by omega)
      refine ⟨k + 1, ?_⟩
      simp only [D, Set.mem_sdiff, Set.mem_Icc]
      rw [h] at hn
      have habs := abs_le.mp hn
      refine ⟨habs, fun hmem => hk_not (abs_le.mpr hmem)⟩
  have hsum : HasSum (fun n => E (D n) x) x := by
    have hs := hM.countAdd D hD_meas hD_disj x
    rwa [hD_union, hM.univ] at hs
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), E (D k) x =
      E (Set.Icc (-(n : ℝ)) (n : ℝ)) x := by
    intro n
    induction n with
    | zero => simp [D]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hsub : Set.Icc (-(k : ℝ)) (k : ℝ) ⊆ Set.Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) := by
        intro t ht
        simp only [Set.mem_Icc] at ht ⊢
        push_cast
        constructor <;> linarith
      have hun : Set.Icc (-(k : ℝ)) (k : ℝ) ∪ D (k + 1) =
          Set.Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) := by
        simpa [D] using Set.union_sdiff_cancel hsub
      have hdis : Disjoint (Set.Icc (-(k : ℝ)) (k : ℝ)) (D (k + 1)) := by
        simpa [D] using disjoint_sdiff_self_right
      rw [← E_add hM _ _ measurableSet_Icc (hD_meas (k + 1)) hdis x, hun]
  have htend := hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, hpart] using htend

end SpectralMeasureProps

section PoissonInversion

private lemma integral_poisson_Ioc (a b t ε : ℝ) (hab : a ≤ b) (hε : 0 < ε) :
    ∫ s in Set.Ioc a b, ε / ((t - s) ^ 2 + ε ^ 2) =
      Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε) := by
  rw [← intervalIntegral.integral_of_le hab]
  have heq : (fun s : ℝ => ε / ((t - s) ^ 2 + ε ^ 2)) =
      fun s : ℝ => ε⁻¹ * (1 + (ε⁻¹ * s - ε⁻¹ * t) ^ 2)⁻¹ := by
    ext s
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (fun x : ℝ => (1 + x ^ 2)⁻¹) (inv_ne_zero hε.ne') (ε⁻¹ * t),
    integral_inv_one_add_sq]
  simp only [smul_eq_mul, inv_inv]
  have hε0 : ε ≠ 0 := hε.ne'
  have hb : ε⁻¹ * b - ε⁻¹ * t = (b - t) / ε := by ring
  have ha : ε⁻¹ * a - ε⁻¹ * t = (a - t) / ε := by ring
  rw [hb, ha, ← mul_assoc, inv_mul_cancel₀ hε0, one_mul]

private lemma measure_eq_of_poisson_eq (μ ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν]
    (h : ∀ s ε : ℝ, 0 < ε →
      ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂μ = ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂ν) :
    μ = ν := by
  have hint_interval : ∀ a b ε : ℝ, a < b → 0 < ε →
      ∫ t : ℝ, (Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)) ∂μ =
      ∫ t : ℝ, (Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)) ∂ν := by
    intro a b ε hab hε
    let lam : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc a b)
    have hlam_fin : MeasureTheory.IsFiniteMeasure lam := by
      refine ⟨?_⟩
      rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    let F : ℝ → ℝ → ℝ := fun t s => ε / ((t - s) ^ 2 + ε ^ 2)
    have hF_cont : Continuous (Function.uncurry F) := by
      refine Continuous.div continuous_const ?_ ?_
      · exact ((continuous_fst.sub continuous_snd).pow 2).add continuous_const
      · intro p
        have : 0 < (p.1 - p.2) ^ 2 + ε ^ 2 := by positivity
        exact this.ne'
    have hF_bound : ∀ p : ℝ × ℝ, ‖Function.uncurry F p‖ ≤ ε⁻¹ := by
      intro p
      simp only [Function.uncurry, F, Real.norm_eq_abs]
      have hpos : 0 < (p.1 - p.2) ^ 2 + ε ^ 2 := by positivity
      rw [abs_of_nonneg (div_nonneg hε.le hpos.le)]
      calc ε / ((p.1 - p.2) ^ 2 + ε ^ 2)
          ≤ ε / ε ^ 2 := by
            gcongr
            linarith [sq_nonneg (p.1 - p.2)]
        _ = ε⁻¹ := by
            have hε0 : ε ≠ 0 := hε.ne'
            field_simp
    have hInt_mu : MeasureTheory.Integrable (Function.uncurry F) (μ.prod lam) :=
      MeasureTheory.Integrable.of_bound hF_cont.aestronglyMeasurable ε⁻¹
        (Filter.Eventually.of_forall hF_bound)
    have hInt_nu : MeasureTheory.Integrable (Function.uncurry F) (ν.prod lam) :=
      MeasureTheory.Integrable.of_bound hF_cont.aestronglyMeasurable ε⁻¹
        (Filter.Eventually.of_forall hF_bound)
    have swap_mu := MeasureTheory.integral_integral_swap hInt_mu
    have swap_nu := MeasureTheory.integral_integral_swap hInt_nu
    have h_inner : ∀ (t : ℝ), ∫ s : ℝ, F t s ∂lam =
        Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε) := fun t =>
      integral_poisson_Ioc a b t ε hab.le hε
    simp_rw [h_inner] at swap_mu swap_nu
    rw [swap_mu, swap_nu]
    congr 1
    ext s
    exact h s ε hε
  let limK : ℝ → ℝ → ℝ → ℝ := fun a b t =>
    if a < t ∧ t < b then Real.pi
    else if t = a ∨ t = b then Real.pi / 2
    else 0
  have hlim_interval : ∀ a b : ℝ, a < b →
      ∫ t : ℝ, limK a b t ∂μ = ∫ t : ℝ, limK a b t ∂ν := by
    intro a b hab
    let εn : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    let Kn : ℕ → ℝ → ℝ := fun n t =>
      Real.arctan ((b - t) / εn n) - Real.arctan ((a - t) / εn n)
    have hKn_meas : ∀ n, MeasureTheory.AEStronglyMeasurable (Kn n) μ := fun n =>
      ((Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const _)).sub
        (Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const _))).aestronglyMeasurable
    have hKn_meas_nu : ∀ n, MeasureTheory.AEStronglyMeasurable (Kn n) ν := fun n =>
      ((Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const _)).sub
        (Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const _))).aestronglyMeasurable
    have hKn_bound : ∀ n, ∀ t : ℝ, ‖Kn n t‖ ≤ Real.pi := by
      intro n t
      rw [Real.norm_eq_abs]
      have h1 := Real.neg_pi_div_two_lt_arctan ((b - t) / εn n)
      have h2 := Real.arctan_lt_pi_div_two ((b - t) / εn n)
      have h3 := Real.neg_pi_div_two_lt_arctan ((a - t) / εn n)
      have h4 := Real.arctan_lt_pi_div_two ((a - t) / εn n)
      rw [abs_le]
      constructor <;> linarith
    have hKn_tendsto : ∀ t : ℝ, Filter.Tendsto (fun n => Kn n t) Filter.atTop (nhds (limK a b t)) := by
      intro t
      have hNat : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have harctan_pos : ∀ c : ℝ, 0 < c →
          Filter.Tendsto (fun n => Real.arctan (c / εn n)) Filter.atTop (nhds (Real.pi / 2)) := by
        intro c hc
        have hd : Filter.Tendsto (fun n : ℕ => c * ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hc hNat
        have hcomp := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hd
        convert hcomp using 1
        ext n
        simp [εn, div_inv_eq_mul]
      have harctan_neg : ∀ c : ℝ, c < 0 →
          Filter.Tendsto (fun n => Real.arctan (c / εn n)) Filter.atTop (nhds (-(Real.pi / 2))) := by
        intro c hc
        have hd : Filter.Tendsto (fun n : ℕ => c * ((n : ℝ) + 1)) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg hc hNat
        have hcomp := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hd
        convert hcomp using 1
        ext n
        simp [εn, div_inv_eq_mul]
      rcases lt_trichotomy t a with hta | hta_eq | hat
      · have hbt : 0 < b - t := by linarith
        have hat' : 0 < a - t := by linarith
        have h_lim := (harctan_pos (b - t) hbt).sub (harctan_pos (a - t) hat')
        have hpi0 : Real.pi / 2 - Real.pi / 2 = 0 := sub_self _
        rw [hpi0] at h_lim
        have hval : limK a b t = 0 := by
          simp [limK, not_lt.mpr hta.le, hta.ne, (by linarith : t ≠ b)]
        simpa only [Kn, hval] using h_lim
      · have hba : 0 < b - t := by linarith
        have hzero : Filter.Tendsto (fun n : ℕ => Real.arctan ((a - t) / εn n)) Filter.atTop (nhds 0) := by
          simp [hta_eq]
        have h_lim := (harctan_pos (b - t) hba).sub hzero
        have hpi2 : Real.pi / 2 - 0 = Real.pi / 2 := sub_zero _
        rw [hpi2] at h_lim
        have hval : limK a b t = Real.pi / 2 := by
          simp [limK, hta_eq]
        simpa only [Kn, hval] using h_lim
      · rcases lt_trichotomy t b with htb | htb_eq | hbt
        · have hbt' : 0 < b - t := by linarith
          have hat' : a - t < 0 := by linarith
          have h_lim := (harctan_pos (b - t) hbt').sub (harctan_neg (a - t) hat')
          have hpi : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
          rw [hpi] at h_lim
          have hval : limK a b t = Real.pi := by
            simp [limK, hat, htb]
          simpa only [Kn, hval] using h_lim
        · have hat' : a - t < 0 := by linarith
          have hzero : Filter.Tendsto (fun n : ℕ => Real.arctan ((b - t) / εn n)) Filter.atTop (nhds 0) := by
            simp [htb_eq]
          have h_lim := hzero.sub (harctan_neg (a - t) hat')
          have hpi : 0 - -(Real.pi / 2) = Real.pi / 2 := by ring
          rw [hpi] at h_lim
          have hval : limK a b t = Real.pi / 2 := by
            simp [limK, htb_eq]
          simpa only [Kn, hval] using h_lim
        · have hbt' : b - t < 0 := by linarith
          have hat' : a - t < 0 := by linarith
          have h_lim := (harctan_neg (b - t) hbt').sub (harctan_neg (a - t) hat')
          have hpi0 : -(Real.pi / 2) - -(Real.pi / 2) = 0 := sub_self _
          rw [hpi0] at h_lim
          have hval : limK a b t = 0 := by
            simp [limK, not_lt.mpr hbt.le, hbt.ne', (by linarith : t ≠ a)]
          simpa only [Kn, hval] using h_lim
    have ht_mu := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => Real.pi) hKn_meas (MeasureTheory.integrable_const Real.pi)
      (fun n => Filter.Eventually.of_forall (hKn_bound n))
      (Filter.Eventually.of_forall hKn_tendsto)
    have ht_nu := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => Real.pi) hKn_meas_nu (MeasureTheory.integrable_const Real.pi)
      (fun n => Filter.Eventually.of_forall (hKn_bound n))
      (Filter.Eventually.of_forall hKn_tendsto)
    have heq_n : ∀ n, ∫ t : ℝ, Kn n t ∂μ = ∫ t : ℝ, Kn n t ∂ν := fun n =>
      hint_interval a b (εn n) hab (by positivity)
    exact tendsto_nhds_unique ht_mu (by simpa only [heq_n] using ht_nu)
  have heval_limK : ∀ (ρ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure ρ]
      (a b : ℝ) (hab : a < b),
      ∫ t : ℝ, limK a b t ∂ρ =
        Real.pi * (ρ.real (Set.Ioo a b) + (1 / 2) * ρ.real {a} + (1 / 2) * ρ.real {b}) := by
    intro ρ _ a b hab
    have hfun : limK a b =
        ((Set.Ioo a b).indicator (fun _ => Real.pi) +
         ({a} : Set ℝ).indicator (fun _ => Real.pi / 2)) +
        ({b} : Set ℝ).indicator (fun _ => Real.pi / 2) := by
      ext t
      simp only [Pi.add_apply]
      by_cases h1 : a < t ∧ t < b
      · have hta : t ≠ a := h1.1.ne'
        have htb : t ≠ b := h1.2.ne
        simp [limK, h1, hta, htb]
      · by_cases h2 : t = a
        · subst h2
          simp [limK, hab.ne]
        · by_cases h3 : t = b
          · subst h3
            simp [limK, hab.ne.symm]
          · simp [limK, h1, h2, h3]
    rw [hfun]
    have hi1 : MeasureTheory.Integrable ((Set.Ioo a b).indicator (fun _ : ℝ => Real.pi)) ρ :=
      (MeasureTheory.integrable_const Real.pi).indicator measurableSet_Ioo
    have hi2 : MeasureTheory.Integrable (({a} : Set ℝ).indicator (fun _ : ℝ => Real.pi / 2)) ρ :=
      (MeasureTheory.integrable_const (Real.pi / 2)).indicator (measurableSet_singleton a)
    have hi3 : MeasureTheory.Integrable (({b} : Set ℝ).indicator (fun _ : ℝ => Real.pi / 2)) ρ :=
      (MeasureTheory.integrable_const (Real.pi / 2)).indicator (measurableSet_singleton b)
    erw [MeasureTheory.integral_add (hi1.add hi2) hi3, MeasureTheory.integral_add hi1 hi2]
    rw [MeasureTheory.integral_indicator measurableSet_Ioo,
      MeasureTheory.integral_indicator (measurableSet_singleton a),
      MeasureTheory.integral_indicator (measurableSet_singleton b),
      MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const]
    simp only [smul_eq_mul]
    ring
  have hcomb : ∀ a b : ℝ, a < b →
      μ.real (Set.Ioo a b) + (1 / 2) * μ.real {a} + (1 / 2) * μ.real {b} =
      ν.real (Set.Ioo a b) + (1 / 2) * ν.real {a} + (1 / 2) * ν.real {b} := by
    intro a b hab
    have h1 := hlim_interval a b hab
    rw [heval_limK μ a b hab, heval_limK ν a b hab] at h1
    exact mul_left_cancel₀ Real.pi_ne_zero h1
  have hsing : ∀ c : ℝ, μ.real {c} = ν.real {c} := by
    intro c
    let F : (MeasureTheory.Measure ℝ) → ℕ → ℝ := fun ρ n =>
      ρ.real (Set.Ioo (c - ((n : ℝ) + 1)⁻¹) (c + ((n : ℝ) + 1)⁻¹)) +
      (1 / 2) * ρ.real {c - ((n : ℝ) + 1)⁻¹} +
      (1 / 2) * ρ.real {c + ((n : ℝ) + 1)⁻¹}
    have hF_eq : ∀ n, F μ n = F ν n := fun n =>
      hcomb (c - ((n : ℝ) + 1)⁻¹) (c + ((n : ℝ) + 1)⁻¹)
        (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity])
    have hF_tendsto : ∀ (ρ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure ρ],
        Filter.Tendsto (F ρ) Filter.atTop (nhds (ρ.real {c})) := by
      intro ρ _
      let sIoo : ℕ → Set ℝ := fun n => Set.Ioo (c - ((n : ℝ) + 1)⁻¹) (c + ((n : ℝ) + 1)⁻¹)
      let sIcc : ℕ → Set ℝ := fun n => Set.Icc (c - ((n : ℝ) + 1)⁻¹) (c + ((n : ℝ) + 1)⁻¹)
      have h_le : ∀ n, ρ.real (sIoo n) ≤ F ρ n := by
        intro n
        dsimp only [F]
        linarith [MeasureTheory.measureReal_nonneg (μ := ρ) (s := {c - ((n : ℝ) + 1)⁻¹}),
          MeasureTheory.measureReal_nonneg (μ := ρ) (s := {c + ((n : ℝ) + 1)⁻¹})]
      have h_ge : ∀ n, F ρ n ≤ ρ.real (sIcc n) := by
        intro n
        dsimp only [F]
        have hsub1 : sIoo n ∪ {c - ((n : ℝ) + 1)⁻¹} ∪ {c + ((n : ℝ) + 1)⁻¹} ⊆ sIcc n := by
          intro t ht
          rcases ht with (ht | rfl) | rfl
          · exact ⟨ht.1.le, ht.2.le⟩
          · exact ⟨le_rfl, by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]⟩
          · exact ⟨by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity], le_rfl⟩
        have hdis1 : Disjoint (sIoo n) {c - ((n : ℝ) + 1)⁻¹} :=
          Set.disjoint_singleton_right.mpr (fun h => h.1.ne rfl)
        have hdis2 : Disjoint (sIoo n ∪ {c - ((n : ℝ) + 1)⁻¹}) {c + ((n : ℝ) + 1)⁻¹} :=
          Set.disjoint_singleton_right.mpr (by
            rintro (h | h)
            · exact h.2.ne rfl
            · have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
              linarith [Set.mem_singleton_iff.mp h])
        have hm1 : ρ.real (sIoo n ∪ {c - ((n : ℝ) + 1)⁻¹} ∪ {c + ((n : ℝ) + 1)⁻¹}) =
            ρ.real (sIoo n) + ρ.real {c - ((n : ℝ) + 1)⁻¹} + ρ.real {c + ((n : ℝ) + 1)⁻¹} := by
          rw [MeasureTheory.measureReal_union hdis2 (measurableSet_singleton _),
            MeasureTheory.measureReal_union hdis1 (measurableSet_singleton _)]
        have hm2 := MeasureTheory.measureReal_mono hsub1 (MeasureTheory.measure_ne_top ρ _)
        rw [hm1] at hm2
        linarith [MeasureTheory.measureReal_nonneg (μ := ρ) (s := {c - ((n : ℝ) + 1)⁻¹}),
          MeasureTheory.measureReal_nonneg (μ := ρ) (s := {c + ((n : ℝ) + 1)⁻¹})]
      have hInter_Ioo : (⋂ n : ℕ, sIoo n) = {c} := by
        ext t
        simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_singleton_iff, sIoo]
        constructor
        · intro ht
          by_contra hne
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
          have htn := ht n
          rw [one_div] at hn
          have : |t - c| < ((n : ℝ) + 1)⁻¹ := abs_sub_lt_iff.mpr ⟨by linarith [htn.2], by linarith [htn.1]⟩
          linarith
        · rintro rfl n
          have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          constructor <;> linarith
      have hInter_Icc : (⋂ n : ℕ, sIcc n) = {c} := by
        ext t
        simp only [Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff, sIcc]
        constructor
        · intro ht
          by_contra hne
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
          have htn := ht n
          rw [one_div] at hn
          have : |t - c| ≤ ((n : ℝ) + 1)⁻¹ := abs_sub_le_iff.mpr ⟨by linarith [htn.2], by linarith [htn.1]⟩
          linarith
        · rintro rfl n
          have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          constructor <;> linarith
      have hAnti_Ioo : Antitone sIoo := by
        intro i j hij t ht
        have hij' : ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) := by gcongr
        have hinv : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) hij'
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hAnti_Icc : Antitone sIcc := by
        intro i j hij t ht
        have hij' : ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) := by gcongr
        have hinv : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) hij'
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht_Ioo_e := MeasureTheory.tendsto_measure_iInter_atTop
        (fun n => measurableSet_Ioo.nullMeasurableSet) hAnti_Ioo ⟨0, MeasureTheory.measure_ne_top ρ _⟩
      have ht_Icc_e := MeasureTheory.tendsto_measure_iInter_atTop
        (fun n => measurableSet_Icc.nullMeasurableSet) hAnti_Icc ⟨0, MeasureTheory.measure_ne_top ρ _⟩
      rw [hInter_Ioo] at ht_Ioo_e
      rw [hInter_Icc] at ht_Icc_e
      have ht_Ioo : Filter.Tendsto (fun n => ρ.real (sIoo n)) Filter.atTop (nhds (ρ.real {c})) :=
        (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top ρ _)).tendsto.comp ht_Ioo_e
      have ht_Icc : Filter.Tendsto (fun n => ρ.real (sIcc n)) Filter.atTop (nhds (ρ.real {c})) :=
        (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top ρ _)).tendsto.comp ht_Icc_e
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_Ioo ht_Icc h_le h_ge
    have hF_fun : F μ = F ν := funext hF_eq
    exact tendsto_nhds_unique (hF_tendsto μ) (hF_fun ▸ hF_tendsto ν)
  have hIoo : ∀ a b : ℝ, a < b → μ.real (Set.Ioo a b) = ν.real (Set.Ioo a b) := by
    intro a b hab
    have hc := hcomb a b hab
    rw [hsing a, hsing b] at hc
    linarith
  refine MeasureTheory.Measure.ext_of_Ico μ ν fun a b hab => ?_
  have hIco : Set.Ico a b = {a} ∪ Set.Ioo a b := by
    ext t
    simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
    constructor
    · rintro ⟨hat, htb⟩
      rcases eq_or_lt_of_le hat with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, htb⟩
    · rintro (rfl | ⟨hlt, htb⟩)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hlt.le, htb⟩
  have hdis : Disjoint ({a} : Set ℝ) (Set.Ioo a b) :=
    Set.disjoint_singleton_left.mpr (fun h => h.1.ne rfl)
  have hreal_eq : μ.real (Set.Ico a b) = ν.real (Set.Ico a b) := by
    rw [hIco, MeasureTheory.measureReal_union hdis measurableSet_Ioo,
      MeasureTheory.measureReal_union hdis measurableSet_Ioo, hsing a, hIoo a b hab]
  exact (MeasureTheory.measureReal_eq_measureReal_iff
    (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top ν _)).mp hreal_eq

end PoissonInversion

section OperatorSpectralProps

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}

private lemma mem_domain_of_E (hE : IsSpectralResolution E A)
    (S : Set ℝ) (hS : MeasurableSet S) (x : A.domain) :
    E S (x : H) ∈ A.domain := by
  rw [hE.mem_domain_iff, spectralMeasure_E_eq_restrict hE.measure S hS (x : H)]
  exact ((hE.mem_domain_iff (x : H)).mp x.2).restrict

private lemma mem_domain_of_E_subset_Icc (hE : IsSpectralResolution E A)
    (a b : ℝ) (T : Set ℝ) (hT : MeasurableSet T) (hsub : T ⊆ Set.Icc a b) (x : H) :
    E T x ∈ A.domain := by
  rw [hE.mem_domain_iff, spectralMeasure_E_eq_restrict hE.measure T hT x]
  refine MeasureTheory.Integrable.of_bound (continuous_pow 2).aestronglyMeasurable
    (max (a ^ 2) (b ^ 2)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem hT] with t ht
  have hab := hsub ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  rcases le_or_gt t 0 with ht0 | ht0
  · have h1 : t ^ 2 ≤ a ^ 2 := by nlinarith [hab.1]
    exact h1.trans (le_max_left _ _)
  · have h2 : t ^ 2 ≤ b ^ 2 := by nlinarith [hab.2]
    exact h2.trans (le_max_right _ _)

private lemma dense_domain (hE : IsSpectralResolution E A) : Dense (A.domain : Set H) := by
  rw [Metric.dense_iff]
  intro x r hr
  have htend := E_Icc_tendsto hE.measure x
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend r hr
  refine ⟨E (Set.Icc (-(N : ℝ)) (N : ℝ)) x, ?_,
    mem_domain_of_E_subset_Icc hE (-N) N _ measurableSet_Icc Set.Subset.rfl x⟩
  rw [Metric.mem_ball]
  exact hN N le_rfl

private lemma A_isClosed (hA : IsSelfAdjoint A) (hE : IsSpectralResolution E A) :
    A.IsClosed := by
  have hc := LinearPMap.adjoint_isClosed (dense_domain hE)
  rwa [LinearPMap.isSelfAdjoint_def.mp hA] at hc

private lemma A_symm (hA : IsSelfAdjoint A) (hE : IsSpectralResolution E A)
    (u v : A.domain) : ⟪A u, (v : H)⟫_ℂ = ⟪(u : H), A v⟫_ℂ := by
  have hf := LinearPMap.adjoint_isFormalAdjoint (dense_domain hE)
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hf
  exact hf u v

omit [CompleteSpace H] in
private lemma domain_polar (A : H →ₗ.[ℂ] H) (u v : A.domain) :
    4 * ⟪(u : H), A v⟫_ℂ =
      ⟪((u + v : A.domain) : H), A (u + v)⟫_ℂ -
      ⟪((u - v : A.domain) : H), A (u - v)⟫_ℂ -
      Complex.I * ⟪((u + Complex.I • v : A.domain) : H), A (u + Complex.I • v)⟫_ℂ +
      Complex.I * ⟪((u - Complex.I • v : A.domain) : H), A (u - Complex.I • v)⟫_ℂ := by
  have h1 : A (u + v) = A u + A v := A.map_add u v
  have h2 : A (u - v) = A u - A v := A.map_sub u v
  have h3 : A (u + Complex.I • v) = A u + Complex.I • A v := by
    rw [A.map_add, A.map_smul]
  have h4 : A (u - Complex.I • v) = A u - Complex.I • A v := by
    rw [A.map_sub, A.map_smul]
  rw [h1, h2, h3, h4]
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    inner_add_left, inner_sub_left, inner_smul_left,
    inner_add_right, inner_sub_right, inner_smul_right, Complex.conj_I]
  linear_combination (⟪(u : H), A v⟫_ℂ * 2 + ⟪(v : H), A u⟫_ℂ * (-2)) * Complex.I_sq

omit [CompleteSpace H] in
private lemma linearPMap_map_sum {ι : Type*} [DecidableEq ι] (A : H →ₗ.[ℂ] H)
    (s : Finset ι) (f : ι → A.domain) :
    A (∑ i ∈ s, f i) = ∑ i ∈ s, A (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [A.map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, A.map_add, ih]

private lemma disjoint_spectralMeasure_add (hM : IsSpectralMeasure E)
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T)
    (x y : H) (c : ℂ) (hc : ‖c‖ = 1) :
    spectralMeasure hM (E T y + c • E S x) =
      spectralMeasure hM (E T y) + spectralMeasure hM (E S x) := by
  refine MeasureTheory.Measure.ext fun U hU => ?_
  rw [MeasureTheory.Measure.add_apply, spectralMeasure_apply hM U hU,
    spectralMeasure_apply hM U hU, spectralMeasure_apply hM U hU]
  have horth : ⟪E U (E T y), c • E U (E S x)⟫_ℂ = 0 := by
    rw [inner_smul_right, E_mul_apply hM U T hU hT, E_mul_apply hM U S hU hS,
      E_disjoint_inner hM (U ∩ T) (U ∩ S) (hU.inter hT) (hU.inter hS)
        (hd.symm.mono Set.inter_subset_right Set.inter_subset_right), mul_zero]
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (E U (E T y)) (c • E U (E S x)) horth
  simp only [← sq] at hnorm
  rw [map_add, map_smul, hnorm, norm_smul, hc, one_mul,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

private lemma disjoint_inner_apply_eq_zero (hE : IsSpectralResolution E A)
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T)
    (x y : A.domain) :
    ⟪E T (y : H), A ⟨E S (x : H), mem_domain_of_E hE S hS x⟩⟫_ℂ = 0 := by
  let u : A.domain := ⟨E T (y : H), mem_domain_of_E hE T hT y⟩
  let v : A.domain := ⟨E S (x : H), mem_domain_of_E hE S hS x⟩
  have hm1 : spectralMeasure hE.measure ((u + v : A.domain) : H) =
      spectralMeasure hE.measure u.1 + spectralMeasure hE.measure v.1 := by
    simpa [u, v] using disjoint_spectralMeasure_add hE.measure S T hS hT hd x.1 y.1 1 (by simp)
  have hm2 : spectralMeasure hE.measure ((u - v : A.domain) : H) =
      spectralMeasure hE.measure u.1 + spectralMeasure hE.measure v.1 := by
    simpa [u, v, sub_eq_add_neg] using
      disjoint_spectralMeasure_add hE.measure S T hS hT hd x.1 y.1 (-1) (by simp)
  have hm3 : spectralMeasure hE.measure ((u + Complex.I • v : A.domain) : H) =
      spectralMeasure hE.measure u.1 + spectralMeasure hE.measure v.1 := by
    simpa [u, v] using
      disjoint_spectralMeasure_add hE.measure S T hS hT hd x.1 y.1 Complex.I (by simp)
  have hm4 : spectralMeasure hE.measure ((u - Complex.I • v : A.domain) : H) =
      spectralMeasure hE.measure u.1 + spectralMeasure hE.measure v.1 := by
    simpa [u, v, sub_eq_add_neg] using
      disjoint_spectralMeasure_add hE.measure S T hS hT hd x.1 y.1 (-Complex.I) (by simp)
  have hpol := domain_polar A u v
  rw [hE.inner_apply_eq (u + v), hE.inner_apply_eq (u - v),
    hE.inner_apply_eq (u + Complex.I • v), hE.inner_apply_eq (u - Complex.I • v),
    hm1, hm2, hm3, hm4] at hpol
  have hzero : 4 * ⟪(u : H), A v⟫_ℂ = 0 := by rw [hpol]; ring
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

private lemma E_commute_A_apply (hE : IsSpectralResolution E A)
    (S : Set ℝ) (hS : MeasurableSet S) (x : A.domain) :
    E S (A x) = A ⟨E S (x : H), mem_domain_of_E hE S hS x⟩ := by
  let sx : A.domain := ⟨E S (x : H), mem_domain_of_E hE S hS x⟩
  let cx : A.domain := ⟨E Sᶜ (x : H), mem_domain_of_E hE Sᶜ hS.compl x⟩
  have h_fix : ∀ (U : Set ℝ) (hU : MeasurableSet U) (u : A.domain),
      E U (A ⟨E U (u : H), mem_domain_of_E hE U hU u⟩) =
        A ⟨E U (u : H), mem_domain_of_E hE U hU u⟩ := by
    intro U hU u
    let su : A.domain := ⟨E U (u : H), mem_domain_of_E hE U hU u⟩
    have horth : ∀ z : H, ⟪z, E Uᶜ (A su)⟫_ℂ = 0 := by
      intro z
      have h_n : ∀ n : ℕ, ⟪E (Set.Icc (-(n : ℝ)) (n : ℝ)) z, E Uᶜ (A su)⟫_ℂ = 0 := by
        intro n
        rw [← E_inner_left hE.measure Uᶜ hU.compl]
        exact disjoint_inner_apply_eq_zero hE U Uᶜ hU hU.compl disjoint_compl_right u
          ⟨E (Set.Icc (-(n : ℝ)) (n : ℝ)) z,
            mem_domain_of_E_subset_Icc hE (-n) n _ measurableSet_Icc Set.Subset.rfl z⟩
      have hcont : Continuous (fun y : H => ⟪y, E Uᶜ (A su)⟫_ℂ) :=
        continuous_id.inner continuous_const
      have htend := hcont.continuousAt.tendsto.comp (E_Icc_tendsto hE.measure z)
      rw [Function.comp_def] at htend
      simp_rw [h_n] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have hzero : E Uᶜ (A su) = 0 := ext_inner_left ℂ fun z => by
      simpa using horth z
    have hsum := E_compl hE.measure U hU (A su)
    rw [hzero, add_zero] at hsum
    exact hsum
  have hx_eq : x = sx + cx := by
    apply Subtype.ext
    simpa [sx, cx] using (E_compl hE.measure S hS (x : H)).symm
  have hAx : A x = A sx + A cx := by
    rw [hx_eq, A.map_add]
  have hS_cx : E S (A cx) = 0 := by
    have h1 := h_fix Sᶜ hS.compl x
    have h2 := E_compl hE.measure S hS (A cx)
    change E S (A cx) + E Sᶜ (A cx) = A cx at h2
    rw [show cx = ⟨E Sᶜ (x : H), mem_domain_of_E hE Sᶜ hS.compl x⟩ from rfl] at h2 ⊢
    rw [h1] at h2
    have h3 : E S (A cx) + A cx = 0 + A cx := by simpa using h2
    exact add_right_cancel h3
  rw [hAx, map_add, h_fix S hS x, hS_cx, add_zero]

private lemma integrable_id_of_integrable_sq (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ]
    (hsq : MeasureTheory.Integrable (fun t : ℝ => t ^ 2) μ) :
    MeasureTheory.Integrable (fun t : ℝ => t) μ := by
  refine ((MeasureTheory.integrable_const (1 : ℝ)).add hsq).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards with t
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg t, sq_abs t]

private lemma norm_A_sub_smul_le (hA : IsSelfAdjoint A) (hE : IsSpectralResolution E A)
    (a b : ℝ) (hab : a ≤ b) (T : Set ℝ) (hT : MeasurableSet T) (hsub : T ⊆ Set.Icc a b)
    (x : H) (hx : x ∈ A.domain) (hfix : E T x = x) :
    ‖A ⟨x, hx⟩ - (((a + b) / 2 : ℝ) : ℂ) • x‖ ≤ ((b - a) / 2) * ‖x‖ := by
  let c : ℝ := (a + b) / 2
  let r : ℝ := (b - a) / 2
  have hr_nn : 0 ≤ r := by dsimp [r]; linarith
  have hre_bound : ∀ (y : H) (hy : y ∈ A.domain), E T y = y →
      |(⟪y, A ⟨y, hy⟩ - (c : ℂ) • y⟫_ℂ).re| ≤ r * ‖y‖ ^ 2 := by
    intro y hy hyfix
    have hμ : spectralMeasure hE.measure y = (spectralMeasure hE.measure y).restrict T := by
      conv_lhs => rw [← hyfix]
      exact spectralMeasure_E_eq_restrict hE.measure T hT y
    have hy_sq : MeasureTheory.Integrable (fun t : ℝ => t ^ 2) (spectralMeasure hE.measure y) :=
      (hE.mem_domain_iff y).mp hy
    have hy_id : MeasureTheory.Integrable (fun t : ℝ => t) (spectralMeasure hE.measure y) :=
      integrable_id_of_integrable_sq _ hy_sq
    have h_inner_re : (⟪y, A ⟨y, hy⟩⟫_ℂ).re = ∫ t : ℝ, t ∂(spectralMeasure hE.measure y) := by
      have h1 := congrArg Complex.re (hE.inner_apply_eq ⟨y, hy⟩)
      have h_of : ∫ t : ℝ, (t : ℂ) ∂(spectralMeasure hE.measure y) =
          ((∫ t : ℝ, t ∂(spectralMeasure hE.measure y) : ℝ) : ℂ) := integral_ofReal
      rw [h_of, Complex.ofReal_re] at h1
      exact h1
    have h_sub_re : (⟪y, A ⟨y, hy⟩ - (c : ℂ) • y⟫_ℂ).re =
        ∫ t : ℝ, (t - c) ∂(spectralMeasure hE.measure y) := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      have h_cy : ((c : ℂ) * ((‖y‖ : ℂ) ^ 2)).re = c * ‖y‖ ^ 2 := by norm_cast
      rw [Complex.sub_re, h_inner_re]
      simp only [Complex.coe_algebraMap]
      rw [h_cy, MeasureTheory.integral_sub hy_id (MeasureTheory.integrable_const c),
        MeasureTheory.integral_const, smul_eq_mul, spectralMeasure_real_univ hE.measure y, mul_comm]
    rw [h_sub_re]
    have hae : ∀ᵐ t ∂(spectralMeasure hE.measure y), ‖t - c‖ ≤ r := by
      rw [hμ]
      filter_upwards [MeasureTheory.ae_restrict_mem hT] with t ht
      have hI := hsub ht
      rw [Real.norm_eq_abs, abs_le]
      dsimp [c, r]
      constructor <;> linarith [hI.1, hI.2]
    calc |∫ t : ℝ, (t - c) ∂(spectralMeasure hE.measure y)|
        ≤ ∫ t : ℝ, ‖t - c‖ ∂(spectralMeasure hE.measure y) := by
          simpa [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm (fun t : ℝ => t - c)
      _ ≤ ∫ _ : ℝ, r ∂(spectralMeasure hE.measure y) := by
          refine MeasureTheory.integral_mono_ae (hy_id.sub (MeasureTheory.integrable_const c)).norm
            (MeasureTheory.integrable_const r) hae
      _ = r * ‖y‖ ^ 2 := by
          rw [MeasureTheory.integral_const, smul_eq_mul, spectralMeasure_real_univ hE.measure y, mul_comm]
  let y : H := A ⟨x, hx⟩ - (c : ℂ) • x
  have hy_fix : E T y = y := by
    dsimp [y]
    rw [map_sub, ContinuousLinearMap.map_smul_of_tower (E T) c x,
      E_commute_A_apply hE T hT ⟨x, hx⟩]
    simp only [hfix]
  have hy : y ∈ A.domain := by
    rw [← hy_fix]
    exact mem_domain_of_E_subset_Icc hE a b T hT hsub y
  by_cases hx0 : x = 0
  · subst hx0
    have hA0 : A ⟨0, hx⟩ = 0 := by
      have hsub0 : (⟨0, hx⟩ : A.domain) = 0 := rfl
      rw [hsub0]
      exact A.map_zero
    simp [hA0]
  by_cases hy0 : y = 0
  · change ‖y‖ ≤ r * ‖x‖
    rw [hy0, norm_zero]
    positivity
  let t : ℝ := ‖y‖ / ‖x‖
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have ht_pos : 0 < t := div_pos hy_pos hx_pos
  let tz : ℂ := (t : ℂ)
  let xdom : A.domain := ⟨x, hx⟩
  let ydom : A.domain := ⟨y, hy⟩
  let u : A.domain := ydom + tz • xdom
  let v : A.domain := ydom - tz • xdom
  have hu_fix : E T (u : H) = (u : H) := by
    simp only [u, ydom, xdom, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, hy_fix, hfix]
  have hv_fix : E T (v : H) = (v : H) := by
    simp only [v, ydom, xdom, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, hy_fix, hfix]
  have h1 := hre_bound u.1 u.2 hu_fix
  have h2 := hre_bound v.1 v.2 hv_fix
  have hdiff_id : (⟪u.1, A u - (c : ℂ) • u.1⟫_ℂ).re - (⟪v.1, A v - (c : ℂ) • v.1⟫_ℂ).re =
      4 * t * ‖y‖ ^ 2 := by
    have hAu : A u - (c : ℂ) • u.1 = (A ydom - (c : ℂ) • y) + tz • y := by
      have hadd : A u = A ydom + tz • A xdom := by
        dsimp [u]
        rw [A.map_add, A.map_smul]
      rw [hadd]
      simp only [u, ydom, xdom, Submodule.coe_add, Submodule.coe_smul, y]
      module
    have hAv : A v - (c : ℂ) • v.1 = (A ydom - (c : ℂ) • y) - tz • y := by
      have hsub' : A v = A ydom - tz • A xdom := by
        dsimp [v]
        rw [A.map_sub, A.map_smul]
      rw [hsub']
      simp only [v, ydom, xdom, Submodule.coe_sub, Submodule.coe_smul, y]
      module
    have hsym : ⟪x, A ydom⟫_ℂ = ⟪y, y⟫_ℂ + (c : ℂ) * ⟪x, y⟫_ℂ := by
      rw [← A_symm hA hE xdom ydom]
      have hy_eq : A xdom = y + (c : ℂ) • x := by dsimp [y, xdom]; abel
      rw [hy_eq, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    have hexp : ⟪u.1, A u - (c : ℂ) • u.1⟫_ℂ - ⟪v.1, A v - (c : ℂ) • v.1⟫_ℂ =
        4 * tz * ⟪y, y⟫_ℂ := by
      rw [hAu, hAv]
      simp only [u, v, ydom, xdom, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
        inner_add_left, inner_sub_left, inner_smul_left,
        inner_add_right, inner_sub_right, inner_smul_right]
      have htz_conj : (starRingEnd ℂ) tz = tz := Complex.conj_ofReal t
      rw [htz_conj, hsym]
      ring
    have hre := congrArg Complex.re hexp
    rw [Complex.sub_re] at hre
    rw [hre]
    have h_inner_yy : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    rw [h_inner_yy]
    dsimp [tz]
    norm_cast
  have h_abs_le : 4 * t * ‖y‖ ^ 2 ≤ r * (‖u.1‖ ^ 2 + ‖v.1‖ ^ 2) := by
    have hsub_le := abs_sub_le (⟪u.1, A u - (c : ℂ) • u.1⟫_ℂ).re
      (0 : ℝ) (⟪v.1, A v - (c : ℂ) • v.1⟫_ℂ).re
    have hpar : 4 * t * ‖y‖ ^ 2 = |(⟪u.1, A u - (c : ℂ) • u.1⟫_ℂ).re -
        (⟪v.1, A v - (c : ℂ) • v.1⟫_ℂ).re| := by
      rw [hdiff_id, abs_of_nonneg (by positivity)]
    linarith [abs_le.mp h1, abs_le.mp h2]
  have hpar2 : ‖u.1‖ ^ 2 + ‖v.1‖ ^ 2 = 2 * (‖y‖ ^ 2 + t ^ 2 * ‖x‖ ^ 2) := by
    have hpar := parallelogram_law_with_norm ℂ y (tz • x)
    have hnorm_tx : ‖tz • x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, mul_pow]
    have hpar' : ‖y + tz • x‖ ^ 2 + ‖y - tz • x‖ ^ 2 = 2 * (‖y‖ ^ 2 + t ^ 2 * ‖x‖ ^ 2) := by
      nlinarith [hpar, hnorm_tx]
    dsimp only [u, v, ydom, xdom]
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul]
    exact hpar'
  rw [hpar2] at h_abs_le
  have ht_sq : t ^ 2 * ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    dsimp [t]
    field_simp [hx_pos.ne']
  rw [ht_sq] at h_abs_le
  have h_le2 : 4 * t * ‖y‖ ^ 2 ≤ 4 * r * ‖y‖ ^ 2 := by linarith
  have hy_sq_pos : 0 < 4 * ‖y‖ ^ 2 := by positivity
  have htr : t ≤ r := by nlinarith
  change ‖y‖ ≤ r * ‖x‖
  calc ‖y‖ = t * ‖x‖ := by dsimp [t]; field_simp [hx_pos.ne']
    _ ≤ r * ‖x‖ := mul_le_mul_of_nonneg_right htr (norm_nonneg x)

private lemma norm_le_norm_A_sub (hE : IsSpectralResolution E A)
    (z : ℂ) (x : A.domain) :
    |z.im| * ‖(x : H)‖ ≤ ‖A x - z • (x : H)‖ := by
  have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  let w : H := A x - (z.re : ℂ) • (x : H)
  have hAx_im : (⟪(x : H), A x⟫_ℂ).im = 0 := by
    rw [hE.inner_apply_eq x]
    have hreal : ∫ t : ℝ, (t : ℂ) ∂(spectralMeasure hE.measure x) =
        ((∫ t : ℝ, t ∂(spectralMeasure hE.measure x) : ℝ) : ℂ) := integral_ofReal
    rw [hreal, Complex.ofReal_im]
  have hinner_wx_im : (⟪w, (x : H)⟫_ℂ).im = 0 := by
    have hw : ⟪w, (x : H)⟫_ℂ = ⟪A x, (x : H)⟫_ℂ - (z.re : ℂ) * ⟪(x : H), (x : H)⟫_ℂ := by
      dsimp [w]
      rw [inner_sub_left, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
    rw [hw, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    have hAx_conj : (⟪A x, (x : H)⟫_ℂ).im = 0 := by
      have h := congrArg Complex.im (inner_conj_symm (A x) (x : H))
      simp only [Complex.conj_im, hAx_im, neg_zero] at h
      exact h.symm
    have hnorm_im : (((z.re : ℂ) * ((‖(x : H)‖ : ℂ) ^ 2))).im = 0 := by
      norm_cast
    simp only [Complex.sub_im, hAx_conj, Complex.coe_algebraMap, hnorm_im, sub_zero]
  have horth_re : (⟪w, ((z.im : ℂ) * Complex.I) • (x : H)⟫_ℂ).re = 0 := by
    rw [inner_smul_right]
    simp [Complex.mul_re, hinner_wx_im]
  have hsub : A x - z • (x : H) = w - ((z.im : ℂ) * Complex.I) • (x : H) := by
    dsimp [w]
    conv_lhs => rw [hz_eq]
    module
  have hsq : ‖A x - z • (x : H)‖ ^ 2 = ‖w‖ ^ 2 + z.im ^ 2 * ‖(x : H)‖ ^ 2 := by
    rw [hsub]
    have h := @norm_sub_sq ℂ H _ _ _ w (((z.im : ℂ) * Complex.I) • (x : H))
    have hnorm : ‖((z.im : ℂ) * Complex.I) • (x : H)‖ ^ 2 = z.im ^ 2 * ‖(x : H)‖ ^ 2 := by
      rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
    have hre0 : (RCLike.re (⟪w, ((z.im : ℂ) * Complex.I) • (x : H)⟫_ℂ)) = 0 := horth_re
    nlinarith [sq (‖w - ((z.im : ℂ) * Complex.I) • (x : H)‖), sq ‖w‖,
      sq (‖((z.im : ℂ) * Complex.I) • (x : H)‖)]
  have h_le_sq : (|z.im| * ‖(x : H)‖) ^ 2 ≤ ‖A x - z • (x : H)‖ ^ 2 := by
    rw [mul_pow, sq_abs, hsq]
    linarith [sq_nonneg ‖w‖]
  exact le_of_sq_le_sq h_le_sq (norm_nonneg _)

end OperatorSpectralProps

section Resolvent

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}

omit [CompleteSpace H] in
private lemma norm_sum_sq_of_orth {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h0 : ⟪f a, ∑ i ∈ s, f i⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      exact horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ i ∈ s, f i) h0
    simp only [← sq] at hadd
    rw [hadd, ih (fun i hi j hj hij =>
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

private lemma norm_inv_sub_le (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖((c : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  have him : |z.im| ≤ ‖(c : ℂ) - z‖ := by
    have h1 : |((c : ℂ) - z).im| ≤ ‖(c : ℂ) - z‖ := Complex.abs_im_le_norm _
    simpa [Complex.sub_im, Complex.ofReal_im] using h1
  exact inv_anti₀ (abs_pos.mpr hz) him

private noncomputable def partA (N m : ℕ) (j : Fin (m + 1)) : ℝ :=
  -(N : ℝ) + 2 * (N : ℝ) * (j : ℝ) / ((m : ℝ) + 1)

private noncomputable def partB (N m : ℕ) (j : Fin (m + 1)) : ℝ :=
  -(N : ℝ) + 2 * (N : ℝ) * ((j : ℝ) + 1) / ((m : ℝ) + 1)

private noncomputable def partC (N m : ℕ) (j : Fin (m + 1)) : ℝ :=
  (partA N m j + partB N m j) / 2

private def partI (N m : ℕ) (j : Fin (m + 1)) : Set ℝ :=
  Set.Ico (partA N m j) (partB N m j)

private lemma partA_le_partB (N m : ℕ) (j : Fin (m + 1)) :
    partA N m j ≤ partB N m j := by
  dsimp [partA, partB]
  have h1 : 0 ≤ 2 * (N : ℝ) / ((m : ℝ) + 1) := by positivity
  linarith [show 2 * (N : ℝ) * ((j : ℝ) + 1) / ((m : ℝ) + 1) -
    2 * (N : ℝ) * (j : ℝ) / ((m : ℝ) + 1) = 2 * (N : ℝ) / ((m : ℝ) + 1) by ring]

private lemma partB_sub_partA (N m : ℕ) (j : Fin (m + 1)) :
    (partB N m j - partA N m j) / 2 = (N : ℝ) / ((m : ℝ) + 1) := by
  dsimp [partA, partB]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma partI_measurableSet (N m : ℕ) (j : Fin (m + 1)) :
    MeasurableSet (partI N m j) := measurableSet_Ico

private lemma partI_subset_Icc (N m : ℕ) (j : Fin (m + 1)) :
    partI N m j ⊆ Set.Icc (partA N m j) (partB N m j) := Set.Ico_subset_Icc_self

private lemma partI_pairwiseDisjoint (N m : ℕ) :
    ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint (partI N m) := by
  have hlt_disj : ∀ {j k : Fin (m + 1)}, j < k → Disjoint (partI N m j) (partI N m k) := by
    intro j k hlt
    refine Set.disjoint_left.mpr fun t htj htk => ?_
    have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    have hba : partB N m j ≤ partA N m k := by
      dsimp [partA, partB]
      have hm : 0 < (m : ℝ) + 1 := by positivity
      have hN : 0 ≤ 2 * (N : ℝ) := by positivity
      gcongr
    linarith [htj.2, htk.1]
  intro j _ k _ hjk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact hlt_disj hlt
  · exact (hjk rfl).elim
  · exact (hlt_disj hgt).symm

private lemma partI_disjoint_singleton (N m : ℕ) (j : Fin (m + 1)) :
    Disjoint ({(N : ℝ)} : Set ℝ) (partI N m j) := by
  refine Set.disjoint_singleton_left.mpr fun hmem => ?_
  have hj : (j : ℝ) + 1 ≤ (m : ℝ) + 1 := by
    have hjlt : (j : ℕ) + 1 ≤ m + 1 := j.isLt
    exact_mod_cast hjlt
  have hble : partB N m j ≤ (N : ℝ) := by
    dsimp [partB]
    have hm : 0 < (m : ℝ) + 1 := by positivity
    have h1 : 2 * (N : ℝ) * ((j : ℝ) + 1) / ((m : ℝ) + 1) ≤ 2 * (N : ℝ) := by
      rw [div_le_iff₀ hm]
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    linarith
  linarith [hmem.2]

private lemma partI_biUnion_eq (N m : ℕ) (hN : 1 ≤ N) :
    (⋃ j ∈ (Finset.univ : Finset (Fin (m + 1))), partI N m j) = Set.Ico (-(N : ℝ)) (N : ℝ) := by
  ext t
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, partI, Set.mem_Ico]
  constructor
  · rintro ⟨j, hjt1, hjt2⟩
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hjm : (j : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast j.isLt
    have ha : -(N : ℝ) ≤ partA N m j := by
      dsimp [partA]
      have : 0 ≤ 2 * (N : ℝ) * (j : ℝ) / ((m : ℝ) + 1) := by positivity
      linarith
    have hb : partB N m j ≤ (N : ℝ) := by
      dsimp [partB]
      have hm : 0 < (m : ℝ) + 1 := by positivity
      have h1 : 2 * (N : ℝ) * ((j : ℝ) + 1) / ((m : ℝ) + 1) ≤ 2 * (N : ℝ) := by
        rw [div_le_iff₀ hm]
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      linarith
    exact ⟨ha.trans hjt1, hjt2.trans_le hb⟩
  · rintro ⟨ht1, ht2⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let u : ℝ := (t + (N : ℝ)) * ((m : ℝ) + 1) / (2 * (N : ℝ))
    have hu_nn : 0 ≤ u := by
      dsimp [u]
      have : 0 ≤ t + (N : ℝ) := by linarith
      positivity
    have hu_lt : u < (m : ℝ) + 1 := by
      dsimp [u]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    let k : ℕ := Nat.floor u
    have hk_lt : k < m + 1 := by
      rw [← Nat.cast_lt (α := ℝ)]
      have hfl := Nat.floor_le hu_nn
      push_cast
      linarith
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · dsimp [partA]
      have hle : (k : ℝ) ≤ u := Nat.floor_le hu_nn
      dsimp [u] at hle
      have h1 : 2 * (N : ℝ) * (k : ℝ) / ((m : ℝ) + 1) ≤ t + (N : ℝ) := by
        rw [div_le_iff₀ hm_pos]
        rw [le_div_iff₀ (by positivity)] at hle
        linarith
      linarith
    · dsimp [partB]
      have hlt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
      dsimp [u] at hlt
      have h1 : t + (N : ℝ) < 2 * (N : ℝ) * ((k : ℝ) + 1) / ((m : ℝ) + 1) := by
        rw [lt_div_iff₀ hm_pos]
        rw [div_lt_iff₀ (by positivity)] at hlt
        linarith
      linarith

private lemma partI_union_singleton_eq (N m : ℕ) (hN : 1 ≤ N) :
    {(N : ℝ)} ∪ (⋃ j ∈ (Finset.univ : Finset (Fin (m + 1))), partI N m j) =
      Set.Icc (-(N : ℝ)) (N : ℝ) := by
  rw [partI_biUnion_eq N m hN]
  ext t
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity], le_rfl⟩
    · exact ⟨h1, h2.le⟩
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, hlt⟩

private lemma partC_dist_le (N m : ℕ) (j : Fin (m + 1)) {t : ℝ} (ht : t ∈ partI N m j) :
    |t - partC N m j| ≤ (N : ℝ) / ((m : ℝ) + 1) := by
  rw [abs_le]
  have h1 : partA N m j ≤ t := ht.1
  have h2 : t < partB N m j := ht.2
  have hrad := partB_sub_partA N m j
  dsimp [partC] at *
  constructor <;> linarith

private noncomputable def approxSeq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Set ℝ → (H →L[ℂ] H)) (z : ℂ) (N m : ℕ) (y : H) : H :=
  ((N : ℂ) - z)⁻¹ • E {(N : ℝ)} y +
    ∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ • E (partI N m j) y

private lemma approxSeq_mem_domain (hE : IsSpectralResolution E A)
    (z : ℂ) (N m : ℕ) (y : H) :
    approxSeq E z N m y ∈ A.domain := by
  refine A.domain.add_mem (A.domain.smul_mem _ ?_) (A.domain.sum_mem fun j _ => A.domain.smul_mem _ ?_)
  · exact mem_domain_of_E_subset_Icc hE N N _ (measurableSet_singleton _)
      (Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩) y
  · exact mem_domain_of_E_subset_Icc hE _ _ _ (partI_measurableSet N m j)
      (partI_subset_Icc N m j) y

private lemma approxSeq_tendsto_A_sub (hA : IsSelfAdjoint A) (hE : IsSpectralResolution E A)
    {z : ℂ} (hz : z.im ≠ 0) (N : ℕ) (hN : 1 ≤ N) (y : H) :
    Filter.Tendsto
      (fun m : ℕ => A ⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩ - z • approxSeq E z N m y)
      Filter.atTop (nhds (E (Set.Icc (-(N : ℝ)) (N : ℝ)) y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((N : ℝ) * ‖y‖ / (|z.im| * ε))
  refine ⟨M, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have hE_Icc : E (Set.Icc (-(N : ℝ)) (N : ℝ)) y =
      E {(N : ℝ)} y + ∑ j : Fin (m + 1), E (partI N m j) y := by
    rw [← partI_union_singleton_eq N m hN,
      E_add hE.measure _ _ (measurableSet_singleton _)
        (Finset.measurableSet_biUnion _ fun j _ => partI_measurableSet N m j)
        (Set.disjoint_iUnion₂_right.mpr fun j _ => partI_disjoint_singleton N m j) y,
      E_finset_biUnion hE.measure Finset.univ (partI N m) (fun j _ => partI_measurableSet N m j)
        (partI_pairwiseDisjoint N m) y]
  let hN_dom : (E {(N : ℝ)} y) ∈ A.domain :=
    mem_domain_of_E_subset_Icc hE N N _ (measurableSet_singleton _)
      (Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩) y
  let hI_dom : ∀ j : Fin (m + 1), E (partI N m j) y ∈ A.domain := fun j =>
    mem_domain_of_E_subset_Icc hE _ _ _ (partI_measurableSet N m j) (partI_subset_Icc N m j) y
  have hA_expand : A ⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩ =
      ((N : ℂ) - z)⁻¹ • A ⟨E {(N : ℝ)} y, hN_dom⟩ +
      ∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ • A ⟨E (partI N m j) y, hI_dom j⟩ := by
    let s0 : A.domain := ((N : ℂ) - z)⁻¹ • ⟨E {(N : ℝ)} y, hN_dom⟩
    let sf : Fin (m + 1) → A.domain := fun j =>
      ((partC N m j : ℂ) - z)⁻¹ • ⟨E (partI N m j) y, hI_dom j⟩
    have hdom_eq : (⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩ : A.domain) =
        s0 + ∑ j : Fin (m + 1), sf j := by
      apply Subtype.ext
      simp [approxSeq, s0, sf, AddSubmonoidClass.coe_finsetSum]
    rw [hdom_eq, A.map_add, linearPMap_map_sum A]
    simp only [s0, sf, A.map_smul]
  have h_sing_err : A ⟨E {(N : ℝ)} y, hN_dom⟩ - (N : ℂ) • E {(N : ℝ)} y = 0 := by
    have hb := norm_A_sub_smul_le hA hE N N le_rfl {(N : ℝ)} (measurableSet_singleton _)
      (Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩) (E {(N : ℝ)} y) hN_dom
      (E_idem hE.measure _ (measurableSet_singleton _) y)
    have hmid : ((N : ℝ) + (N : ℝ)) / 2 = (N : ℝ) := by ring
    have hrad : ((N : ℝ) - (N : ℝ)) / 2 = 0 := by ring
    rw [hmid, hrad, zero_mul] at hb
    have hb' : A ⟨E {(N : ℝ)} y, hN_dom⟩ - (N : ℂ) • E {(N : ℝ)} y = 0 :=
      norm_le_zero_iff.mp (by simpa using hb)
    exact hb'
  have hN_ne : (N : ℂ) - z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [hz] at him
  have hC_ne : ∀ j : Fin (m + 1), (partC N m j : ℂ) - z ≠ 0 := fun j h0 => by
    have him := congrArg Complex.im h0
    simp [hz] at him
  have h_sing_cancel : ((N : ℂ) - z)⁻¹ • A ⟨E {(N : ℝ)} y, hN_dom⟩ -
      z • (((N : ℂ) - z)⁻¹ • E {(N : ℝ)} y) - E {(N : ℝ)} y = 0 := by
    have h_alg : ((N : ℂ) - z)⁻¹ • A ⟨E {(N : ℝ)} y, hN_dom⟩ -
        z • (((N : ℂ) - z)⁻¹ • E {(N : ℝ)} y) - E {(N : ℝ)} y =
        ((N : ℂ) - z)⁻¹ • (A ⟨E {(N : ℝ)} y, hN_dom⟩ - (N : ℂ) • E {(N : ℝ)} y) := by
      have hcoef : z * ((N : ℂ) - z)⁻¹ + 1 = ((N : ℂ) - z)⁻¹ * (N : ℂ) := by
        field_simp [hN_ne]
        ring
      calc ((N : ℂ) - z)⁻¹ • A ⟨E {(N : ℝ)} y, hN_dom⟩ -
            z • (((N : ℂ) - z)⁻¹ • E {(N : ℝ)} y) - E {(N : ℝ)} y
          = ((N : ℂ) - z)⁻¹ • A ⟨E {(N : ℝ)} y, hN_dom⟩ -
            ((z * ((N : ℂ) - z)⁻¹ + 1) • E {(N : ℝ)} y) := by
              rw [smul_smul, sub_sub]
              congr 1
              module
        _ = ((N : ℂ) - z)⁻¹ • A ⟨E {(N : ℝ)} y, hN_dom⟩ -
            (((N : ℂ) - z)⁻¹ * (N : ℂ)) • E {(N : ℝ)} y := by
              rw [hcoef]
        _ = ((N : ℂ) - z)⁻¹ • (A ⟨E {(N : ℝ)} y, hN_dom⟩ - (N : ℂ) • E {(N : ℝ)} y) := by
              rw [← smul_smul, ← smul_sub]
    rw [h_alg, h_sing_err, smul_zero]
  let err : Fin (m + 1) → H := fun j =>
    ((partC N m j : ℂ) - z)⁻¹ •
      (A ⟨E (partI N m j) y, hI_dom j⟩ - (partC N m j : ℂ) • E (partI N m j) y)
  have h_diff_eq : A ⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩ -
      z • approxSeq E z N m y - E (Set.Icc (-(N : ℝ)) (N : ℝ)) y =
      ∑ j : Fin (m + 1), err j := by
    rw [hA_expand, hE_Icc]
    dsimp [approxSeq]
    rw [smul_add, Finset.smul_sum]
    have h_term : ∀ j : Fin (m + 1),
        ((partC N m j : ℂ) - z)⁻¹ • A ⟨E (partI N m j) y, hI_dom j⟩ -
        z • (((partC N m j : ℂ) - z)⁻¹ • E (partI N m j) y) - E (partI N m j) y = err j := by
      intro j
      dsimp [err]
      have hcoef : z * ((partC N m j : ℂ) - z)⁻¹ + 1 =
          ((partC N m j : ℂ) - z)⁻¹ * (partC N m j : ℂ) := by
        field_simp [hC_ne j]
        ring
      calc ((partC N m j : ℂ) - z)⁻¹ • A ⟨E (partI N m j) y, hI_dom j⟩ -
            z • (((partC N m j : ℂ) - z)⁻¹ • E (partI N m j) y) - E (partI N m j) y
          = ((partC N m j : ℂ) - z)⁻¹ • A ⟨E (partI N m j) y, hI_dom j⟩ -
            ((z * ((partC N m j : ℂ) - z)⁻¹ + 1) • E (partI N m j) y) := by
              rw [smul_smul, sub_sub]
              congr 1
              module
        _ = ((partC N m j : ℂ) - z)⁻¹ • A ⟨E (partI N m j) y, hI_dom j⟩ -
            (((partC N m j : ℂ) - z)⁻¹ * (partC N m j : ℂ)) • E (partI N m j) y := by
              rw [hcoef]
        _ = ((partC N m j : ℂ) - z)⁻¹ •
              (A ⟨E (partI N m j) y, hI_dom j⟩ - (partC N m j : ℂ) • E (partI N m j) y) := by
              rw [← smul_smul, ← smul_sub]
    have hsplit : (((N : ℂ) - z)⁻¹ • A ⟨E {(N : ℝ)} y, hN_dom⟩ +
        ∑ j, ((partC N m j : ℂ) - z)⁻¹ • A ⟨E (partI N m j) y, hI_dom j⟩) -
        (z • (((N : ℂ) - z)⁻¹ • E {(N : ℝ)} y) +
        ∑ j, z • (((partC N m j : ℂ) - z)⁻¹ • E (partI N m j) y)) -
        (E {(N : ℝ)} y + ∑ j, E (partI N m j) y) =
        (((N : ℂ) - z)⁻¹ • A ⟨E {(N : ℝ)} y, hN_dom⟩ -
          z • (((N : ℂ) - z)⁻¹ • E {(N : ℝ)} y) - E {(N : ℝ)} y) +
        ∑ j, (((partC N m j : ℂ) - z)⁻¹ • A ⟨E (partI N m j) y, hI_dom j⟩ -
          z • (((partC N m j : ℂ) - z)⁻¹ • E (partI N m j) y) - E (partI N m j) y) := by
      simp only [Finset.sum_sub_distrib]
      abel
    rw [hsplit, h_sing_cancel, zero_add]
    exact Finset.sum_congr rfl fun j _ => h_term j
  have h_err_fix : ∀ j : Fin (m + 1), E (partI N m j) (err j) = err j := by
    intro j
    dsimp [err]
    rw [map_smul, map_sub, ContinuousLinearMap.map_smul_of_tower,
      E_commute_A_apply hE _ (partI_measurableSet N m j)]
    simp only [E_idem hE.measure _ (partI_measurableSet N m j)]
  have h_err_orth : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), j ≠ k → ⟪err j, err k⟫_ℂ = 0 := by
    intro j _ k _ hjk
    rw [← h_err_fix j, ← h_err_fix k]
    exact E_disjoint_inner hE.measure _ _ (partI_measurableSet N m j) (partI_measurableSet N m k)
      (partI_pairwiseDisjoint N m (Finset.mem_coe.mpr (Finset.mem_univ j))
        (Finset.mem_coe.mpr (Finset.mem_univ k)) hjk) _ _
  have h_sum_sq : ‖∑ j : Fin (m + 1), err j‖ ^ 2 = ∑ j : Fin (m + 1), ‖err j‖ ^ 2 :=
    norm_sum_sq_of_orth Finset.univ err h_err_orth
  have h_err_bound : ∀ j : Fin (m + 1),
      ‖err j‖ ≤ |z.im|⁻¹ * (((N : ℝ) / ((m : ℝ) + 1)) * ‖E (partI N m j) y‖) := by
    intro j
    dsimp [err]
    rw [norm_smul]
    have hb1 := norm_inv_sub_le (partC N m j) hz
    have hb2 := norm_A_sub_smul_le hA hE (partA N m j) (partB N m j) (partA_le_partB N m j)
      (partI N m j) (partI_measurableSet N m j) (partI_subset_Icc N m j)
      (E (partI N m j) y) (hI_dom j) (E_idem hE.measure _ (partI_measurableSet N m j) y)
    have hmid : (partA N m j + partB N m j) / 2 = partC N m j := rfl
    rw [hmid, partB_sub_partA] at hb2
    exact mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
  have h_E_sum_sq : ∑ j : Fin (m + 1), ‖E (partI N m j) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h_orth : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
        ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), j ≠ k →
          ⟪E (partI N m j) y, E (partI N m k) y⟫_ℂ = 0 := by
      intro j _ k _ hjk
      exact E_disjoint_inner hE.measure _ _ (partI_measurableSet N m j) (partI_measurableSet N m k)
        (partI_pairwiseDisjoint N m (Finset.mem_coe.mpr (Finset.mem_univ j))
          (Finset.mem_coe.mpr (Finset.mem_univ k)) hjk) y y
    rw [← norm_sum_sq_of_orth Finset.univ (fun j => E (partI N m j) y) h_orth,
      ← E_finset_biUnion hE.measure Finset.univ (partI N m) (fun j _ => partI_measurableSet N m j)
        (partI_pairwiseDisjoint N m) y]
    have hle := E_norm_le hE.measure
      (⋃ j ∈ (Finset.univ : Finset (Fin (m + 1))), partI N m j)
      (Finset.measurableSet_biUnion Finset.univ fun j _ => partI_measurableSet N m j) y
    nlinarith [norm_nonneg y, norm_nonneg (E (⋃ j ∈ Finset.univ, partI N m j) y)]
  have h_total_sq : ‖∑ j : Fin (m + 1), err j‖ ^ 2 ≤
      (|z.im|⁻¹ * ((N : ℝ) / ((m : ℝ) + 1)) * ‖y‖) ^ 2 := by
    rw [h_sum_sq]
    calc ∑ j : Fin (m + 1), ‖err j‖ ^ 2
        ≤ ∑ j : Fin (m + 1), (|z.im|⁻¹ * (((N : ℝ) / ((m : ℝ) + 1)) * ‖E (partI N m j) y‖)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := h_err_bound j
          nlinarith [norm_nonneg (err j)]
      _ = (|z.im|⁻¹ * ((N : ℝ) / ((m : ℝ) + 1))) ^ 2 * ∑ j : Fin (m + 1), ‖E (partI N m j) y‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (|z.im|⁻¹ * ((N : ℝ) / ((m : ℝ) + 1))) ^ 2 * ‖y‖ ^ 2 := by
          gcongr
      _ = (|z.im|⁻¹ * ((N : ℝ) / ((m : ℝ) + 1)) * ‖y‖) ^ 2 := by ring
  have h_total : ‖∑ j : Fin (m + 1), err j‖ ≤ |z.im|⁻¹ * ((N : ℝ) / ((m : ℝ) + 1)) * ‖y‖ :=
    le_of_sq_le_sq h_total_sq (by positivity)
  rw [h_diff_eq]
  refine h_total.trans_lt ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_gt : (N : ℝ) * ‖y‖ / (|z.im| * ε) < (m : ℝ) + 1 := by
    have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h_zim_pos : 0 < |z.im| := abs_pos.mpr hz
  rw [div_lt_iff₀ (by positivity)] at hm_gt
  calc |z.im|⁻¹ * ((N : ℝ) / ((m : ℝ) + 1)) * ‖y‖
      = (N : ℝ) * ‖y‖ / (|z.im| * ((m : ℝ) + 1)) := by
        field_simp [h_zim_pos.ne', hm_pos.ne']
    _ < ε := by
      rw [div_lt_iff₀ (by positivity)]
      linarith

private lemma exists_resolvent_Icc (hA : IsSelfAdjoint A) (hE : IsSpectralResolution E A)
    {z : ℂ} (hz : z.im ≠ 0) (N : ℕ) (hN : 1 ≤ N) (y : H) :
    ∃ xN : A.domain, A xN - z • (xN : H) = E (Set.Icc (-(N : ℝ)) (N : ℝ)) y ∧
      Filter.Tendsto (fun m => approxSeq E z N m y) Filter.atTop (nhds (xN : H)) := by
  have hT_sub := approxSeq_tendsto_A_sub hA hE hz N hN y
  have hC_sub : CauchySeq (fun m : ℕ =>
      A ⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩ - z • approxSeq E z N m y) :=
    hT_sub.cauchySeq
  have hC_seq : CauchySeq (fun m : ℕ => approxSeq E z N m y) := by
    rw [Metric.cauchySeq_iff] at hC_sub ⊢
    intro ε hε
    have hzim_pos : 0 < |z.im| := abs_pos.mpr hz
    obtain ⟨K, hK⟩ := hC_sub (|z.im| * ε) (mul_pos hzim_pos hε)
    refine ⟨K, fun m hm k hk => ?_⟩
    have hdiff := norm_le_norm_A_sub hE z
      (⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩ -
       ⟨approxSeq E z N k y, approxSeq_mem_domain hE z N k y⟩)
    have h1 : A (⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩ -
        ⟨approxSeq E z N k y, approxSeq_mem_domain hE z N k y⟩) -
        z • (approxSeq E z N m y - approxSeq E z N k y) =
        (A ⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩ - z • approxSeq E z N m y) -
        (A ⟨approxSeq E z N k y, approxSeq_mem_domain hE z N k y⟩ - z • approxSeq E z N k y) := by
      rw [A.map_sub]
      module
    simp only [Submodule.coe_sub] at hdiff
    rw [h1] at hdiff
    have hdist := hK m hm k hk
    rw [dist_eq_norm] at hdist ⊢
    nlinarith
  obtain ⟨x, hx_tend⟩ := cauchySeq_tendsto_of_complete hC_seq
  have hA_tend : Filter.Tendsto (fun m : ℕ => A ⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩)
      Filter.atTop (nhds (E (Set.Icc (-(N : ℝ)) (N : ℝ)) y + z • x)) := by
    have hadd := hT_sub.add ((tendsto_const_nhds (x := z)).smul hx_tend)
    simpa [sub_add_cancel] using hadd
  have hpair_tend : Filter.Tendsto (fun m : ℕ =>
      (approxSeq E z N m y, A ⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩))
      Filter.atTop (nhds (x, E (Set.Icc (-(N : ℝ)) (N : ℝ)) y + z • x)) :=
    hx_tend.prodMk_nhds hA_tend
  have hmem_graph : (x, E (Set.Icc (-(N : ℝ)) (N : ℝ)) y + z • x) ∈ (A.graph : Set (H × H)) :=
    (A_isClosed hA hE).mem_of_tendsto hpair_tend (Filter.Eventually.of_forall fun m =>
      (A.mem_graph_iff).mpr ⟨⟨approxSeq E z N m y, approxSeq_mem_domain hE z N m y⟩, rfl, rfl⟩)
  obtain ⟨xdom, hx1, hx2⟩ := (A.mem_graph_iff).mp hmem_graph
  have hx1' : (xdom : H) = x := hx1
  have hx_mem : x ∈ A.domain := by
    rw [← hx1']
    exact xdom.2
  have hAx_eq : A ⟨x, hx_mem⟩ = E (Set.Icc (-(N : ℝ)) (N : ℝ)) y + z • x := by
    have hsub : (⟨x, hx_mem⟩ : A.domain) = xdom := Subtype.ext hx1'.symm
    rw [hsub]
    exact hx2
  refine ⟨⟨x, hx_mem⟩, ?_, hx_tend⟩
  rw [hAx_eq, add_sub_cancel_right]

private lemma exists_resolvent (hA : IsSelfAdjoint A) (hE : IsSpectralResolution E A)
    {z : ℂ} (hz : z.im ≠ 0) (y : H) :
    ∃ x : A.domain, A x - z • (x : H) = y ∧
      ∀ (xN : ℕ → A.domain),
        (∀ N : ℕ, 1 ≤ N → A (xN N) - z • (xN N : H) = E (Set.Icc (-(N : ℝ)) (N : ℝ)) y) →
        Filter.Tendsto (fun N => (xN N : H)) Filter.atTop (nhds (x : H)) := by
  classical
  let pickN : ℕ → A.domain := fun N =>
    if hN : 1 ≤ N then (exists_resolvent_Icc hA hE hz N hN y).choose else 0
  have hpickN : ∀ N : ℕ, 1 ≤ N → A (pickN N) - z • (pickN N : H) = E (Set.Icc (-(N : ℝ)) (N : ℝ)) y := by
    intro N hN
    dsimp [pickN]
    rw [dif_pos hN]
    exact (exists_resolvent_Icc hA hE hz N hN y).choose_spec.1
  have hT_E : Filter.Tendsto (fun N : ℕ => A (pickN N) - z • (pickN N : H)) Filter.atTop (nhds y) := by
    refine (E_Icc_tendsto hE.measure y).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hpickN N hN).symm
  have hC_pick : CauchySeq (fun N : ℕ => (pickN N : H)) := by
    have hC_sub := hT_E.cauchySeq
    rw [Metric.cauchySeq_iff] at hC_sub ⊢
    intro ε hε
    have hzim_pos : 0 < |z.im| := abs_pos.mpr hz
    obtain ⟨K, hK⟩ := hC_sub (|z.im| * ε) (mul_pos hzim_pos hε)
    refine ⟨K, fun m hm k hk => ?_⟩
    have hdiff := norm_le_norm_A_sub hE z (pickN m - pickN k)
    have h1 : A (pickN m - pickN k) - z • ((pickN m : H) - (pickN k : H)) =
        (A (pickN m) - z • (pickN m : H)) - (A (pickN k) - z • (pickN k : H)) := by
      rw [A.map_sub]
      module
    simp only [Submodule.coe_sub] at hdiff
    rw [h1] at hdiff
    have hdist := hK m hm k hk
    rw [dist_eq_norm] at hdist ⊢
    nlinarith
  obtain ⟨x, hx_tend⟩ := cauchySeq_tendsto_of_complete hC_pick
  have hA_tend : Filter.Tendsto (fun N : ℕ => A (pickN N)) Filter.atTop (nhds (y + z • x)) := by
    have hadd := hT_E.add ((tendsto_const_nhds (x := z)).smul hx_tend)
    simpa [sub_add_cancel] using hadd
  have hpair_tend : Filter.Tendsto (fun N : ℕ => ((pickN N : H), A (pickN N)))
      Filter.atTop (nhds (x, y + z • x)) := hx_tend.prodMk_nhds hA_tend
  have hmem_graph : (x, y + z • x) ∈ (A.graph : Set (H × H)) :=
    (A_isClosed hA hE).mem_of_tendsto hpair_tend (Filter.Eventually.of_forall fun N =>
      (A.mem_graph_iff).mpr ⟨pickN N, rfl, rfl⟩)
  obtain ⟨xdom, hx1, hx2⟩ := (A.mem_graph_iff).mp hmem_graph
  have hx1' : (xdom : H) = x := hx1
  have hx_mem : x ∈ A.domain := by
    rw [← hx1']
    exact xdom.2
  have hAx_eq : A ⟨x, hx_mem⟩ = y + z • x := by
    have hsub : (⟨x, hx_mem⟩ : A.domain) = xdom := Subtype.ext hx1'.symm
    rw [hsub]
    exact hx2
  refine ⟨⟨x, hx_mem⟩, ?_, fun xN hxN => ?_⟩
  · rw [hAx_eq, add_sub_cancel_right]
  · refine hx_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hdiff := norm_le_norm_A_sub hE z (pickN N - xN N)
    have h0 : A (pickN N - xN N) - z • ((pickN N : H) - (xN N : H)) = 0 := by
      rw [A.map_sub]
      have hsub : A (pickN N) - z • (pickN N : H) - (A (xN N) - z • (xN N : H)) = 0 := by
        rw [hpickN N hN, hxN N hN, sub_self]
      convert hsub using 1
      module
    simp only [Submodule.coe_sub] at hdiff
    rw [h0, norm_zero] at hdiff
    have hzim_pos : 0 < |z.im| := abs_pos.mpr hz
    have hzero : ‖(pickN N : H) - (xN N : H)‖ = 0 := by
      nlinarith [norm_nonneg ((pickN N : H) - (xN N : H))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma resolvent_unique (hE : IsSpectralResolution E A)
    {z : ℂ} (hz : z.im ≠ 0) {x₁ x₂ : A.domain} {y : H}
    (h1 : A x₁ - z • (x₁ : H) = y) (h2 : A x₂ - z • (x₂ : H) = y) :
    (x₁ : H) = (x₂ : H) := by
  have hdiff := norm_le_norm_A_sub hE z (x₁ - x₂)
  have h0 : A (x₁ - x₂) - z • ((x₁ - x₂ : A.domain) : H) = 0 := by
    rw [A.map_sub, Submodule.coe_sub]
    have hs : A x₁ - z • (x₁ : H) - (A x₂ - z • (x₂ : H)) = 0 := by rw [h1, h2, sub_self]
    convert hs using 1
    module
  rw [h0, norm_zero] at hdiff
  have hzim_pos : 0 < |z.im| := abs_pos.mpr hz
  have hzero : ‖((x₁ - x₂ : A.domain) : H)‖ = 0 := by
    nlinarith [norm_nonneg ((x₁ - x₂ : A.domain) : H)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma B_commute_resolvent (hE : IsSpectralResolution E A)
    (B : H →L[ℂ] H)
    (hBA : ∀ x : A.domain, ∃ hx : B (x : H) ∈ A.domain, B (A x) = A ⟨B (x : H), hx⟩)
    {z : ℂ} (hz : z.im ≠ 0) {y : H} {x w : A.domain}
    (hx : A x - z • (x : H) = y) (hw : A w - z • (w : H) = B y) :
    B (x : H) = (w : H) := by
  obtain ⟨hBx, hBAx⟩ := hBA x
  have hBx_eq : A ⟨B (x : H), hBx⟩ - z • B (x : H) = B y := by
    rw [← hBAx, ← map_smul, ← map_sub, hx]
  exact resolvent_unique hE hz hBx_eq hw

private lemma integral_approxSeq_tendsto (ρ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure ρ] {z : ℂ} (hz : z.im ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun m : ℕ => ((N : ℂ) - z)⁻¹ * (ρ.real {(N : ℝ)} : ℂ) +
        ∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ * (ρ.real (partI N m j) : ℂ))
      Filter.atTop
      (nhds (∫ t : ℝ, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t ∂ρ)) := by
  let fn : ℕ → ℝ → ℂ := fun m t =>
    ({(N : ℝ)} : Set ℝ).indicator (fun _ => ((N : ℂ) - z)⁻¹) t +
      ∑ j : Fin (m + 1), (partI N m j).indicator (fun _ => ((partC N m j : ℂ) - z)⁻¹) t
  have hfn_int : ∀ m : ℕ, ∫ t : ℝ, fn m t ∂ρ =
      ((N : ℂ) - z)⁻¹ * (ρ.real {(N : ℝ)} : ℂ) +
        ∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ * (ρ.real (partI N m j) : ℂ) := by
    intro m
    have hi0 : MeasureTheory.Integrable
        (({(N : ℝ)} : Set ℝ).indicator (fun _ : ℝ => ((N : ℂ) - z)⁻¹)) ρ :=
      (MeasureTheory.integrable_const _).indicator (measurableSet_singleton _)
    have hij : ∀ j : Fin (m + 1), MeasureTheory.Integrable
        ((partI N m j).indicator (fun _ : ℝ => ((partC N m j : ℂ) - z)⁻¹)) ρ := fun j =>
      (MeasureTheory.integrable_const _).indicator (partI_measurableSet N m j)
    have hsum_int : MeasureTheory.Integrable
        (fun t : ℝ => ∑ j : Fin (m + 1),
          (partI N m j).indicator (fun _ : ℝ => ((partC N m j : ℂ) - z)⁻¹) t) ρ :=
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ => hij j
    dsimp [fn]
    erw [MeasureTheory.integral_add hi0 hsum_int]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ => hij j,
      MeasureTheory.integral_indicator (measurableSet_singleton _),
      MeasureTheory.setIntegral_const, Complex.real_smul, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_indicator (partI_measurableSet N m j),
      MeasureTheory.setIntegral_const, Complex.real_smul, mul_comm]
  have hfn_meas : ∀ m : ℕ, MeasureTheory.AEStronglyMeasurable (fn m) ρ := by
    intro m
    have hi0 : MeasureTheory.Integrable
        (({(N : ℝ)} : Set ℝ).indicator (fun _ : ℝ => ((N : ℂ) - z)⁻¹)) ρ :=
      (MeasureTheory.integrable_const _).indicator (measurableSet_singleton _)
    have hsum_int : MeasureTheory.Integrable
        (fun t : ℝ => ∑ j : Fin (m + 1),
          (partI N m j).indicator (fun _ : ℝ => ((partC N m j : ℂ) - z)⁻¹) t) ρ :=
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
        (MeasureTheory.integrable_const _).indicator (partI_measurableSet N m j)
    exact hi0.aestronglyMeasurable.add hsum_int.aestronglyMeasurable
  have hfn_bound : ∀ m : ℕ, ∀ t : ℝ, ‖fn m t‖ ≤ |z.im|⁻¹ := by
    intro m t
    dsimp [fn]
    by_cases htN : t = (N : ℝ)
    · subst htN
      have hnot : ∀ j : Fin (m + 1), (N : ℝ) ∉ partI N m j := fun j hj =>
        Set.disjoint_left.mp (partI_disjoint_singleton N m j) (Set.mem_singleton (N : ℝ)) hj
      simp only [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem (hnot _),
        Finset.sum_const_zero, add_zero]
      exact norm_inv_sub_le N hz
    · have h0 : ({(N : ℝ)} : Set ℝ).indicator (fun _ => ((N : ℂ) - z)⁻¹) t = 0 :=
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr htN) _
      rw [h0, zero_add]
      by_cases hex : ∃ j : Fin (m + 1), t ∈ partI N m j
      · obtain ⟨j0, hj0⟩ := hex
        have huniq : ∀ j : Fin (m + 1), j ≠ j0 → t ∉ partI N m j := fun j hne hj =>
          Set.disjoint_left.mp (partI_pairwiseDisjoint N m (Finset.mem_coe.mpr (Finset.mem_univ j))
            (Finset.mem_coe.mpr (Finset.mem_univ j0)) hne) hj hj0
        have hsum_eq : ∑ j : Fin (m + 1),
            (partI N m j).indicator (fun _ : ℝ => ((partC N m j : ℂ) - z)⁻¹) t =
            ((partC N m j0 : ℂ) - z)⁻¹ := by
          rw [Finset.sum_eq_single j0 (fun j _ hj => Set.indicator_of_notMem (huniq j hj) _)
            (fun h => (h (Finset.mem_univ j0)).elim)]
          exact Set.indicator_of_mem hj0 _
        rw [hsum_eq]
        exact norm_inv_sub_le (partC N m j0) hz
      · push Not at hex
        have hsum_eq : ∑ j : Fin (m + 1),
            (partI N m j).indicator (fun _ : ℝ => ((partC N m j : ℂ) - z)⁻¹) t = 0 :=
          Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hex j) _
        rw [hsum_eq, norm_zero]
        positivity
  have hfn_tend : ∀ t : ℝ, Filter.Tendsto (fun m => fn m t) Filter.atTop
      (nhds ((Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t)) := by
    intro t
    by_cases ht_mem : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
    · rw [Set.indicator_of_mem ht_mem]
      rcases eq_or_lt_of_le ht_mem.2 with rfl | ht_lt
      · have hconst : ∀ m : ℕ, fn m (N : ℝ) = ((N : ℂ) - z)⁻¹ := by
          intro m
          dsimp [fn]
          have hnot : ∀ j : Fin (m + 1), (N : ℝ) ∉ partI N m j := fun j hj =>
            Set.disjoint_left.mp (partI_disjoint_singleton N m j) (Set.mem_singleton (N : ℝ)) hj
          simp [hnot]
        simp_rw [hconst]
        exact tendsto_const_nhds
      · have ht_Ico : t ∈ Set.Ico (-(N : ℝ)) (N : ℝ) := ⟨ht_mem.1, ht_lt⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        have ht_ne : (t : ℂ) - z ≠ 0 := fun h0 => by
          have him := congrArg Complex.im h0
          simp [hz] at him
        have hcont : ContinuousAt (fun r : ℝ => ((r : ℂ) - z)⁻¹) t :=
          (Complex.continuous_ofReal.sub continuous_const).continuousAt.inv₀ ht_ne
        rw [Metric.continuousAt_iff] at hcont
        obtain ⟨δ, hδ, hδ_imp⟩ := hcont ε hε
        obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / δ)
        refine ⟨M, fun m hm => ?_⟩
        have ht_ex : ∃ j : Fin (m + 1), t ∈ partI N m j := by
          have hbu := partI_biUnion_eq N m hN
          rw [← hbu] at ht_Ico
          simpa using ht_Ico
        obtain ⟨j0, hj0⟩ := ht_ex
        have hfn_val : fn m t = ((partC N m j0 : ℂ) - z)⁻¹ := by
          dsimp [fn]
          have hnot : t ≠ (N : ℝ) := ht_lt.ne
          have huniq : ∀ j : Fin (m + 1), j ≠ j0 → t ∉ partI N m j := fun j hne hj =>
            Set.disjoint_left.mp (partI_pairwiseDisjoint N m (Finset.mem_coe.mpr (Finset.mem_univ j))
              (Finset.mem_coe.mpr (Finset.mem_univ j0)) hne) hj hj0
          rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hnot) _, zero_add,
            Finset.sum_eq_single j0 (fun j _ hj => Set.indicator_of_notMem (huniq j hj) _)
              (fun h => (h (Finset.mem_univ j0)).elim),
            Set.indicator_of_mem hj0 _]
        rw [hfn_val]
        refine hδ_imp ?_
        rw [Real.dist_eq, abs_sub_comm]
        have hd := partC_dist_le N m j0 hj0
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hm_gt : (N : ℝ) / δ < (m : ℝ) + 1 := by
          have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hlt_δ : (N : ℝ) / ((m : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ hδ] at hm_gt
          rw [div_lt_iff₀ hm_pos]
          linarith
        exact hd.trans_lt hlt_δ
    · rw [Set.indicator_of_notMem ht_mem]
      have hzero : ∀ m : ℕ, fn m t = 0 := by
        intro m
        dsimp [fn]
        have hnotN : t ≠ (N : ℝ) := fun h => ht_mem (h ▸ ⟨by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity], le_rfl⟩)
        have hnotI : ∀ j : Fin (m + 1), t ∉ partI N m j := fun j hj => by
          apply ht_mem
          rw [← partI_union_singleton_eq N m hN]
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩)
        simp [hnotN, hnotI]
      simp_rw [hzero]
      exact tendsto_const_nhds
  have ht := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ => |z.im|⁻¹) hfn_meas (MeasureTheory.integrable_const _)
    (fun m => Filter.Eventually.of_forall (hfn_bound m))
    (Filter.Eventually.of_forall hfn_tend)
  simpa only [hfn_int] using ht

private lemma integral_indicator_Icc_tendsto (ρ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure ρ] {z : ℂ} (hz : z.im ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ => ∫ t : ℝ, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t ∂ρ)
      Filter.atTop (nhds (∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ρ)) := by
  let gn : ℕ → ℝ → ℂ := fun N t =>
    (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t
  have hgn_meas : ∀ N : ℕ, MeasureTheory.AEStronglyMeasurable (gn N) ρ := fun N =>
    (((Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h0 => by
      have him := congrArg Complex.im h0
      simp [hz] at him).aestronglyMeasurable).indicator measurableSet_Icc
  have hgn_bound : ∀ N : ℕ, ∀ t : ℝ, ‖gn N t‖ ≤ |z.im|⁻¹ := by
    intro N t
    dsimp [gn]
    by_cases ht : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
    · rw [Set.indicator_of_mem ht]
      exact norm_inv_sub_le t hz
    · rw [Set.indicator_of_notMem ht, norm_zero]
      positivity
  have hgn_tend : ∀ t : ℝ, Filter.Tendsto (fun N => gn N t) Filter.atTop (nhds (((t : ℂ) - z)⁻¹)) := by
    intro t
    obtain ⟨N0, hN0⟩ := exists_nat_ge |t|
    refine tendsto_atTop_of_eventually_const (i₀ := N0) fun N hN => ?_
    have hle : |t| ≤ (N : ℝ) := hN0.trans (by exact_mod_cast hN)
    dsimp [gn]
    rw [Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp hle))]
  exact MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ => |z.im|⁻¹) hgn_meas (MeasureTheory.integrable_const _)
    (fun N => Filter.Eventually.of_forall (hgn_bound N))
    (Filter.Eventually.of_forall hgn_tend)

private lemma resolvent_inner_eq (hA : IsSelfAdjoint A) (hE : IsSpectralResolution E A)
    {z : ℂ} (hz : z.im ≠ 0) (u y : H) (x : A.domain) (hx : A x - z • (x : H) = y) :
    4 * ⟪u, (x : H)⟫_ℂ =
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(spectralMeasure hE.measure (u + y)) -
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(spectralMeasure hE.measure (u - y)) -
      Complex.I * ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(spectralMeasure hE.measure (u + Complex.I • y)) +
      Complex.I * ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(spectralMeasure hE.measure (u - Complex.I • y)) := by
  classical
  let pickN : ℕ → A.domain := fun N =>
    if hN : 1 ≤ N then (exists_resolvent_Icc hA hE hz N hN y).choose else 0
  have hpickN_eq : ∀ N : ℕ, 1 ≤ N →
      A (pickN N) - z • (pickN N : H) = E (Set.Icc (-(N : ℝ)) (N : ℝ)) y := by
    intro N hN
    dsimp [pickN]
    rw [dif_pos hN]
    exact (exists_resolvent_Icc hA hE hz N hN y).choose_spec.1
  have hpickN_tend : ∀ N : ℕ, 1 ≤ N →
      Filter.Tendsto (fun m => approxSeq E z N m y) Filter.atTop (nhds (pickN N : H)) := by
    intro N hN
    dsimp [pickN]
    rw [dif_pos hN]
    exact (exists_resolvent_Icc hA hE hz N hN y).choose_spec.2
  have hN_formula : ∀ N : ℕ, 1 ≤ N →
      4 * ⟪u, (pickN N : H)⟫_ℂ =
        (∫ t : ℝ, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t
          ∂(spectralMeasure hE.measure (u + y))) -
        (∫ t : ℝ, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t
          ∂(spectralMeasure hE.measure (u - y))) -
        Complex.I * (∫ t : ℝ, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t
          ∂(spectralMeasure hE.measure (u + Complex.I • y))) +
        Complex.I * (∫ t : ℝ, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t
          ∂(spectralMeasure hE.measure (u - Complex.I • y))) := by
    intro N hN
    have hlhs : Filter.Tendsto (fun m => 4 * ⟪u, approxSeq E z N m y⟫_ℂ)
        Filter.atTop (nhds (4 * ⟪u, (pickN N : H)⟫_ℂ)) := by
      have hcont : Continuous (fun v : H => 4 * ⟪u, v⟫_ℂ) :=
        continuous_const.mul (continuous_const.inner continuous_id)
      exact hcont.continuousAt.tendsto.comp (hpickN_tend N hN)
    have hm_eq : ∀ m : ℕ, 4 * ⟪u, approxSeq E z N m y⟫_ℂ =
        (((N : ℂ) - z)⁻¹ * ((spectralMeasure hE.measure (u + y)).real {(N : ℝ)} : ℂ) +
          ∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ *
            ((spectralMeasure hE.measure (u + y)).real (partI N m j) : ℂ)) -
        (((N : ℂ) - z)⁻¹ * ((spectralMeasure hE.measure (u - y)).real {(N : ℝ)} : ℂ) +
          ∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ *
            ((spectralMeasure hE.measure (u - y)).real (partI N m j) : ℂ)) -
        Complex.I * (((N : ℂ) - z)⁻¹ * ((spectralMeasure hE.measure (u + Complex.I • y)).real {(N : ℝ)} : ℂ) +
          ∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ *
            ((spectralMeasure hE.measure (u + Complex.I • y)).real (partI N m j) : ℂ)) +
        Complex.I * (((N : ℂ) - z)⁻¹ * ((spectralMeasure hE.measure (u - Complex.I • y)).real {(N : ℝ)} : ℂ) +
          ∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ *
            ((spectralMeasure hE.measure (u - Complex.I • y)).real (partI N m j) : ℂ)) := by
      intro m
      dsimp [approxSeq]
      rw [inner_add_right, inner_smul_right, inner_sum]
      conv_lhs => simp only [inner_smul_right, mul_add, Finset.mul_sum]
      have h_sing := inner_E_eq_polar hE.measure u y {(N : ℝ)} (measurableSet_singleton _)
      have h_I : ∀ j : Fin (m + 1), 4 * ⟪u, E (partI N m j) y⟫_ℂ =
          ((spectralMeasure hE.measure (u + y)).real (partI N m j) : ℂ) -
          ((spectralMeasure hE.measure (u - y)).real (partI N m j) : ℂ) -
          Complex.I * ((spectralMeasure hE.measure (u + Complex.I • y)).real (partI N m j) : ℂ) +
          Complex.I * ((spectralMeasure hE.measure (u - Complex.I • y)).real (partI N m j) : ℂ) :=
        fun j => inner_E_eq_polar hE.measure u y (partI N m j) (partI_measurableSet N m j)
      have h_sing' : 4 * (((N : ℂ) - z)⁻¹ * ⟪u, E {(N : ℝ)} y⟫_ℂ) =
          ((N : ℂ) - z)⁻¹ * (4 * ⟪u, E {(N : ℝ)} y⟫_ℂ) := by ring
      rw [h_sing', h_sing]
      have h_I' : ∑ j : Fin (m + 1), 4 * (((partC N m j : ℂ) - z)⁻¹ * ⟪u, E (partI N m j) y⟫_ℂ) =
          ∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ * (4 * ⟪u, E (partI N m j) y⟫_ℂ) := by
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h_I']
      simp_rw [h_I]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have pullI : ∀ f : Fin (m + 1) → ℂ,
          (∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ * (Complex.I * f j)) =
            Complex.I * ∑ j : Fin (m + 1), ((partC N m j : ℂ) - z)⁻¹ * f j := fun f => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [pullI, pullI]
      ring
    have hrhs1 := integral_approxSeq_tendsto (spectralMeasure hE.measure (u + y)) hz N hN
    have hrhs2 := integral_approxSeq_tendsto (spectralMeasure hE.measure (u - y)) hz N hN
    have hrhs3 := integral_approxSeq_tendsto (spectralMeasure hE.measure (u + Complex.I • y)) hz N hN
    have hrhs4 := integral_approxSeq_tendsto (spectralMeasure hE.measure (u - Complex.I • y)) hz N hN
    have hrhs := ((hrhs1.sub hrhs2).sub ((tendsto_const_nhds (x := Complex.I)).mul hrhs3)).add
      ((tendsto_const_nhds (x := Complex.I)).mul hrhs4)
    have hlhs' := hlhs.congr (fun m => hm_eq m)
    exact tendsto_nhds_unique hlhs' hrhs
  obtain ⟨x', hx'_eq, hx'_tend⟩ := exists_resolvent hA hE hz y
  have hx_eq : (x : H) = (x' : H) := resolvent_unique hE hz hx hx'_eq
  rw [hx_eq]
  have hlhs : Filter.Tendsto (fun N : ℕ => 4 * ⟪u, (pickN N : H)⟫_ℂ)
      Filter.atTop (nhds (4 * ⟪u, (x' : H)⟫_ℂ)) := by
    have hcont : Continuous (fun v : H => 4 * ⟪u, v⟫_ℂ) :=
      continuous_const.mul (continuous_const.inner continuous_id)
    exact hcont.continuousAt.tendsto.comp (hx'_tend pickN hpickN_eq)
  have hrhs := ((integral_indicator_Icc_tendsto (spectralMeasure hE.measure (u + y)) hz).sub
    (integral_indicator_Icc_tendsto (spectralMeasure hE.measure (u - y)) hz)).sub
    ((tendsto_const_nhds (x := Complex.I)).mul
      (integral_indicator_Icc_tendsto (spectralMeasure hE.measure (u + Complex.I • y)) hz)) |>.add
    ((tendsto_const_nhds (x := Complex.I)).mul
      (integral_indicator_Icc_tendsto (spectralMeasure hE.measure (u - Complex.I • y)) hz))
  have hlhs' : Filter.Tendsto
      (fun N : ℕ =>
        (∫ t : ℝ, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t
          ∂(spectralMeasure hE.measure (u + y))) -
        (∫ t : ℝ, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t
          ∂(spectralMeasure hE.measure (u - y))) -
        Complex.I * (∫ t : ℝ, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t
          ∂(spectralMeasure hE.measure (u + Complex.I • y))) +
        Complex.I * (∫ t : ℝ, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t : ℝ => ((t : ℂ) - z)⁻¹) t
          ∂(spectralMeasure hE.measure (u - Complex.I • y))))
      Filter.atTop (nhds (4 * ⟪u, (x' : H)⟫_ℂ)) := by
    refine hlhs.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact hN_formula N hN
  exact tendsto_nhds_unique hlhs' hrhs

end Resolvent

private lemma inv_sub_sub_inv_add (t s ε : ℝ) (hε : 0 < ε) :
    ((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))⁻¹ -
      ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))⁻¹ =
    (2 * Complex.I) * ((ε / ((t - s) ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  have hden1 : (t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hden2 : (t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hprod : ((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I)) *
      ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I)) =
      ((t : ℂ) - (s : ℂ)) ^ 2 + (ε : ℂ) ^ 2 := by
    linear_combination -((ε : ℂ) ^ 2) * Complex.I_sq
  have hsub : ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I)) -
      ((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I)) = 2 * Complex.I * (ε : ℂ) := by ring
  calc ((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))⁻¹ -
        ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))⁻¹
      = (((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I)) -
          ((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))) /
        (((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I)) *
          ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))) := by
        rw [inv_sub_inv hden1 hden2]
    _ = (2 * Complex.I) * ((ε / ((t - s) ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
        rw [hsub, hprod]
        push_cast
        ring

private lemma integrable_inv_sub (ρ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure ρ]
    {z : ℂ} (hz : z.im ≠ 0) :
    MeasureTheory.Integrable (fun t : ℝ => ((t : ℂ) - z)⁻¹) ρ := by
  refine MeasureTheory.Integrable.of_bound ?_ |z.im|⁻¹ ?_
  · exact ((Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h0 => by
      have him := congrArg Complex.im h0
      simp [hz] at him).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => norm_inv_sub_le t hz

private lemma integrable_poisson (ρ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure ρ]
    (s ε : ℝ) (hε : 0 < ε) :
    MeasureTheory.Integrable (fun t : ℝ => ε / ((t - s) ^ 2 + ε ^ 2)) ρ := by
  refine MeasureTheory.Integrable.of_bound ?_ ε⁻¹ ?_
  · refine (Continuous.div continuous_const
      (((continuous_id.sub continuous_const).pow 2).add continuous_const) fun t => ?_).aestronglyMeasurable
    have : 0 < (t - s) ^ 2 + ε ^ 2 := by positivity
    exact this.ne'
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs]
    have hpos : 0 < (t - s) ^ 2 + ε ^ 2 := by positivity
    rw [abs_of_nonneg (div_nonneg hε.le hpos.le)]
    calc ε / ((t - s) ^ 2 + ε ^ 2)
        ≤ ε / ε ^ 2 := by gcongr; linarith [sq_nonneg (t - s)]
      _ = ε⁻¹ := by field_simp [hε.ne']

theorem OMA.solution : type_of% @OMA.S_mo_387170.main := by
  intro H _ _ _ A E B hA hE hBA S hS
  have hM := hE.measure
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_left ℂ fun y => ?_
  change ⟪y, B (E S x)⟫_ℂ = ⟪y, E S (B x)⟫_ℂ
  let α₀ := spectralMeasure hM (B.adjoint y + x)
  let α₁ := spectralMeasure hM (B.adjoint y + Complex.I • x)
  let α₂ := spectralMeasure hM (B.adjoint y - x)
  let α₃ := spectralMeasure hM (B.adjoint y - Complex.I • x)
  let β₀ := spectralMeasure hM (y + B x)
  let β₁ := spectralMeasure hM (y + Complex.I • B x)
  let β₂ := spectralMeasure hM (y - B x)
  let β₃ := spectralMeasure hM (y - Complex.I • B x)
  have hPoisson : ∀ s ε : ℝ, 0 < ε →
      (∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂α₀ - ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂α₂ =
       ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂β₀ - ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂β₂) ∧
      (∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂α₃ - ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂α₁ =
       ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂β₃ - ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂β₁) := by
    intro s ε hε
    let zp : ℂ := (s : ℂ) + (ε : ℂ) * Complex.I
    let zm : ℂ := (s : ℂ) - (ε : ℂ) * Complex.I
    have hzp : zp.im ≠ 0 := by simp [zp, hε.ne']
    have hzm : zm.im ≠ 0 := by simp [zm, hε.ne']
    obtain ⟨xp, hxp_eq, _⟩ := exists_resolvent hA hE hzp x
    obtain ⟨xm, hxm_eq, _⟩ := exists_resolvent hA hE hzm x
    obtain ⟨wp, hwp_eq, _⟩ := exists_resolvent hA hE hzp (B x)
    obtain ⟨wm, hwm_eq, _⟩ := exists_resolvent hA hE hzm (B x)
    have hBp : B (xp : H) = (wp : H) := B_commute_resolvent hE B hBA hzp hxp_eq hwp_eq
    have hBm : B (xm : H) = (wm : H) := B_commute_resolvent hE B hBA hzm hxm_eq hwm_eq
    have h_inner_eq : 4 * ⟪B.adjoint y, (xp : H) - (xm : H)⟫_ℂ = 4 * ⟪y, (wp : H) - (wm : H)⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hBp, hBm]
    have hL1 := resolvent_inner_eq hA hE hzp (B.adjoint y) x xp hxp_eq
    have hL2 := resolvent_inner_eq hA hE hzm (B.adjoint y) x xm hxm_eq
    have hR1 := resolvent_inner_eq hA hE hzp y (B x) wp hwp_eq
    have hR2 := resolvent_inner_eq hA hE hzm y (B x) wm hwm_eq
    have hdiff_int : ∀ (ρ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure ρ],
        ∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂ρ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂ρ =
          (2 * Complex.I) * ((∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂ρ : ℝ) : ℂ) := by
      intro ρ _
      rw [← MeasureTheory.integral_sub (integrable_inv_sub ρ hzp) (integrable_inv_sub ρ hzm)]
      have heq : (fun t : ℝ => ((t : ℂ) - zp)⁻¹ - ((t : ℂ) - zm)⁻¹) =
          fun t : ℝ => (2 * Complex.I) * ((ε / ((t - s) ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
        ext t
        exact inv_sub_sub_inv_add t s ε hε
      have hof : (∫ t : ℝ, ((ε / ((t - s) ^ 2 + ε ^ 2) : ℝ) : ℂ) ∂ρ) =
          ((∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂ρ : ℝ) : ℂ) := integral_ofReal
      rw [heq, MeasureTheory.integral_const_mul, hof]
    have hL : 4 * ⟪B.adjoint y, (xp : H) - (xm : H)⟫_ℂ =
        (2 * Complex.I) *
          ((((∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂α₀ -
              ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂α₂ : ℝ) : ℂ)) +
           Complex.I * (((∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂α₃ -
              ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂α₁ : ℝ) : ℂ))) := by
      rw [inner_sub_right, mul_sub, hL1, hL2]
      have hcomb :
          (∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂α₀ - ∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂α₂ -
            Complex.I * ∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂α₁ +
            Complex.I * ∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂α₃) -
          (∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂α₀ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂α₂ -
            Complex.I * ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂α₁ +
            Complex.I * ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂α₃) =
          ((∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂α₀ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂α₀) -
           (∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂α₂ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂α₂)) +
          Complex.I *
          ((∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂α₃ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂α₃) -
           (∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂α₁ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂α₁)) := by ring
      rw [hcomb, hdiff_int α₀, hdiff_int α₂, hdiff_int α₃, hdiff_int α₁]
      push_cast
      ring
    have hR : 4 * ⟪y, (wp : H) - (wm : H)⟫_ℂ =
        (2 * Complex.I) *
          ((((∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂β₀ -
              ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂β₂ : ℝ) : ℂ)) +
           Complex.I * (((∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂β₃ -
              ∫ t : ℝ, ε / ((t - s) ^ 2 + ε ^ 2) ∂β₁ : ℝ) : ℂ))) := by
      rw [inner_sub_right, mul_sub, hR1, hR2]
      have hcomb :
          (∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂β₀ - ∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂β₂ -
            Complex.I * ∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂β₁ +
            Complex.I * ∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂β₃) -
          (∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂β₀ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂β₂ -
            Complex.I * ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂β₁ +
            Complex.I * ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂β₃) =
          ((∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂β₀ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂β₀) -
           (∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂β₂ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂β₂)) +
          Complex.I *
          ((∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂β₃ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂β₃) -
           (∫ t : ℝ, ((t : ℂ) - zp)⁻¹ ∂β₁ - ∫ t : ℝ, ((t : ℂ) - zm)⁻¹ ∂β₁)) := by ring
      rw [hcomb, hdiff_int β₀, hdiff_int β₂, hdiff_int β₃, hdiff_int β₁]
      push_cast
      ring
    rw [hL, hR] at h_inner_eq
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    have hcancel := mul_left_cancel₀ h2I h_inner_eq
    have hre := congrArg Complex.re hcancel
    have him := congrArg Complex.im hcancel
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, one_mul, zero_add] at hre him
    exact ⟨hre, him⟩
  have hmeas_re : α₀ + β₂ = α₂ + β₀ := by
    refine measure_eq_of_poisson_eq (α₀ + β₂) (α₂ + β₀) fun s ε hε => ?_
    rw [MeasureTheory.integral_add_measure (integrable_poisson α₀ s ε hε) (integrable_poisson β₂ s ε hε),
      MeasureTheory.integral_add_measure (integrable_poisson α₂ s ε hε) (integrable_poisson β₀ s ε hε)]
    linarith [(hPoisson s ε hε).1]
  have hmeas_im : α₃ + β₁ = α₁ + β₃ := by
    refine measure_eq_of_poisson_eq (α₃ + β₁) (α₁ + β₃) fun s ε hε => ?_
    rw [MeasureTheory.integral_add_measure (integrable_poisson α₃ s ε hε) (integrable_poisson β₁ s ε hε),
      MeasureTheory.integral_add_measure (integrable_poisson α₁ s ε hε) (integrable_poisson β₃ s ε hε)]
    linarith [(hPoisson s ε hε).2]
  have hreal_add : ∀ (μ₁ μ₂ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ₁]
      [MeasureTheory.IsFiniteMeasure μ₂], (μ₁ + μ₂).real S = μ₁.real S + μ₂.real S := by
    intro μ₁ μ₂ _ _
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
      MeasureTheory.Measure.add_apply, ENNReal.toReal_add (MeasureTheory.measure_ne_top μ₁ S)
        (MeasureTheory.measure_ne_top μ₂ S)]
  have hs_re : α₀.real S - α₂.real S = β₀.real S - β₂.real S := by
    have h1 := congrArg (fun ρ : MeasureTheory.Measure ℝ => ρ.real S) hmeas_re
    rw [hreal_add α₀ β₂, hreal_add α₂ β₀] at h1
    linarith
  have hs_im : α₃.real S - α₁.real S = β₃.real S - β₁.real S := by
    have h1 := congrArg (fun ρ : MeasureTheory.Measure ℝ => ρ.real S) hmeas_im
    rw [hreal_add α₃ β₁, hreal_add α₁ β₃] at h1
    linarith
  have h4 : 4 * ⟪y, B (E S x)⟫_ℂ = 4 * ⟪y, E S (B x)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left B (E S x) y,
      inner_E_eq_polar hM (B.adjoint y) x S hS, inner_E_eq_polar hM y (B x) S hS]
    change (α₀.real S : ℂ) - (α₂.real S : ℂ) - Complex.I * (α₁.real S : ℂ) +
        Complex.I * (α₃.real S : ℂ) =
      (β₀.real S : ℂ) - (β₂.real S : ℂ) - Complex.I * (β₁.real S : ℂ) +
        Complex.I * (β₃.real S : ℂ)
    have h1 : (α₀.real S : ℂ) - (α₂.real S : ℂ) = (β₀.real S : ℂ) - (β₂.real S : ℂ) := by
      exact_mod_cast hs_re
    have h2 : (α₃.real S : ℂ) - (α₁.real S : ℂ) = (β₃.real S : ℂ) - (β₁.real S : ℂ) := by
      exact_mod_cast hs_im
    linear_combination h1 + Complex.I * h2
  have hdiff0 : (4 : ℂ) * (⟪y, B (E S x)⟫_ℂ - ⟪y, E S (B x)⟫_ℂ) = 0 := by
    linear_combination h4
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left (by norm_num))
