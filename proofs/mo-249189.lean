import OMAStatements.S_mo_249189

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal RealInnerProductSpace

namespace OMA.Aux

lemma gauss_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hind : iIndepFun X P) (hmeas : ∀ k, Measurable (X k))
    (hlaw : ∀ k, P.map (X k) = gaussianReal 0 1) (a : ι → ℝ) (s : Finset ι) :
    P.map (fun ω => ∑ k ∈ s, a k * X k ω) = gaussianReal 0 (∑ k ∈ s, (a k ^ 2).toNNReal) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Measure.map_const, gaussianReal_zero_var]
  | insert j s hj ih =>
    have h1 : P.map (fun ω => a j * X j ω) = gaussianReal 0 (a j ^ 2).toNNReal := by
      rw [show (fun ω => a j * X j ω) = (fun x => a j * x) ∘ X j from rfl,
        ← Measure.map_map (measurable_const_mul (a j)) (hmeas j), hlaw j,
        gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [Real.coe_toNNReal _ (sq_nonneg _)]
    have hY : iIndepFun (fun k ω => a k * X k ω) P :=
      hind.comp (fun k x => a k * x) (fun k => measurable_const_mul (a k))
    have hind2 := hY.indepFun_finsetSum_of_notMem
      (fun k => (measurable_const_mul (a k)).comp (hmeas k)) hj
    have h2 := gaussianReal_add_gaussianReal_of_indepFun hind2
      (by
        convert ih using 2
        ext ω; simp [Finset.sum_apply]) h1
    convert h2 using 2
    · ext ω; simp [Finset.sum_insert hj, add_comm]
    · simp
    · rw [Finset.sum_insert hj, add_comm]

open OMA.S_mo_249189

lemma finiteGaussian_coe {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    {n : ℕ} (i : H →L[ℝ] B) (u : Fin n → H) :
    (finiteGaussian i u : Measure B) =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fun z => ∑ j, z j • i (u j)) := rfl

lemma map_sum_smul {Ω ι B : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B]
    {X : ι → Ω → ℝ} (hind : iIndepFun X P) (hmeas : ∀ k, Measurable (X k))
    (hlaw : ∀ k, P.map (X k) = gaussianReal 0 1) (x : ι → B) (s : Finset ι)
    (L : B →L[ℝ] ℝ) :
    (P.map (fun ω => ∑ k ∈ s, X k ω • x k)).map L
      = gaussianReal 0 (∑ k ∈ s, (L (x k) ^ 2).toNNReal) := by
  have hm : Measurable (fun ω => ∑ k ∈ s, X k ω • x k) := by
    apply Finset.measurable_sum; intro k _; exact (hmeas k).smul_const _
  rw [Measure.map_map L.continuous.measurable hm]
  have : (L ∘ fun ω => ∑ k ∈ s, X k ω • x k) = fun ω => ∑ k ∈ s, L (x k) * X k ω := by
    ext ω; simp [map_sum, mul_comm]
  rw [this]
  exact gauss_sum hind hmeas hlaw _ s

lemma law_eq {Ω ι H B : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B]
    {X : ι → Ω → ℝ} (hind : iIndepFun X P) (hmeas : ∀ k, Measurable (X k))
    (hlaw : ∀ k, P.map (X k) = gaussianReal 0 1) (x : ι → B) (s : Finset ι)
    (i : H →L[ℝ] B) {m : ℕ} (v : Fin m → H)
    (hv : ∀ L : B →L[ℝ] ℝ, ∑ j, (L (i (v j)) ^ 2).toNNReal = ∑ k ∈ s, (L (x k) ^ 2).toNNReal) :
    P.map (fun ω => ∑ k ∈ s, X k ω • x k) = (finiteGaussian i v : Measure B) := by
  have hm : Measurable (fun ω => ∑ k ∈ s, X k ω • x k) := by
    apply Finset.measurable_sum; intro k _; exact (hmeas k).smul_const _
  have : IsProbabilityMeasure (P.map (fun ω => ∑ k ∈ s, X k ω • x k)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    map_sum_smul hind hmeas hlaw x s L, finiteGaussian_coe]
  have h2 := map_sum_smul (P := Measure.pi (fun _ : Fin m => gaussianReal 0 1))
    (X := fun j z => z j) (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id))
    (fun j => measurable_pi_apply j)
    (fun j => (measurePreserving_eval (μ := fun _ : Fin m => gaussianReal 0 1) j).map_eq)
    (fun j => i (v j)) Finset.univ L
  rw [h2, hv]

section VFam
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Classical in
noncomputable def vfam (g : ℕ → H) (s : Finset ℕ) :
    Fin (s.filter (fun k => g k ≠ 0)).card → H :=
  fun j => g ((s.filter (fun k => g k ≠ 0)).equivFin.symm j)

lemma vfam_orthonormal (g : ℕ → H) (hg : ∀ k l, k ≠ l → ⟪g k, g l⟫ = 0)
    (hn : ∀ k, g k ≠ 0 → ‖g k‖ = 1) (s : Finset ℕ) : Orthonormal ℝ (vfam g s) := by
  classical
  rw [orthonormal_iff_ite]
  intro j j'
  by_cases hjj : j = j'
  · subst hjj
    simp only [if_true]
    have hmem := ((s.filter (fun k => g k ≠ 0)).equivFin.symm j).2
    rw [Finset.mem_filter] at hmem
    rw [real_inner_self_eq_norm_sq, vfam, hn _ hmem.2]; norm_num
  · rw [if_neg hjj]
    apply hg
    intro h
    apply hjj
    exact (s.filter (fun k => g k ≠ 0)).equivFin.symm.injective (Subtype.ext h)

lemma vfam_sum {R : Type*} [AddCommMonoid R] (g : ℕ → H) (s : Finset ℕ) (F : H → R)
    (hF : F 0 = 0) : ∑ j, F (vfam g s j) = ∑ k ∈ s, F (g k) := by
  classical
  unfold vfam
  rw [Equiv.sum_comp (s.filter (fun k => g k ≠ 0)).equivFin.symm (fun t => F (g t)),
    Finset.sum_coe_sort (s.filter (fun k => g k ≠ 0)) (fun t => F (g t)), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with h
  · rfl
  · rw [not_not.mp h, hF]

lemma vfam_mem (g : ℕ → H) (s : Finset ℕ) (j) :
    ∃ k ∈ s, vfam g s j = g k ∧ g k ≠ 0 := by
  classical
  have hmem := ((s.filter (fun k => g k ≠ 0)).equivFin.symm j).2
  rw [Finset.mem_filter] at hmem
  exact ⟨_, hmem.1, rfl, hmem.2⟩

lemma span_vfam (g : ℕ → H) (s : Finset ℕ) :
    Submodule.span ℝ (Set.range (vfam g s)) = Submodule.span ℝ (g '' (s : Set ℕ)) := by
  classical
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    obtain ⟨k, hk, he, -⟩ := vfam_mem g s j
    exact ⟨k, hk, he.symm⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    by_cases h0 : g k = 0
    · rw [h0]; exact Submodule.zero_mem _
    · apply Submodule.subset_span
      have hm : k ∈ s.filter (fun k => g k ≠ 0) := Finset.mem_filter.2 ⟨hk, h0⟩
      refine ⟨(s.filter (fun k => g k ≠ 0)).equivFin ⟨k, hm⟩, ?_⟩
      simp [vfam]

lemma inner_span_zero {x : H} {S : Set H} (h : ∀ y ∈ S, ⟪x, y⟫ = 0) :
    ∀ y ∈ Submodule.span ℝ S, ⟪x, y⟫ = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]

lemma gs_orth (f : ℕ → H) (k l : ℕ) (hkl : k ≠ l) :
    ⟪InnerProductSpace.gramSchmidtNormed ℝ f k, InnerProductSpace.gramSchmidtNormed ℝ f l⟫ = 0 := by
  simp [InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
    InnerProductSpace.gramSchmidt_orthogonal ℝ f hkl]

lemma gs_norm (f : ℕ → H) (k : ℕ) (h : InnerProductSpace.gramSchmidtNormed ℝ f k ≠ 0) :
    ‖InnerProductSpace.gramSchmidtNormed ℝ f k‖ = 1 :=
  InnerProductSpace.gramSchmidtNormed_unit_length' h

lemma gs_span (f : ℕ → H) (c : ℕ) :
    Submodule.span ℝ (InnerProductSpace.gramSchmidtNormed ℝ f '' ((Finset.Iic c : Finset ℕ) : Set ℕ))
      = Submodule.span ℝ (f '' Set.Iic c) := by
  rw [Finset.coe_Iic, InnerProductSpace.span_gramSchmidtNormed,
    InnerProductSpace.span_gramSchmidt_Iic]

end VFam

noncomputable abbrev PP : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

lemma PP_indep : iIndepFun (fun k (ω : ℕ → ℝ) => ω k) PP :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

lemma PP_law (k : ℕ) : PP.map (fun ω : ℕ → ℝ => ω k) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ k

def pm {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : IsProbabilityMeasure μ) :
    ProbabilityMeasure X := ⟨μ, h⟩

@[simp] lemma pm_coe {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : IsProbabilityMeasure μ) :
    (pm μ h : Measure X) = μ := rfl

section Core
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B]

lemma law_S (i : H →L[ℝ] B) (g : ℕ → H) (s : Finset ℕ) :
    PP.map (fun ω : ℕ → ℝ => ∑ k ∈ s, ω k • i (g k)) = (finiteGaussian i (vfam g s) : Measure B) := by
  apply law_eq PP_indep (fun k => measurable_pi_apply k) PP_law (fun k => i (g k)) s i
  intro L
  exact vfam_sum g s (fun h => ((L (i h)) ^ 2).toNNReal) (by simp)

lemma measurable_S (i : H →L[ℝ] B) (g : ℕ → H) (s : Finset ℕ) :
    Measurable (fun ω : ℕ → ℝ => ∑ k ∈ s, ω k • i (g k)) := by
  apply Finset.measurable_sum; intro k _; exact (measurable_pi_apply k).smul_const _

lemma cauchy_bound (i : H →L[ℝ] B) (g : ℕ → H) (hg : ∀ k l, k ≠ l → ⟪g k, g l⟫ = 0)
    (hn : ∀ k, g k ≠ 0 → ‖g k‖ = 1) (c : ℕ → ℕ) (hc : Monotone c)
    (hε : ∀ k : ℕ, ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v →
      (∀ j l, l ≤ c (k+1) → ⟪v j, g l⟫ = 0) →
      (finiteGaussian i v : Measure B) {b | (1/2 : ℝ)^k < ‖b‖} ≤ ENNReal.ofReal ((1/2 : ℝ)^k))
    (k n m : ℕ) (hkn : k + 1 ≤ n) (hnm : n ≤ m) :
    PP {ω : ℕ → ℝ | (1/2 : ℝ)^k < ‖∑ l ∈ Finset.Iic (c m), ω l • i (g l)
        - ∑ l ∈ Finset.Iic (c n), ω l • i (g l)‖} ≤ ENNReal.ofReal ((1/2 : ℝ)^k) := by
  have hsub : Finset.Iic (c n) ⊆ Finset.Iic (c m) := Finset.Iic_subset_Iic.2 (hc hnm)
  have heq : ∀ ω : ℕ → ℝ, ∑ l ∈ Finset.Iic (c m), ω l • i (g l)
        - ∑ l ∈ Finset.Iic (c n), ω l • i (g l)
      = ∑ l ∈ Finset.Iic (c m) \ Finset.Iic (c n), ω l • i (g l) := by
    intro ω; rw [Finset.sum_sdiff_eq_sub hsub]
  simp_rw [heq]
  have hms : MeasurableSet {b : B | (1/2 : ℝ)^k < ‖b‖} :=
    measurableSet_lt measurable_const measurable_norm
  have := Measure.map_apply (μ := PP) (measurable_S i g (Finset.Iic (c m) \ Finset.Iic (c n))) hms
  rw [law_S] at this
  rw [Set.preimage_ofPred_eq] at this
  rw [← this]
  apply hε k _ _ (vfam_orthonormal g hg hn _)
  intro j l hl
  obtain ⟨l', hl', he, -⟩ := vfam_mem g (Finset.Iic (c m) \ Finset.Iic (c n)) j
  rw [he]
  apply hg
  rw [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Iic] at hl'
  have : c (k+1) ≤ c n := hc hkn
  omega

lemma ae_conv (i : H →L[ℝ] B) (g : ℕ → H) (hg : ∀ k l, k ≠ l → ⟪g k, g l⟫ = 0)
    (hn : ∀ k, g k ≠ 0 → ‖g k‖ = 1) (c : ℕ → ℕ) (hc : Monotone c)
    (hε : ∀ k : ℕ, ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v →
      (∀ j l, l ≤ c (k+1) → ⟪v j, g l⟫ = 0) →
      (finiteGaussian i v : Measure B) {b | (1/2 : ℝ)^k < ‖b‖} ≤ ENNReal.ofReal ((1/2 : ℝ)^k)) :
    ∃ Z : (ℕ → ℝ) → B, Measurable Z ∧ ∀ᵐ ω ∂PP,
      Tendsto (fun n => ∑ l ∈ Finset.Iic (c n), ω l • i (g l)) atTop (𝓝 (Z ω)) := by
  set S : ℕ → (ℕ → ℝ) → B := fun n ω => ∑ l ∈ Finset.Iic (c n), ω l • i (g l) with hS
  set A : ℕ → Set (ℕ → ℝ) := fun k => {ω | (1/2 : ℝ)^k < ‖S (k+2) ω - S (k+1) ω‖} with hA
  have hAle : ∀ k, PP (A k) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have := cauchy_bound i g hg hn c hc hε k (k+1) (k+2) le_rfl (by omega)
    refine this.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have hsum : (∑' k, PP (A k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hAle)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have hae := ae_eventually_notMem hsum
  have hconv : ∀ᵐ ω ∂PP, ∃ z, Tendsto (fun n => S n ω) atTop (𝓝 z) := by
    filter_upwards [hae] with ω hω
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_summable_dist
    apply Summable.of_norm_bounded_eventually_nat
      (g := fun n => 2 * (1/2 : ℝ)^n)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
    rw [Filter.eventually_atTop] at hω ⊢
    obtain ⟨K, hK⟩ := hω
    refine ⟨K + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := hK k (by omega)
    simp only [hA, Set.mem_ofPred_eq, not_lt] at this
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
    calc ‖S (k+1+1) ω - S (k+1) ω‖ ≤ (1/2 : ℝ)^k := this
      _ = 2 * (1/2 : ℝ)^(k+1) := by rw [pow_succ]; ring
  obtain ⟨Z, hZm, hZ⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (measurable_S i g (Finset.Iic (c n))).aemeasurable) hconv
  exact ⟨Z, hZm, hZ⟩

lemma tend_laws (i : H →L[ℝ] B) (g : ℕ → H) (c : ℕ → ℕ) (Z : (ℕ → ℝ) → B) (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂PP, Tendsto (fun n => ∑ l ∈ Finset.Iic (c n), ω l • i (g l)) atTop (𝓝 (Z ω))) :
    Tendsto (fun n => pm (PP.map (fun ω : ℕ → ℝ => ∑ l ∈ Finset.Iic (c n), ω l • i (g l)))
        (Measure.isProbabilityMeasure_map (measurable_S i g _).aemeasurable))
      atTop (𝓝 (pm (PP.map Z) (Measure.isProbabilityMeasure_map hZm.aemeasurable))) := by
  have h := tendstoInDistribution_of_ae_tendsto (l := atTop)
    (fun n => (measurable_S i g (Finset.Iic (c n))).aemeasurable) hZm.aemeasurable hZ
  exact h.tendsto

lemma gauss_tendsto (v : ℕ → NNReal) (w : NNReal) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => pm (gaussianReal 0 (v n)) inferInstance) atTop
      (𝓝 (pm (gaussianReal 0 w) inferInstance)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  show Tendsto (fun n => charFun (gaussianReal 0 (v n)) t) atTop (𝓝 (charFun (gaussianReal 0 w) t))
  simp only [charFun_gaussianReal]
  apply Tendsto.cexp
  apply Tendsto.sub tendsto_const_nhds
  apply Tendsto.div_const
  apply Tendsto.mul_const
  exact (Complex.continuous_ofReal.comp NNReal.continuous_coe).continuousAt.tendsto.comp hv

lemma limit_map (i : H →L[ℝ] B) (g : ℕ → H) (c : ℕ → ℕ) (hc : Tendsto c atTop atTop)
    (Z : (ℕ → ℝ) → B) (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂PP, Tendsto (fun n => ∑ l ∈ Finset.Iic (c n), ω l • i (g l)) atTop (𝓝 (Z ω)))
    (ℓ : B →L[ℝ] ℝ) (σ2 : ℝ) (hpars : HasSum (fun k => (ℓ (i (g k)))^2) σ2) :
    (PP.map Z).map ℓ = gaussianReal 0 σ2.toNNReal := by
  have h1 := tend_laws i g c Z hZm hZ
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h1 ℓ.continuous
  have hv : Tendsto (fun n => ∑ k ∈ Finset.Iic (c n), ((ℓ (i (g k)))^2).toNNReal) atTop
      (𝓝 σ2.toNNReal) := by
    have hs := hpars.tendsto_sum_nat
    have hs2 : Tendsto (fun n => ∑ k ∈ Finset.Iic (c n), (ℓ (i (g k)))^2) atTop (𝓝 σ2) := by
      have : Tendsto (fun n => c n + 1) atTop atTop :=
        (tendsto_add_atTop_nat 1).comp hc
      have := hs.comp this
      refine this.congr (fun n => ?_)
      simp [Function.comp, Nat.range_succ_eq_Iic]
    have := (continuous_real_toNNReal.tendsto σ2).comp hs2
    refine this.congr (fun n => ?_)
    simp only [Function.comp]
    rw [Real.toNNReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
  have h3 := gauss_tendsto _ _ hv
  have h2' := Tendsto.congr (f₂ := fun n => pm (gaussianReal 0
      (∑ k ∈ Finset.Iic (c n), ((ℓ (i (g k)))^2).toNNReal)) inferInstance)
    (fun n => by
      apply Subtype.ext
      exact map_sum_smul PP_indep (fun k => measurable_pi_apply k) PP_law (fun k => i (g k)) _ ℓ) h2
  have := tendsto_nhds_unique h2' h3
  exact congrArg ProbabilityMeasure.toMeasure this

end Core

lemma parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (g : ℕ → H) (hg : ∀ k l, k ≠ l → ⟪g k, g l⟫ = 0)
    (hn : ∀ k, g k ≠ 0 → ‖g k‖ = 1)
    (hsp : ⊤ ≤ (Submodule.span ℝ (Set.range g)).topologicalClosure) (a : H) :
    HasSum (fun k => ⟪a, g k⟫ ^ 2) (‖a‖ ^ 2) := by
  set J : Set ℕ := {k | g k ≠ 0}
  have hJ : Orthonormal ℝ (fun k : J => g k) := by
    rw [orthonormal_iff_ite]
    intro k l
    by_cases hkl : k = l
    · subst hkl; simp only [if_true]
      rw [real_inner_self_eq_norm_sq, hn _ k.2]; norm_num
    · rw [if_neg hkl]; exact hg _ _ (fun h => hkl (Subtype.ext h))
  have hspan : Submodule.span ℝ (Set.range (fun k : J => g k)) = Submodule.span ℝ (Set.range g) := by
    apply le_antisymm
    · apply Submodule.span_mono; rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      by_cases h0 : g k = 0
      · rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨k, h0⟩, rfl⟩
  let b := HilbertBasis.mk hJ (by rw [hspan]; exact hsp)
  have h := b.hasSum_inner_mul_inner a a
  simp only [b, HilbertBasis.coe_mk] at h
  rw [real_inner_self_eq_norm_sq] at h
  have h' : HasSum ((fun k => ⟪a, g k⟫ ^ 2) ∘ ((↑) : J → ℕ)) (‖a‖ ^ 2) := by
    refine h.congr_fun ?_
    intro k; simp [Function.comp, real_inner_comm, sq]
  refine (hasSum_subtype_iff_of_support_subset ?_).1 h'
  intro k hk
  simp only [Function.mem_support] at hk
  intro h0
  apply hk; simp [h0]

lemma pm_unique {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (μ ν : ProbabilityMeasure B)
    (h : ∀ ℓ : B →L[ℝ] ℝ, (μ : Measure B).map ℓ = (ν : Measure B).map ℓ) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  exact congrArg (fun m => charFun m 1) (h L)

lemma compact_tight {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (μs : ℕ → ProbabilityMeasure B) (μ : ProbabilityMeasure B) (h : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (Set.range (fun n => (μs n : Measure B))) ∧
      IsCompact (closure (Set.range μs)) := by
  have hK := h.isCompact_insert_range
  have hcl : IsCompact (closure (Set.range μs)) :=
    hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) hK.isClosed)
  refine ⟨?_, hcl⟩
  have := isTightMeasureSet_of_isCompact_closure hcl
  convert this using 1
  ext ν
  simp

end OMA.Aux

open OMA.Aux OMA.S_mo_249189 in
theorem OMA.solution : type_of% @OMA.S_mo_249189.main := by
  intro H B _ _ _ _ _ _ _ _ _ _ i _hinj _hdense hmn
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  choose len u hu_on hu_prop using fun k : ℕ => hmn ((1/2 : ℝ)^k) (by positivity)
  let f' : ℕ × ℕ → H := fun p => match p with
    | (0, b) => d b
    | (k+1, j) => if h : j < len k then u k ⟨j, h⟩ else 0
  let f : ℕ → H := fun m => f' (Nat.unpair m)
  have hf0 : ∀ b, f (Nat.pair 0 b) = d b := by intro b; simp only [f, Nat.unpair_pair]; rfl
  have hf1 : ∀ k (j : Fin (len k)), f (Nat.pair (k+1) j) = u k j := by
    intro k j; simp only [f, Nat.unpair_pair]; simp [f', j.2]
  let F : ℕ → ℕ := fun k => max (Nat.pair 0 k) ((Finset.range (len k)).sup (fun j => Nat.pair (k+1) j))
  let c : ℕ → ℕ := fun n => (Finset.range n).sup F
  have hc : Monotone c := fun a b hab => Finset.sup_mono (Finset.range_subset_range.2 hab)
  have hc0 : ∀ k n, k < n → Nat.pair 0 k ≤ c n := by
    intro k n hkn
    exact le_trans (le_max_left _ _) (Finset.le_sup (f := F) (Finset.mem_range.2 hkn))
  have hc1 : ∀ k n (j : Fin (len k)), k < n → Nat.pair (k+1) j ≤ c n := by
    intro k n j hkn
    refine le_trans ?_ (Finset.le_sup (f := F) (Finset.mem_range.2 hkn))
    exact le_trans (Finset.le_sup (f := fun j => Nat.pair (k+1) j) (Finset.mem_range.2 j.2))
      (le_max_right _ _)
  have hctend : Tendsto c atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; refine ⟨b+1, fun n hn => ?_⟩
    calc b ≤ Nat.pair 0 b := Nat.right_le_pair 0 b
      _ ≤ c n := hc0 b n (by omega)
  set g := InnerProductSpace.gramSchmidtNormed ℝ f with hgdef
  have hg : ∀ k l, k ≠ l → ⟪g k, g l⟫ = 0 := gs_orth f
  have hn : ∀ k, g k ≠ 0 → ‖g k‖ = 1 := gs_norm f
  have hspan : ∀ n, Submodule.span ℝ (Set.range (vfam g (Finset.Iic (c n))))
      = Submodule.span ℝ (f '' Set.Iic (c n)) := by
    intro n; rw [span_vfam, gs_span]
  have hfmem : ∀ m n, m ≤ c n → f m ∈ Submodule.span ℝ (Set.range (vfam g (Finset.Iic (c n)))) := by
    intro m n hm; rw [hspan]; exact Submodule.subset_span ⟨m, hm, rfl⟩
  have hgmem : ∀ l n, l ≤ c n → g l ∈ Submodule.span ℝ (Set.range (vfam g (Finset.Iic (c n)))) := by
    intro l n hl; rw [span_vfam]; exact Submodule.subset_span ⟨l, by simpa using hl, rfl⟩
  have hε' : ∀ k : ℕ, ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v →
      (∀ j l, l ≤ c (k+1) → ⟪v j, g l⟫ = 0) →
      (finiteGaussian i v : Measure B) {b | (1/2 : ℝ)^k < ‖b‖} ≤ ENNReal.ofReal ((1/2 : ℝ)^k) := by
    intro k m v hv horth
    apply hu_prop k m v hv
    intro j l
    have hmem : u k l ∈ Submodule.span ℝ (g '' ((Finset.Iic (c (k+1)) : Finset ℕ) : Set ℕ)) := by
      rw [gs_span, ← hf1]; exact Submodule.subset_span ⟨_, hc1 k (k+1) l (by omega), rfl⟩
    refine inner_span_zero ?_ _ hmem
    rintro _ ⟨l', hl', rfl⟩
    exact horth j l' (by simpa using hl')
  obtain ⟨Z, hZm, hZ⟩ := ae_conv i g hg hn c hc hε'
  set μ := pm (PP.map Z) (Measure.isProbabilityMeasure_map hZm.aemeasurable) with hμ
  have hlaw : ∀ n, finiteGaussian i (vfam g (Finset.Iic (c n))) =
      pm (PP.map (fun ω : ℕ → ℝ => ∑ l ∈ Finset.Iic (c n), ω l • i (g l)))
        (Measure.isProbabilityMeasure_map (measurable_S i g _).aemeasurable) := by
    intro n; apply ProbabilityMeasure.toMeasure_injective; rw [pm_coe, law_S]
  have hT : Tendsto (fun n => finiteGaussian i (vfam g (Finset.Iic (c n)))) atTop (𝓝 μ) := by
    simp_rw [hlaw]; exact tend_laws i g c Z hZm hZ
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range g)).topologicalClosure := by
    intro x _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    have : Set.range d ⊆ (Submodule.span ℝ (Set.range g) : Set H) := by
      rintro _ ⟨b, rfl⟩
      rw [hgdef, InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
      exact Submodule.subset_span ⟨Nat.pair 0 b, hf0 b⟩
    exact closure_mono this (hd.closure_eq ▸ Set.mem_univ x)
  have hmap : ∀ ℓ : B →L[ℝ] ℝ,
      (μ : Measure B).map ℓ = gaussianReal 0 ((‖ℓ.comp i‖ ^ 2 : ℝ).toNNReal) := by
    intro ℓ
    apply limit_map i g c hctend Z hZm hZ ℓ
    have := parseval g hg hn hsp ((InnerProductSpace.toDual ℝ H).symm (ℓ.comp i))
    simp only [InnerProductSpace.toDual_symm_apply, LinearIsometryEquiv.norm_map] at this
    simpa using this
  obtain ⟨htight, hcomp⟩ := compact_tight _ μ hT
  refine ⟨_, fun n => vfam g (Finset.Iic (c n)), fun n => vfam_orthonormal g hg hn _,
    ?_, ?_, ?_, htight, hcomp, ?_, ?_⟩
  · intro a b hab
    dsimp only
    rw [hspan a, hspan b]
    exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 (hc hab)))
  · apply Dense.mono _ hd
    rintro _ ⟨b, rfl⟩
    exact Set.mem_iUnion.2 ⟨b+1, by rw [← hf0]; exact hfmem _ _ (hc0 b (b+1) (by omega))⟩
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
    refine ⟨k+1, fun m v hv horth => ?_⟩
    have h1 := hε' k m v hv (fun j l hl =>
      inner_span_zero (by rintro _ ⟨j', rfl⟩; exact horth j j') _ (hgmem l (k+1) hl))
    calc (finiteGaussian i v : Measure B) {b | ε < ‖b‖}
        ≤ (finiteGaussian i v : Measure B) {b | (1/2 : ℝ)^k < ‖b‖} :=
          measure_mono (fun b hb => lt_trans hk hb)
      _ ≤ _ := h1
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hk.le
  · refine ⟨μ, hmap, fun ν hν => ?_⟩
    apply pm_unique; intro ℓ; rw [hν ℓ, hmap ℓ]
  · intro ν hν
    have : ν = μ := pm_unique _ _ (fun ℓ => by rw [hν ℓ, hmap ℓ])
    rw [this]; exact hT
