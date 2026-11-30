import OMAStatements.S_mo_397401
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace OMA_mo_397401

/-- If `N` is a measurable `μ`-null set, then `condExpKernel μ m' ω N = 0` for `μ.trim hm'`-a.e. `ω`. -/
private lemma ae_condExpKernel_null {Ω : Type*} {m' mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (hm' : m' ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {N : Set Ω} (hN_meas : MeasurableSet N) (hN_null : μ N = 0) :
    ∀ᵐ ω ∂(μ.trim hm'), condExpKernel μ m' ω N = 0 := by
  have hlint : ∫⁻ ω, condExpKernel μ m' ω N ∂(μ.trim hm') = 0 := by
    have hcomp := condExpKernel_comp_trim (μ := μ) hm'
    have happ := congrArg (fun ν : Measure Ω => ν N) hcomp
    rw [Measure.bind_apply hN_meas (Kernel.aemeasurable _)] at happ
    rw [happ, hN_null]
  exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ hN_meas)).mp hlint

/-- `CondIndepFun` is invariant under `=ᵐ[μ]` modification. -/
private lemma condIndepFun_congr_ae {Ω β γ : Type*} {m' mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (hm' : m' ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ]
    [MeasurableSpace β] [MeasurableSpace γ]
    {f f' : Ω → β} {g g' : Ω → γ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    CondIndepFun m' hm' f g μ ↔ CondIndepFun m' hm' f' g' μ := by
  have hnull : μ {x | f x ≠ f' x ∨ g x ≠ g' x} = 0 := by
    have hsub : {x | f x ≠ f' x ∨ g x ≠ g' x} = {x | f x ≠ f' x} ∪ {x | g x ≠ g' x} := rfl
    rw [hsub]
    exact measure_union_null (ae_iff.mp hf) (ae_iff.mp hg)
  obtain ⟨N, hsubN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hnull
  have haeN : ∀ᵐ ω ∂(μ.trim hm'), condExpKernel μ m' ω N = 0 :=
    ae_condExpKernel_null hm' hN_meas hN_null
  have hcongr_pre : ∀ (U : Set β) (V : Set γ), ∀ᵐ ω ∂(μ.trim hm'),
      condExpKernel μ m' ω (f ⁻¹' U) = condExpKernel μ m' ω (f' ⁻¹' U) ∧
      condExpKernel μ m' ω (g ⁻¹' V) = condExpKernel μ m' ω (g' ⁻¹' V) ∧
      condExpKernel μ m' ω (f ⁻¹' U ∩ g ⁻¹' V) = condExpKernel μ m' ω (f' ⁻¹' U ∩ g' ⁻¹' V) := by
    intro U V
    filter_upwards [haeN] with ω hω
    have hfeq : (f ⁻¹' U : Set Ω) =ᵐ[condExpKernel μ m' ω] (f' ⁻¹' U : Set Ω) := by
      refine Filter.Eventually.mono (measure_mono_null (fun x hx => hsubN (Or.inl hx)) hω) ?_
      intro x hx
      apply propext
      change x ∈ f ⁻¹' U ↔ x ∈ f' ⁻¹' U
      simp [hx]
    have hgeq : (g ⁻¹' V : Set Ω) =ᵐ[condExpKernel μ m' ω] (g' ⁻¹' V : Set Ω) := by
      refine Filter.Eventually.mono (measure_mono_null (fun x hx => hsubN (Or.inr hx)) hω) ?_
      intro x hx
      apply propext
      change x ∈ g ⁻¹' V ↔ x ∈ g' ⁻¹' V
      simp [hx]
    exact ⟨measure_congr hfeq, measure_congr hgeq, measure_congr (hfeq.inter hgeq)⟩
  simp only [CondIndepFun, Kernel.indepFun_iff_measure_inter_preimage_eq_mul]
  constructor
  · intro h U V hU hV
    filter_upwards [h U V hU hV, hcongr_pre U V] with ω hω ⟨h1, h2, h3⟩
    rwa [← h1, ← h2, ← h3]
  · intro h U V hU hV
    filter_upwards [h U V hU hV, hcongr_pre U V] with ω hω ⟨h1, h2, h3⟩
    rwa [h1, h2, h3]

/-- From `CondIndepFun` of measurable `ℂ`-valued functions, obtain pointwise `IndepFun`
for `μ.trim hm'`-a.e. `ω` using a countable π-system generating `borel ℂ`. -/
private lemma ae_indepFun_condExpKernel {Ω : Type*} {m' mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (hm' : m' ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hind : CondIndepFun m' hm' f g μ) :
    ∀ᵐ ω ∂(μ.trim hm'), IndepFun f g (condExpKernel μ m' ω) := by
  obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis ℂ
  haveI : Countable B := hB_cnt.to_subtype
  -- Form the countable π-system of finite intersections of basis elements
  let P : Set (Set ℂ) := Set.range (fun F : Finset B => ⋂ b ∈ F, (b : Set ℂ))
  have hP_cnt : P.Countable := Set.countable_range _
  have hP_pi : IsPiSystem P := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
    refine ⟨F₁ ∪ F₂, ?_⟩
    ext z
    simp [or_imp, forall_and]
  have hP_meas : ∀ s ∈ P, MeasurableSet s := by
    rintro _ ⟨F, rfl⟩
    exact Finset.measurableSet_biInter F fun b _ => (hB_basis.isOpen b.2).measurableSet
  have hP_gen : (inferInstance : MeasurableSpace ℂ) = MeasurableSpace.generateFrom P := by
    rw [BorelSpace.measurable_eq (α := ℂ), borel_eq_generateFrom_of_subbasis hB_basis.eq_generateFrom]
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_mono fun U hU => ?_
      refine ⟨{⟨U, hU⟩}, ?_⟩
      simp
    · rw [MeasurableSpace.generateFrom_le_iff]
      rintro _ ⟨F, rfl⟩
      rw [← borel_eq_generateFrom_of_subbasis hB_basis.eq_generateFrom,
        ← BorelSpace.measurable_eq (α := ℂ)]
      exact Finset.measurableSet_biInter F fun b _ => (hB_basis.isOpen b.2).measurableSet
  have hpair : ∀ s : P, ∀ t : P, ∀ᵐ ω ∂(μ.trim hm'),
      condExpKernel μ m' ω (f ⁻¹' s.1 ∩ g ⁻¹' t.1) =
        condExpKernel μ m' ω (f ⁻¹' s.1) * condExpKernel μ m' ω (g ⁻¹' t.1) := fun s t =>
    Kernel.indepFun_iff_measure_inter_preimage_eq_mul.mp hind s.1 t.1 (hP_meas s.1 s.2) (hP_meas t.1 t.2)
  haveI : Countable P := hP_cnt.to_subtype
  have hall : ∀ᵐ ω ∂(μ.trim hm'), ∀ s : P, ∀ t : P,
      condExpKernel μ m' ω (f ⁻¹' s.1 ∩ g ⁻¹' t.1) =
        condExpKernel μ m' ω (f ⁻¹' s.1) * condExpKernel μ m' ω (g ⁻¹' t.1) := by
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    exact hpair s
  filter_upwards [hall] with ω hω
  rw [IndepFun]
  have hf_gen : MeasurableSpace.comap f (inferInstance : MeasurableSpace ℂ) =
      MeasurableSpace.generateFrom ((fun s => f ⁻¹' s) '' P) := by
    rw [hP_gen, MeasurableSpace.comap_generateFrom]
  have hg_gen : MeasurableSpace.comap g (inferInstance : MeasurableSpace ℂ) =
      MeasurableSpace.generateFrom ((fun s => g ⁻¹' s) '' P) := by
    rw [hP_gen, MeasurableSpace.comap_generateFrom]
  refine IndepSets.indep hf.comap_le hg.comap_le (hP_pi.comap f) (hP_pi.comap g) hf_gen hg_gen ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  exact hω ⟨s, hs⟩ ⟨t, ht⟩

end OMA_mo_397401

theorem OMA.solution : type_of% @OMA.S_mo_397401.main := by
  intro n S _ _ mS _ e _ μ _ ζ hc _ h k
  let : MeasurableSpace Circle := borel Circle
  have : BorelSpace Circle := ⟨rfl⟩
  have hm' : OMA.S_mo_397401.given ζ ≤ mS := hc.measurable.comap_le
  -- S is a compact metric space, hence Polish, hence StandardBorelSpace
  have : SecondCountableTopology S := inferInstance
  have : PolishSpace S := inferInstance
  have : StandardBorelSpace S := inferInstance
  -- Replace h, k by measurable representatives h', k'
  let h' : S → ℂ := (Lp.aestronglyMeasurable h).aemeasurable.mk h
  let k' : S → ℂ := (Lp.aestronglyMeasurable k).aemeasurable.mk k
  have hh'_meas : Measurable h' := (Lp.aestronglyMeasurable h).aemeasurable.measurable_mk
  have hk'_meas : Measurable k' := (Lp.aestronglyMeasurable k).aemeasurable.measurable_mk
  have hh_ae : (h : S → ℂ) =ᵐ[μ] h' := (Lp.aestronglyMeasurable h).aemeasurable.ae_eq_mk
  have hk_ae : (k : S → ℂ) =ᵐ[μ] k' := (Lp.aestronglyMeasurable k).aemeasurable.ae_eq_mk
  have hind_iff :
      CondIndepFun (OMA.S_mo_397401.given ζ) hm' (h : S → ℂ) (k : S → ℂ) μ ↔
      CondIndepFun (OMA.S_mo_397401.given ζ) hm' h' k' μ :=
    OMA_mo_397401.condIndepFun_congr_ae hm' hh_ae hk_ae
  constructor
  · -- Part 1: characterization via conditional expectations of preimage indicators
    rw [hind_iff, condIndepFun_iff_condExp_inter_preimage_eq_mul hh'_meas hk'_meas]
    have hce_h : ∀ U : Set ℂ, (μ⟦(h : S → ℂ) ⁻¹' U | OMA.S_mo_397401.given ζ⟧) =ᵐ[μ]
        (μ⟦h' ⁻¹' U | OMA.S_mo_397401.given ζ⟧) := fun U => by
      refine condExp_congr_ae ?_
      filter_upwards [hh_ae] with ω hω
      by_cases hmem : ω ∈ (h : S → ℂ) ⁻¹' U
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (by simpa [Set.mem_preimage, hω] using hmem)]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (by simpa [Set.mem_preimage, hω] using hmem)]
    have hce_k : ∀ V : Set ℂ, (μ⟦(k : S → ℂ) ⁻¹' V | OMA.S_mo_397401.given ζ⟧) =ᵐ[μ]
        (μ⟦k' ⁻¹' V | OMA.S_mo_397401.given ζ⟧) := fun V => by
      refine condExp_congr_ae ?_
      filter_upwards [hk_ae] with ω hω
      by_cases hmem : ω ∈ (k : S → ℂ) ⁻¹' V
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (by simpa [Set.mem_preimage, hω] using hmem)]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (by simpa [Set.mem_preimage, hω] using hmem)]
    have hce_hk : ∀ U V : Set ℂ,
        (μ⟦(h : S → ℂ) ⁻¹' U ∩ (k : S → ℂ) ⁻¹' V | OMA.S_mo_397401.given ζ⟧) =ᵐ[μ]
        (μ⟦h' ⁻¹' U ∩ k' ⁻¹' V | OMA.S_mo_397401.given ζ⟧) := fun U V => by
      refine condExp_congr_ae ?_
      filter_upwards [hh_ae, hk_ae] with ω hωh hωk
      by_cases hmem : ω ∈ (h : S → ℂ) ⁻¹' U ∩ (k : S → ℂ) ⁻¹' V
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (by simpa [Set.mem_inter_iff, Set.mem_preimage, hωh, hωk] using hmem)]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (by simpa [Set.mem_inter_iff, Set.mem_preimage, hωh, hωk] using hmem)]
    constructor
    · intro h1 U V hU hV
      filter_upwards [h1 U V hU hV, hce_hk U V, hce_h U, hce_k V] with ω hω h1' h2' h3'
      rw [h1', h2', h3', hω]
    · intro h1 U V hU hV
      filter_upwards [h1 U V hU hV, hce_hk U V, hce_h U, hce_k V] with ω hω h1' h2' h3'
      rw [← h1', ← h2', ← h3', hω]
  · -- Part 2: E[h * k | given ζ] = E[h | given ζ] * E[k | given ζ]
    intro hind hint_hk
    have hind' : CondIndepFun (OMA.S_mo_397401.given ζ) hm' h' k' μ := hind_iff.mp hind
    have hint_h : Integrable (h : S → ℂ) μ := L1.integrable_coeFn h
    have hint_k : Integrable (k : S → ℂ) μ := L1.integrable_coeFn k
    have hint_h' : Integrable h' μ := hint_h.congr hh_ae
    have hint_k' : Integrable k' μ := hint_k.congr hk_ae
    have hmul_ae : (fun ω => (h : S → ℂ) ω * (k : S → ℂ) ω) =ᵐ[μ] (fun ω => h' ω * k' ω) := by
      filter_upwards [hh_ae, hk_ae] with ω h1 h2; rw [h1, h2]
    have hint_hk' : Integrable (fun ω => h' ω * k' ω) μ := hint_hk.congr hmul_ae
    have hce_h : μ[(h : S → ℂ) | OMA.S_mo_397401.given ζ] =ᵐ[μ]
        fun ω => ∫ y, h' y ∂(condExpKernel μ (OMA.S_mo_397401.given ζ) ω) :=
      (condExp_congr_ae hh_ae).trans (condExp_ae_eq_integral_condExpKernel hm' hint_h')
    have hce_k : μ[(k : S → ℂ) | OMA.S_mo_397401.given ζ] =ᵐ[μ]
        fun ω => ∫ y, k' y ∂(condExpKernel μ (OMA.S_mo_397401.given ζ) ω) :=
      (condExp_congr_ae hk_ae).trans (condExp_ae_eq_integral_condExpKernel hm' hint_k')
    have hce_hk : μ[fun ω => (h : S → ℂ) ω * (k : S → ℂ) ω | OMA.S_mo_397401.given ζ] =ᵐ[μ]
        fun ω => ∫ y, h' y * k' y ∂(condExpKernel μ (OMA.S_mo_397401.given ζ) ω) :=
      (condExp_congr_ae hmul_ae).trans (condExp_ae_eq_integral_condExpKernel hm' hint_hk')
    have hae_ind : ∀ᵐ ω ∂μ, IndepFun h' k' (condExpKernel μ (OMA.S_mo_397401.given ζ) ω) :=
      ae_of_ae_trim hm' (OMA_mo_397401.ae_indepFun_condExpKernel hm' hh'_meas hk'_meas hind')
    filter_upwards [hce_hk, hce_h, hce_k, hae_ind] with ω hω_hk hω_h hω_k hω_ind
    rw [hω_hk, hω_h, hω_k]
    exact hω_ind.integral_fun_mul_eq_mul_integral
      hh'_meas.aestronglyMeasurable hk'_meas.aestronglyMeasurable
