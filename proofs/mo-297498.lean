import OMAStatements.S_mo_297498

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal ProbabilityTheory
noncomputable section

namespace OMA.S_mo_297498

variable {ι : Type} (μ : Measure (ι → ℝ))
abbrev Sparse := {f : ι → ℝ // (Function.support f).Countable}

theorem sparse_dense (A : Set (ι → ℝ)) (hA : MeasurableSet A)
    (h : ∀ f : Sparse (ι := ι), (f : ι → ℝ) ∈ A) : A = univ := by
  obtain ⟨I, t, hI, ht⟩ := hA.eq_preimage_restrict_countable
  apply Set.eq_univ_of_forall
  intro f
  let g : ι → ℝ := I.indicator f
  have hgsub : Function.support g ⊆ I := by
    intro x hx
    by_contra hnot
    simp [Function.mem_support, g] at hx
    exact hnot hx.1
  have hg : (Function.support g).Countable := hI.mono hgsub
  have hga : g ∈ A := h ⟨g, hg⟩
  rw [ht] at hga ⊢
  have heq : I.domRestrict g = I.domRestrict f := by
    funext i
    change g i.1 = f i.1
    simp [g, i.property]
  change I.domRestrict g ∈ t at hga
  change I.domRestrict f ∈ t
  rwa [heq] at hga

def outer : OuterMeasure (Sparse (ι := ι)) := OuterMeasure.comap Subtype.val μ.toOuterMeasure

theorem outer_caratheodory : (inferInstance : MeasurableSpace (Sparse (ι := ι))) ≤ (outer μ).caratheodory := by
  intro s hs
  change ∃ A : Set (ι → ℝ), MeasurableSet A ∧ Subtype.val ⁻¹' A = s at hs
  obtain ⟨A, hA, rfl⟩ := hs
  intro t
  have h := le_toOuterMeasure_caratheodory μ A hA (Subtype.val '' t)
  change μ.toOuterMeasure (Subtype.val '' t) =
    μ.toOuterMeasure (Subtype.val '' (t ∩ (Subtype.val ⁻¹' A))) +
    μ.toOuterMeasure (Subtype.val '' (t \ (Subtype.val ⁻¹' A)))
  simpa only [Set.image_inter_preimage, Set.image_sdiff_preimage] using h

noncomputable def trace : Measure (Sparse (ι := ι)) := (outer μ).toMeasure (outer_caratheodory μ)

theorem measurable_subset_of_trace {A B : Set (ι → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ f : Sparse (ι := ι), (f : ι → ℝ) ∈ A → (f : ι → ℝ) ∈ B) : A ⊆ B := by
  classical
  have hd : (A \ B)ᶜ = univ := sparse_dense (A \ B)ᶜ (hA.diff hB).compl (by
    intro f
    change ¬ ((f : ι → ℝ) ∈ A ∧ (f : ι → ℝ) ∉ B)
    rintro ⟨ha, hb⟩
    exact hb (h f ha))
  intro x hx
  have hx' : x ∈ (A \ B)ᶜ := by rw [hd]; trivial
  change ¬ (x ∈ A ∧ x ∉ B) at hx'
  by_contra hb
  exact hx' ⟨hx, hb⟩

theorem measure_sparse_inter (A : Set (ι → ℝ)) (hA : MeasurableSet A) :
    μ (({f | (Function.support f).Countable} : Set (ι → ℝ)) ∩ A) = μ A := by
  apply le_antisymm (measure_mono (inter_subset_right))
  rw [measure_eq_iInf (μ := μ) (({f | (Function.support f).Countable} : Set (ι → ℝ)) ∩ A)]
  refine le_iInf fun B => le_iInf fun hsub => le_iInf fun hB => ?_
  apply measure_mono
  apply measurable_subset_of_trace hA hB
  intro f hf
  apply hsub
  exact ⟨f.property, hf⟩

theorem trace_map : Measure.map Subtype.val (trace μ) = μ := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_subtype_coe hA]
  unfold trace
  rw [toMeasure_apply _ _ (measurable_subtype_coe hA)]
  change μ (Subtype.val '' (Subtype.val ⁻¹' A)) = μ A
  rw [Set.image_preimage_eq_inter_range]
  rw [inter_comm]
  have hr : Set.range (Subtype.val : Sparse (ι := ι) → (ι → ℝ)) =
      {f | (Function.support f).Countable} := by ext f; simp
  rw [hr]
  exact measure_sparse_inter μ A hA

theorem trace_probability [IsProbabilityMeasure μ] : IsProbabilityMeasure (trace μ) := by
  constructor
  have h := trace_map μ
  have hm := congrArg (fun ν : Measure (ι → ℝ) => ν univ) h
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at hm
  simpa using hm

open ProbabilityTheory
open scoped ProbabilityTheory
noncomputable def coin : Measure ℝ := bernoulliMeasure (-1) 1 ⟨1/2, by norm_num⟩
noncomputable def base : Measure (Time → ℝ) := Measure.infinitePi (fun _ : Time => coin)
noncomputable def P : Measure (Sparse (ι := Time)) := trace base
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance
instance : IsProbabilityMeasure base := by unfold base; infer_instance
instance : IsProbabilityMeasure P := trace_probability base

def Z (ω : Sparse (ι := Time)) (t : Time) : ℝ := ω.1 t

theorem Z_meas : Measurable Z := measurable_subtype_coe

theorem Z_coord (t : Time) : Measurable (fun ω => Z ω t) := (measurable_pi_iff.mp Z_meas) t

theorem Z_law (t : Time) : Measure.map (fun ω => Z ω t) P = coin := by
  change Measure.map ((fun f : Time → ℝ => f t) ∘ Subtype.val) (trace base) = coin
  rw [← Measure.map_map (by fun_prop) measurable_subtype_coe, trace_map]
  exact Measure.infinitePi_map_eval (fun _ : Time => coin) t

theorem Z_indep : iIndepFun (fun t ω => Z ω t) P := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map Z_coord).mpr
  change Measure.map Subtype.val (trace base) = _
  rw [trace_map]
  simp only [Z_law]
  rfl

theorem path_meas (ω : Sparse (ι := Time)) : Measurable (Z ω) := by
  apply Measurable.measurable_of_countable_ne (measurable_const : Measurable (fun _ : Time => (0 : ℝ)))
  simpa [Z, Function.support, ne_comm] using ω.property

theorem path_ae_zero (ω : Sparse (ι := Time)) : Z ω =ᵐ[(volume : Measure Time)] 0 := by
  have hnull : (volume : Measure Time) (Function.support ω.1) = 0 := ω.property.measure_zero _
  filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hnull)] with t ht
  simpa [Z, Function.mem_support] using ht

theorem path_integral_zero (ω : Sparse (ι := Time)) : (∫ t, Z ω t ∂(volume : Measure Time)) = 0 := by
  rw [integral_congr_ae (path_ae_zero ω)]
  simp

theorem Z_integrable (t : Time) (g : ℝ → ℝ) (hg : Continuous g) : Integrable (fun ω => g (Z ω t)) P := by
  have hp : MeasurePreserving (fun ω => Z ω t) P coin := ⟨Z_coord t, Z_law t⟩
  apply (hp.integrable_comp hg.aestronglyMeasurable).mpr
  unfold coin
  exact integrable_bernoulliMeasure (-1 : ℝ) 1 ⟨1/2, by norm_num⟩ g

theorem Z_expect (t : Time) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ ω, g (Z ω t) ∂P) = ((g (-1) + g 1) / 2) := by
  have h := integral_map (μ := P) (Z_coord t).aemeasurable (hg.aestronglyMeasurable)
  rw [Z_law] at h
  rw [← h]
  unfold coin
  rw [integral_bernoulliMeasure]
  norm_num
  ring

theorem path_integrable (ω : Sparse (ι := Time)) : Integrable (Z ω) (volume : Measure Time) := by
  exact (integrable_zero Time ℝ (volume : Measure Time)).congr (path_ae_zero ω).symm


end OMA.S_mo_297498

open OMA.S_mo_297498

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297498.main) := by
  intro h
  have hmoment (t : Time) : CenteredUnit P (fun ω => Z ω t) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Z_integrable t id continuous_id
    · exact Z_integrable t (fun x => x^2) (continuous_id.pow 2)
    · simpa using Z_expect t id continuous_id
    · convert Z_expect t (fun x => x^2) (continuous_id.pow 2) using 1 <;> norm_num
  have hy : Measurable (fun ω => ∫ t, Z ω t ∂(volume : Measure Time)) := by
    have heq : (fun ω => ∫ t, Z ω t ∂(volume : Measure Time)) = fun _ => (0 : ℝ) := by
      funext ω
      exact path_integral_zero ω
    rw [heq]
    exact measurable_const
  have bad := h (Sparse (ι := Time)) inferInstance P inferInstance Z Z Z_meas Z_meas hmoment Z_indep rfl
    (fun ω => ⟨(path_meas ω).nullMeasurable, path_integrable ω⟩)
  exact bad hy

