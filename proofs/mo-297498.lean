import OMAStatements.S_mo_297498
import Mathlib

namespace OMA.W220

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev T := Set.Icc (0 : ℝ) 1

/-- sets that depend on countably many coordinates -/
def DepCount (C : Set (T → ℝ)) : Prop :=
  ∃ J : Set T, J.Countable ∧ ∀ x y : T → ℝ, (∀ j ∈ J, x j = y j) → (x ∈ C ↔ y ∈ C)

abbrev countMS : MeasurableSpace (T → ℝ) where
  MeasurableSet' := DepCount
  measurableSet_empty := ⟨∅, Set.countable_empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro C ⟨J, hJ, hC⟩
    exact ⟨J, hJ, fun x y hxy => not_congr (hC x y hxy)⟩
  measurableSet_iUnion := by
    intro f hf
    choose J hJ hfJ using hf
    refine ⟨⋃ n, J n, Set.countable_iUnion hJ, fun x y hxy => ?_⟩
    simp only [Set.mem_iUnion]
    exact exists_congr fun n => hfJ n x y fun j hj => hxy j (Set.mem_iUnion.2 ⟨n, hj⟩)

lemma pi_le_countMS : (MeasurableSpace.pi : MeasurableSpace (T → ℝ)) ≤ countMS := by
  refine iSup_le fun t => ?_
  rintro s ⟨u, -, rfl⟩
  refine ⟨{t}, Set.countable_singleton t, fun x y hxy => ?_⟩
  simp only [Set.mem_preimage]
  rw [hxy t rfl]

def Ω0 : Set (T → ℝ) := {x | (Function.support x).Countable}

lemma meets (C : Set (T → ℝ)) (hC : MeasurableSet C) (x : T → ℝ) (hx : x ∈ C) :
    ∃ y ∈ C, y ∈ Ω0 := by
  obtain ⟨J, hJ, hCJ⟩ := pi_le_countMS C hC
  classical
  refine ⟨fun t => if t ∈ J then x t else 0, (hCJ _ _ fun j hj => by simp [hj]).1 hx, ?_⟩
  refine hJ.mono fun t ht => ?_
  by_contra h
  exact ht (by simp [h])

noncomputable def ν : Measure ℝ :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 0 + Measure.dirac (Real.sqrt 2) +
    Measure.dirac (-Real.sqrt 2))

instance : IsProbabilityMeasure ν := by
  constructor
  simp only [ν, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

noncomputable def μ : Measure (T → ℝ) := Measure.infinitePi (fun _ : T => ν)

instance : IsProbabilityMeasure μ := by
  unfold μ; infer_instance

lemma full (A : Set (T → ℝ)) (hA : MeasurableSet A) : μ (A ∩ Ω0) = μ A := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  set B := toMeasurable μ (A ∩ Ω0)
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hsub : A ⊆ B := by
    intro x hx
    by_contra hxB
    obtain ⟨y, hy, hy0⟩ := meets (A \ B) (hA.diff hB) x ⟨hx, hxB⟩
    exact hy.2 (subset_toMeasurable μ _ ⟨hy.1, hy0⟩)
  calc μ A ≤ μ B := measure_mono hsub
    _ = μ (A ∩ Ω0) := measure_toMeasurable _

noncomputable def m0 : OuterMeasure Ω0 :=
  OuterMeasure.comap Subtype.val μ.toOuterMeasure

lemma m0_apply (s : Set Ω0) : m0 s = μ (Subtype.val '' s) := rfl

lemma le_carath : (inferInstance : MeasurableSpace Ω0) ≤ m0.caratheodory := by
  rintro s ⟨A, hA, rfl⟩
  refine (OuterMeasure.isCaratheodory_iff_le' m0).2 fun t => ?_
  rw [m0_apply, m0_apply, m0_apply, Set.sdiff_eq, ← Set.preimage_compl, Set.image_inter_preimage,
    Set.image_inter_preimage, ← Set.sdiff_eq]
  exact (measure_inter_add_sdiff _ hA).le

noncomputable def Q : Measure Ω0 := m0.toMeasure le_carath

lemma map_Q : Q.map Subtype.val = μ := by
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA, Q, toMeasure_apply _ _
    (measurable_subtype_coe hA), m0_apply, Subtype.image_preimage_coe, Set.inter_comm]
  exact full A hA

instance : IsProbabilityMeasure Q := by
  constructor
  have := congrArg (fun P : Measure (T → ℝ) => P Set.univ) map_Q
  simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    measure_univ] at this
  exact this

lemma integrable_ν (g : ℝ → ℝ) : Integrable g ν := by
  unfold ν
  refine Integrable.smul_measure ?_ (by norm_num)
  simp only [integrable_add_measure]
  exact ⟨⟨⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩, integrable_dirac (by simp)⟩,
    integrable_dirac (by simp)⟩

lemma integral_ν (g : ℝ → ℝ) : ∫ y, g y ∂ν =
    (4 : ℝ)⁻¹ * (g 0 + g 0 + g (Real.sqrt 2) + g (-Real.sqrt 2)) := by
  unfold ν
  have hd : ∀ a : ℝ, Integrable g (Measure.dirac a) := fun a => integrable_dirac (by simp)
  rw [integral_smul_measure, integral_add_measure (((hd _).add_measure (hd _)).add_measure (hd _))
    (hd _), integral_add_measure ((hd _).add_measure (hd _)) (hd _),
    integral_add_measure (hd _) (hd _)]
  simp only [integral_dirac, smul_eq_mul]
  norm_num

lemma hlaw (t : T) : Q.map (fun ω : Ω0 => ω.val t) = ν := by
  have : (fun ω : Ω0 => ω.val t) = (fun x : T → ℝ => x t) ∘ Subtype.val := rfl
  rw [this, ← Measure.map_map (measurable_pi_apply t) measurable_subtype_coe, map_Q, μ,
    Measure.infinitePi_map_eval]

end OMA.W220

open MeasureTheory ProbabilityTheory OMA.W220 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297498.main) := by
  intro h
  have hmX : ∀ t : T, Measurable (fun ω : Ω0 => ω.val t) := fun t =>
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hcent : ∀ t : T, OMA.S_mo_297498.CenteredUnit Q (fun ω : Ω0 => ω.val t) := by
    intro t
    have hg : ∀ g : ℝ → ℝ, Measurable g → Integrable (fun ω : Ω0 => g (ω.val t)) Q := by
      intro g hg
      have := integrable_ν g
      rw [← hlaw t] at this
      exact (integrable_map_measure hg.aestronglyMeasurable (hmX t).aemeasurable).1 this
    have hi : ∀ g : ℝ → ℝ, Measurable g → ∫ ω, g (ω.val t) ∂Q = ∫ y, g y ∂ν := by
      intro g hg
      rw [← hlaw t, integral_map (hmX t).aemeasurable hg.aestronglyMeasurable]
    refine ⟨hg id measurable_id, hg (fun y => y ^ 2) (by fun_prop), ?_, ?_⟩
    · exact (hi id measurable_id).trans (by rw [integral_ν]; simp)
    · exact (hi (fun y => y ^ 2) (by fun_prop)).trans (by rw [integral_ν]; norm_num)
  have hind : iIndepFun (fun (t : T) (ω : Ω0) => ω.val t) Q := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmX]
    simp_rw [hlaw]
    exact map_Q
  have hpath : ∀ ω : Ω0, (fun t : T => ω.val t) =ᵐ[(volume : Measure T)] 0 := by
    intro ω
    rw [Filter.EventuallyEq, ae_iff]
    exact ω.2.measure_zero _
  refine h Ω0 inferInstance Q inferInstance (fun ω t => ω.val t) (fun ω t => ω.val t)
    measurable_subtype_coe measurable_subtype_coe hcent hind rfl (fun ω =>
      ⟨measurable_const.nullMeasurable.congr (hpath ω).symm,
        (integrable_zero _ _ _).congr (hpath ω).symm⟩) ?_
  have : (fun ω : Ω0 => ∫ t, ω.val t ∂(volume : Measure T)) = fun _ => 0 := by
    funext ω
    rw [integral_congr_ae (hpath ω)]
    simp
  rw [this]
  exact measurable_const
