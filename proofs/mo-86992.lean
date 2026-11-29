import OMAStatements.S_mo_86992
import Mathlib

open OMA.S_mo_86992
open MeasureTheory ProbabilityTheory

/- DISPROOF. The pointwise family of densities need not be jointly measurable. The Borel
sigma-algebra of I is countably generated, so it has at most continuum many sets, while I has
2^continuum subsets: pick a non-Borel A. Take P = leb, the constant kernel at leb, and
rho y x = 1 + [y in A and x = y]. Each rho y equals 1 off the null set {y}, so
leb.withDensity (rho y) = leb. If (y, x) to rho y x were measurable, its composition with the
diagonal y to (y, y), which is 2 on A and 1 off A, would be measurable, so A would be Borel. -/

lemma hv_nonmeas : ∃ A : Set I, ¬ MeasurableSet A := by
  by_contra h
  push_neg at h
  have hgen : (inferInstance : MeasurableSpace I) =
      MeasurableSpace.generateFrom (MeasurableSpace.countableGeneratingSet I) :=
    (MeasurableSpace.generateFrom_countableGeneratingSet).symm
  have hcount : Cardinal.mk (MeasurableSpace.countableGeneratingSet I) ≤ Cardinal.continuum :=
    (Cardinal.mk_le_aleph0_iff.2 (MeasurableSpace.countable_countableGeneratingSet).to_subtype).trans
      Cardinal.aleph0_le_continuum
  have hle := MeasurableSpace.cardinal_measurableSet_le_continuum hcount
  rw [← hgen] at hle
  have huniv : {t : Set I | MeasurableSet t} = Set.univ := Set.eq_univ_of_forall h
  rw [huniv, Cardinal.mk_univ, Cardinal.mk_set] at hle
  have hI : Cardinal.mk I = Cardinal.continuum := Cardinal.mk_Ioo_real (by norm_num)
  rw [hI] at hle
  exact absurd hle (not_le.2 (Cardinal.cantor _))

lemma hv_leb_apply (s : Set I) (hs : MeasurableSet s) : leb s = volume (Subtype.val '' s) := by
  unfold leb
  exact Measure.comap_apply _ Subtype.val_injective
    (fun t ht => measurableSet_Ioo.subtype_image ht) _ hs

lemma hv_leb_prob : IsProbabilityMeasure leb := by
  constructor
  rw [hv_leb_apply _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
  rw [Real.volume_Ioo]; norm_num

lemma hv_leb_single (y : I) : leb {y} = 0 := by
  rw [hv_leb_apply _ (measurableSet_singleton y), Set.image_singleton]
  exact Real.volume_singleton

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86992.main) := by
  intro h
  classical
  obtain ⟨A, hA⟩ := hv_nonmeas
  have : IsProbabilityMeasure leb := hv_leb_prob
  let S : I → Set I := fun y => if y ∈ A then {y} else ∅
  have hSm : ∀ y, MeasurableSet (S y) := by
    intro y; by_cases hy : y ∈ A
    · simp only [S, hy, if_true]; exact measurableSet_singleton y
    · simp only [S, hy, if_false]; exact MeasurableSet.empty
  have hSnull : ∀ y, leb (S y) = 0 := by
    intro y; by_cases hy : y ∈ A
    · simp only [S, hy, if_true]; exact hv_leb_single y
    · simp only [S, hy, if_false]; exact measure_empty
  let ρ : I → I → ℝ := fun y x => 1 + (S y).indicator 1 x
  let κ : Kernel I I := Kernel.const I leb
  have hprops : ∀ y, Measurable (ρ y) ∧ (∀ x, 0 ≤ ρ y x) ∧
      κ y = leb.withDensity (fun x => ENNReal.ofReal (ρ y x)) := by
    intro y
    refine ⟨measurable_const.add (measurable_one.indicator (hSm y)), fun x => ?_, ?_⟩
    · have : 0 ≤ (S y).indicator (1 : I → ℝ) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
      simp only [ρ]; linarith
    · rw [Kernel.const_apply]
      have hae : (fun x => ENNReal.ofReal (ρ y x)) =ᵐ[leb] fun _ => 1 := by
        have h0 : ∀ᵐ x ∂leb, x ∉ S y := by
          rw [ae_iff]; simpa using hSnull y
        filter_upwards [h0] with x hx
        simp [ρ, Set.indicator_of_notMem hx]
      rw [withDensity_congr_ae hae]
      exact withDensity_one.symm
  have hj := h leb (leb.compProd κ) κ ρ inferInstance inferInstance inferInstance rfl hprops
  have hd : Measurable (fun y : I => ρ y y) := hj.comp (measurable_id.prodMk measurable_id)
  have hpre : (fun y : I => ρ y y) ⁻¹' {2} = A := by
    ext y
    by_cases hy : y ∈ A
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, ρ, S, hy, if_true,
        Set.indicator_of_mem (Set.mem_singleton y), Pi.one_apply, iff_true]
      norm_num
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, ρ, S, hy, if_false,
        Set.indicator_empty, Pi.zero_apply, add_zero, iff_false]
      norm_num
  exact hA (hpre ▸ hd (measurableSet_singleton 2))
