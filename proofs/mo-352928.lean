import OMAStatements.S_mo_352928
import Mathlib

/-!
(→) The uniform probability on the finite invariant set is invariant (map of a finite sum of Dirac
masses, reindexed by the bijection `f i` of the set) and gives mass `1/n` to each of its points.
(←) Invariance gives `μ {f i y} = μ {y}`, so the set of points of mass at least `μ {x}` is invariant;
it is nonempty and finite since disjoint singletons of mass at least `μ {x} > 0` are finitely many.
-/

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_352928.main := by
  intro ι f
  have hmeas : ∀ i, Measurable (f i) := fun i => (f i).continuous.measurable
  constructor
  · rintro ⟨s, hs, hne, hinv⟩
    obtain ⟨S, hmemS⟩ : ∃ S : Finset (AddCircle (1 : ℝ)), ∀ y, y ∈ S ↔ y ∈ s :=
      ⟨hs.toFinset, fun _ => hs.mem_toFinset⟩
    have hn0 : (S.card : ℝ≥0∞) ≠ 0 := by
      have : S.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, (hmemS x).2 hx⟩
      exact_mod_cast this.card_pos.ne'
    have hntop : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    refine ⟨(S.card : ℝ≥0∞)⁻¹ • ∑ y ∈ S, Measure.dirac y, ⟨?_⟩, ?_, ?_⟩
    · rw [Measure.smul_apply, Measure.finsetSum_apply]
      simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hn0 hntop
    · intro i
      have hmap : ∀ y ∈ s, f i y ∈ s := fun y hy => hinv i ▸ Set.mem_image_of_mem _ hy
      have hmap' : ∀ z ∈ s, (f i).symm z ∈ s := by
        intro z hz
        rw [← hinv i] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        simpa using hy
      rw [← Measure.mapₗ_apply_of_measurable (hmeas i), map_smul, map_sum]
      simp only [Measure.mapₗ_apply_of_measurable (hmeas i), Measure.map_dirac' (hmeas i)]
      congr 1
      exact Finset.sum_nbij' (f i) (f i).symm
        (fun y hy => (hmemS _).2 (hmap y ((hmemS y).1 hy)))
        (fun z hz => (hmemS _).2 (hmap' z ((hmemS z).1 hz)))
        (fun y _ => by simp) (fun z _ => by simp) (fun y _ => rfl)
    · obtain ⟨x, hx⟩ := hne
      refine ⟨x, ?_⟩
      rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hntop) ?_
      have : (1 : ℝ≥0∞) ≤ ∑ y ∈ S, Measure.dirac y {x} := by
        calc (1 : ℝ≥0∞) = Measure.dirac x {x} := by simp
          _ ≤ _ := Finset.single_le_sum (f := fun y => Measure.dirac y {x})
              (fun _ _ => zero_le) ((hmemS x).2 hx)
      exact (zero_lt_one.trans_le this).ne'
  · rintro ⟨μ, hμ, hinv, x, hx⟩
    have key : ∀ i y, μ {f i y} = μ {y} := by
      intro i y
      conv_lhs => rw [← hinv i]
      rw [Measure.map_apply (hmeas i) (measurableSet_singleton _)]
      congr 1
      ext z
      simp
    refine ⟨{y | μ {x} ≤ μ {y}}, ?_, ⟨x, le_refl (μ {x})⟩, ?_⟩
    · exact Measure.finite_const_le_meas_of_disjoint_iUnion μ hx
        (As := fun y => ({y} : Set (AddCircle (1 : ℝ))))
        (fun y => measurableSet_singleton y)
        (fun _ _ hab => Set.disjoint_singleton.mpr hab) (measure_ne_top μ _)
    · intro i
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        show μ {x} ≤ μ {f i y}
        rw [key]
        exact hy
      · intro hz
        refine ⟨(f i).symm z, ?_, (f i).apply_symm_apply z⟩
        show μ {x} ≤ μ {(f i).symm z}
        rw [← key i ((f i).symm z), (f i).apply_symm_apply]
        exact hz
