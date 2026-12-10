import OMAStatements.S_mo_363711

open OMA.S_mo_363711
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

universe u

namespace OMA.P_mo_363711

abbrev Om := ULift.{u} {s : Set ℝ≥0 // s.Countable}

def Large (A : Set Om.{u}) : Prop :=
  ∃ c : Om.{u}, ∀ w : Om.{u}, c.down.val ⊆ w.down.val → w ∈ A

lemma large_mono {A B : Set Om.{u}} (h : Large A) (hAB : A ⊆ B) : Large B := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c, fun w hw => hAB (hc w hw)⟩

lemma large_univ : Large (univ : Set Om.{u}) :=
  ⟨⟨⟨∅, countable_empty⟩⟩, fun _ _ => mem_univ _⟩

lemma large_iInter (A : ℕ → Set Om.{u}) (h : ∀ n, Large (A n)) :
    Large (⋂ n, A n) := by
  choose c hc using h
  refine ⟨⟨⟨⋃ n, (c n).down.val, countable_iUnion fun n => (c n).down.property⟩⟩, ?_⟩
  intro w hw
  exact mem_iInter.mpr fun n => hc n w ((subset_iUnion (fun n => (c n).down.val) n).trans hw)

lemma large_not_disjoint {A B : Set Om.{u}} (ha : Large A) (hb : Large B) :
    ¬ Disjoint A B := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let w : Om.{u} := ⟨⟨a.down.val ∪ b.down.val, a.down.property.union b.down.property⟩⟩
  intro hd
  exact Set.disjoint_left.mp hd (ha w subset_union_left) (hb w subset_union_right)

lemma large_not_empty : ¬ Large (∅ : Set Om.{u}) := by
  rintro ⟨c,hc⟩
  exact hc c Subset.rfl

instance : MeasurableSpace Om.{u} where
  MeasurableSet' A := Large A ∨ Large Aᶜ
  measurableSet_empty := Or.inr (by simpa using large_univ)
  measurableSet_compl A h := h.elim (fun h => Or.inr (by simpa using h)) Or.inl
  measurableSet_iUnion A h := by
    by_cases he : ∃ n, Large (A n)
    · obtain ⟨n,hn⟩ := he
      exact Or.inl (large_mono hn (subset_iUnion A n))
    · exact Or.inr (by
        rw [compl_iUnion]
        exact large_iInter _ fun n => (h n).resolve_left (fun hn => he ⟨n,hn⟩))

noncomputable def mass (A : Set Om.{u}) : ℝ≥0∞ := by
  classical
  exact if Large A then 1 else 0

lemma mass_empty : mass ∅ = 0 := by
  simp [mass, large_not_empty]

lemma mass_union {A : ℕ → Set Om.{u}} (h : ∀ n, MeasurableSet (A n))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) : mass (⋃ n, A n) = ∑' n, mass (A n) := by
  classical
  by_cases he : ∃ n, Large (A n)
  · obtain ⟨n,hn⟩ := he
    have hother (m : ℕ) (hm : m ≠ n) : mass (A m) = 0 := by
      have hnl : ¬ Large (A m) := fun hl => large_not_disjoint hl hn (hd hm)
      simp [mass, hnl]
    rw [tsum_eq_single n hother]
    simp [mass, hn, large_mono hn (subset_iUnion A n)]
  · have hc : Large (⋃ n, A n)ᶜ := by
      rw [compl_iUnion]
      exact large_iInter _ fun n => (h n).resolve_left (fun hn => he ⟨n,hn⟩)
    have hnl : ¬ Large (⋃ n, A n) := fun hl => large_not_disjoint hl hc disjoint_compl_right
    have hzero (n : ℕ) : mass (A n) = 0 := by
      have hn : ¬ Large (A n) := fun hn => he ⟨n,hn⟩
      simp [mass, hn]
    rw [show mass (⋃ n, A n) = 0 by simp [mass, hnl]]
    simp only [hzero, tsum_zero]

noncomputable def P : Measure Om.{u} :=
  Measure.ofMeasurable (fun A _ => mass A) mass_empty (fun f h hd => mass_union h hd)

lemma P_apply {A : Set Om.{u}} (h : MeasurableSet A) : P A = mass A :=
  Measure.ofMeasurable_apply A h

instance : IsProbabilityMeasure P.{u} where
  measure_univ := by rw [P_apply MeasurableSet.univ]; simp [mass, large_univ]

lemma large_mem (t : ℝ≥0) : Large {w : Om.{u} | t ∈ w.down.val} :=
  ⟨⟨⟨{t}, countable_singleton t⟩⟩, fun w hw => hw (mem_singleton t)⟩

lemma ae_mem (t : ℝ≥0) : ∀ᵐ (w : Om.{u}) ∂P, t ∈ w.down.val := by
  have h : MeasurableSet {w : Om.{u} | t ∈ w.down.val} := Or.inl (large_mem t)
  have hn : ¬ Large {w : Om.{u} | t ∉ w.down.val} := by
    intro hl
    exact large_not_disjoint (large_mem t) hl (by simp [Set.disjoint_left])
  rw [ae_iff]
  change P ({w : Om.{u} | t ∈ w.down.val}ᶜ) = 0
  rw [P_apply h.compl]
  change mass {w : Om.{u} | t ∉ w.down.val} = 0
  simp [mass, hn]

lemma time_mass (t : ℝ≥0) : timeMeasure (Ioc 0 t) = ENNReal.ofReal (t : ℝ) := by
  have he : MeasurableEmbedding (fun s : ℝ≥0 => (s : ℝ)) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hi : (fun s : ℝ≥0 => (s : ℝ)) '' Ioc 0 t = Ioc 0 (t : ℝ) := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact hs
    · intro hx
      exact ⟨⟨x, hx.1.le⟩, hx, rfl⟩
  rw [timeMeasure, he.comap_apply, hi, Real.volume_Ioc, sub_zero]

lemma time_ae (w : Om.{u}) : ∀ᵐ t ∂timeMeasure, t ∉ w.down.val := by
  have he : MeasurableEmbedding (fun s : ℝ≥0 => (s : ℝ)) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hh := (w.down.property.image (fun s : ℝ≥0 => (s : ℝ))).measure_zero (volume : Measure ℝ)
  rw [ae_iff]
  simp only [not_not]
  change timeMeasure w.down.val = 0
  rw [timeMeasure, he.comap_apply _ _]
  exact hh

lemma wiener : IsStandardWiener P.{u} (fun _ _ => (0 : Euclidean 0)) := by
  constructor
  · intro t; exact measurable_const
  constructor
  · exact Filter.Eventually.of_forall fun _ => ⟨rfl, continuous_const⟩
  constructor
  · intro n t ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hs
    simp only [sub_zero]
    by_cases h : ∀ i ∈ S, (0 : Euclidean 0) ∈ sets i
    · have he : ∀ i ∈ S, (fun _ : Om.{u} => (0 : Euclidean 0)) ⁻¹' sets i = univ := by
        intro i hi; ext w; simp [h i hi]
      have hI : (⋂ i ∈ S, (fun _ : Om.{u} => (0 : Euclidean 0)) ⁻¹' sets i) = univ := by
        ext w
        simpa only [mem_iInter, mem_preimage, mem_univ, iff_true] using h
      rw [hI, measure_univ]
      symm
      apply Finset.prod_eq_one
      intro i hi
      rw [he i hi, measure_univ]
    · push_neg at h
      obtain ⟨i,hi,hni⟩ := h
      have he : (fun _ : Om.{u} => (0 : Euclidean 0)) ⁻¹' sets i = ∅ := by
        ext w; simp [hni]
      have hI : (⋂ j ∈ S, (fun _ : Om.{u} => (0 : Euclidean 0)) ⁻¹' sets j) = ∅ := by
        ext w
        simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false]
        exact fun hh => hni (hh i hi)
      rw [hI, measure_empty, Finset.prod_eq_zero hi]
      simp [he]
  · intro s t h
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp only [sub_zero, Measure.map_const, measure_univ, one_smul]
    apply Measure.ext
    intro A hA
    have hsets : A = ∅ ∨ A = univ := by
      by_cases hmem : (0 : Euclidean 0) ∈ A
      · right; ext x; have hx : x = 0 := Subsingleton.elim _ _; simp [hx,hmem]
      · left; ext x; have hx : x = 0 := Subsingleton.elim _ _; simp [hx,hmem]
    rcases hsets with rfl | rfl <;> simp

lemma counter : ¬ (type_of% @OMA.S_mo_363711.main.{u}) := by
  classical
  intro H
  let L : TopologicalSpace.Opens (Euclidean 0) := ⊤
  have hm : (volume : Measure (Euclidean 0)).restrict L = Measure.dirac 0 := by
    simp [L, volume_euclideanSpace_eq_dirac]
  let v : SpatialL2 L := indicatorConstLp 2 MeasurableSet.univ (by rw [hm]; simp) (1 : ℝ)
  have hv : ‖v‖ = 1 := by
    simp only [v]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), hm]
    simp
  let X : ℝ≥0 → Om.{u} → SpatialL2 L := fun t w => if t ∈ w.down.val then (t : ℝ) • v else 0
  let Y : ℝ≥0 → Om.{u} → SpatialL2 L := fun _ _ => v
  have hXm (t : ℝ≥0) : Measurable[_, borel (SpatialL2 L)] (X t) :=
    Measurable.ite (Or.inl (large_mem t)) measurable_const measurable_const
  have hX0 (w : Om.{u}) : X 0 w = 0 := by simp [X]
  have hweak (t : ℝ≥0) : ∀ᵐ w ∂P, ∀ φ : TestFunction L ℝ ⊤,
      IntegrableOn (fun s => inner ℝ (Y s w) (testVector φ)) (Ioc 0 t) timeMeasure ∧
      inner ℝ (X t w) (testVector φ) = inner ℝ (X 0 w) (testVector φ) +
      (∫ s in Ioc 0 t, inner ℝ (Y s w) (testVector φ) ∂timeMeasure) +
      inner ℝ ((0 : Euclidean 0 →ₗ[ℝ] SpatialL2 L) 0) (testVector φ) := by
    filter_upwards [ae_mem t] with w hw
    intro φ
    constructor
    · exact integrableOn_const (C := inner ℝ v (testVector φ)) (by rw [time_mass]; simp) (by simp)
    · simp [X, Y, hw, hX0, real_inner_smul_left, integral_const, Measure.real,
        Measure.restrict_apply MeasurableSet.univ, time_mass, ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
  obtain ⟨J,hJ,hE⟩ := H P.{u} 0 0 L X Y hXm (fun _ => measurable_const)
    (fun _ _ => 0) wiener 0 hweak
  obtain ⟨F,ha,hi,b,hb,hab,hcont,ht⟩ := hJ
  obtain ⟨_,c,_,_,_,hc⟩ := ht 1
  have hj : J 1 =ᵐ[P] fun _ => 0 := by
    have hc' : TendstoInMeasure P (fun (_ : ℕ) (_ : Om.{u}) => (0 : ℝ)) atTop (J 1) := by
      simpa using hc
    apply tendstoInMeasure_ae_unique hc'
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simpa [dist_self, not_le.mpr hε] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have hzero (w : Om.{u}) : (∫ s in Ioc 0 1, inner ℝ (X s w) (Y s w) ∂timeMeasure) = 0 := by
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (time_ae w)] with s hs
    simp [X, hs]
  have hfalse : ∀ᵐ w ∂P, False := by
    filter_upwards [hE 1, ae_mem 1, hj] with w he hw hjw
    have he' := he.2
    simp [X, hw, hX0, hzero, hjw, hv] at he'
  have hz : P.{u} = 0 := by simpa using hfalse
  exact (NeZero.ne P.{u}) hz

end OMA.P_mo_363711

open OMA.P_mo_363711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363711.main) := counter
