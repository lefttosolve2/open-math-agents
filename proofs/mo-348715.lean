import OMAStatements.S_mo_348715
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bases
import Mathlib.Topology.UrysohnsBounded

/-!
# A countable family of tests, an affine embedding and projection

Source https://mathoverflow.net/questions/348715 by Steve.
Proof by @kimihiro64. Urysohn functions for pairs of finite unions of
basis sets detect compact subsets of opens. The Portmanteau theorem
recovers the weak topology from their integrals. Weight those integrals
geometrically and use the real Hilbert space projection theorem.
-/

open MeasureTheory Set Filter TopologicalSpace Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace OMA.S_mo_348715

section
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]

def Tests (f : ℕ → E →ᵇ ℝ) : Prop :=
  (∀ n, ‖f n‖ ≤ 1) ∧ ∀ (K U : Set E), IsCompact K → IsOpen U → K ⊆ U →
    ∃ n, (∀ x, K.indicator (1 : E → ℝ) x ≤ f n x) ∧
      (∀ x, f n x ≤ U.indicator (1 : E → ℝ) x)

lemma tests_exist (E : Type*) [MetricSpace E] [SecondCountableTopology E] :
    ∃ f : ℕ → E →ᵇ ℝ, Tests f := by
  classical
  obtain ⟨B, hB, _, hb⟩ := exists_countable_basis E
  let J := {p : B × B // closure p.1.val ⊆ p.2.val}
  let V := fun j : J => j.val.1.val
  let W := fun j : J => j.val.2.val
  have hV (j : J) : IsOpen (V j) := hb.isOpen j.val.1.property
  have hW (j : J) : IsOpen (W j) := hb.isOpen j.val.2.property
  let L := fun s : Finset J => ⋃ j ∈ s, closure (V j)
  let R := fun s : Finset J => ⋃ j ∈ s, W j
  have aux (s : Finset J) : ∃ g : E →ᵇ ℝ, ‖g‖ ≤ 1 ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x ∈ L s, g x = 1) ∧ (∀ x ∉ R s, g x = 0) := by
    have hl : IsClosed (L s) := isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hr : IsOpen (R s) := isOpen_biUnion fun j _ => hW j
    have hs : L s ⊆ R s := by
      intro x hx
      obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨j, hj, j.property h⟩
    obtain ⟨g, hg0, hg1, hI⟩ :=
      exists_continuous_zero_one_of_isClosed hr.isClosed_compl hl
        (disjoint_compl_left_iff_subset.mpr hs)
    have hbd (x y) : dist (g x) (g y) ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(hI x).1, (hI y).2], by linarith [(hI x).2, (hI y).1]⟩
    refine ⟨BoundedContinuousFunction.mkOfBound g 1 hbd,
      (BoundedContinuousFunction.norm_le zero_le_one).mpr ?_, hI, fun _ h => hg1 h,
      fun _ h => hg0 h⟩
    intro x
    change ‖g x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hI x).1]
    exact (hI x).2
  choose g hg h01 hleft hright using aux
  let : Countable B := hB.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset J)
  refine ⟨fun n => g (e n), fun n => hg (e n), ?_⟩
  intro K U hK hU hKU
  let P := {j : J | W j ⊆ U}
  have hc : K ⊆ ⋃ j ∈ P, V j := by
    intro x hx
    obtain ⟨t, ht, hxt, htu⟩ := hb.exists_subset_of_mem_open (hKU hx) hU
    obtain ⟨c, hxc, hcc, hct⟩ :=
      exists_mem_nhds_isClosed_subset ((hb.isOpen ht).mem_nhds hxt)
    obtain ⟨s, hsb, hxs, hsc⟩ := hb.mem_nhds_iff.mp hxc
    let j : J := ⟨(⟨s, hsb⟩, ⟨t, ht⟩), (closure_minimal hsc hcc).trans hct⟩
    exact mem_iUnion₂.mpr ⟨j, htu, hxs⟩
  obtain ⟨T, hT, ht, hcov⟩ := hK.elim_finite_subcover_image (fun j _ => hV j) hc
  obtain ⟨n, hn⟩ := he ht.toFinset
  refine ⟨n, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ K
    · obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp (hcov hx)
      have hxL : x ∈ L (e n) :=
        mem_iUnion₂.mpr ⟨j, by rw [hn]; exact ht.mem_toFinset.mpr hj, subset_closure hjx⟩
      rw [indicator_of_mem hx, hleft _ x hxL]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact (h01 _ x).1
  · intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (h01 _ x).2
    · rw [indicator_of_notMem hx]
      apply le_of_eq
      apply hright
      intro h
      obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp h
      rw [hn] at hj
      exact hx ((show W j ⊆ U from hT (ht.mem_toFinset.mp hj)) hjx)
end

section
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : ℕ → E →ᵇ ℝ}

def avg (b : E →ᵇ ℝ) (μ : ProbabilityMeasure E) : ℝ := ∫ x, b x ∂(μ : Measure E)

lemma weak_of_tests (hf : Tests f) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [l.NeBot] {μ : ProbabilityMeasure E} {p : ι → ProbabilityMeasure E}
    (h : ∀ n, Tendsto (fun i => avg (f n) (p i)) l (𝓝 (avg (f n) μ))) :
    Tendsto p l (𝓝 μ) := by
  apply tendsto_of_forall_isOpen_le_liminf
  intro U hU
  have hbd : IsBoundedUnder (· ≤ ·) l (fun i => p i U) :=
    ⟨1, show ∀ᶠ i in l, p i U ≤ 1 from Eventually.of_forall fun i => (p i).apply_le_one U⟩
  apply le_of_not_gt
  intro hlt
  obtain ⟨z, hz, hzm⟩ := exists_between hlt
  have he : (z : ℝ≥0∞) < (μ : Measure E) U := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ENNReal.coe_lt_coe.mpr hzm
  rw [hU.measure_eq_iSup_isCompact] at he
  obtain ⟨K, hK⟩ := lt_iSup_iff.mp he
  obtain ⟨hKU, hK'⟩ := lt_iSup_iff.mp hK
  obtain ⟨hc, hμ⟩ := lt_iSup_iff.mp hK'
  obtain ⟨n, hlo, hhi⟩ := hf.2 K U hc hU hKU
  have hlow : (z : ℝ) < avg (f n) μ := by
    have hzK : (z : ℝ) < (μ : Measure E).real K := by
      rw [measureReal_def, ← ENNReal.coe_toReal z]
      exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (measure_ne_top _ _)).mpr hμ
    have hm := hc.isClosed.measurableSet
    rw [← integral_indicator_one hm] at hzK
    exact hzK.trans_le (integral_mono ((integrable_const 1).indicator hm)
      ((f n).integrable _) hlo)
  have hhigh (i) : avg (f n) (p i) ≤ ((p i U) : ℝ) := by
    change (∫ x, f n x ∂(p i : Measure E)) ≤ (p i : Measure E).real U
    rw [← integral_indicator_one hU.measurableSet]
    exact integral_mono ((f n).integrable _)
      ((integrable_const 1).indicator hU.measurableSet) hhi
  apply hz.not_ge
  apply le_liminf_of_le hbd.isCoboundedUnder_ge
  filter_upwards [(h n).eventually_const_lt hlow] with i hi
  exact NNReal.coe_le_coe.mp (hi.le.trans (hhigh i))
end

section
variable {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : ℕ → E →ᵇ ℝ}

abbrev H := lp (fun _ : ℕ => ℝ) 2

def weight (n : ℕ) : ℝ := (1 / 2 : ℝ)^n

lemma weight_pos (n) : 0 < weight n := by
  unfold weight
  positivity

lemma weight_sum : Summable weight :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

def coord (f : ℕ → E →ᵇ ℝ) (n : ℕ) (μ : ProbabilityMeasure E) : H :=
  (weight n * avg (f n) μ) • (lp.single 2 n (1 : ℝ) : H)

def feature (f : ℕ → E →ᵇ ℝ) (μ : ProbabilityMeasure E) : H :=
  ∑' n, coord f n μ

lemma coord_le (hf : Tests f) (n : ℕ) (μ : ProbabilityMeasure E) :
    ‖coord f n μ‖ ≤ weight n := by
  have h : ‖avg (f n) μ‖ ≤ 1 :=
    ((f n).norm_integral_le_norm (μ : Measure E)).trans (hf.1 n)
  unfold coord
  rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one, norm_mul,
    Real.norm_eq_abs (weight n), abs_of_pos (weight_pos n)]
  exact mul_le_of_le_one_right (weight_pos n).le h

lemma feature_cont (hf : Tests f) : Continuous (feature f) := by
  apply continuous_tsum (f := coord f) _ weight_sum (coord_le hf)
  intro n
  have h : Continuous (avg (f n)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f n)
  exact (continuous_const.mul h).smul continuous_const

def readCoord (n : ℕ) : H →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n

lemma read_feature (hf : Tests f) (n : ℕ) (μ : ProbabilityMeasure E) :
    readCoord n (feature f μ) = weight n * avg (f n) μ := by
  have hs : Summable (fun m => coord f m μ) :=
    Summable.of_norm_bounded weight_sum (fun m => coord_le hf m μ)
  unfold feature
  rw [(readCoord n).map_tsum hs, tsum_eq_single n]
  · change (coord f n μ : ℕ → ℝ) n = _
    rw [coord, lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self, smul_eq_mul, mul_one]
  · intro m hm
    change (coord f m μ : ℕ → ℝ) n = 0
    rw [coord, lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne _ _ _ (Ne.symm hm), smul_zero]

variable [SecondCountableTopology E] [CompleteSpace E]

lemma feature_embedding (hf : Tests f) : IsEmbedding (feature f) := by
  apply IsInducing.isEmbedding
  apply isInducing_iff_nhds.mpr
  intro μ
  apply le_antisymm ((feature_cont hf).tendsto μ).le_comap
  let l := comap (feature f) (𝓝 (feature f μ))
  have : l.NeBot := comap_neBot fun _ hs => ⟨μ, mem_of_mem_nhds hs⟩
  have h : Tendsto (feature f) l (𝓝 (feature f μ)) := tendsto_comap
  have hlim : Tendsto id l (𝓝 μ) := by
    apply weak_of_tests hf (p := fun p => p)
    intro n
    have ht := (((readCoord n).continuous.tendsto _).comp h).div_const (weight n)
    simpa only [Function.comp_apply, read_feature hf, mul_div_cancel_left₀ _
      (weight_pos n).ne'] using ht
  simpa only [Tendsto, Filter.map_id] using hlim
end

section
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {f : ℕ → E →ᵇ ℝ}

lemma feature_mix (hf : Tests f) (μ ν ρ : ProbabilityMeasure E) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (ρ : Measure E) =
      ENNReal.ofReal a • (μ : Measure E) + ENNReal.ofReal b • (ν : Measure E)) :
    feature f ρ = a • feature f μ + b • feature f ν := by
  apply lp.ext
  funext n
  change readCoord n (feature f ρ) =
    readCoord n (a • feature f μ + b • feature f ν)
  rw [map_add, map_smul, map_smul, read_feature hf, read_feature hf, read_feature hf,
    smul_eq_mul, smul_eq_mul]
  unfold avg
  rw [he, integral_add_measure
    (((f n).integrable (μ : Measure E)).smul_measure ENNReal.ofReal_ne_top)
    (((f n).integrable (ν : Measure E)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  ring

lemma feature_convex (hf : Tests f) {Q : Set (ProbabilityMeasure E)}
    (hQ : ConvexFamily Q) : Convex ℝ (feature f '' Q) := by
  rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
  obtain ⟨ρ, hρ, he⟩ := hQ μ hμ ν hν a b ha hb hab
  exact ⟨ρ, hρ, feature_mix hf μ ν ρ a b ha hb he⟩

variable [SecondCountableTopology E] [CompleteSpace E]

lemma project (hf : Tests f) :
    ProjectionProperty (fun p q => dist (feature f p) (feature f q)) := by
  intro Q hQ hc hv θ
  have hconv := feature_convex hf hv
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (hQ.image (feature f)) (hc.image (feature_cont hf)).isComplete hconv (feature f θ)
  have hip := (norm_eq_iInf_iff_real_inner_le_zero hconv hy).mp hmin
  obtain ⟨p, hp, rfl⟩ := hy
  have hpy (μ) (hμ : μ ∈ Q) :
      dist (feature f p) (feature f θ) ^ 2 + dist (feature f μ) (feature f p) ^ 2 ≤
        dist (feature f μ) (feature f θ) ^ 2 := by
    have hh := hip (feature f μ) ⟨μ, hμ, rfl⟩
    have hid := norm_sub_sq_real (feature f θ - feature f p) (feature f μ - feature f p)
    rw [sub_sub_sub_cancel_right] at hid
    rw [dist_comm (feature f p) (feature f θ), dist_comm (feature f μ) (feature f θ),
      dist_eq_norm, dist_eq_norm, dist_eq_norm]
    linarith
  refine ⟨p, hp, hpy, ?_⟩
  intro μ hμ hne
  have hdiff : feature f μ ≠ feature f p :=
    fun he => hne ((feature_embedding hf).injective he)
  have hpos := sq_pos_of_ne_zero (dist_ne_zero.mpr hdiff)
  apply lt_of_not_ge
  intro hle
  have hsq := pow_le_pow_left₀ dist_nonneg hle 2
  linarith [hpy μ hμ]

lemma compatible (E : Type*) [MetricSpace E] [SecondCountableTopology E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] :
    ∃ m : MetricSpace (ProbabilityMeasure E),
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (ProbabilityMeasure E)) ∧
      ProjectionProperty (@dist (ProbabilityMeasure E) m.toDist) := by
  obtain ⟨b, hb⟩ := tests_exist E
  have h := feature_embedding hb
  exact ⟨MetricSpace.induced (feature b) h.injective inferInstance,
    h.toIsInducing.eq_induced.symm, project hb⟩
end

end OMA.S_mo_348715
end

open OMA.S_mo_348715 in
theorem OMA.solution : type_of% @OMA.S_mo_348715.main := by
  intro E m s c t b
  exact compatible E
