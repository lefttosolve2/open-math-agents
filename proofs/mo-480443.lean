import OMAStatements.S_mo_480443

/-!
The coordinate map on an uncountable Bernoulli cube has simple projections. Every integrable
map is almost everywhere invariant in some coordinate under the corresponding input flip.
The finite-coordinate truncations form a Cauchy net, and the same invariance rules out a limit.
-/

open OMA.S_mo_480443
open MeasureTheory Set Filter TopologicalSpace
open scoped BigOperators ENNReal Topology

namespace OMA.Mo480443

noncomputable section

private abbrev Cube := (ℝ → ZMod 2)
private abbrev Vectors := (ℝ → ℝ)

local instance : MeasurableSpace Cube := borel Cube
local instance : BorelSpace Cube := ⟨rfl⟩

private def prob : Measure Cube :=
  Measure.addHaarMeasure (⊤ : PositiveCompacts Cube)

local instance : IsProbabilityMeasure prob where
  measure_univ := Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts Cube))

/-- The value of a function depends only on the indicated coordinates. -/
private def DependsOn {Y : Type*} (s : Set ℝ) (f : Cube → Y) : Prop :=
  ∀ ⦃x y⦄, (∀ i ∈ s, x i = y i) → f x = f y

private def cylinderRing : SetRing Cube where
  carrier := {A | MeasurableSet A ∧ ∃ s : Set ℝ, s.Countable ∧ DependsOn s (· ∈ A)}
  empty_mem := ⟨MeasurableSet.empty, ∅, countable_empty, fun {_ _} _ => rfl⟩
  union_mem := by
    rintro A B ⟨hA, s, hs, hAs⟩ ⟨hB, t, ht, hBt⟩
    refine ⟨hA.union hB, s ∪ t, hs.union ht, ?_⟩
    intro x y hxy
    simp only [mem_union, hAs (fun i hi => hxy i (Or.inl hi)),
      hBt (fun i hi => hxy i (Or.inr hi))]
  diff_mem := by
    rintro A B ⟨hA, s, hs, hAs⟩ ⟨hB, t, ht, hBt⟩
    refine ⟨hA.diff hB, s ∪ t, hs.union ht, ?_⟩
    intro x y hxy
    simp only [Set.mem_sdiff, hAs (fun i hi => hxy i (Or.inl hi)),
      hBt (fun i hi => hxy i (Or.inr hi))]

private def μ : RingMeasure cylinderRing where
  measure A := (prob A).toReal
  nonneg _ _ := ENNReal.toReal_nonneg
  measure_empty := by simp
  sigma_additive A hA hdisj _ := by
    have hsum : (∑' n, prob (A n)) = prob (⋃ n, A n) :=
      (measure_iUnion hdisj (fun n => (hA n).1)).symm
    rw [← hsum, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    exact (ENNReal.summable_toReal (hsum ▸ measure_ne_top _ _)).hasSum

private def p : SeminormFamily ℝ Vectors ℝ :=
  fun i => (normSeminorm ℝ ℝ).comp (LinearMap.proj i)

private lemma p_apply (i : ℝ) (v : Vectors) : p i v = |v i| := rfl

private lemma with_p : WithSeminorms p :=
  (withSeminorms_pi (κ := fun _ : ℝ => Fin 1) (E := fun _ : ℝ => ℝ)
    (fun _ => norm_withSeminorms ℝ ℝ)).congr_equiv
      (Equiv.sigmaUnique ℝ (fun _ => Fin 1)).symm

private lemma simple_depends {f : Cube → Vectors} (hf : IsSimple cylinderRing f) :
    ∃ s : Set ℝ, s.Countable ∧ DependsOn s f := by
  classical
  rcases hf with ⟨n, v, A, hA, hf⟩
  choose s hs hAs using fun i => (hA i).2
  refine ⟨⋃ i, s i, countable_iUnion hs, ?_⟩
  intro x y hxy
  rw [hf x, hf y]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [indicator, hAs i (fun j hj => hxy j (mem_iUnion_of_mem i hj))]

private lemma simple_norm_measurable {f : Cube → Vectors} (hf : IsSimple cylinderRing f)
    (i : ℝ) : Measurable (fun x => p i (f x)) := by
  classical
  rcases hf with ⟨n, v, A, hA, hf⟩
  have heq : (fun x => p i (f x)) =
      (fun x => |∑ j : Fin n, (A j).indicator (fun _ => v j i) x|) := by
    funext x
    rw [p_apply, hf x, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by by_cases h : x ∈ A j <;> simp [h]
  rw [heq]
  exact ((Finset.measurable_sum _ fun j _ =>
    measurable_const.indicator (hA j).1).abs)

private lemma simple_norm_finite {f : Cube → Vectors} (hf : IsSimple cylinderRing f)
    (i : ℝ) : (range fun x => p i (f x)).Finite := by
  classical
  rcases hf with ⟨n, v, A, _, hf⟩
  let values (b : Fin n → Bool) := p i (∑ j : Fin n, if b j then v j else 0)
  refine (finite_range values).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨fun j => decide (x ∈ A j), by simp [values, hf x, indicator]⟩

private lemma simpleIntegral_nonneg {φ : Cube → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ simpleRealIntegral μ φ := by
  apply tsum_nonneg
  intro c
  by_cases hc : c ∈ range φ
  · obtain ⟨x, rfl⟩ := hc
    exact mul_nonneg (hφ x) ENNReal.toReal_nonneg
  · have hempty : φ ⁻¹' {c} = ∅ := by
      exact eq_empty_iff_forall_notMem.2 fun x hx => hc ⟨x, hx⟩
    simp [hempty, μ.measure_empty]

private lemma ofReal_simpleIntegral {φ : Cube → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (hm : Measurable φ) (hf : (range φ).Finite) :
    ENNReal.ofReal (simpleRealIntegral μ φ) = ∫⁻ x, ENNReal.ofReal (φ x) ∂prob := by
  classical
  let s : SimpleFunc Cube ℝ := ⟨φ, fun c => hm (measurableSet_singleton c), hf⟩
  change _ = ∫⁻ x, (s.map ENNReal.ofReal) x ∂prob
  rw [SimpleFunc.lintegral_eq_lintegral, SimpleFunc.map_lintegral, simpleRealIntegral,
    tsum_eq_sum (s := s.range)]
  · rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro c hc
      have hnc : 0 ≤ c := by
        obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 hc
        exact hφ x
      rw [ENNReal.ofReal_mul hnc, show μ.measure (φ ⁻¹' {c}) =
        (prob (φ ⁻¹' {c})).toReal from rfl, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rfl
    · intro c hc
      obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 hc
      exact mul_nonneg (hφ x) ENNReal.toReal_nonneg
  · intro c hc
    have hempty : φ ⁻¹' {c} = ∅ := by
      exact eq_empty_iff_forall_notMem.2 fun x hx => hc (SimpleFunc.mem_range.2 ⟨x, hx⟩)
    simp [hempty, μ.measure_empty]

private def flip (i : ℝ) : Cube → Cube := by
  classical
  exact fun x => Pi.single i (1 : ZMod 2) + x

private lemma flip_preserving (i : ℝ) : MeasurePreserving (flip i) prob prob := by
  classical
  change MeasurePreserving (fun x => Pi.single i (1 : ZMod 2) + x) prob prob
  refine ⟨(continuous_const.add continuous_id).measurable, ?_⟩
  unfold prob
  exact map_add_left_eq_self _ _

private lemma flip_agree {i j : ℝ} (h : j ≠ i) (x : Cube) : flip i x j = x j := by
  classical
  simp [flip, Pi.single_eq_of_ne h]

private def realBit (z : ZMod 2) : ℝ := if z = 0 then 0 else 1

private def target (x : Cube) (i : ℝ) : ℝ := realBit (x i)

private lemma target_flip (x : Cube) (i : ℝ) : |target x i - target (flip i x) i| = 1 := by
  classical
  have hbit (z : ZMod 2) : |realBit z - realBit (1 + z)| = 1 := by
    have hadd : (1 : ZMod 2) + 1 = 0 := by decide
    fin_cases z
    · change |realBit 0 - realBit (1 + 0)| = 1
      norm_num [realBit]
    · change |realBit 1 - realBit (1 + 1)| = 1
      rw [hadd]
      norm_num [realBit]
  simpa [target, flip] using hbit (x i)

private def seriesNorm (fn : ℕ → Cube → Vectors) (i : ℝ) (x : Cube) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (p i (fn n x))

private lemma seriesNorm_measurable {fn : ℕ → Cube → Vectors}
    (hs : ∀ n, IsSimple cylinderRing (fn n)) (i : ℝ) :
    Measurable (seriesNorm fn i) :=
  Measurable.tsum fun n => (simple_norm_measurable (hs n) i).ennreal_ofReal

private lemma lintegral_seriesNorm {f : Cube → Vectors} {fn : ℕ → Cube → Vectors}
    (hf : HasSeriesExpansion μ p f fn) (i : ℝ) :
    (∫⁻ x, seriesNorm fn i x ∂prob) =
      ENNReal.ofReal (∑' n, simpleRealIntegral μ (fun x => p i (fn n x))) := by
  change (∫⁻ x, ∑' n, ENNReal.ofReal (p i (fn n x)) ∂prob) = _
  rw [lintegral_tsum (fun n =>
    (simple_norm_measurable (hf.1 n) i).ennreal_ofReal.aemeasurable),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => simpleIntegral_nonneg (fun _ => apply_nonneg _ _))
      (hf.2.1 i)]
  congr 1 with n
  exact (ofReal_simpleIntegral (fun _ => apply_nonneg _ _)
    (simple_norm_measurable (hf.1 n) i) (simple_norm_finite (hf.1 n) i)).symm

/-- Each coordinate of an expansion agrees almost everywhere with the sum of its series. -/
private lemma ae_series {f : Cube → Vectors} {fn : ℕ → Cube → Vectors}
    (hf : HasSeriesExpansion μ p f fn) (i : ℝ) :
    ∀ᵐ x ∂prob, f x i = ∑' n, fn n x i ∧
      ENNReal.ofReal |f x i| ≤ seriesNorm fn i x := by
  have hfinite := ae_lt_top (seriesNorm_measurable hf.1 i)
    (by rw [lintegral_seriesNorm hf i]; exact ENNReal.ofReal_ne_top)
  filter_upwards [hfinite] with x hx
  have habs : Summable (fun n => p i (fn n x)) := by
    simpa only [ENNReal.toReal_ofReal (apply_nonneg _ _)] using
      ENNReal.summable_toReal (f := fun n => ENNReal.ofReal (p i (fn n x))) hx.ne
  have hsum : Summable (fun n => ‖fn n x i‖) := habs
  have ht := hf.2.2 i x habs
  have ht' : Tendsto (fun m => ∑ n ∈ Finset.range m, fn n x i) atTop (𝓝 (f x i)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [p_apply, Pi.sub_apply, Finset.sum_apply, Real.dist_eq, abs_sub_comm] using ht
  have heq : f x i = ∑' n, fn n x i :=
    tendsto_nhds_unique ht' hsum.of_norm.hasSum.tendsto_sum_nat
  refine ⟨heq, ?_⟩
  rw [seriesNorm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => apply_nonneg _ _) habs, heq]
  exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum)

/-- A single sequence of simple functions can see only countably many coordinates. -/
private lemma exists_invariant {f : Cube → Vectors} (hf : IsLCSIntegrable μ p f) :
    ∃ i : ℝ, ∀ᵐ x ∂prob, f x i = f (flip i x) i := by
  rcases hf with ⟨fn, hfn⟩
  choose s hs hdep using fun n => simple_depends (hfn.1 n)
  have hc : (⋃ n, s n).Countable := countable_iUnion hs
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ⋃ n, s n := by
    by_contra! h
    exact not_countable_univ ((eq_univ_iff_forall.mpr h) ▸ hc)
  refine ⟨i, ?_⟩
  have h := (ae_series hfn i).mono fun _ hx => hx.1
  filter_upwards [h, (flip_preserving i).quasiMeasurePreserving.ae h] with x hx hy
  rw [hx, hy]
  congr 1 with n
  apply congrFun (hdep n ?_) i
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    exact hi (mem_iUnion_of_mem n hj)
  exact (flip_agree hji x).symm

private lemma target_not_integrable : ¬ IsLCSIntegrable μ p target := by
  intro hf
  obtain ⟨i, hi⟩ := exists_invariant hf
  obtain ⟨x, hx⟩ := hi.exists
  simpa [hx] using target_flip x i

/-- Any expansion of the difference from a flip-invariant coordinate has cost at least one half. -/
private lemma expansion_gap {g h : Cube → Vectors} {i : ℝ}
    (hg : ∀ᵐ x ∂prob, g x i = g (flip i x) i) (hh : ∀ x, h x i = target x i)
    {fn : ℕ → Cube → Vectors} (hfn : HasSeriesExpansion μ p (h - g) fn) :
    1 / 2 ≤ ∑' n, simpleRealIntegral μ (fun x => p i (fn n x)) := by
  have hb := (ae_series hfn i).mono fun _ hx => hx.2
  have hpoint : ∀ᵐ x ∂prob, (1 : ℝ≥0∞) ≤ seriesNorm fn i x + seriesNorm fn i (flip i x) := by
    filter_upwards [hg, hb, (flip_preserving i).quasiMeasurePreserving.ae hb] with x hx hy hz
    have htriangle : 1 ≤ |target x i - g x i| + |target (flip i x) i - g (flip i x) i| := by
      calc
        1 = |target x i - target (flip i x) i| := (target_flip x i).symm
        _ ≤ |target x i - g x i| + |g x i - target (flip i x) i| := abs_sub_le _ _ _
        _ = _ := by rw [abs_sub_comm (g x i) (target (flip i x) i), ← hx]
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (|(h - g) x i| + |(h - g) (flip i x) i|) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [Pi.sub_apply, hh] using htriangle
      _ = ENNReal.ofReal |(h - g) x i| + ENNReal.ofReal |(h - g) (flip i x) i| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ seriesNorm fn i x + seriesNorm fn i (flip i x) := add_le_add hy hz
  have hi := lintegral_mono_ae hpoint
  have hm := seriesNorm_measurable hfn.1 i
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_left hm,
    (flip_preserving i).lintegral_comp hm, lintegral_seriesNorm hfn i] at hi
  have hn : 0 ≤ ∑' n, simpleRealIntegral μ (fun x => p i (fn n x)) :=
    tsum_nonneg fun _ => simpleIntegral_nonneg (fun _ => apply_nonneg _ _)
  rw [← ENNReal.ofReal_add hn hn, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hn hn)] at hi
  linarith

private lemma simple_zero {F : Type*} [AddCommGroup F] [Module ℝ F] :
    IsSimple cylinderRing (0 : Cube → F) :=
  ⟨0, Fin.elim0, Fin.elim0, (fun i => Fin.elim0 i), by simp⟩

private lemma simple_neg {f : Cube → Vectors} (hf : IsSimple cylinderRing f) :
    IsSimple cylinderRing (-f) := by
  classical
  rcases hf with ⟨n, v, A, hA, hf⟩
  refine ⟨n, fun i => -v i, A, hA, fun x => ?_⟩
  rw [Pi.neg_apply, hf x, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : x ∈ A i <;> simp [h]

private lemma simple_add {f g : Cube → Vectors} (hf : IsSimple cylinderRing f)
    (hg : IsSimple cylinderRing g) : IsSimple cylinderRing (f + g) := by
  rcases hf with ⟨n, v, A, hA, hf⟩
  rcases hg with ⟨m, w, B, hB, hg⟩
  refine ⟨n + m, Fin.addCases v w, Fin.addCases A B, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hA i
    · simpa using hB i
  · intro x
    simp [Pi.add_apply, hf x, hg x, Fin.sum_univ_add]

private lemma simple_map {F : Type*} [AddCommGroup F] [Module ℝ F] {f : Cube → Vectors}
    (hf : IsSimple cylinderRing f) (L : Vectors →ₗ[ℝ] F) :
    IsSimple cylinderRing (L ∘ f) := by
  classical
  rcases hf with ⟨n, v, A, hA, hf⟩
  refine ⟨n, fun i => L (v i), A, hA, fun x => ?_⟩
  rw [Function.comp_apply, hf x, map_sum]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : x ∈ A i <;> simp [h]

private lemma integral_zero : simpleRealIntegral μ (fun _ => 0) = 0 := by
  rw [simpleRealIntegral, tsum_eq_single 0]
  · simp
  · intro c hc
    have hempty : (fun _ : Cube => (0 : ℝ)) ⁻¹' {c} = ∅ := by
      ext x
      simp [Ne.symm hc]
    simp [hempty, μ.measure_empty]

private def oneTerm {F : Type*} [Zero F] (f : F) : ℕ → F
  | 0 => f
  | _ + 1 => 0

private lemma oneTerm_simple {F : Type*} [AddCommGroup F] [Module ℝ F] {f : Cube → F}
    (hf : IsSimple cylinderRing f) (n : ℕ) : IsSimple cylinderRing (oneTerm f n) := by
  cases n
  · exact hf
  · exact simple_zero

private lemma oneTerm_summable {F : Type*} [Zero F] (ν : F → ℝ) (hν : ν 0 = 0)
    (f : Cube → F) :
    Summable (fun n => simpleRealIntegral μ (fun x => ν (oneTerm f n x))) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [oneTerm, Pi.zero_apply, hν, integral_zero] using
    (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))

private lemma oneTerm_tendsto {F : Type*} [AddCommGroup F] (ν : F → ℝ) (hν : ν 0 = 0)
    (f : Cube → F) (x : Cube) :
    Tendsto (fun m => ν (f x - ∑ n ∈ Finset.range m, oneTerm f n x)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp [Finset.sum_range_succ', oneTerm, hν]

private lemma oneTerm_expansion {f : Cube → Vectors} (hf : IsSimple cylinderRing f) :
    HasSeriesExpansion μ p f (oneTerm f) :=
  ⟨oneTerm_simple hf, fun i => oneTerm_summable (p i) (map_zero _) f,
    fun i x _ => oneTerm_tendsto (p i) (map_zero _) f x⟩

private lemma l1_le_of_simple {f : Cube → Vectors} (hf : IsSimple cylinderRing f) (i : ℝ) :
    l1SeminormVal μ p i f ≤ simpleRealIntegral μ (fun x => p i (f x)) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨fn, _, rfl⟩
    exact tsum_nonneg fun _ => simpleIntegral_nonneg (fun _ => apply_nonneg _ _)
  · refine ⟨oneTerm f, oneTerm_expansion hf, ?_⟩
    symm
    rw [tsum_eq_single 0]
    · rfl
    · intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => simp [oneTerm, integral_zero]

private def prependSub (h : Cube → Vectors) (fn : ℕ → Cube → Vectors) :
    ℕ → Cube → Vectors
  | 0 => h
  | n + 1 => -fn n

private lemma simple_sub_integrable {h g : Cube → Vectors} (hh : IsSimple cylinderRing h)
    (hg : IsLCSIntegrable μ p g) : IsLCSIntegrable μ p (h - g) := by
  rcases hg with ⟨fn, hfn⟩
  refine ⟨prependSub h fn, ?_, ?_, ?_⟩
  · rintro (_ | n)
    · exact hh
    · exact simple_neg (hfn.1 n)
  · intro i
    apply (summable_nat_add_iff 1).mp
    simpa [prependSub, p_apply] using hfn.2.1 i
  · intro i x hs
    have hs' : Summable (fun n => p i (fn n x)) := by
      simpa [prependSub, p_apply] using (summable_nat_add_iff 1).mpr hs
    have heq (m : ℕ) :
        (h - g) x - ∑ n ∈ Finset.range (m + 1), prependSub h fn n x =
          -(g x - ∑ n ∈ Finset.range m, fn n x) := by
      rw [Finset.sum_range_succ']
      simp only [prependSub, Pi.sub_apply, Pi.neg_apply, Finset.sum_neg_distrib]
      abel
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [heq, map_neg_eq_map] using hfn.2.2 i x hs'

private def bitSet (i : ℝ) : Set Cube := {x | x i ≠ 0}

private lemma bitSet_mem (i : ℝ) : bitSet i ∈ cylinderRing.carrier := by
  refine ⟨?_, {i}, countable_singleton i, ?_⟩
  · have hi : Continuous (fun x : Cube => x i) := continuous_apply i
    exact ((isOpen_discrete ({0}ᶜ : Set (ZMod 2))).preimage hi).measurableSet
  · intro x y heq
    change (x i ≠ 0) = (y i ≠ 0)
    rw [heq i (by simp)]

private def truncation (s : Finset ℝ) (x : Cube) : Vectors := by
  classical
  exact fun i => if i ∈ s then target x i else 0

private lemma truncation_apply {i : ℝ} {s : Finset ℝ} (hi : i ∈ s) (x : Cube) :
    truncation s x i = target x i := by
  classical
  simp [truncation, hi]

private lemma truncation_simple (s : Finset ℝ) : IsSimple cylinderRing (truncation s) := by
  classical
  let e := s.equivFin.symm
  refine ⟨s.card, fun j => Pi.single (e j).val 1, fun j => bitSet (e j).val,
    fun j => bitSet_mem _, fun x => ?_⟩
  let term (j : ℝ) : Vectors := (bitSet j).indicator (fun _ => Pi.single j 1) x
  change truncation s x = ∑ j : Fin s.card, term (e j)
  rw [e.sum_comp (fun j : s => term j), Finset.sum_coe_sort s term]
  ext i
  rw [Finset.sum_apply]
  have hterm (j : ℝ) : term j i = if j = i then target x i else 0 := by
    by_cases h : j = i
    · subst j
      by_cases hx : x i = 0 <;> simp [term, bitSet, hx, target, realBit]
    · by_cases hx : x j = 0 <;> simp [term, bitSet, hx, h]
  simp [hterm, truncation]

private lemma projection_simple (i : ℝ) :
    IsSimple cylinderRing (quotientProj (p i) ∘ target) := by
  have heq : quotientProj (p i) ∘ target = quotientProj (p i) ∘ truncation {i} := by
    funext x
    apply (Submodule.Quotient.eq (seminormKer (p i))).mpr
    change p i (target x - truncation {i} x) = 0
    simp [p_apply, truncation_apply (Finset.mem_singleton_self i)]
  rw [heq]
  exact simple_map (truncation_simple {i}) _

private lemma projection_integrable (i : ℝ) :
    IsBochnerIntegrable μ (quotientNorm (p i)) (quotientProj (p i) ∘ target) := by
  have hzero : quotientNorm (p i) 0 = 0 := map_zero (p i)
  exact ⟨oneTerm _, oneTerm_simple (projection_simple i),
    oneTerm_summable _ hzero _, fun x _ => oneTerm_tendsto _ hzero _ x⟩

private lemma not_question1 : ¬ Question1 := by
  intro h
  exact target_not_integrable (h Cube cylinderRing μ ℝ Vectors p with_p target
    projection_integrable)

private lemma not_complete : ¬ IsL1Complete μ p := by
  classical
  intro h
  obtain ⟨g, hg, hlim⟩ := h (Finset ℝ) truncation
    (fun s => ⟨oneTerm _, oneTerm_expansion (truncation_simple s)⟩) (by
      intro i ε hε
      refine ⟨{i}, fun s t hs ht => ?_⟩
      have hs' : i ∈ s := hs (Finset.mem_singleton_self i)
      have ht' : i ∈ t := ht (Finset.mem_singleton_self i)
      have hsimple : IsSimple cylinderRing (truncation s - truncation t) := by
        simpa only [sub_eq_add_neg] using simple_add (truncation_simple s)
          (simple_neg (truncation_simple t))
      have hnorm : (fun x => p i ((truncation s - truncation t) x)) = fun _ => 0 := by
        funext x
        simp [p_apply, truncation_apply hs', truncation_apply ht']
      have hbound := l1_le_of_simple hsimple i
      rw [hnorm, integral_zero] at hbound
      exact hbound.trans_lt hε)
  obtain ⟨i, hi⟩ := exists_invariant hg
  obtain ⟨s, hs⟩ := hlim i (1 / 2) (by norm_num)
  let t := insert i s
  have ht := hs t (Finset.subset_insert i s)
  have hlower : 1 / 2 ≤ l1SeminormVal μ p i (truncation t - g) := by
    apply le_csInf
    · obtain ⟨fn, hfn⟩ := simple_sub_integrable (truncation_simple t) hg
      exact ⟨_, fn, hfn, rfl⟩
    · rintro r ⟨fn, hfn, rfl⟩
      exact expansion_gap hi (truncation_apply (Finset.mem_insert_self i s)) hfn
  exact (not_lt_of_ge hlower) ht

private lemma not_question2 : ¬ Question2 := by
  intro h
  exact not_complete (h Cube cylinderRing μ ℝ Vectors p with_p)

end

end OMA.Mo480443

theorem OMA.solution : type_of% @OMA.S_mo_480443.main :=
  ⟨Mo480443.not_question1, Mo480443.not_question2⟩
