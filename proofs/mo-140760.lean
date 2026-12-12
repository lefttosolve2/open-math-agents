import OMAStatements.S_mo_140760

/-!
The narrow topology forgets the action on discontinuous functions.
Its Hausdorff image is the entire weak dual of bounded continuous
functions by norm-preserving extension. Tightness lets us metrize
each relevant weak-star closure by countably many continuous tests.
-/

noncomputable section

open OMA.S_mo_140760 Set Filter Topology
open scoped BoundedContinuousFunction

namespace OMA.Charges

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

section General
variable {X : Type u} [TopologicalSpace X]
  (i : (X →ᵇ ℝ) →ₗᵢ[ℝ] E) (S : Set (StrongDual ℝ E))

theorem onto : Function.Surjective (tests i) := by
  intro L
  let e := i.equivRange
  let h := L.toStrongDual.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨μ, hμ, _⟩ := exists_extension_norm_eq i.range h
  refine ⟨μ, DFunLike.ext _ _ ?_⟩
  intro f
  change μ (i f) = L f
  have he : μ (i f) = L (e.symm (e f)) := hμ (e f)
  rw [he, e.symm_apply_apply]

theorem rc_of_image {A B : Type*} [TopologicalSpace B] (p : A → B)
    (hp : Function.Surjective p) (s : Set A) :
    let t := TopologicalSpace.induced p inferInstance
    @IsCompact _ t (@closure _ t s) ↔ IsCompact (closure (p '' s)) := by
  let t := TopologicalSpace.induced p inferInstance
  have h : IsInducing p := ⟨rfl⟩
  change IsCompact (closure s) ↔ _
  rw [h.isCompact_iff, h.closure_eq_preimage_closure_image, image_preimage_eq _ hp]

theorem bound_image :
    BoundedTests i S ↔ Bornology.IsBounded (tests i '' S) := by
  rw [← WeakDual.isBounded_toWeakDual_preimage_iff_isBounded, isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨M, h⟩
    refine ⟨M, ?_⟩
    rintro L ⟨μ, hμ, hm⟩
    have he := h μ hμ
    rw [hm] at he
    exact he
  · rintro ⟨M, h⟩
    exact ⟨M, fun μ hμ => h _ (show StrongDual.toWeakDual (tests i μ).toStrongDual ∈
      tests i '' S from ⟨μ, hμ, rfl⟩)⟩

theorem compact_image (hb : BoundedTests i S) :
    IsCompact (closure (tests i '' S)) :=
  WeakDual.isCompact_of_bounded_of_closed
    (WeakDual.isBounded_closure ((bound_image i S).mp hb)) isClosed_closure

theorem criterion : NarrowRC i S ↔ BoundedTests i S := by
  refine (rc_of_image _ (onto i) S).trans ⟨?_, compact_image i S⟩
  intro hc
  apply (bound_image i S).mpr
  exact ((WeakDual.isBounded_iff_isVonNBounded).mpr
    (hc.isVonNBounded ℝ)).subset subset_closure

end General

variable {X : Type u} [MetricSpace X]

/-- Truncate a test at height d. Its remainder vanishes wherever the
original test was already bounded by d. -/
theorem split (f : X →ᵇ ℝ) (d : ℝ) (hd : 0 ≤ d) :
    ∃ g : X →ᵇ ℝ, ‖g‖ ≤ d ∧ ∀ x, ‖f x‖ ≤ d → g x = f x := by
  let g := (f ⊔ BoundedContinuousFunction.const X (-d)) ⊓
    BoundedContinuousFunction.const X d
  refine ⟨g, (BoundedContinuousFunction.norm_le hd).mpr ?_, ?_⟩
  · intro x
    change ‖min (max (f x) (-d)) d‖ ≤ d
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  · intro x hx
    rw [Real.norm_eq_abs, abs_le] at hx
    change min (max (f x) (-d)) d = f x
    rw [max_eq_left hx.1, min_eq_left hx.2]

theorem dense_tests (K : Set X) (hK : IsCompact K) :
    ∃ g : ℕ → (X →ᵇ ℝ), ∀ f : X →ᵇ ℝ, ∀ d : ℝ, 0 < d →
      ∃ n, ‖g n‖ ≤ ‖f‖ + d ∧ ∀ x ∈ K, ‖f x - g n x‖ ≤ d := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T : (X →ᵇ ℝ) → ℝ × C(↥K, ℝ) :=
    fun f => (‖f‖, ⟨fun x => f x.val, f.continuous.comp continuous_subtype_val⟩)
  let e := TopologicalSpace.denseSeq (Set.range T)
  have hr : DenseRange e := TopologicalSpace.denseRange_denseSeq _
  choose g hg using fun n => (e n).property
  refine ⟨g, ?_⟩
  intro f d hd
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hr ⟨T f, Set.mem_range_self _⟩ d hd
  change dist (T f) (e n).val < d at hn
  rw [← hg n, Prod.dist_eq, max_lt_iff] at hn
  refine ⟨n, ?_, ?_⟩
  · have h : dist ‖f‖ ‖g n‖ < d := hn.1
    rw [Real.dist_eq, abs_lt] at h
    linarith
  · intro x hx
    have h := (ContinuousMap.dist_apply_le_dist (f := (T f).2)
      (g := (T (g n)).2) (⟨x, hx⟩ : K)).trans hn.2.le
    rw [dist_eq_norm] at h
    exact h

section Separate
variable (i : (X →ᵇ ℝ) →ₗᵢ[ℝ] E) (S : Set (StrongDual ℝ E))

theorem spread {d M : ℝ} (hd : 0 < d) (hM : 0 ≤ M)
    (hb : ∀ μ ∈ S, ‖(tests i μ).toStrongDual‖ ≤ M)
    (K : Set X) (ht : ∀ μ ∈ S, ∀ u : X →ᵇ ℝ, (∀ x ∈ K, u x = 0) → ‖μ (i u)‖ ≤ d * ‖u‖)
    (f g : X →ᵇ ℝ) (hg : ‖g‖ ≤ ‖f‖ + d) (hfg : ∀ x ∈ K, ‖f x - g x‖ ≤ d)
    (L : WeakDual ℝ (X →ᵇ ℝ)) (hL : L ∈ closure (tests i '' S)) :
    dist (L f) (L g) ≤ M * d + d * (2 * ‖f‖ + 2 * d) := by
  obtain ⟨a, ha, ea⟩ := split (f - g) d hd.le
  have hz : ∀ x ∈ K, (f - g - a) x = 0 :=
    fun x hx => sub_eq_zero.mpr (ea x (hfg x hx)).symm
  have hn : ‖f - g - a‖ ≤ 2 * ‖f‖ + 2 * d := by
    linarith [norm_sub_le (f - g) a, norm_sub_le f g]
  refine closure_minimal ?_ (isClosed_le
    ((WeakDual.eval_continuous f).dist (WeakDual.eval_continuous g)) continuous_const) hL
  rintro _ ⟨μ, hμ, rfl⟩
  let U := (tests i μ).toStrongDual
  change dist (U f) (U g) ≤ _
  rw [dist_eq_norm, ← map_sub]
  have e : U (f - g) = U a + U (f - g - a) := by rw [map_sub U (f - g)]; abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add
    ((U.le_opNorm a).trans (mul_le_mul (hb μ hμ) ha (norm_nonneg _) hM))
    ((ht μ hμ _ hz).trans (mul_le_mul_of_nonneg_left hn hd.le)))

theorem distinguish (hb : BoundedTests i S) (ht : TightTests i S) :
    ∃ b : ℕ × ℕ → (X →ᵇ ℝ), ∀ u ∈ closure (tests i '' S),
      ∀ v ∈ closure (tests i '' S), (∀ k, u (b k) = v (b k)) → u = v := by
  obtain ⟨C, hC⟩ := hb
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hB : ∀ μ ∈ S, ‖(tests i μ).toStrongDual‖ ≤ M :=
    fun μ hμ => (hC μ hμ).trans (le_max_left _ _)
  let d : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hd : ∀ n, 0 < d n := by intro n; dsimp [d]; positivity
  have td : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose K hK hk using fun n => ht (d n) (hd n)
  choose g hg using fun n => dense_tests (K n) (hK n)
  refine ⟨fun p => g p.1 p.2, ?_⟩
  intro u hu v hv eq
  apply DFunLike.ext
  intro f
  let R (n : ℕ) := M * d n + d n * (2 * ‖f‖ + 2 * d n)
  have tr : Tendsto R atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      (td.const_mul M).add (td.mul ((tendsto_const_nhds (x := 2 * ‖f‖)).add
        (td.const_mul 2)))
  apply dist_le_zero.mp
  have tr' : Tendsto (fun n => R n + R n) atTop (𝓝 0) := by simpa using tr.add tr
  apply ge_of_tendsto tr'
  apply Eventually.of_forall
  intro n
  obtain ⟨m, hm, hh⟩ := hg n f (d n) (hd n)
  have su := spread i S (hd n) hM hB (K n) (hk n) f (g n m) hm hh u hu
  have sv := spread i S (hd n) hM hB (K n) (hk n) f (g n m) hm hh v hv
  have e : u (g n m) = v (g n m) := eq (n, m)
  rw [e] at su
  exact (dist_triangle_right _ _ (v (g n m))).trans (add_le_add su sv)

theorem sequential (hb : BoundedTests i S) (ht : TightTests i S) : Extract i S := by
  let T := closure (tests i '' S)
  let : CompactSpace T := isCompact_iff_compactSpace.mp (compact_image i S hb)
  obtain ⟨b, hb'⟩ := distinguish i S hb ht
  let P : T → ℕ × ℕ → ℝ := fun L k => L.val (b k)
  have hP : Continuous P := continuous_pi fun k =>
    (WeakDual.eval_continuous (b k)).comp continuous_subtype_val
  have hin : Function.Injective P :=
    fun u v e => Subtype.ext (hb' _ u.property _ v.property fun k => congrFun e k)
  have : SecondCountableTopology T :=
    (hP.isClosedEmbedding hin).isEmbedding.secondCountableTopology
  intro a ha
  let r : ℕ → T := fun n => ⟨tests i (a n), subset_closure ⟨a n, ha n, rfl⟩⟩
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq r
  obtain ⟨μ, hμ⟩ := onto i z.val
  refine ⟨μ, φ, hφ, ?_⟩
  intro f
  change Tendsto (fun n => (r (φ n)).val f) atTop (𝓝 (tests i μ f))
  rw [hμ]
  exact ((WeakDual.eval_continuous f).comp continuous_subtype_val).continuousAt.tendsto.comp hz

end Separate

def includeTests (Y : Type u) [TopologicalSpace Y] :
    (Y →ᵇ ℝ) →ₗᵢ[ℝ] AllTests Y where
  toFun f := f.compContinuous ⟨fun y : WithDiscreteTopology Y => y.ofTopology,
    continuous_of_discreteTopology⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let g := f.compContinuous ⟨fun y : WithDiscreteTopology Y => y.ofTopology,
      continuous_of_discreteTopology⟩
    change ‖g‖ = ‖f‖
    exact le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
      (fun y => f.norm_coe_le_norm y.ofTopology))
      ((BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr
        (fun y => g.norm_coe_le_norm (WithTopology.toTopology ⊥ y)))

theorem charge {Y : Type u} (μ : StrongDual ℝ (AllTests Y)) :
    mass μ ∅ = 0 ∧ ∀ A B : Set Y, Disjoint A B →
      mass μ (A ∪ B) = mass μ A + mass μ B := by
  let I (A : Set Y) := BoundedContinuousFunction.indicator
    {y : WithDiscreteTopology Y | y.ofTopology ∈ A} (isClopen_discrete _)
  constructor
  · have e : I ∅ = 0 := by
      ext y
      simp [I, BoundedContinuousFunction.indicator_apply]
    change μ (I ∅) = 0
    rw [e, map_zero]
  intro A B hd
  have e : I (A ∪ B) = I A + I B := by
    ext y
    by_cases h : y.ofTopology ∈ A
    · have k := Set.disjoint_left.mp hd h
      simp [I, BoundedContinuousFunction.indicator_apply, Set.indicator, h, k]
    · by_cases k : y.ofTopology ∈ B <;>
        simp [I, BoundedContinuousFunction.indicator_apply, Set.indicator, h, k]
  change μ (I (A ∪ B)) = μ (I A) + μ (I B)
  rw [e, map_add]

theorem bounded {i : (X →ᵇ ℝ) →ₗᵢ[ℝ] E} {S : Set (StrongDual ℝ E)}
    (h : ∃ M : ℝ, ∀ μ ∈ S, ‖μ‖ ≤ M) : BoundedTests i S := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun μ hμ => ?_⟩
  apply le_trans _ (hM μ hμ)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ)
  intro f
  change ‖μ (i f)‖ ≤ ‖μ‖ * ‖f‖
  simpa only [i.norm_map] using μ.le_opNorm (i f)

theorem tight {S : Set (StrongDual ℝ (AllTests X))} (h : TightTV S) :
    TightTests (includeTests X) S := by
  intro d hd
  obtain ⟨K, hK, ht⟩ := h d hd
  refine ⟨K, hK, fun μ hμ f hf => ?_⟩
  simpa only [(includeTests X).norm_map] using ht μ hμ ((includeTests X) f) hf

def dirac (n : ℕ) : StrongDual ℝ (ℕ →ᵇ ℝ) :=
  BoundedContinuousFunction.evalCLM ℝ n

theorem dirac_bd : ∃ M : ℝ, ∀ μ ∈ Set.range dirac, ‖μ‖ ≤ M := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact f.norm_coe_le_norm n

theorem dirac_fail :
    ¬ Extract (LinearIsometry.id : (ℕ →ᵇ ℝ) →ₗᵢ[ℝ] (ℕ →ᵇ ℝ)) (Set.range dirac) := by
  intro h
  obtain ⟨μ, φ, hm, he⟩ := h dirac (fun n => ⟨n, rfl⟩)
  let A := Set.range fun n : ℕ => φ (2 * n)
  let f := BoundedContinuousFunction.indicator A (isClopen_discrete _)
  have ht : Tendsto (fun n => f (φ n)) atTop (𝓝 (μ f)) := he f
  have heven : StrictMono (fun n : ℕ => 2 * n) := by intro x y hxy; dsimp; omega
  have hodd : StrictMono (fun n : ℕ => 2 * n + 1) := by intro x y hxy; dsimp; omega
  have te : Tendsto (fun n => f (φ (2 * n))) atTop (𝓝 (μ f)) :=
    ht.comp heven.tendsto_atTop
  have to' : Tendsto (fun n => f (φ (2 * n + 1))) atTop (𝓝 (μ f)) :=
    ht.comp hodd.tendsto_atTop
  have ev : (fun n => f (φ (2 * n))) = fun _ => (1 : ℝ) := by
    funext n
    have hx : φ (2 * n) ∈ A := ⟨n, rfl⟩
    simp [f, BoundedContinuousFunction.indicator_apply, hx]
  have od : (fun n => f (φ (2 * n + 1))) = fun _ => (0 : ℝ) := by
    funext n
    have hx : φ (2 * n + 1) ∉ A := by
      rintro ⟨m, hm'⟩
      have := hm.injective hm'
      omega
    simp [f, BoundedContinuousFunction.indicator_apply, hx]
  rw [ev] at te
  rw [od] at to'
  exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds te).trans
    (tendsto_nhds_unique to' tendsto_const_nhds))

/-- A cluster charge at infinity puts mass one on every cofinite set. -/
theorem at_infinity :
    let i : (ℕ →ᵇ ℝ) →ₗᵢ[ℝ] (ℕ →ᵇ ℝ) := LinearIsometry.id
    ∃ μ : StrongDual ℝ (ℕ →ᵇ ℝ), μ 1 = 1 ∧ (∀ f, 0 ≤ f → 0 ≤ μ f) ∧
      Extract i {μ} ∧ ¬ TightTests i {μ} := by
  classical
  intro i
  let u := fun n => tests i (dirac n)
  have h : IsCompact (closure (tests i '' Set.range dirac)) :=
    compact_image _ _ (bounded dirac_bd)
  obtain ⟨z, _, hz⟩ := h.exists_mapClusterPt_of_frequently
    (f := u) (l := atTop) (Eventually.frequently (Eventually.of_forall fun n =>
      subset_closure ⟨dirac n, ⟨n, rfl⟩, rfl⟩))
  have eval (f : ℕ →ᵇ ℝ) (hf : ∀ᶠ n in atTop, f n = 1) : z f = 1 := by
    refine (isClosed_eq (WeakDual.eval_continuous f) continuous_const).mem_of_mapClusterPt hz ?_
    exact hf
  refine ⟨z.toStrongDual, eval 1 (Eventually.of_forall fun _ => rfl), ?_, ?_, ?_⟩
  · intro f hf
    apply (isClosed_le continuous_const (WeakDual.eval_continuous f)).mem_of_mapClusterPt hz
    exact Eventually.of_forall (fun n => hf n)
  · intro a ha
    refine ⟨z.toStrongDual, id, strictMono_id, fun f => ?_⟩
    have eq : a = fun _ => z.toStrongDual := funext (fun n => ha n)
    rw [eq]
    exact tendsto_const_nhds
  · intro ht
    obtain ⟨K, hK, hk⟩ := ht (1/2) (by norm_num)
    let f := BoundedContinuousFunction.indicator Kᶜ (isClopen_discrete _)
    have he : z f = 1 := by
      obtain ⟨m, hm⟩ := hK.finite_of_discrete.bddAbove
      apply eval
      filter_upwards [eventually_gt_atTop m] with n hn
      have hh : n ∈ Kᶜ := fun hmem => (hn.not_ge (hm hmem))
      simp [f, BoundedContinuousFunction.indicator_apply, hh]
    have hn : ‖f‖ ≤ 1 := by
      apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
      intro n
      by_cases hx : n ∈ Kᶜ <;>
        simp only [f, BoundedContinuousFunction.indicator_apply, Set.indicator, hx,
          if_true, if_false, Pi.one_apply, norm_one, norm_zero, zero_le_one, le_refl]
    have hz' : ∀ n ∈ K, f n = 0 := by
      intro n hh
      have hc : n ∉ Kᶜ := fun hmem => hmem hh
      simp [f, BoundedContinuousFunction.indicator_apply, hc]
    have e := hk z.toStrongDual rfl f hz'
    change ‖z f‖ ≤ 1/2 * ‖f‖ at e
    rw [he, norm_one] at e
    linarith

end OMA.Charges
open OMA.Charges

theorem OMA.solution : type_of% @OMA.S_mo_140760.main := by
  refine ⟨fun _ _ _ _ _ i S => criterion i S, fun _ _ _ _ _ i S => sequential i S, ?_, ?_⟩
  · intro X _
    refine ⟨fun μ => charge μ, includeTests X, fun _ _ => rfl, ?_⟩
    intro S h
    have hb : BoundedTests (includeTests X) S := bounded h
    exact ⟨(criterion _ _).mpr hb, fun ht => sequential _ _ hb (tight ht)⟩
  · exact ⟨(criterion _ _).mpr (bounded dirac_bd), dirac_fail, at_infinity⟩

end
