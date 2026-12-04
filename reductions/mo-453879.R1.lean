import OMAStatements.S_mo_453879

namespace OMA.R_mo_453879_R1

/-! The sampling bounds use a finite cover or a separated net. The rank comparison comes
from inclusions of offsets. A concentrated atomless law lets a sample miss the circle class,
and radial retraction identifies the population rank with the first homology of the circle. -/
open MeasureTheory Set Metric
open OMA.S_mo_453879
open scoped ENNReal NNReal BigOperators Function

private theorem real_measure_compl {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : Set X} (hK : MeasurableSet K) :
    μ.real Kᶜ = 1 - μ.real K :=
  probReal_compl_eq_one_sub hK

private theorem coverBound {d n : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
    (K : Set (Euclidean d)) (ε p : ℝ) (center : ι → Euclidean d)
    (hm : MeasurableSet K) (hμ : μ K = 1)
    (hε : 0 < ε) (_hp : p ≤ 1)
    (hC : ∀ x ∈ K, ∃ i, dist x (center i) ≤ ε / 2)
    (hP : ∀ i, p ≤ μ.real (ball (center i) (ε / 2))) :
    failureProbability μ n K ε ≤ (Fintype.card ι : ℝ) * (1 - p) ^ n := by
  classical
  let A : Set (Fin n → Euclidean d) := univ.pi (fun _ => K)
  let B (i : ι) : Set (Euclidean d) := ball (center i) (ε / 2)
  let M (i : ι) : Set (Fin n → Euclidean d) := univ.pi (fun _ => (B i)ᶜ)
  have : IsProbabilityMeasure (sampleLaw μ n) := by unfold sampleLaw; infer_instance
  have hA : (sampleLaw μ n).real Aᶜ = 0 := by
    have hAm : MeasurableSet A := MeasurableSet.univ_pi (fun _ => hm)
    have hAone : sampleLaw μ n A = 1 := by
      simp [sampleLaw, A, Measure.pi_pi, hμ]
    rw [real_measure_compl _ hAm, measureReal_def, hAone, ENNReal.toReal_one, sub_self]
  have hM (i : ι) : (sampleLaw μ n).real (M i) ≤ (1 - p) ^ n := by
    have hBi : MeasurableSet (B i) := measurableSet_ball
    have h1 : μ.real (B i)ᶜ = 1 - μ.real (B i) := real_measure_compl μ hBi
    have hle : μ.real (B i)ᶜ ≤ 1 - p := by
      rw [h1]
      exact sub_le_sub_left (hP i) _
    change ((Measure.pi (fun _ : Fin n => μ)) (univ.pi (fun _ => (B i)ᶜ))).toReal ≤ _
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ measureReal_nonneg hle _
  have hsubset : {x | ε < hausdorffDist K (range x)} ⊆ Aᶜ ∪ ⋃ i, M i := by
    intro x hx
    by_cases hgood : x ∈ A
    · apply Or.inr
      by_contra hi
      have hhit (i : ι) : ∃ j, x j ∈ B i := by
        by_contra hn
        apply hi
        refine mem_iUnion.2 ⟨i, ?_⟩
        intro j _
        exact fun hj => hn ⟨j,hj⟩
      have hd : hausdorffDist K (range x) ≤ ε := by
        apply hausdorffDist_le_of_mem_dist hε.le
        · intro y hy
          obtain ⟨i,hi'⟩ := hC y hy
          obtain ⟨j,hj⟩ := hhit i
          refine ⟨x j, ⟨j,rfl⟩, ?_⟩
          have hj' : dist (x j) (center i) < ε / 2 := hj
          have ht := dist_triangle_right y (x j) (center i)
          linarith
        · rintro _ ⟨j,rfl⟩
          exact ⟨x j, hgood j (mem_univ j), by simpa using hε.le⟩
      exact (not_lt_of_ge hd) hx
    · exact Or.inl hgood
  calc
    failureProbability μ n K ε ≤ (sampleLaw μ n).real (Aᶜ ∪ ⋃ i, M i) :=
      measureReal_mono hsubset
    _ ≤ (sampleLaw μ n).real Aᶜ + (sampleLaw μ n).real (⋃ i, M i) :=
      measureReal_union_le _ _
    _ ≤ ∑ i, (sampleLaw μ n).real (M i) := by
      rw [hA, zero_add]
      exact measureReal_iUnion_fintype_le M
    _ ≤ ∑ _i : ι, (1 - p) ^ n := Finset.sum_le_sum (fun i _ => hM i)
    _ = (Fintype.card ι : ℝ) * (1 - p) ^ n := by
      simp

private theorem finiteCover {d n m : ℕ} (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
    (K : Set (Euclidean d)) (ε p : ℝ) (center : Fin m → Euclidean d)
    (_hn : 0 < n) (_hKn : K.Nonempty) (hK : IsCompact K) (hμ : μ K = 1)
    (hε : 0 < ε) (_hp₀ : 0 < p) (hp : p ≤ 1)
    (hC : ∀ x ∈ K, ∃ i, dist x (center i) < ε / 2)
    (hP : ∀ i, p ≤ μ.real (ball (center i) (ε / 2))) :
    failureProbability μ n K ε ≤ m * (1 - p) ^ n := by
  simpa only [Fintype.card_fin] using
    coverBound μ K ε p center hK.isClosed.measurableSet hμ hε hp
      (fun x hx => (hC x hx).imp (fun _ h => h.le)) hP

private theorem lowerMassBound {d n q : ℕ} (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
    (K : Set (Euclidean d)) (ε c : ℝ) (_hn : 0 < n) (hKn : K.Nonempty)
    (hK : IsCompact K) (hμ : μ K = 1) (hε : 0 < ε) (hc : 0 < c)
    (hMass : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ ε / 2 → c * r ^ q ≤ μ.real (ball x r)) :
    failureProbability μ n K ε ≤
      Real.exp (-((n : ℝ) * c * (ε / 2) ^ q)) / (c * (ε / 4) ^ q) := by
  classical
  let r : ℝ≥0 := ⟨ε / 4, by positivity⟩
  let δ : ℝ≥0 := 2 * r
  have hr : (r : ℝ) = ε / 4 := rfl
  have hδ : (δ : ℝ) = ε / 2 := by
    change (2 : ℝ) * (r : ℝ) = _
    rw [hr]
    ring
  obtain ⟨N, _, hNf, hNc⟩ := exists_finite_isCover_of_isCompact (ε := r)
    (by intro h; have hh := congrArg NNReal.toReal h; change ε / 4 = 0 at hh; linarith) hK
  have hpack : packingNumber δ K ≠ ⊤ :=
    ne_of_lt ((packingNumber_two_mul_le_externalCoveringNumber r K).trans_lt
      (hNc.externalCoveringNumber_le_encard.trans_lt
        (lt_top_iff_ne_top.mpr (Set.encard_ne_top_iff.mpr hNf))))
  let C := maximalSeparatedSet δ K
  have hCf : C.Finite :=
    Set.encard_ne_top_iff.mp ((encard_maximalSeparatedSet hpack).trans_ne hpack)
  let : Fintype C := hCf.fintype
  have hCsub : C ⊆ K := maximalSeparatedSet_subset
  have hCcov : IsCover δ K C := isCover_maximalSeparatedSet hpack
  have hcenters : ∀ x ∈ K, ∃ y : C, dist x y.val ≤ ε / 2 := by
    intro x hx
    have hcover := (isCover_iff_subset_iUnion_closedBall.mp hCcov) hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp hcover
    obtain ⟨hyC, hyBall⟩ := mem_iUnion.mp hy
    exact ⟨⟨y, hyC⟩, by simpa [hδ] using hyBall⟩
  have hsep : IsSeparated (δ : ℝ≥0∞) C := isSeparated_maximalSeparatedSet
  have hdisj : Pairwise (Disjoint on fun i : C => ball i.val (ε / 4)) := by
    intro i j hij
    have hdist : ε / 2 < dist i.val j.val := by
      have hh := hsep i.property j.property (fun he => hij (Subtype.ext he))
      change (δ : ℝ≥0∞) < edist i.val j.val at hh
      rw [edist_dist, ENNReal.coe_nnreal_eq] at hh
      exact lt_of_not_ge (fun h => hh.not_ge (ENNReal.ofReal_le_ofReal (h.trans_eq hδ.symm)))
    refine Set.disjoint_left.mpr ?_
    intro y hi hj
    have hi' : dist y i.val < ε / 4 := hi
    have hj' : dist y j.val < ε / 4 := hj
    linarith [dist_triangle_left i.val j.val y]
  let p := c * (ε / 2) ^ q
  let t := c * (ε / 4) ^ q
  have ht₀ : 0 < t := by dsimp [t]; positivity
  obtain ⟨k, hk⟩ := hKn
  have hp₁ : p ≤ 1 := by
    have h := hMass k hk (ε / 2) (by positivity) le_rfl
    have hh : μ.real (ball k (ε / 2)) ≤ μ.real univ := measureReal_mono (subset_univ _)
    simpa only [probReal_univ] using h.trans hh
  have hb := coverBound (n := n) μ K ε p (fun i : C => i.val) hK.isClosed.measurableSet hμ hε hp₁
    hcenters (fun i => hMass i.val (hCsub i.property) _ (by positivity) le_rfl)
  have hcount : (Fintype.card C : ℝ) ≤ 1 / t := by
    apply (le_div_iff₀ ht₀).mpr
    calc
      (Fintype.card C : ℝ) * t = ∑ _i : C, t := by simp
      _ ≤ ∑ i : C, μ.real (ball i.val (ε / 4)) := by
        exact Finset.sum_le_sum (fun i _ => hMass _ (hCsub i.property) _ (by positivity) (by linarith))
      _ ≤ 1 := by
        simpa only [probReal_univ] using
          (sum_measureReal_le_measureReal_univ (μ := μ) (s := Finset.univ)
            (t := fun i : C => ball i.val (ε / 4))
            (fun _ _ => measurableSet_ball) (fun _ _ _ _ hij => hdisj hij))
  have hexp : (1 - p) ^ n ≤ Real.exp (-((n : ℝ) * c * (ε / 2) ^ q)) := by
    have h : 1 - p ≤ Real.exp (-p) := by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr hp₁) h n
    rw [← Real.exp_nat_mul] at hp
    have he : (n : ℝ) * (-p) = -((n : ℝ) * c * (ε / 2) ^ q) := by
      dsimp [p]
      ring
    rwa [he] at hp
  calc
    failureProbability μ n K ε ≤ (Fintype.card C : ℝ) * (1 - p) ^ n := hb
    _ ≤ (1 / t) * Real.exp (-((n : ℝ) * c * (ε / 2) ^ q)) :=
      mul_le_mul hcount hexp (by positivity) (by positivity)
    _ = Real.exp (-((n : ℝ) * c * (ε / 2) ^ q)) / (c * (ε / 4) ^ q) := by
      dsimp [t]
      ring

open CategoryTheory CategoryTheory.Limits

private theorem inc_comp {X : Type} [TopologicalSpace X] {A B C : Set X}
    (h : A ⊆ B) (k : B ⊆ C) : (TopCat.ofHom (ContinuousMap.inclusion h)) ≫ (TopCat.ofHom (ContinuousMap.inclusion k)) = (TopCat.ofHom (ContinuousMap.inclusion (h.trans k))) := by
  ext x
  rfl

private theorem inc_rank_le_middle (k : ℕ) {X : Type} [TopologicalSpace X]
    {A B C D : Set X} (h₁ : A ⊆ B) (h₂ : B ⊆ C) (h₃ : C ⊆ D) :
    LinearMap.rank ((rationalHomology k).map ((TopCat.ofHom (ContinuousMap.inclusion (h₁.trans (h₂.trans h₃)))))).hom ≤
      LinearMap.rank ((rationalHomology k).map ((TopCat.ofHom (ContinuousMap.inclusion h₂)))).hom := by
  rw [← inc_comp h₁ (h₂.trans h₃), ← inc_comp h₂ h₃]
  simp only [Functor.map_comp, ModuleCat.hom_comp]
  exact (LinearMap.rank_comp_le_left _ _).trans (LinearMap.rank_comp_le_right _ _)

private theorem offset_inc {d : ℕ} (K : Set (Euclidean d)) {a b : ℝ} (hab : a ≤ b) :
    offset K a ⊆ offset K b := fun _ hx => le_trans hx hab

private theorem rank_eq_inc {d k : ℕ} {K : Set (Euclidean d)} {a b : ℝ} (hab : a ≤ b) :
    persistentRank k K a b =
      LinearMap.rank ((rationalHomology k).map ((TopCat.ofHom (ContinuousMap.inclusion (offset_inc K hab))))).hom := by
  unfold persistentRank
  rw [dif_pos hab]
  rfl

private theorem offset_shift {d : ℕ} {K S : Set (Euclidean d)} (hfin : hausdorffEDist K S ≠ ⊤)
    {ε r s : ℝ} (hDist : hausdorffDist K S ≤ ε) (h : r + ε ≤ s) :
    offset K r ⊆ offset S s := by
  intro x hx
  change infDist x K ≤ r at hx
  change infDist x S ≤ s
  have hh := infDist_le_infDist_add_hausdorffDist (x := x) hfin
  linarith

private theorem rankSandwich (d k : ℕ) (K S : Set (Euclidean d)) (ε a b : ℝ)
    (hKn : K.Nonempty) (hSn : S.Nonempty) (hK : IsCompact K) (hS : IsCompact S)
    (hε : 0 ≤ ε) (hDist : hausdorffDist K S ≤ ε) (hab : a + 2 * ε ≤ b) :
    persistentRank k K (a - ε) (b + ε) ≤ persistentRank k S a b ∧
      persistentRank k S a b ≤ persistentRank k K (a + ε) (b - ε) := by
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hKn hSn hK.isBounded hS.isBounded
  have hfin' : hausdorffEDist S K ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have hDist' : hausdorffDist S K ≤ ε := by rwa [hausdorffDist_comm]
  have hab' : a ≤ b := by linarith
  constructor
  · rw [rank_eq_inc (by linarith : a - ε ≤ b + ε), rank_eq_inc hab']
    exact inc_rank_le_middle k
      (offset_shift hfin hDist (show (a - ε) + ε ≤ a by linarith))
      (offset_inc S hab')
      (offset_shift hfin' hDist' (show b + ε ≤ b + ε by rfl))
  · have hab'' : a + ε ≤ b - ε := by linarith
    rw [rank_eq_inc hab', rank_eq_inc hab'']
    exact inc_rank_le_middle k
      (offset_shift hfin' hDist' (show a + ε ≤ a + ε by rfl))
      (offset_inc K hab'')
      (offset_shift hfin hDist (show (b - ε) + ε ≤ b by linarith))

private theorem homology_map_eq {X Y : TopCat} {f g : X ⟶ Y} (k : ℕ)
    (H : TopCat.Homotopy f g) : (rationalHomology k).map f = (rationalHomology k).map g :=
  H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℚ ℚ) k

private theorem homology_id_zero (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    {k : ℕ} (hk : k ≠ 0) : 𝟙 ((rationalHomology k).obj (TopCat.of X)) = 0 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  let f : TopCat.of X ⟶ TopCat.of Unit := TopCat.ofHom e.toFun
  let g : TopCat.of Unit ⟶ TopCat.of X := TopCat.ofHom e.invFun
  obtain ⟨H⟩ := e.left_inv
  have h := homology_map_eq k (f := f ≫ g) (g := 𝟙 _) H
  have hzero : Limits.IsZero ((rationalHomology k).obj (TopCat.of Unit)) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat ℚ) k (ModuleCat.of ℚ ℚ) (TopCat.of Unit) hk
  rw [Functor.map_comp, (rationalHomology k).map_id, hzero.eq_of_tgt ((rationalHomology k).map f) 0,
    zero_comp] at h
  exact h.symm

private theorem clustered_rank_zero (d n : ℕ) (hn : 0 < n) (center : Euclidean d)
    (x : Fin n → Euclidean d) (hx : ∀ j, x j ∈ ball center (1 / 16)) :
    persistentRank 1 (range x) (1 / 4) (1 / 2) = 0 := by
  let i : Fin n := ⟨0, hn⟩
  let B := closedBall (x i) (3 / 8)
  have hnin : (range x).Nonempty := ⟨x i, mem_range_self i⟩
  have hi : dist (x i) center < 1 / 16 := hx i
  have hA : offset (range x) (1 / 4) ⊆ B := by
    intro y hy
    have hlow : dist y (x i) - 1 / 8 ≤ infDist y (range x) := by
      apply (le_infDist hnin).mpr
      rintro _ ⟨j,rfl⟩
      have hj : dist (x j) center < 1 / 16 := hx j
      linarith [dist_triangle y (x j) (x i), dist_triangle_right (x j) (x i) center]
    change infDist y (range x) ≤ 1 / 4 at hy
    change dist y (x i) ≤ 3 / 8
    linarith
  have hB : B ⊆ offset (range x) (1 / 2) := by
    intro y hy
    change dist y (x i) ≤ 3 / 8 at hy
    exact (infDist_le_dist_of_mem (mem_range_self i)).trans (hy.trans (by norm_num))
  let : ContractibleSpace B := contractibleSpace_closedBall (by norm_num)
  rw [rank_eq_inc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
  have heq : TopCat.ofHom (ContinuousMap.inclusion
      (offset_inc (range x) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))) =
      TopCat.ofHom (ContinuousMap.inclusion hA) ≫ TopCat.ofHom (ContinuousMap.inclusion hB) :=
    (inc_comp hA hB).symm
  rw [heq, Functor.map_comp]
  have hz : (rationalHomology 1).map (TopCat.ofHom (ContinuousMap.inclusion hA)) = 0 := by
    rw [← Category.comp_id ((rationalHomology 1).map (TopCat.ofHom (ContinuousMap.inclusion hA))),
      homology_id_zero B (by decide), comp_zero]
  rw [hz, zero_comp]
  change LinearMap.rank (0 : ((rationalHomology 1).obj (TopCat.of (offset (range x) (1 / 4)))) →ₗ[ℚ]
    ((rationalHomology 1).obj (TopCat.of (offset (range x) (1 / 2))))) = 0
  exact LinearMap.rank_zero

private theorem has_circle_measure :
    ∃ ν : Measure (Euclidean 2), IsProbabilityMeasure ν ∧ ν.support = (sphere (0 : Euclidean 2) 1) ∧ ∀ y, ν {y} = 0 := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let ρ : Measure (AddCircle (1 : ℝ)) := volume
  have : IsProbabilityMeasure ρ := ⟨by simp [ρ]⟩
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have : Nontrivial (AddCircle (1 : ℝ)) :=
    ⟨⟨e.symm (-1), e.symm 1, fun h => Circle.neg_ne_self 1 (e.symm.injective h)⟩⟩
  have : NullSingletonClass ρ := Measure.IsAddHaarMeasure.nullSingletonClass ρ
  let u := Complex.orthonormalBasisOneI.repr
  let f : AddCircle (1 : ℝ) → (Euclidean 2) := fun t => u ((e t : Circle) : ℂ)
  have hf : Continuous f := u.continuous.comp (continuous_subtype_val.comp e.continuous)
  have hf_inj : Function.Injective f := u.injective.comp (Subtype.val_injective.comp e.injective)
  have hf_range : range f = (sphere (0 : Euclidean 2) 1) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact Circle.norm_coe (e a)
    · intro hx
      let z : Circle := ⟨u.symm x, by
        change u.symm x ∈ sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp hx⟩
      obtain ⟨t, ht⟩ := e.surjective z
      exact ⟨t, by change u ((e t : Circle) : ℂ) = x; rw [ht]; exact u.apply_symm_apply x⟩
  let ν := ρ.map f
  refine ⟨ν, Measure.isProbabilityMeasure_map hf.measurable.aemeasurable, ?_, ?_⟩
  · apply subset_antisymm
    · apply Measure.support_subset_of_isClosed isClosed_sphere
      rw [mem_ae_iff, Measure.map_apply hf.measurable isClosed_sphere.measurableSet.compl]
      have h : f ⁻¹' (sphere (0 : Euclidean 2) 1)ᶜ = ∅ := by
        rw [← hf_range]; simp
      rw [h, measure_empty]
    · rw [← hf_range]
      rintro _ ⟨t, rfl⟩
      apply (Measure.mem_support_iff_forall _).mpr
      intro U hU
      obtain ⟨V, hVU, hVo, htV⟩ := _root_.mem_nhds_iff.mp hU
      have hV : ν V = ρ (f ⁻¹' V) := Measure.map_apply hf.measurable hVo.measurableSet
      apply lt_of_lt_of_le _ (measure_mono hVU)
      rw [hV]
      exact (hVo.preimage hf).measure_pos ρ ⟨t,htV⟩
  · intro y
    rw [Measure.map_apply hf.measurable (measurableSet_singleton _)]
    exact ((Set.subsingleton_singleton.preimage hf_inj) : (f ⁻¹' {y}).Subsingleton).countable.measure_zero ρ

private theorem concentrated_measure (n : ℕ) (α : ℝ) (hn : 0 < n) (hα : 0 < α)
    (hα₁ : α < 1) :
    ∃ μ : Measure (Euclidean 2), IsProbabilityMeasure μ ∧ μ.support = (sphere (0 : Euclidean 2) 1) ∧
       (∀ y, μ {y} = 0) ∧
       1 - α < (sampleLaw μ n).real {x | persistentRank 1 (range x) (1 / 4) (1 / 2) = 0} := by
  obtain ⟨ν, hν, hs, hnull⟩ := has_circle_measure
  let p : Euclidean 2 := Complex.orthonormalBasisOneI.repr 1
  have hp : p ∈ (sphere (0 : Euclidean 2) 1) := by
    rw [mem_sphere_zero_iff_norm]
    simp [p]
  let B := ball p (1 / 16)
  have hBm : MeasurableSet B := measurableSet_ball
  have hBpos : ν B ≠ 0 := by
    rw [← hs] at hp
    exact (((Measure.mem_support_iff_forall p).mp hp) B (ball_mem_nhds p (by norm_num))).ne'
  have hBfin : ν B ≠ ⊤ := measure_ne_top ν B
  let ξ := (ν B)⁻¹ • ν.restrict B
  have hξB : ξ B = 1 := by
    simp [ξ, Measure.smul_apply, Measure.restrict_apply hBm, ENNReal.inv_mul_cancel hBpos hBfin]
  have hξ : IsProbabilityMeasure ξ := ⟨by
    simp [ξ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, ENNReal.inv_mul_cancel hBpos hBfin]⟩
  let t : ℝ := α / (2 * (n : ℝ))
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := by
    dsimp [t]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hnt : (n : ℝ) * t = α / 2 := by dsimp [t]; field_simp
  let μ := ENNReal.ofReal (1 - t) • ξ + ENNReal.ofReal t • ν
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) ht.le]
    simp⟩
  have : IsProbabilityMeasure (sampleLaw μ n) := by unfold sampleLaw; infer_instance
  have hνK : ν (sphere (0 : Euclidean 2) 1)ᶜ = 0 := by
    simpa only [hs] using Measure.measure_compl_support (μ := ν)
  refine ⟨μ, hμ, ?_, ?_, ?_⟩
  · apply subset_antisymm
    · apply Measure.support_subset_of_isClosed isClosed_sphere
      rw [mem_ae_iff]
      have hξK : ξ (sphere (0 : Euclidean 2) 1)ᶜ = 0 := by
        have hν' : (ν.restrict B) (sphere (0 : Euclidean 2) 1)ᶜ = 0 :=
          le_antisymm (le_trans (Measure.restrict_le_self (s := B) (μ := ν) _) hνK.le) bot_le
        simp [ξ, Measure.smul_apply, hν']
      simp [μ, Measure.add_apply, Measure.smul_apply, hξK, hνK]
    · rw [← hs]
      intro y hy
      apply (Measure.mem_support_iff_forall _).mpr
      intro U hU
      have hνU := (Measure.mem_support_iff_forall y).mp hy U hU
      have hpositive : 0 < ENNReal.ofReal t * ν U := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ht).ne' hνU.ne'
      exact hpositive.trans_le (by simp [μ, Measure.add_apply, Measure.smul_apply])
  · intro y
    have hξy : ξ {y} = 0 := by
      have hν' : (ν.restrict B) {y} = 0 :=
        le_antisymm (le_trans (Measure.restrict_le_self (s := B) (μ := ν) _) (hnull y).le) bot_le
      simp [ξ, Measure.smul_apply, hν']
    simp [μ, Measure.add_apply, Measure.smul_apply, hnull, hξy]
  · let A : Set (Fin n → (Euclidean 2)) := univ.pi fun _ => B
    have hsub : A ⊆ {x | persistentRank 1 (range x) (1 / 4) (1 / 2) = 0} :=
      fun x hx => clustered_rank_zero 2 n hn p x fun j => hx j (mem_univ j)
    have hμB : ENNReal.ofReal (1 - t) ≤ μ B := by
      simp [μ, Measure.add_apply, Measure.smul_apply, hξB]
    have hlower : 1 - t ≤ μ.real B := by
      rw [measureReal_def, ← ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁.le)]
      exact ENNReal.toReal_mono (measure_ne_top μ B) hμB
    have hA : (sampleLaw μ n).real A = μ.real B ^ n := by
      simp [sampleLaw, A, measureReal_def, Measure.pi_pi, ENNReal.toReal_pow]
    calc
      1 - α < 1 - α / 2 := by linarith
      _ = 1 + (n : ℝ) * (-t) := by rw [mul_neg, hnt]; ring
      _ ≤ (1 + (-t)) ^ n := one_add_mul_le_pow (by linarith) n
      _ ≤ μ.real B ^ n := by
        exact pow_le_pow_left₀ (by linarith) (by simpa only [sub_eq_add_neg] using hlower) _
      _ = (sampleLaw μ n).real A := hA.symm
      _ ≤ _ := measureReal_mono hsub

private theorem radial_mem_unit {x : Euclidean 2} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ (sphere (0 : Euclidean 2) 1) := by
  simp [norm_smul, hx]

private theorem infDist_unit (x : Euclidean 2) : infDist x (sphere (0 : Euclidean 2) 1) = |‖x‖ - 1| := by
  let z : Euclidean 2 := Complex.orthonormalBasisOneI.repr 1
  have hz : z ∈ (sphere (0 : Euclidean 2) 1) := by simp [z]
  apply le_antisymm
  · by_cases hx : x = 0
    · simpa [hx, dist_zero_left, mem_sphere_zero_iff_norm.mp hz] using
        (infDist_le_dist_of_mem (x := (0 : Euclidean 2)) hz)
    · have hy := radial_mem_unit hx
      refine (infDist_le_dist_of_mem hy).trans_eq ?_
      have hn := norm_pos_iff.mpr hx
      calc
        dist x (‖x‖⁻¹ • x) = ‖(1 - ‖x‖⁻¹) • x‖ := by rw [dist_eq_norm, sub_smul, one_smul]
        _ = |(1 - ‖x‖⁻¹) * ‖x‖| := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn.le]
        _ = |‖x‖ - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hn.ne']
  · apply (le_infDist ⟨z,hz⟩).mpr
    intro y hy
    simpa [mem_sphere_zero_iff_norm.mp hy, dist_eq_norm] using abs_norm_sub_norm_le x y

private theorem sphere_sub_offset {r : ℝ} (hr : 0 ≤ r) : (sphere (0 : Euclidean 2) 1) ⊆ offset (sphere (0 : Euclidean 2) 1) r := by
  intro x hx
  change infDist x (sphere (0 : Euclidean 2) 1) ≤ r
  simpa [infDist_unit, mem_sphere_zero_iff_norm.mp hx] using hr

private theorem norm_ne_zero_of_offset {r : ℝ} (hr : r < 1) (x : offset (sphere (0 : Euclidean 2) 1) r) :
    ‖(x : Euclidean 2)‖ ≠ 0 := by
  have hx : |‖(x : Euclidean 2)‖ - 1| ≤ r := (infDist_unit x.val) ▸ x.property
  intro hz
  rw [hz] at hx
  norm_num at hx
  linarith

private theorem annular_retraction {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    ∃ f : TopCat.of (offset (sphere (0 : Euclidean 2) 1) r) ⟶ TopCat.of (sphere (0 : Euclidean 2) 1),
      (TopCat.ofHom (ContinuousMap.inclusion (sphere_sub_offset hr))) ≫ f = 𝟙 _ ∧
      Nonempty (TopCat.Homotopy (𝟙 (TopCat.of (offset (sphere (0 : Euclidean 2) 1) r)))
        (f ≫ (TopCat.ofHom (ContinuousMap.inclusion (sphere_sub_offset hr))))) := by
  let f : TopCat.of (offset (sphere (0 : Euclidean 2) 1) r) ⟶ TopCat.of (sphere (0 : Euclidean 2) 1) :=
    TopCat.ofHom ⟨fun x => ⟨‖x.val‖⁻¹ • x.val,
      radial_mem_unit (norm_ne_zero_iff.mp (norm_ne_zero_of_offset hr₁ x))⟩,
      ((continuous_subtype_val.norm.inv₀ (norm_ne_zero_of_offset hr₁)).smul
        continuous_subtype_val).subtype_mk _⟩
  refine ⟨f, ?_, ⟨?_⟩⟩
  · apply TopCat.ext
    intro x
    apply Subtype.ext
    change ‖(x : Euclidean 2)‖⁻¹ • (x : Euclidean 2) = x.val
    simp [mem_sphere_zero_iff_norm.mp x.property]
  · let g : unitInterval × offset (sphere (0 : Euclidean 2) 1) r → (Euclidean 2) := fun p =>
      ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.val‖⁻¹) • p.2.val
    have hg : Continuous g := by
      have h_inv : Continuous (fun p : unitInterval × offset (sphere (0 : Euclidean 2) 1) r => ‖p.2.val‖⁻¹) :=
        (continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun p => norm_ne_zero_of_offset hr₁ p.2)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul h_inv)).smul
          (continuous_subtype_val.comp continuous_snd)
    have h_mem (p : unitInterval × offset (sphere (0 : Euclidean 2) 1) r) : g p ∈ offset (sphere (0 : Euclidean 2) 1) r := by
      have ha : 0 ≤ (p.1 : ℝ) := p.1.property.1
      have hb : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
      have h_nonneg : 0 ≤ (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.val‖⁻¹ := by positivity
      have hp : |‖p.2.val‖ - 1| ≤ r := (infDist_unit p.2.val) ▸ p.2.property
      change infDist (g p) (sphere (0 : Euclidean 2) 1) ≤ r
      rw [infDist_unit]
      have h_norm : ‖g p‖ - 1 = (1 - (p.1 : ℝ)) * (‖p.2.val‖ - 1) := by
        dsimp [g]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h_nonneg, add_mul, mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_of_offset hr₁ p.2)]
        ring
      rw [h_norm, abs_mul, abs_of_nonneg hb]
      exact (mul_le_mul_of_nonneg_left hp hb).trans (by nlinarith)
    refine ⟨⟨fun p => ⟨g p, h_mem p⟩, hg.subtype_mk _⟩, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      change ((1 - 0) + 0 * ‖x.val‖⁻¹) • x.val = x.val
      simp
    · intro x
      apply Subtype.ext
      change ((1 - 1) + 1 * ‖x.val‖⁻¹) • x.val = ‖x.val‖⁻¹ • x.val
      simp

private theorem unit_offset_rank {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    persistentRank 1 (sphere (0 : Euclidean 2) 1) a b =
      Module.rank ℚ ((rationalHomology 1).obj (TopCat.of (sphere (0 : Euclidean 2) 1))) := by
  let F := rationalHomology 1
  let i := (TopCat.ofHom (ContinuousMap.inclusion (offset_inc (sphere (0 : Euclidean 2) 1) hab)))
  let j := (TopCat.ofHom (ContinuousMap.inclusion (sphere_sub_offset ha)))
  let k := (TopCat.ofHom (ContinuousMap.inclusion (sphere_sub_offset (ha.trans hab))))
  obtain ⟨f, _, ⟨H⟩⟩ := annular_retraction ha (hab.trans_lt hb)
  obtain ⟨g, hj, _⟩ := annular_retraction (ha.trans hab) hb
  have hi : j ≫ i = k := inc_comp _ _
  have hf : F.map (f ≫ j) = 𝟙 _ := by
    exact (homology_map_eq 1 H).symm.trans (F.map_id _)
  have htop : F.map i = F.map (f ≫ k) := by
    rw [← hi, ← Category.assoc, F.map_comp, hf, Category.id_comp]
  have hlow : (F.map (j ≫ i ≫ g)).hom = LinearMap.id := by
    rw [← Category.assoc, hi, hj, F.map_id]
    rfl
  rw [rank_eq_inc hab]
  change LinearMap.rank (F.map i).hom = _
  apply le_antisymm
  · rw [htop, F.map_comp, ModuleCat.hom_comp]
    exact (LinearMap.rank_comp_le_left _ _).trans (LinearMap.rank_le_domain _)
  · have h_id : LinearMap.rank (LinearMap.id : (F.obj (TopCat.of (sphere (0 : Euclidean 2) 1))) →ₗ[ℚ]
        F.obj (TopCat.of (sphere (0 : Euclidean 2) 1))) = Module.rank ℚ (F.obj (TopCat.of (sphere (0 : Euclidean 2) 1))) := by
      rw [LinearMap.rank, LinearMap.range_id, rank_top]
    rw [← h_id, ← hlow, F.map_comp, F.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp]
    exact (LinearMap.rank_comp_le_left _ _).trans (LinearMap.rank_comp_le_right _ _)

/-- The degree-one rational singular homology of the unit circle has a spanning class. -/
def H1 : Prop :=
  let V := (rationalHomology 1).obj (TopCat.of (sphere (0 : Euclidean 2) 1))
  ∃ v : V, ∀ x : V, ∃ q : ℚ, q • v = x

/-- The degree-one rational singular homology of the unit circle has a nonzero class. -/
def H2 : Prop :=
  let V := (rationalHomology 1).obj (TopCat.of (sphere (0 : Euclidean 2) 1))
  ∃ v : V, v ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_453879.main := by
  intro hspan hnonzero
  refine ⟨?_, ?_, rankSandwich, ?_⟩
  · intro d n m μ hμ K ε p center
    exact finiteCover μ K ε p center
  · intro d n q μ hμ K ε c
    exact lowerMassBound μ K ε c
  · refine ⟨?_, concentrated_measure⟩
    rw [unit_offset_rank (by norm_num) (by norm_num) (by norm_num)]
    apply le_antisymm ((rank_le_one_iff).mpr hspan)
    exact Cardinal.one_le_iff_ne_zero.mpr (rank_pos_iff_exists_ne_zero.mpr hnonzero).ne'

end OMA.R_mo_453879_R1
