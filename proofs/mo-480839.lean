import OMAStatements.S_mo_480839

namespace OMA.P_mo_480839

open AlgebraicGeometry

section

variable {A σ : Type*} [CommRing A] [IsNoetherianRing A]
  [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem exists_other_projective_zero_of_one_equation
    (p : ProjectiveSpectrum 𝒜) (t f : A)
    (ht : t ∉ p.asHomogeneousIdeal) (hf : f ∈ p.asHomogeneousIdeal)
    (hhom : SetLike.IsHomogeneousElem 𝒜 f)
    (hheight : 1 < p.asHomogeneousIdeal.toIdeal.height) :
    ∃ q : ProjectiveSpectrum 𝒜,
      t ∉ q.asHomogeneousIdeal ∧ f ∈ q.asHomogeneousIdeal ∧
        q.asHomogeneousIdeal.toIdeal < p.asHomogeneousIdeal.toIdeal := by
  let I : Ideal A := Ideal.span {f}
  obtain ⟨P, hP, hPp⟩ := Ideal.exists_minimalPrimes_le
    (J := p.asHomogeneousIdeal.toIdeal) (I := I) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf))
  have hPh : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I P hP
  let Q := P.homogeneousCore 𝒜
  have hQP : Q.toIdeal ≤ P := P.toIdeal_homogeneousCore_le 𝒜
  have hQp : Q.toIdeal ≤ p.asHomogeneousIdeal.toIdeal := hQP.trans hPp
  let q : ProjectiveSpectrum 𝒜 :=
    ⟨Q, hP.isPrime.homogeneousCore, fun h ↦ p.not_irrelevant_le (h.trans hQp)⟩
  refine ⟨q, fun h ↦ ht (hQp h), ?_, ?_⟩
  · exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem hhom (hP.le (Ideal.mem_span_singleton_self f))
  · refine lt_of_le_of_ne hQp ?_
    intro heq
    have hpP : P = p.asHomogeneousIdeal.toIdeal :=
      le_antisymm hPp (heq ▸ hQP)
    exact (not_le_of_gt hheight) (hpP ▸ hPh)

end

open MvPolynomial

section

variable {σ k : Type*} [Field k]

noncomputable local instance : GradedAlgebra (homogeneousSubmodule σ k) := MvPolynomial.gradedAlgebra

noncomputable def coordinateIdeal (s : Set σ) : Ideal (MvPolynomial σ k) :=
  Ideal.span (X '' s)

theorem coordinateIdeal_eq_ker (s : Set σ) : coordinateIdeal (k := k) s =
    RingHom.ker (killCompl (R := k) (f := (Subtype.val : {i // i ∉ s} → σ))
      Subtype.val_injective).toRingHom := by
  classical
  let j : {i // i ∉ s} → σ := Subtype.val
  have hj : Function.Injective j := Subtype.val_injective
  let e : MvPolynomial σ k →ₐ[k] MvPolynomial {i // i ∉ s} k := killCompl hj
  have hker : coordinateIdeal (k := k) s = RingHom.ker e.toRingHom := by
    ext f
    change f ∈ Ideal.span (X '' s) ↔ e f = 0
    rw [mem_ideal_span_X_image]
    constructor
    · intro h
      ext m
      rw [show (e f).coeff m = f.coeff (m.mapDomain j) from coeff_killCompl hj, coeff_zero]
      by_contra hn
      obtain ⟨i, hi, hmi⟩ := h (m.mapDomain j) (mem_support_iff.mpr hn)
      have hji : i ∉ Set.range j := fun ⟨x, hx⟩ ↦ x.property (show j x ∈ s from hx.symm ▸ hi)
      exact hmi (Finsupp.mapDomain_of_notMem_range _ _ hji)
    · intro h m hm
      by_contra hn
      push Not at hn
      have hm' : (↑m.support : Set σ) ⊆ Set.range j := by
        intro i hi
        by_cases his : i ∈ s
        · exact (Finsupp.mem_support_iff.mp hi (hn i his)).elim
        · exact ⟨⟨i, his⟩, rfl⟩
      have hcoeff : (e f).coeff (m.comapDomain j hj.injOn) = f.coeff m := by
        rw [show (e f).coeff (m.comapDomain j hj.injOn) =
          f.coeff ((m.comapDomain j hj.injOn).mapDomain j) from coeff_killCompl hj,
          Finsupp.mapDomain_comapDomain _ hj m hm']
      exact mem_support_iff.mp hm (hcoeff ▸ (h ▸ coeff_zero _))
  exact hker

theorem coordinateIdeal_isPrime (s : Set σ) : (coordinateIdeal (k := k) s).IsPrime := by
  rw [coordinateIdeal_eq_ker]
  exact RingHom.ker_isPrime _

@[simp] theorem X_mem_coordinateIdeal (s : Set σ) (i : σ) :
    X (R := k) i ∈ coordinateIdeal s ↔ i ∈ s := by
  classical
  unfold coordinateIdeal
  rw [mem_ideal_span_X_image]
  simp [X, Finsupp.single_apply]

theorem coordinateIdeal_strictMono : StrictMono (coordinateIdeal (σ := σ) (k := k)) := by
  intro s t h
  refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono h.le)) ?_
  intro heq
  obtain ⟨i, hit, his⟩ := Set.exists_of_ssubset h
  exact his ((X_mem_coordinateIdeal s i).mp (heq ▸ (X_mem_coordinateIdeal (k := k) t i).mpr hit))

noncomputable def coordinatePoint (s : Set σ) (i : σ) (hi : i ∉ s) :
    ProjectiveSpectrum (homogeneousSubmodule σ k) := by
  let Q : HomogeneousIdeal (homogeneousSubmodule σ k) :=
    ⟨coordinateIdeal s, Ideal.homogeneous_span _ _ (by
      rintro _ ⟨j, _, rfl⟩
      exact ⟨1, isHomogeneous_X _ _⟩)⟩
  refine ⟨Q, coordinateIdeal_isPrime s, ?_⟩
  intro h
  exact hi ((X_mem_coordinateIdeal s i).mp (h (HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < (1 : ℕ))
    (isHomogeneous_X k i))))

theorem coordinatePoint_height_gt_one (s : Set σ) (i j l : σ) (hi : i ∉ s)
    (hj : j ∈ s) (hl : l ∈ s) (hjl : j ≠ l) :
    1 < (coordinatePoint (k := k) s i hi).asHomogeneousIdeal.toIdeal.height := by
  let Q := coordinateIdeal (k := k) ({j} : Set σ)
  let P := coordinateIdeal (k := k) s
  let : Q.IsPrime := coordinateIdeal_isPrime _
  let : P.IsPrime := coordinateIdeal_isPrime _
  have h0Q : (⊥ : Ideal (MvPolynomial σ k)) < Q := by
    have h := coordinateIdeal_strictMono (k := k) (Set.empty_ssubset.mpr (Set.singleton_nonempty j))
    simpa [coordinateIdeal, Q] using h
  have hQP : Q < P := coordinateIdeal_strictMono (k := k)
    (lt_of_le_of_ne (Set.singleton_subset_iff.mpr hj) (fun he ↦ hjl ((he.symm ▸ hl : l ∈ ({j} : Set σ)).symm)))
  have h1 : 1 ≤ Q.height := by
    exact (le_add_of_nonneg_left zero_le).trans (Ideal.height_add_one_le_of_lt_of_isPrime h0Q)
  exact lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 1 + 1)
    ((add_le_add_left h1 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hQP))

end



open AlgebraicGeometry MvPolynomial HomogeneousLocalization

noncomputable section

variable {σ k : Type} [Field k] [DecidableEq σ]


local instance : GradedAlgebra (homogeneousSubmodule σ k) := MvPolynomial.gradedAlgebra

theorem X_mem_grade_one (i : σ) : X (R := k) i ∈ (homogeneousSubmodule σ k) 1 := isHomogeneous_X k i

theorem C_mem_grade_zero (c : k) : C (σ := σ) c ∈ (homogeneousSubmodule σ k) 0 := isHomogeneous_C _ _

def constants : k →+* (homogeneousSubmodule σ k) 0 where
  toFun c := ⟨C c, C_mem_grade_zero c⟩
  map_one' := Subtype.ext C_1
  map_mul' a b := Subtype.ext (map_mul C a b)
  map_zero' := Subtype.ext C_0
  map_add' a b := Subtype.ext (map_add C a b)

def chartVariable (i j : σ) : Away (homogeneousSubmodule σ k) (X (R := k) i) :=
  Away.mk (homogeneousSubmodule σ k) (X_mem_grade_one i) 1 (X j) (by simpa using X_mem_grade_one (k := k) j)

def chartFrom (i : σ) : MvPolynomial {j // j ≠ i} k →+* Away (homogeneousSubmodule σ k) (X (R := k) i) :=
  eval₂Hom ((fromZeroRingHom (homogeneousSubmodule σ k) _).comp constants) (fun j ↦ chartVariable i j.val)

def chartEval (i : σ) : (MvPolynomial σ k) →+* MvPolynomial {j // j ≠ i} k :=
  eval₂Hom C (fun j ↦ if h : j = i then 1 else X ⟨j, h⟩)

def chartTo (i : σ) : Away (homogeneousSubmodule σ k) (X (R := k) i) →+* MvPolynomial {j // j ≠ i} k :=
  (Localization.awayLift (chartEval i) (X i)
    (show IsUnit (chartEval i (X i)) by simp [chartEval])).comp (algebraMap _ _)

theorem chartTo_mk (i : σ) (n : ℕ) (f : (MvPolynomial σ k)) (hf : f ∈ (homogeneousSubmodule σ k) (n • 1)) :
    chartTo i (Away.mk (homogeneousSubmodule σ k) (X_mem_grade_one i) n f hf) = chartEval i f := by
  simp only [chartTo, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  have h : chartEval (k := k) i (X i) * 1 = 1 := by simp [chartEval]
  simpa using Localization.awayLift_mk (chartEval i) (X i) f 1 h n

theorem chartVariable_self (i : σ) : chartVariable (k := k) i i = 1 := by
  apply val_injective
  rw [chartVariable, Away.val_mk, val_one]
  simpa [Localization.mk_eq_mk'] using
    IsLocalization.mk'_self' (Localization.Away (X (R := k) i))
      (⟨X i, 1, by simp⟩ : Submonoid.powers (X (R := k) i))

theorem chartFrom_C (i : σ) (c : k) : chartFrom i (C c) = fromZeroRingHom (homogeneousSubmodule σ k) _ (constants c) := by
  simp [chartFrom]

theorem chartTo_chartFrom (i : σ) (f : MvPolynomial {j // j ≠ i} k) :
    chartTo i (chartFrom i f) = f := by
  have h : (chartTo i).comp (chartFrom (k := k) i) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, chartFrom_C]
      exact (chartTo_mk i 0 (C c) (C_mem_grade_zero c)).trans (by simp [chartEval])
    · intro j
      simp only [RingHom.comp_apply, RingHom.id_apply, chartFrom, eval₂Hom_X', chartVariable]
      rw [chartTo_mk]
      simp [chartEval, j.property]
  exact RingHom.congr_fun h f

theorem chartFrom_eval_X (i j : σ) :
    chartFrom (k := k) i (chartEval i (X j)) = chartVariable i j := by
  by_cases h : j = i
  · subst j
    simp [chartEval, chartVariable_self]
  · simp [chartEval, chartFrom, h]

theorem chartEval_C (i : σ) (c : k) : chartEval i (C c) = C c := by
  simp [chartEval]

theorem chartFrom_eval_monomial (i : σ) (m : σ →₀ ℕ) (c : k) :
    (chartFrom i (chartEval i (monomial m c))).val =
      Localization.mk (monomial m c)
        (⟨X i ^ m.sum (fun _ a ↦ a), _, rfl⟩ : Submonoid.powers (X (R := k) i)) := by
  rw [monomial_eq]
  simp only [Finsupp.prod, map_mul, map_prod, map_pow, chartFrom_eval_X, chartEval_C,
    chartFrom_C, val_mul]
  change (Localization.mk (C c) 1) * (∏ j ∈ m.support, (chartVariable (k := k) i j) ^ m j).val = _
  rw [← HomogeneousLocalization.algebraMap_apply, map_prod]
  simp only [map_pow, HomogeneousLocalization.algebraMap_apply, chartVariable, Away.val_mk, pow_one,
    Localization.mk_pow, Localization.mk_prod, Localization.mk_mul, Finsupp.sum, one_mul]
  congr 1
  apply Subtype.ext
  simp [Finset.prod_pow_eq_pow_sum]

theorem chartFrom_chartTo (i : σ) (x : Away (homogeneousSubmodule σ k) (X (R := k) i)) :
    chartFrom i (chartTo i x) = x := by
  obtain ⟨n, f, hf, rfl⟩ := x.mk_surjective (homogeneousSubmodule σ k) (X_mem_grade_one i)
  rw [chartTo_mk]
  apply val_injective
  rw [Away.val_mk]
  have hDegree (m : σ →₀ ℕ) (hm : m ∈ f.support) : m.sum (fun _ a ↦ a) = n := by
    have hh : f.IsHomogeneous n := by
      rw [smul_eq_mul, mul_one, mem_homogeneousSubmodule] at hf
      exact hf
    change m.degree = n
    rw [Finsupp.degree_eq_weight_one]
    exact hh (mem_support_iff.mp hm)
  let d : Submonoid.powers (X (R := k) i) := ⟨X i ^ n, n, rfl⟩
  change (chartFrom i (chartEval i f)).val = Localization.mk f d
  calc
    _ = ∑ m ∈ f.support, (chartFrom i (chartEval i (monomial m (f.coeff m)))).val := by
      conv_lhs => rw [f.as_sum]
      simp only [← HomogeneousLocalization.algebraMap_apply, map_sum]
    _ = ∑ m ∈ f.support, Localization.mk (monomial m (f.coeff m)) d := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [chartFrom_eval_monomial]
      congr 1
      exact Subtype.ext (congrArg (fun n ↦ X (R := k) i ^ n) (hDegree m hm))
    _ = Localization.mk f d := by rw [← Localization.mk_sum, ← f.as_sum]

def chartEquiv (i : σ) : Away (homogeneousSubmodule σ k) (X (R := k) i) ≃+* MvPolynomial {j // j ≠ i} k :=
  { chartTo i with
    invFun := chartFrom i
    left_inv := chartFrom_chartTo i
    right_inv := chartTo_chartFrom i }

def constantsEquiv : k ≃+* (homogeneousSubmodule σ k) 0 :=
  RingEquiv.ofBijective constants ⟨fun _ _ h ↦ C_injective σ k (congrArg Subtype.val h), by
    intro f
    let p : (MvPolynomial σ k) := f.val
    have hf : p ∈ (homogeneousSubmodule σ k) 0 := f.property
    rw [homogeneousSubmodule_zero, Submodule.mem_one, MvPolynomial.algebraMap_eq] at hf
    obtain ⟨c, hc⟩ := hf
    exact ⟨c, Subtype.ext hc⟩⟩

theorem irrelevant_le_variables : (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ k)).toIdeal ≤ Ideal.span (Set.range X) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn f hf
  change f ∈ Ideal.span (Set.range X)
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hfm := (mem_homogeneousSubmodule n f).mp hf (mem_support_iff.mp hm)
  by_contra he
  push Not at he
  have hzero : m = 0 := Finsupp.ext fun j ↦ he j (Set.mem_univ j)
  simp [hzero] at hfm
  exact hn.ne' hfm.symm

def variableCover : (Proj (homogeneousSubmodule σ k)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (homogeneousSubmodule σ k) X X_mem_grade_one (fun _ ↦ Nat.one_pos) irrelevant_le_variables

open CategoryTheory in
theorem smooth_projectiveSpace [Finite σ] : Smooth (Proj.toSpecZero (homogeneousSubmodule σ k)) := by
  let : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) variableCover.openCover
  intro i
  change σ at i
  change Smooth (Proj.awayι (homogeneousSubmodule σ k) (X i) (X_mem_grade_one i) Nat.one_pos ≫ Proj.toSpecZero (homogeneousSubmodule σ k))
  rw [Proj.awayι_toSpecZero, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (fromZeroRingHom (homogeneousSubmodule σ k) (Submonoid.powers (X i))).Smooth
  have h : (fromZeroRingHom (homogeneousSubmodule σ k) (Submonoid.powers (X i))).comp (constantsEquiv (k := k)).toRingHom =
      (chartEquiv i).symm.toRingHom.comp C := by
    apply RingHom.ext
    intro c
    exact (chartFrom_C i c).symm
  letI : Fintype {j // j ≠ i} := Fintype.ofFinite _
  have hc : (C : k →+* MvPolynomial {j // j ≠ i} k).Smooth :=
    RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  have hs : ((fromZeroRingHom (homogeneousSubmodule σ k) (Submonoid.powers (X i))).comp (constantsEquiv (k := k)).toRingHom).Smooth := by
    rw [h]
    exact RingHom.Smooth.respectsIso.1 _ (chartEquiv i).symm hc
  have h' := RingHom.Smooth.respectsIso.2 _ (constantsEquiv (σ := σ) (k := k)).symm hs
  simpa [RingHom.comp_assoc] using h'


end


open AlgebraicGeometry CategoryTheory HomogeneousIdeal HomogeneousLocalization
open Topology

noncomputable section

variable {A B σ τ : Type} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (h : Function.RightInverse g f)

include g h

theorem split_irrelevant_map : (irrelevant 𝒜).map f = irrelevant ℬ := by
  apply le_antisymm
  · apply map_le_of_le_comap
    rw [← toIdeal_le_toIdeal_iff, toIdeal_irrelevant_le]
    intro n hn a ha
    exact mem_irrelevant_of_mem _ hn (f.map_mem ha)
  · rw [← toIdeal_le_toIdeal_iff, toIdeal_irrelevant_le]
    intro n hn b hb
    have hb' : g b ∈ (irrelevant 𝒜).toIdeal := mem_irrelevant_of_mem _ hn (g.map_mem hb)
    exact h b ▸ Ideal.mem_map_of_mem f hb'

def splitProj : Proj ℬ ⟶ Proj 𝒜 :=
  Proj.map f (split_irrelevant_map f g h).ge

theorem splitProj_range (p : Proj 𝒜) : p ∈ Set.range (splitProj f g h).base ↔
    RingHom.ker f.toRingHom ≤ p.asHomogeneousIdeal.toIdeal := by
  constructor
  · rintro ⟨q, rfl⟩ a ha
    change f a ∈ q.asHomogeneousIdeal.toIdeal
    rw [show f a = 0 from ha]
    exact Ideal.zero_mem _
  · intro hp
    change ProjectiveSpectrum 𝒜 at p
    let qI := p.asHomogeneousIdeal.map f
    have hcomap : (qI.comap f).toIdeal = p.asHomogeneousIdeal.toIdeal := by
      change (p.asHomogeneousIdeal.toIdeal.map f.toRingHom).comap f.toRingHom = _
      rw [Ideal.comap_map_of_surjective f.toRingHom h.surjective]
      exact sup_eq_left.mpr hp
    have hprime : qI.toIdeal.IsPrime := Ideal.map_isPrime_of_surjective h.surjective hp
    have hrel : ¬irrelevant ℬ ≤ qI := by
      intro hq
      apply p.not_irrelevant_le
      have hh := le_comap_of_map_le f ((split_irrelevant_map f g h).trans_le hq)
      simpa only [← toIdeal_le_toIdeal_iff, hcomap] using hh
    refine ⟨⟨qI, hprime, hrel⟩, ?_⟩
    apply ProjectiveSpectrum.ext
    change qI.comap f = p.asHomogeneousIdeal
    exact HomogeneousIdeal.ext hcomap

theorem splitProj_closedEmbedding : IsClosedEmbedding (splitProj f g h).base := by
  rw [IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  refine ⟨(splitProj f g h).continuous, ?_, ?_⟩
  · intro p q hpq
    change ProjectiveSpectrum ℬ at p q
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext
    have e := congrArg (fun p : Proj 𝒜 ↦ p.asHomogeneousIdeal.toIdeal) hpq
    change p.asHomogeneousIdeal.toIdeal.comap f.toRingHom = q.asHomogeneousIdeal.toIdeal.comap f.toRingHom at e
    simpa only [Ideal.map_comap_of_surjective f.toRingHom h.surjective] using congrArg (Ideal.map f.toRingHom) e
  · intro s hs
    change Set (ProjectiveSpectrum ℬ) at s
    change IsClosed (X := ProjectiveSpectrum ℬ) s at hs
    change IsClosed (ProjectiveSpectrum.comap f (split_irrelevant_map f g h).ge '' s)
    rw [ProjectiveSpectrum.isClosed_iff_zeroLocus] at hs ⊢
    obtain ⟨u, rfl⟩ := hs
    refine ⟨f ⁻¹' u ∪ (RingHom.ker f.toRingHom : Set A), ?_⟩
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩ a (ha | ha)
      · exact hq ha
      · change f a ∈ q.asHomogeneousIdeal.toIdeal
        rw [show f a = 0 from ha]
        exact Ideal.zero_mem _
    · intro hp
      obtain ⟨q, rfl⟩ := (splitProj_range f g h p).mpr (fun a ha ↦ hp (Or.inr ha))
      refine ⟨q, ?_, rfl⟩
      intro b hb
      obtain ⟨a, rfl⟩ := h.surjective b
      exact hp (Or.inl hb)

theorem splitProj_isClosedImmersion : IsClosedImmersion (splitProj f g h) := by
  refine { isClosedEmbedding := splitProj_closedEmbedding f g h, stalkMap_surjective := ?_ }
  intro q
  change ProjectiveSpectrum ℬ at q
  change Function.Surjective ((Proj.sheafedSpaceMap f (split_irrelevant_map f g h).ge).hom.stalkMap q)
  erw [← Proj.localRingHom_comp_stalkIso f _ q]
  let p := ProjectiveSpectrum.comap f (split_irrelevant_map f g h).ge q
  let φ := localRingHom f p.asHomogeneousIdeal.toIdeal q.asHomogeneousIdeal.toIdeal rfl
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := y.mk_surjective
    have hd : f (g z.den) ∉ q.asHomogeneousIdeal := by
      rw [h]
      exact z.den_mem
    refine ⟨HomogeneousLocalization.mk ⟨z.deg, ⟨g z.num, g.map_mem z.num.property⟩,
      ⟨g z.den, g.map_mem z.den.property⟩, hd⟩, ?_⟩
    change localRingHom f _ _ rfl _ = _
    unfold localRingHom
    erw [HomogeneousLocalization.map_mk]
    congr 1
    apply NumDenSameDeg.ext
    · rfl
    · exact h _
    · exact h _
  exact ((ConcreteCategory.bijective_of_isIso (Proj.stalkIso ℬ q).inv).2.comp hφ).comp
    (ConcreteCategory.bijective_of_isIso (Proj.stalkIso 𝒜 p).hom).2

omit g h in
theorem projMap_toSpecZero (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f) :
    Proj.map f hf ≫ Proj.toSpecZero 𝒜 =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := by
  apply (Proj.mapAffineOpenCover f hf).openCover.hom_ext
  intro i
  change (Σ j : PNat, 𝒜 j) at i
  obtain ⟨⟨d, hd⟩, ⟨s, hs⟩⟩ := i
  change s ∈ 𝒜 d at hs
  change Proj.awayι ℬ (f s) (f.map_mem hs) hd ≫ (Proj.map f hf ≫ Proj.toSpecZero 𝒜) =
    Proj.awayι ℬ (f s) (f.map_mem hs) hd ≫
      (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom))
  rw [Proj.awayι_comp_map_assoc f hf hd s hs, Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  let z : NumDenSameDeg 𝒜 (Submonoid.powers s) := ⟨0, x, 1, Submonoid.one_mem _⟩
  change Away.map f s (mk z) = fromZeroRingHom ℬ _ (f.gradedZeroRingHom x)
  unfold Away.map
  rw [HomogeneousLocalization.map_mk]
  apply val_injective
  change Localization.mk (f x) ⟨f 1, _⟩ = Localization.mk (f x) 1
  congr 1
  exact Subtype.ext (map_one f)


end

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology

noncomputable section

variable {k : Type} [Field k]


local instance {σ : Type} : GradedAlgebra (homogeneousSubmodule σ k) := MvPolynomial.gradedAlgebra

def keepVariables {σ : Type} (s : Set σ) : (homogeneousSubmodule σ k) →+*ᵍ (homogeneousSubmodule {i // i ∉ s} k) where
  __ := (killCompl (R := k) Subtype.val_injective).toRingHom
  map_mem := by
    intro n f hf
    change (killCompl Subtype.val_injective f).IsHomogeneous n
    have h := (mem_homogeneousSubmodule n f).mp hf
    unfold killCompl
    simpa only [one_mul] using h.aeval (n := 1) _ (fun i ↦ by
      split
      · exact isHomogeneous_X k _
      · exact isHomogeneous_zero _ _ _)

def includeVariables {σ : Type} (s : Set σ) : (homogeneousSubmodule {i // i ∉ s} k) →+*ᵍ (homogeneousSubmodule σ k) where
  __ := (rename (R := k) Subtype.val).toRingHom
  map_mem := fun hf ↦ ((mem_homogeneousSubmodule _ _).mp hf).rename_isHomogeneous

theorem keep_include {σ : Type} (s : Set σ) :
    Function.RightInverse (includeVariables (k := k) s) (keepVariables s) :=
  fun f ↦ killCompl_rename_app Subtype.val_injective f

def coordinateInclusion {σ : Type} (s : Set σ) :
    Proj (homogeneousSubmodule {i // i ∉ s} k) ⟶ Proj (homogeneousSubmodule σ k) :=
  splitProj (keepVariables s) (includeVariables s) (keep_include s)

theorem coordinateInclusion_closed {σ : Type} (s : Set σ) :
    IsClosedImmersion (coordinateInclusion (k := k) s) :=
  splitProj_isClosedImmersion _ _ _

theorem coordinateInclusion_range {σ : Type} (s : Set σ) (p : Proj (homogeneousSubmodule σ k)) :
    p ∈ Set.range (coordinateInclusion (k := k) s).base ↔
      coordinateIdeal s ≤ p.asHomogeneousIdeal.toIdeal := by
  rw [coordinateInclusion, splitProj_range, coordinateIdeal_eq_ker]
  rfl

theorem coordinateInclusion_smooth {σ : Type} [Finite σ] (s : Set σ) :
    Smooth (coordinateInclusion (k := k) s ≫ Proj.toSpecZero (homogeneousSubmodule σ k)) := by
  classical
  rw [coordinateInclusion, splitProj, projMap_toSpecZero]
  have : Smooth (Proj.toSpecZero (homogeneousSubmodule {i // i ∉ s} k)) := smooth_projectiveSpace
  have he : (keepVariables (k := k) s).gradedZeroRingHom =
      (constantsEquiv (k := k) (σ := {i // i ∉ s})).toRingHom.comp
        (constantsEquiv (k := k) (σ := σ)).symm.toRingHom := by
    apply RingHom.ext
    intro a
    obtain ⟨b, rfl⟩ := (constantsEquiv (k := k) (σ := σ)).surjective a
    apply Subtype.ext
    change killCompl Subtype.val_injective (C b) = C ((constantsEquiv (σ := σ)).symm (constantsEquiv b))
    rw [RingEquiv.symm_apply_apply, killCompl_C]
  rw [he]
  have : IsIso (Spec.map (CommRingCat.ofHom
      ((constantsEquiv (k := k) (σ := {i // i ∉ s})).toRingHom.comp
        (constantsEquiv (k := k) (σ := σ)).symm.toRingHom))) := by
    change IsIso (Spec.map (((constantsEquiv (k := k) (σ := σ)).symm.trans
        (constantsEquiv (k := k) (σ := {i // i ∉ s}))).toCommRingCatIso.hom))
    infer_instance
  infer_instance


end

section

variable {Y Z P : Scheme.{0}} (l : Y ⟶ P) (r : Z ⟶ P)

theorem scheme_coprod_desc_apply (p : Y ⊕ Z) :
    (coprod.desc l r) (coprodMk Y Z p) = Sum.elim l r p := by
  cases p with
  | inl p => rw [coprodMk_inl, ← Scheme.Hom.comp_apply, coprod.inl_desc]; rfl
  | inr p => rw [coprodMk_inr, ← Scheme.Hom.comp_apply, coprod.inr_desc]; rfl

theorem scheme_coprod_desc_range : Set.range (coprod.desc l r).base =
    Set.range l.base ∪ Set.range r.base := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨q, rfl⟩ := (coprodMk Y Z).surjective q
    rw [scheme_coprod_desc_apply]
    cases q with
    | inl q => exact Or.inl ⟨q, rfl⟩
    | inr q => exact Or.inr ⟨q, rfl⟩
  · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨coprodMk Y Z (.inl q), scheme_coprod_desc_apply l r _⟩
    · exact ⟨coprodMk Y Z (.inr q), scheme_coprod_desc_apply l r _⟩

theorem closedImmersion_coprod [IsClosedImmersion l] [IsClosedImmersion r]
    (hd : Disjoint (Set.range l.base) (Set.range r.base)) : IsClosedImmersion (coprod.desc l r) := by
  have hstalks : SurjectiveOnStalks (coprod.desc l r) := by
    apply IsZariskiLocalAtSource.of_openCover (P := @SurjectiveOnStalks) (coprodOpenCover.{0, 0} Y Z)
    rintro (_ | _)
    · change SurjectiveOnStalks (coprod.inl ≫ coprod.desc l r)
      rw [coprod.inl_desc]
      infer_instance
    · change SurjectiveOnStalks (coprod.inr ≫ coprod.desc l r)
      rw [coprod.inr_desc]
      infer_instance
  refine { isClosedEmbedding := ?_ }
  have hinj : Function.Injective (Sum.elim (⇑l) (⇑r)) := by
    rw [Sum.elim_injective]
    exact ⟨l.isClosedEmbedding.injective, r.isClosedEmbedding.injective, fun a b h ↦
      Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, h.symm⟩⟩
  have he : IsClosedEmbedding (Sum.elim (⇑l) (⇑r)) :=
    l.isClosedEmbedding.sumElim r.isClosedEmbedding hinj
  have hEq : (⇑(coprod.desc l r)) = Sum.elim (⇑l) (⇑r) ∘ (coprodMk Y Z).symm := by
    funext x
    obtain ⟨q, rfl⟩ := (coprodMk Y Z).surjective x
    simpa [Function.comp_def] using scheme_coprod_desc_apply l r q
  rw [hEq]
  exact he.comp (coprodMk Y Z).symm.isClosedEmbedding

theorem smooth_coprod_comp {S : Scheme.{0}} (f : P ⟶ S)
    [Smooth (l ≫ f)] [Smooth (r ≫ f)] : Smooth (coprod.desc l r ≫ f) := by
  let : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) (coprodOpenCover.{0, 0} Y Z)
  rintro (_ | _)
  · change Smooth (coprod.inl ≫ coprod.desc l r ≫ f)
    rw [coprod.inl_desc_assoc]
    infer_instance
  · change Smooth (coprod.inr ≫ coprod.desc l r ≫ f)
    rw [coprod.inr_desc_assoc]
    infer_instance

theorem schemeDim_le_of_inducing (h : IsInducing (⇑l)) : Order.krullDim Y ≤ Order.krullDim P :=
  Order.krullDim_le_of_strictMono l (fun a b hab ↦ by
    simp only [lt_iff_le_not_ge, Scheme.le_iff_specializes, h.specializes_iff] at hab ⊢
    exact hab)

end

section

variable {k σ : Type} [Field k] [Finite σ]

noncomputable local instance : GradedAlgebra (homogeneousSubmodule σ k) := MvPolynomial.gradedAlgebra

theorem projectiveDimension_upper : Order.krullDim (Proj (homogeneousSubmodule σ k)) ≤ Nat.card σ := by
  let e (p : Proj (homogeneousSubmodule σ k)) : (PrimeSpectrum (MvPolynomial σ k))ᵒᵈ :=
    OrderDual.toDual ⟨p.asHomogeneousIdeal.toIdeal, p.isPrime⟩
  have he (p q : Proj (homogeneousSubmodule σ k)) : e p ≤ e q ↔ p ≤ q := by
    rw [Scheme.le_iff_specializes, specializes_iff_mem_closure]
    exact ProjectiveSpectrum.le_iff_mem_closure (𝒜 := (homogeneousSubmodule σ k))
      (show ProjectiveSpectrum (homogeneousSubmodule σ k) from q) (show ProjectiveSpectrum (homogeneousSubmodule σ k) from p)
  have hmono : StrictMono e := fun p q h ↦ by simpa only [lt_iff_le_not_ge, he] using h
  refine (Order.krullDim_le_of_strictMono e hmono).trans ?_
  rw [Order.krullDim_orderDual]
  change ringKrullDim (MvPolynomial σ k) ≤ Nat.card σ
  simp [ringKrullDim_eq_zero_of_field]

theorem projectiveDimension_lower [DecidableEq σ] (i : σ) :
    (Nat.card {j // j ≠ i} : WithBot ℕ∞) ≤ Order.krullDim (Proj (homogeneousSubmodule σ k)) := by
  let chart := Proj.awayι (homogeneousSubmodule σ k) (X i) (X_mem_grade_one i) Nat.one_pos
  have h := schemeDim_le_of_inducing chart chart.isOpenEmbedding.isInducing
  refine le_trans ?_ h
  rw [Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum _), Order.krullDim_orderDual]
  change (Nat.card {j // j ≠ i} : WithBot ℕ∞) ≤ ringKrullDim _
  rw [ringKrullDim_eq_of_ringEquiv (chartEquiv (k := k) i)]
  simp [ringKrullDim_eq_zero_of_field]

theorem positive_finite_dim {n : WithBot ℕ∞} (hlo : (3 : WithBot ℕ∞) ≤ n)
    (hhi : n ≤ (5 : WithBot ℕ∞)) : ∃ d : ℕ, n = (d : WithBot ℕ∞) ∧ 3 ≤ d := by
  cases n using WithBot.recBotCoe with
  | bot => norm_num at hlo
  | coe n =>
    cases n using ENat.recTopCoe with
    | top =>
      have h : (⊤ : ℕ∞) ≤ (5 : ℕ∞) := WithBot.coe_le_coe.mp hhi
      exact ((ENat.natCast_lt_top 5).not_ge h).elim
    | coe d =>
      have h : (3 : ℕ∞) ≤ (d : ℕ∞) := WithBot.coe_le_coe.mp hlo
      exact ⟨d, rfl, by exact_mod_cast h⟩

end

end OMA.P_mo_480839

open OMA.P_mo_480839 OMA.S_mo_480839 AlgebraicGeometry CategoryTheory MvPolynomial Topology

open CategoryTheory.Limits

noncomputable local instance {σ k : Type} [Field k] :
    GradedAlgebra (homogeneousSubmodule σ k) := MvPolynomial.gradedAlgebra

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480839.main) := by
  classical
  intro h
  let k := ℂ
  let H : Set (Fin 5) := {0}
  let P : Set (Fin 5) := Hᶜ
  let l := coordinateInclusion (k := k) H
  let r := coordinateInclusion (k := k) P
  let W := Proj (homogeneousSubmodule {i : Fin 5 // i ∉ H} k) ⨿
    Proj (homogeneousSubmodule {i : Fin 5 // i ∉ P} k)
  let i : W ⟶ projectiveSpace k 4 := coprod.desc l r
  let T := Proj.toSpecZero (homogeneousSubmodule (Fin 5) k)
  have hl : IsClosedImmersion l := coordinateInclusion_closed H
  have hr : IsClosedImmersion r := coordinateInclusion_closed P
  have hd : Disjoint (Set.range l.base) (Set.range r.base) := by
    apply Set.disjoint_left.mpr
    intro q hqH hqP
    have hH := (coordinateInclusion_range H q).mp hqH
    have hP := (coordinateInclusion_range P q).mp hqP
    apply q.not_irrelevant_le
    refine irrelevant_le_variables.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ H
    · exact hH ((X_mem_coordinateIdeal H j).mpr hj)
    · exact hP ((X_mem_coordinateIdeal P j).mpr hj)
  have hi : IsClosedImmersion i := closedImmersion_coprod l r hd
  have hsl : Smooth (l ≫ T) := coordinateInclusion_smooth H
  have hsr : Smooth (r ≫ T) := coordinateInclusion_smooth P
  have hs : Smooth (i ≫ T) := smooth_coprod_comp l r T
  let j : {j : Fin 5 // j ∉ H} := ⟨1, by simp [H]⟩
  have hc : Nat.card {a // a ≠ j} = 3 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, H]
  have hlower : (3 : WithBot ℕ∞) ≤ schemeDim W := by
    have h := projectiveDimension_lower (k := k) j
    rw [hc] at h
    let a : Proj (homogeneousSubmodule {i : Fin 5 // i ∉ H} k) ⟶ W := coprod.inl
    exact h.trans (schemeDim_le_of_inducing a a.isOpenEmbedding.isInducing)
  have hupper : schemeDim W ≤ (5 : WithBot ℕ∞) :=
    (schemeDim_le_of_inducing i hi.isClosedEmbedding.isInducing).trans (by
      change Order.krullDim (Proj (homogeneousSubmodule (Fin 5) k)) ≤ _
      simpa using projectiveDimension_upper (σ := Fin 5) (k := k))
  obtain ⟨d, hdim, hd3⟩ := positive_finite_dim hlower hupper
  obtain ⟨d', fs, hdim', hlen, hhom, _, _, he⟩ := h.1 k 4 _ i hi hs ⟨d, hdim, by omega⟩
  let p : ProjectiveSpectrum (homogeneousSubmodule (Fin 5) k) := coordinatePoint P 0 (by simp [P, H])
  have hpHeight : 1 < p.asHomogeneousIdeal.toIdeal.height :=
    coordinatePoint_height_gt_one P 0 1 2 (by simp [P, H]) (by simp [P, H]) (by simp [P, H]) (by decide)
  have hpx : X (R := k) (0 : Fin 5) ∉ p.asHomogeneousIdeal :=
    fun hpx ↦ (show (0 : Fin 5) ∉ P by simp [P, H]) ((X_mem_coordinateIdeal P 0).mp hpx)
  have hp : p ∈ Set.range i.base := by
    change (p : Proj (homogeneousSubmodule (Fin 5) k)) ∈ Set.range (coprod.desc l r).base
    rw [scheme_coprod_desc_range]
    exact Or.inr ((coordinateInclusion_range P p).mpr le_rfl)
  have hSingle : fs.length ≤ 1 := by
    have hed : d' = d := by exact_mod_cast (hdim'.symm.trans hdim)
    omega
  have hchoose : ∃ f : coordRing k 4, (∀ g ∈ fs, g = f) ∧
      SetLike.IsHomogeneousElem (homogeneousSubmodule (Fin 5) k) f ∧ f ∈ p.asHomogeneousIdeal := by
    cases fs with
    | nil =>
      exact ⟨0, by simp, ⟨0, isHomogeneous_zero _ _ _⟩, Ideal.zero_mem _⟩
    | cons f rest =>
      have hrest : rest = [] := List.length_eq_zero_iff.mp (by simpa using hSingle)
      subst rest
      have hpf : ∀ g ∈ [f], g ∈ p.asHomogeneousIdeal := by
        rw [he] at hp
        exact hp
      exact ⟨f, by simp, hhom f (by simp), hpf f (by simp)⟩
  obtain ⟨f, hfs, hfh, hfp⟩ := hchoose
  obtain ⟨q, hqx, hqf, hqlt⟩ := exists_other_projective_zero_of_one_equation
    (homogeneousSubmodule (Fin 5) k) p (X 0) f hpx hfp hfh hpHeight
  have hq : q ∈ Set.range i.base := by
    rw [he]
    intro g hg
    rw [hfs g hg]
    exact hqf
  change (q : Proj (homogeneousSubmodule (Fin 5) k)) ∈ Set.range (coprod.desc l r).base at hq
  rw [scheme_coprod_desc_range] at hq
  rcases hq with hq | hq
  · exact hqx ((coordinateInclusion_range H q).mp hq ((X_mem_coordinateIdeal H 0).mpr (by simp [H])))
  · exact hqlt.not_ge ((coordinateInclusion_range P q).mp hq)


