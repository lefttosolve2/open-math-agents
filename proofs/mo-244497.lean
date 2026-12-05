import OMAStatements.S_mo_244497
open OMA.S_mo_244497
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
open Topology Set
namespace InfinitePlane

open Polynomial
open scoped TensorProduct

abbrev R (k : Type u) [Field k] := Polynomial (Polynomial k)

noncomputable def x (k : Type u) [Field k] : R k := C X

abbrev L (k : Type u) [Field k] := Localization.Away (x k)

variable (k : Type u) [Field k]

noncomputable abbrev loc : R k →+* L k := algebraMap _ _

noncomputable def v : L k := IsLocalization.Away.invSelf (x k)

lemma xv : loc k (x k) * v k = 1 :=
  IsLocalization.Away.mul_invSelf (x k)

noncomputable def shift (s : L k) : R k →+* L k :=
  eval₂RingHom ((loc k).comp C) (loc k X + s)

@[simp] lemma shift_C (s : L k) (p : Polynomial k) :
    shift k s (C p) = loc k (C p) := by
  simp [shift]

@[simp] lemma shift_X (s : L k) :
    shift k s X = loc k X + s := by
  simp [shift]

noncomputable def extShift (s : L k) : L k →+* L k :=
  IsLocalization.Away.lift (x k) (g := shift k s) (by
    simpa [x] using (IsLocalization.Away.algebraMap_isUnit (S := L k) (x k)))

@[simp] lemma extShift_loc (s : L k) (r : R k) :
    extShift k s (loc k r) = shift k s r := by
  exact IsLocalization.Away.lift_eq _ _ _

lemma shift_comp_neg (s : L k) (hs : extShift k (-s) s = s) :
    (extShift k (-s)).comp (extShift k s) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (x k))
  apply Polynomial.ringHom_ext
  · intro p
    simp
  · simp [hs]

lemma extShift_v (s : L k) : extShift k s (v k) = v k := by
  have hh := congrArg (extShift k s) (xv k)
  simp only [map_mul, map_one, extShift_loc, x, shift_C] at hh
  change loc k (x k) * extShift k s (v k) = 1 at hh
  linear_combination (v k) * hh - (extShift k s (v k)) * (xv k)

noncomputable def shiftEquiv (n : ℕ) : L k ≃+* L k :=
  RingEquiv.ofRingHom (extShift k (v k ^ n)) (extShift k (-(v k ^ n)))
    (by simpa only [neg_neg] using shift_comp_neg k (-(v k ^ n))
          (by simp [extShift_v]))
    (shift_comp_neg k (v k ^ n) (by simp [extShift_v]))

noncomputable abbrev U : Scheme.{u} := Spec (.of (R k))
noncomputable abbrev T : Scheme.{u} := Spec (.of (L k))

noncomputable def g (i : ULift.{u} ℕ) : T k ⟶ U k :=
  Spec.map (CommRingCat.ofHom (shift k (v k ^ (i.down + 1))))

lemma g_eq (i : ULift.{u} ℕ) :
    g k i = Spec.map (shiftEquiv k (i.down + 1)).toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (loc k)) := by
  rw [← Spec.map_comp, g]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (extShift_loc k _ r).symm

instance g_open (i : ULift.{u} ℕ) : IsOpenImmersion (g k i) := by
  rw [g_eq]
  infer_instance

end InfinitePlane
namespace InfinitePlane

variable {U₀ T₀ : Scheme.{u}} (a : ULift.{u} ℕ → (T₀ ⟶ U₀))
variable [ha : ∀ i, IsOpenImmersion (a i)]

noncomputable abbrev offDiagonal : CategoryTheory.GlueData' Scheme.{u} where
  J := ULift.{u} ℕ
  U _ := U₀
  V _ _ _ := T₀
  f i _ _ := a i
  f_mono i j h := by
    letI := ha i
    infer_instance
  t _ _ _ := 𝟙 _
  t' i j _ _ _ _ := pullback.fst (a i) (a i) ≫ pullback.diagonal (a j)
  t_fac := by intros; simp
  t_inv := by intros; simp
  cocycle := by
    intro i j l hij hil hjl
    letI := ha i
    apply pullback.hom_ext
    · simp
    · simpa only [Category.assoc, pullback.diagonal_snd, pullback.diagonal_fst_assoc,
        Category.id_comp, Category.comp_id] using (fst_eq_snd_of_mono_eq (a i))

noncomputable abbrev glue : Scheme.GlueData.{u} where
  J := ULift.{u} ℕ
  U _ := U₀
  V := (CategoryTheory.GlueData.ofGlueData' (offDiagonal a)).V
  f := (offDiagonal a).f'
  f_mono := (CategoryTheory.GlueData.ofGlueData' (offDiagonal a)).f_mono
  f_hasPullback := (CategoryTheory.GlueData.ofGlueData' (offDiagonal a)).f_hasPullback
  f_id := (CategoryTheory.GlueData.ofGlueData' (offDiagonal a)).f_id
  t := (CategoryTheory.GlueData.ofGlueData' (offDiagonal a)).t
  t_id := (CategoryTheory.GlueData.ofGlueData' (offDiagonal a)).t_id
  t' := (CategoryTheory.GlueData.ofGlueData' (offDiagonal a)).t'
  t_fac := (CategoryTheory.GlueData.ofGlueData' (offDiagonal a)).t_fac
  cocycle := (CategoryTheory.GlueData.ofGlueData' (offDiagonal a)).cocycle
  f_open := by
    intro i j
    letI := ha i
    change IsOpenImmersion ((offDiagonal a).f' i j)
    unfold CategoryTheory.GlueData'.f'
    split_ifs <;> infer_instance

noncomputable def overlapIso (i j : ULift.{u} ℕ) (h : i ≠ j) :
    T₀ ≅ (glue a).V (i, j) :=
  eqToIso (by simp [glue, CategoryTheory.GlueData.ofGlueData', h])

@[simp] lemma overlap_fst (i j : ULift.{u} ℕ) (h : i ≠ j) :
    (overlapIso a i j h).hom ≫ (glue a).f i j = a i := by
  simp [overlapIso, eqToIso, glue, CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
    offDiagonal, h]
  rw [← Category.assoc]
  erw [eqToHom_trans]
  rfl

@[simp] lemma overlap_snd (i j : ULift.{u} ℕ) (h : i ≠ j) :
    (overlapIso a i j h).hom ≫ (glue a).t i j ≫ (glue a).f j i = a j := by
  simp [overlapIso, eqToIso, glue, CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
    offDiagonal, h, Ne.symm h]
  rw [← Category.assoc]
  erw [eqToHom_trans]
  rfl

lemma overlap_eq (i j : ULift.{u} ℕ) :
    a i ≫ (glue a).ι i = a j ≫ (glue a).ι j := by
  by_cases h : i = j
  · subst j; rfl
  · have hh := congrArg ((overlapIso a i j h).hom ≫ ·) ((glue a).glue_condition i j)
    have h₁ := congrArg (· ≫ (glue a).ι i) (overlap_fst a i j h)
    have h₂ := congrArg (· ≫ (glue a).ι j) (overlap_snd a i j h)
    simp only [Category.assoc] at h₁ h₂
    exact h₁.symm.trans (hh.symm.trans h₂)

end InfinitePlane
namespace InfinitePlane

open Polynomial
open scoped TensorProduct

variable (k : Type u) [Field k]

noncomputable instance overlapAlgebra : Algebra k (L k) :=
  ((loc k).comp (algebraMap k (R k))).toAlgebra

noncomputable def shiftAlg (n : ℕ) : R k →ₐ[k] L k where
  toRingHom := shift k (v k ^ n)
  commutes' r := by
    change shift k (v k ^ n) (C (C r)) = loc k (C (C r))
    simp

noncomputable def pair (n m : ℕ) : (R k ⊗[k] R k) →ₐ[k] L k :=
  Algebra.TensorProduct.productMap (shiftAlg k n) (shiftAlg k m)

@[simp] lemma pair_left (n m : ℕ) (r : R k) :
    pair k n m (r ⊗ₜ[k] (1 : R k)) = shift k (v k ^ n) r := by
  simp [pair, Algebra.TensorProduct.productMap]
  rfl

@[simp] lemma pair_right (n m : ℕ) (r : R k) :
    pair k n m ((1 : R k) ⊗ₜ[k] r) = shift k (v k ^ m) r := by
  simp [pair, Algebra.TensorProduct.productMap]
  rfl

lemma pow_xv (n : ℕ) : loc k (x k) ^ n * v k ^ n = 1 := by
  rw [← mul_pow, xv, one_pow]

lemma pair_surj_of_lt (n m : ℕ) (h : n < m) : Function.Surjective (pair k n m) := by
  let S : Subring (L k) := @RingHom.range (R k ⊗[k] R k) (L k) _ _ (pair k n m).toRingHom
  have hn (r : R k) : shift k (v k ^ n) r ∈ S := ⟨r ⊗ₜ[k] 1, pair_left k n m r⟩
  have hm (r : R k) : shift k (v k ^ m) r ∈ S := ⟨1 ⊗ₜ[k] r, pair_right k n m r⟩
  have hc (p : Polynomial k) : loc k (C p) ∈ S := by simpa only [shift_C] using hn (C p)
  have hw : loc k (x k) ∈ S := hc X
  have hd : v k ^ m - v k ^ n ∈ S := by
    simpa only [shift_X, add_sub_add_left_eq_sub] using S.sub_mem (hm X) (hn X)
  obtain ⟨d, hmd⟩ : ∃ d : ℕ, m = n + d + 1 := ⟨m - (n+1), by omega⟩
  have heq : loc k (x k) ^ (n + d) * (v k ^ m - v k ^ n) +
      loc k (x k) ^ d = v k := by
    rw [hmd, pow_succ (v k) (n+d), mul_sub, ← mul_assoc, pow_xv, one_mul]
    rw [pow_add, show (loc k (x k) ^ n * loc k (x k) ^ d) * v k ^ n =
      (loc k (x k) ^ n * v k ^ n) * loc k (x k) ^ d by ac_rfl, pow_xv, one_mul,
      sub_add_cancel]
  have hv : v k ∈ S := heq ▸ S.add_mem (S.mul_mem (S.pow_mem hw _) hd) (S.pow_mem hw _)
  have hy : loc k X ∈ S := by
    have hh := S.sub_mem (hn X) (S.pow_mem hv n)
    simpa only [shift_X, add_sub_cancel_right] using hh
  have hl (r : R k) : loc k r ∈ S := by
    induction r using Polynomial.induction_on' with
    | add f g hf hg => simpa only [map_add] using S.add_mem hf hg
    | monomial e p =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact S.mul_mem (hc p) (S.pow_mem hy _)
  intro z
  change z ∈ S
  obtain ⟨e, r, hr⟩ := IsLocalization.Away.surj (x k) z
  have hz : z = loc k r * v k ^ e := by
    rw [← hr, mul_assoc, pow_xv, mul_one]
  rw [hz]
  exact S.mul_mem (hl r) (S.pow_mem hv _)

noncomputable abbrev b : U k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (R k)))

lemma g_over (i j : ULift.{u} ℕ) : g k i ≫ b k = g k j ≫ b k := by
  rw [g, g, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change shift k (v k ^ (i.down + 1)) (C (C r)) =
    shift k (v k ^ (j.down + 1)) (C (C r))
  simp

lemma pair_closed (i j : ULift.{u} ℕ) (h : i.down < j.down) :
    IsClosedImmersion (pullback.lift (g k i) (g k j) (g_over k i j)) := by
  let e := pullbackSpecIso k (R k) (R k)
  let r : CommRingCat.of (R k ⊗[k] R k) ⟶ CommRingCat.of (L k) := CommRingCat.ofHom (pair k (i.down + 1) (j.down + 1)).toRingHom
  have he : pullback.lift (g k i) (g k j) (g_over k i j) ≫ e.hom = Spec.map r := by
    rw [← Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, g]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro p
      exact (pair_left k _ _ p).symm
    · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, g]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro p
      exact (pair_right k _ _ p).symm
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ e.hom, he]
  exact IsClosedImmersion.spec_of_surjective r (pair_surj_of_lt k _ _ (by omega))

end InfinitePlane
namespace InfinitePlane

open Polynomial

variable (k : Type u) [Field k]

noncomputable abbrev D : Scheme.GlueData.{u} := glue (g k)

noncomputable def gluedDesc (E : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (c : ∀ i, E.U i ⟶ S)
    (h : ∀ i j, E.f i j ≫ c i = ((E.t i j ≫ E.f j i) ≫ c j)) : E.glued ⟶ S := by
  fapply Multicoequalizer.desc
  · exact c
  · rintro ⟨i, j⟩
    exact h i j

lemma gluedDesc_chart (E : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (c : ∀ i, E.U i ⟶ S)
    (h : ∀ i j, E.f i j ≫ c i = ((E.t i j ≫ E.f j i) ≫ c j)) (i : E.J) :
    E.ι i ≫ gluedDesc E c h = c i :=
  Multicoequalizer.π_desc _ _ _ _ _

noncomputable def structural : (D k).glued ⟶ Spec (.of k) := by
  apply gluedDesc (D k) (fun _ => b k)
  intro i j
  change (D k).f i j ≫ b k = ((D k).t i j ≫ (D k).f j i) ≫ b k
  by_cases h : i = j
  · subst j
    rw [CategoryTheory.GlueData.t_id, Category.id_comp]
  · apply (cancel_epi (overlapIso (g k) i j h).hom).mp
    have h₁ := congrArg (· ≫ b k) (overlap_fst (g k) i j h)
    have h₂ := congrArg (· ≫ b k) (overlap_snd (g k) i j h)
    simp only [Category.assoc] at h₁ h₂ ⊢
    exact h₁.trans ((g_over k i j).trans h₂.symm)

@[simp] lemma structural_chart (i : ULift.{u} ℕ) :
    (D k).ι i ≫ structural k = b k := by
  exact gluedDesc_chart (D k) _ _ i

lemma structural_finiteType : LocallyOfFiniteType (structural k) := by
  letI : ∀ i, IsAffine ((D k).openCover.X i) := fun _ =>
    inferInstanceAs (IsAffine (U k))
  apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType.{u})
    (f := structural k) (D k).openCover
  intro i
  change ULift.{u} ℕ at i
  have hb : LocallyOfFiniteType (b k) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})).mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hh := HasRingHomProperty.appTop (@LocallyOfFiniteType.{u}) (b k) hb
  change (((D k).ι i ≫ structural k).appTop.hom).FiniteType
  erw [structural_chart k i]
  exact hh

lemma x_ne_zero : x k ≠ 0 := by simp [x]

instance domainL : IsDomain (L k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (L k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (x_ne_zero k))

lemma g_range (i : ULift.{u} ℕ) :
    Set.range (g k i) = (↑(PrimeSpectrum.basicOpen (x k)) : Set (PrimeSpectrum (R k))) := by
  let e : T k ⟶ T k := Spec.map (shiftEquiv k (i.down+1)).toCommRingCatIso.hom
  have he : Function.Surjective e := (ConcreteCategory.bijective_of_isIso e.base).2
  rw [g_eq]
  change Set.range (e ≫ Spec.map (CommRingCat.ofHom (loc k))) = _
  have hf : (⇑(e ≫ Spec.map (CommRingCat.ofHom (loc k)))) =
      (⇑(Spec.map (CommRingCat.ofHom (loc k)))) ∘ e := by
    funext p
    exact Scheme.Hom.comp_apply _ _ _
  rw [hf, Set.range_comp, he.range_eq, Set.image_univ]
  exact PrimeSpectrum.localization_away_comap_range (L k) (x k)

lemma g_dense (i : ULift.{u} ℕ) : DenseRange (g k i) := by
  change Dense (Set.range (g k i))
  rw [g_range]
  letI : IrreducibleSpace (U k) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum (R k)))
  apply IsOpen.dense (PrimeSpectrum.basicOpen (x k)).isOpen
  exact ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa using x_ne_zero k⟩

lemma glued_irred : IrreducibleSpace (D k).glued := by
  let c : T k ⟶ (D k).glued := g k ⟨0⟩ ≫ (D k).ι ⟨0⟩
  have hc : Dense (Set.range c) := by
    intro z
    obtain ⟨i, p, rfl⟩ := (D k).ι_jointly_surjective z
    apply (g_dense k i).induction_on (p := fun p => (D k).ι i p ∈ closure (Set.range c)) p
    · exact isClosed_closure.preimage ((D k).ι i).continuous
    · intro t
      apply subset_closure
      refine ⟨t, ?_⟩
      change c t = (D k).ι i (g k i t)
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun m : T k ⟶ (D k).glued => m t) (overlap_eq (g k) ⟨0⟩ i)
  letI : IrreducibleSpace (T k) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum (L k)))
  have hi : IsIrreducible (Set.range c) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (T k)).image c c.continuous.continuousOn
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (D k).glued)
  rw [← dense_iff_closure_eq.mp hc]
  exact hi.closure

noncomputable def origin : U k :=
  PrimeSpectrum.comap ((evalRingHom (0 : k)).comp (evalRingHom (0 : Polynomial k)))
    ⟨⊥, Ideal.isPrime_bot⟩

lemma origin_not_range (i : ULift.{u} ℕ) : origin k ∉ Set.range (g k i) := by
  rw [g_range]
  change ¬ x k ∉ (origin k : PrimeSpectrum (R k)).asIdeal
  push Not
  change ((evalRingHom (0 : k)).comp (evalRingHom (0 : Polynomial k))) (x k) ∈ (⊥ : Ideal k)
  simp [x]

lemma only_chart (i j : ULift.{u} ℕ) (p : U k)
    (hp : (D k).ι i (origin k) = (D k).ι j p) : i = j := by
  by_contra h
  obtain ⟨t, ht, _⟩ := ((D k).ι_eq_iff i j (origin k) p).mp hp
  apply origin_not_range k i
  refine ⟨(overlapIso (g k) i j h).inv t, ?_⟩
  let e := overlapIso (g k) i j h
  have hh : e.inv ≫ g k i = (D k).f i j :=
    (congrArg (fun m => e.inv ≫ m) (overlap_fst (g k) i j h).symm).trans
      (e.inv_hom_id_assoc _)
  exact (Scheme.Hom.comp_apply e.inv (g k i) t).symm.trans
    ((congrArg (fun m : (D k).V (i,j) ⟶ U k => m t) hh).trans ht)

lemma glued_not_compact : ¬ CompactSpace (D k).glued := by
  intro h
  let W (i : ULift.{u} ℕ) : Set (D k).glued := Set.range ((D k).ι i)
  have hopen (i) : IsOpen (W i) :=
    (Scheme.Hom.isOpenEmbedding _ (H := (D k).ι_isOpenImmersion i)).isOpen_range
  have hcov : (Set.univ : Set (D k).glued) ⊆ ⋃ i, W i := by
    intro z _
    obtain ⟨i, p, hp⟩ := (D k).ι_jointly_surjective z
    exact Set.mem_iUnion.mpr ⟨i, p, hp⟩
  obtain ⟨s, hs⟩ := h.isCompact_univ.elim_finite_subcover W hopen hcov
  have hn : (↑s : Set (ULift.{u} ℕ)).Finite := s.finite_toSet
  obtain ⟨i, hi⟩ := hn.exists_notMem
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ ((D k).ι i (origin k))))
  obtain ⟨hm, p, hp⟩ := Set.mem_iUnion.mp hj
  have e := only_chart k i j p hp.symm
  subst j
  exact hi hm

end InfinitePlane
namespace InfinitePlane

variable {V A B Y S : Scheme.{u}}

noncomputable abbrev chartMap (i : A ⟶ Y) (j : B ⟶ Y) (f : Y ⟶ S) :
    pullback (i ≫ f) (j ≫ f) ⟶ pullback f f :=
  pullback.map _ _ _ _ i j (𝟙 _) (Category.comp_id _) (Category.comp_id _)

lemma diagonal_square (a : V ⟶ A) (b' : V ⟶ B) (i : A ⟶ Y) (j : B ⟶ Y)
    (f : Y ⟶ S) (h : IsPullback a b' i j) :
    IsPullback (a ≫ i)
      (pullback.lift a b' (by simp only [← Category.assoc, h.w]))
      (pullback.diagonal f) (chartMap i j f) := by
  let q : V ⟶ pullback (i ≫ f) (j ≫ f) :=
    pullback.lift a b' (by simp only [← Category.assoc, h.w])
  have hw : (a ≫ i) ≫ pullback.diagonal f = q ≫ chartMap i j f := by
    apply pullback.hom_ext <;> simp [q, chartMap, h.w, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun s => h.lift
    (s.snd ≫ pullback.fst _ _) (s.snd ≫ pullback.snd _ _) ?_) ?_ ?_ ?_⟩⟩
  · have h₁ := congrArg (· ≫ pullback.fst f f) s.condition
    have h₂ := congrArg (· ≫ pullback.snd f f) s.condition
    simp [chartMap, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc] at h₁ h₂
    simpa only [Category.assoc] using h₁.symm.trans h₂
  · intro s
    have h₁ := congrArg (· ≫ pullback.fst f f) s.condition
    simpa [chartMap, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, IsPullback.lift_fst_assoc] using h₁.symm
  · intro s
    apply pullback.hom_ext <;> simp [q, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, IsPullback.lift_fst, IsPullback.lift_snd]
  · intro s m hm₁ hm₂
    apply h.hom_ext
    · simpa [q, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, IsPullback.lift_fst, IsPullback.lift_snd] using congrArg (· ≫ pullback.fst (i ≫ f) (j ≫ f)) hm₂
    · simpa [q, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, IsPullback.lift_fst, IsPullback.lift_snd] using congrArg (· ≫ pullback.snd (i ≫ f) (j ≫ f)) hm₂

noncomputable abbrev localDiag (E : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (f : E.glued ⟶ S) (i j : E.J) :
    E.V (i, j) ⟶ pullback (E.ι i ≫ f) (E.ι j ≫ f) :=
  pullback.lift (E.f i j) (E.t i j ≫ E.f j i) (by
    simp only [← Category.assoc]
    exact congrArg (· ≫ f) (E.glue_condition i j).symm)

lemma localDiag_fst (E : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (f : E.glued ⟶ S) (i j : E.J) :
    localDiag E f i j ≫ pullback.fst (E.ι i ≫ f) (E.ι j ≫ f) = E.f i j :=
  pullback.lift_fst _ _ _

lemma localDiag_snd (E : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (f : E.glued ⟶ S) (i j : E.J) :
    localDiag E f i j ≫ pullback.snd (E.ι i ≫ f) (E.ι j ≫ f) = E.t i j ≫ E.f j i :=
  pullback.lift_snd _ _ _

lemma separated_of_localDiag (E : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (f : E.glued ⟶ S) (h : ∀ i j, IsClosedImmersion (localDiag E f i j)) : IsSeparated f := by
  constructor
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (Scheme.Pullback.openCoverOfLeftRight E.openCover E.openCover f f)
  rintro ⟨i, j⟩
  change IsClosedImmersion (pullback.snd (pullback.diagonal f)
    ((Scheme.Pullback.openCoverOfLeftRight E.openCover E.openCover f f).f (i,j)))
  rw [Scheme.Pullback.openCoverOfLeftRight_f]
  have hp := diagonal_square (E.f i j) (E.t i j ≫ E.f j i) (E.ι i) (E.ι j) f
    (IsPullback.of_isLimit (E.vPullbackConeIsLimit i j))
  change IsPullback _ (localDiag E f i j) _ _ at hp
  change IsClosedImmersion (pullback.snd (pullback.diagonal f) (chartMap (E.ι i) (E.ι j) f))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion hp.isoPullback.hom,
    hp.isoPullback_hom_snd]
  exact h i j

end InfinitePlane
namespace InfinitePlane

variable (k : Type u) [Field k]

lemma pair_closed_ne (i j : ULift.{u} ℕ) (h : i ≠ j) :
    IsClosedImmersion (pullback.lift (g k i) (g k j) (g_over k i j)) := by
  have hd : i.down ≠ j.down := fun he => h (ULift.ext i j he)
  rcases lt_or_gt_of_ne hd with hin | hji
  · exact pair_closed k i j hin
  · let e := pullbackSymmetry (b k) (b k)
    have he : pullback.lift (g k i) (g k j) (g_over k i j) ≫ e.hom =
        pullback.lift (g k j) (g k i) (g_over k j i) := by
      apply pullback.hom_ext <;> simp [e, pullback.lift_fst, pullback.lift_snd]
    rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ e.hom, he]
    exact pair_closed k j i hji

lemma closed_lift_congr {A B C S : Scheme.{u}} {f f' : A ⟶ S} {g g' : B ⟶ S}
    (a : C ⟶ A) (b' : C ⟶ B) (hf : f = f') (hg : g = g')
    (w : a ≫ f = b' ≫ g) (w' : a ≫ f' = b' ≫ g')
    (hc : IsClosedImmersion (pullback.lift a b' w')) : IsClosedImmersion (pullback.lift a b' w) := by
  subst f'
  subst g'
  exact hc

lemma local_closed (i j : ULift.{u} ℕ) : IsClosedImmersion (localDiag (D k) (structural k) i j) := by
  by_cases h : i = j
  · subst j
    have he : localDiag (D k) (structural k) i i =
        (D k).f i i ≫ pullback.diagonal ((D k).ι i ≫ structural k) := by
      apply pullback.hom_ext
      · rw [localDiag_fst (D k) (structural k) i i, Category.assoc,
          pullback.diagonal_fst, Category.comp_id]
      · rw [localDiag_snd (D k) (structural k) i i, Category.assoc,
          pullback.diagonal_snd, Category.comp_id]
        exact congrArg (· ≫ (D k).f i i) (CategoryTheory.GlueData.t_id (D k).toGlueData i) |>.trans
          (Category.id_comp _)
    have hc : IsClosedImmersion (pullback.diagonal ((D k).ι i ≫ structural k)) := by
      rw [structural_chart]
      exact IsSeparated.isClosedImmersion_diagonal (f := b k)
    letI : IsIso ((D k).f i i) := (D k).f_id i
    rw [he]
    exact IsClosedImmersion.comp _ _
  · let e := overlapIso (g k) i j h
    have hw : g k i ≫ ((D k).ι i ≫ structural k) =
        g k j ≫ ((D k).ι j ≫ structural k) := by rw [structural_chart, structural_chart, g_over]
    have he : e.hom ≫ localDiag (D k) (structural k) i j =
        pullback.lift (g k i) (g k j) hw := by
      apply pullback.hom_ext
      · rw [Category.assoc, localDiag_fst (D k) (structural k) i j, pullback.lift_fst]
        exact overlap_fst (g k) i j h
      · rw [Category.assoc, localDiag_snd (D k) (structural k) i j, pullback.lift_snd]
        exact overlap_snd (g k) i j h
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom, he]
    exact closed_lift_congr (g k i) (g k j) (structural_chart k i) (structural_chart k j)
      hw (g_over k i j) (pair_closed_ne k i j h)

end InfinitePlane

theorem OMA.solution : type_of% @OMA.S_mo_244497.main := by
  intro k hk
  let f := InfinitePlane.structural k
  refine ⟨(InfinitePlane.D k).glued, f, InfinitePlane.glued_irred k, ?_, InfinitePlane.structural_finiteType k, ?_⟩
  · exact InfinitePlane.separated_of_localDiag _ _ (InfinitePlane.local_closed k)
  · intro h
    letI : QuasiCompact f := h.2
    exact InfinitePlane.glued_not_compact k (QuasiCompact.compactSpace_of_compactSpace f)
