import OMAStatements.S_mo_433573

namespace OMA.P_mo_433573

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_433573

/-! ## Section 1: Abstract `ElemCor` and `ZtrPresheaf` lemmas -/

lemma smHom_ext {k : Type} [Field k] {S T : SmScheme k} {f g : SmHom S T}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp only [SmHom.mk.injEq]; exact h

/-- The graph of any `k`-morphism `f : S ⟶ X` from an integral `S ∈ Sm / k` is an elementary
finite correspondence. -/
lemma isElemCor_graph {k : Type} [Field k] {S X : SmScheme k} [IsIntegral S.scheme]
    (f : SmHom S X) : IsElemCor S X (graphSet f) := by
  let g := pullback.lift (𝟙 S.scheme) f.hom ((Category.id_comp S.struct).trans f.comm.symm)
  have hclosed : IsClosedImmersion g := by
    have h1 : IsClosedImmersion
        (pullback.lift (𝟙 S.scheme) f.hom (Category.id_comp (f.hom ≫ X.struct))) :=
      inferInstance
    let h2 : pullback (f.hom ≫ X.struct) X.struct ≅ pullback S.struct X.struct :=
      pullback.congrHom f.comm rfl
    have hcomp : g =
        pullback.lift (𝟙 S.scheme) f.hom (Category.id_comp (f.hom ≫ X.struct)) ≫ h2.hom := by
      apply pullback.hom_ext
      · simp only [g, h2, pullback.congrHom, asIso_hom, Category.assoc,
          pullback.lift_fst, Category.comp_id]
      · simp only [g, h2, pullback.congrHom, asIso_hom, Category.assoc,
          pullback.lift_snd, Category.comp_id]
    rw [hcomp]
    infer_instance
  have hfst : g ≫ pullback.fst S.struct X.struct = 𝟙 S.scheme := pullback.lift_fst _ _ _
  refine ⟨S.scheme, g, inferInstance, hclosed, rfl, ?_, ?_⟩
  · rw [hfst]; infer_instance
  · rw [hfst]; infer_instance

/-- The square relating `U ×_k X` and `S ×_k X` via `j : U ⟶ S` is a pullback. -/
lemma isPullback_prodMap_left {k : Type} [Field k] {U S X : SmScheme k} (j : SmHom U S) :
    IsPullback
      (pullback.map U.struct X.struct S.struct X.struct j.hom (𝟙 X.scheme)
        (𝟙 (Spec (CommRingCat.of k)))
        ((Category.comp_id U.struct).trans j.comm.symm)
        ((Category.comp_id X.struct).trans (Category.id_comp X.struct).symm))
      (pullback.fst U.struct X.struct)
      (pullback.fst S.struct X.struct) j.hom := by
  let m := pullback.map U.struct X.struct S.struct X.struct j.hom (𝟙 X.scheme)
    (𝟙 (Spec (CommRingCat.of k)))
    ((Category.comp_id U.struct).trans j.comm.symm)
    ((Category.comp_id X.struct).trans (Category.id_comp X.struct).symm)
  have h1 : IsPullback (pullback.fst S.struct X.struct) (pullback.snd S.struct X.struct)
      S.struct X.struct := IsPullback.of_hasPullback S.struct X.struct
  have h2 : IsPullback (pullback.fst U.struct X.struct) (pullback.snd U.struct X.struct)
      (j.hom ≫ S.struct) X.struct := by
    convert IsPullback.of_hasPullback U.struct X.struct using 1
    exact j.comm
  have hsnd : m ≫ pullback.snd S.struct X.struct = pullback.snd U.struct X.struct := by
    simp only [m, pullback.map, pullback.lift_snd, Category.comp_id]
  have hfst : m ≫ pullback.fst S.struct X.struct = pullback.fst U.struct X.struct ≫ j.hom := by
    simp only [m, pullback.map, pullback.lift_fst]
  have h2' : IsPullback (m ≫ pullback.snd S.struct X.struct) (pullback.fst U.struct X.struct)
      X.struct (j.hom ≫ S.struct) := hsnd.symm ▸ h2.flip
  exact IsPullback.of_right h2' hfst h1.flip

/-- The open-immersion base change `j ×_k id_X : U ×_k X ⟶ S ×_k X` is an open immersion. -/
lemma isOpenImmersion_prodMap_left {k : Type} [Field k] {U S X : SmScheme k}
    (j : SmHom U S) [IsOpenImmersion j.hom] :
    IsOpenImmersion (pullback.map U.struct X.struct S.struct X.struct j.hom (𝟙 X.scheme)
      (𝟙 (Spec (CommRingCat.of k)))
      ((Category.comp_id U.struct).trans j.comm.symm)
      ((Category.comp_id X.struct).trans (Category.id_comp X.struct).symm)) :=
  MorphismProperty.of_isPullback (isPullback_prodMap_left j).flip inferInstance

/-- Restricting an elementary correspondence along an open immersion `j : U ⟶ S` between
integral smooth `k`-schemes yields an elementary correspondence from `U` to `X`. -/
lemma isElemCor_preimageCorSet {k : Type} [Field k] {U S X : SmScheme k}
    [IsIntegral U.scheme] [IsIntegral S.scheme]
    (j : SmHom U S) [IsOpenImmersion j.hom] (W : ElemCor S X) :
    IsElemCor U X (preimageCorSet j W.1) := by
  rcases W.2 with ⟨Wsch, i, hInt, hClosed, hRange, hFin, hSurj⟩
  let m := pullback.map U.struct X.struct S.struct X.struct j.hom (𝟙 X.scheme)
    (𝟙 (Spec (CommRingCat.of k)))
    ((Category.comp_id U.struct).trans j.comm.symm)
    ((Category.comp_id X.struct).trans (Category.id_comp X.struct).symm)
  have : IsOpenImmersion m := isOpenImmersion_prodMap_left j
  have : IsClosedImmersion i := hClosed
  have : IsIntegral Wsch := hInt
  let WU := pullback i m
  let q1 : WU ⟶ Wsch := pullback.fst i m
  let i1 : WU ⟶ prodScheme U X := pullback.snd i m
  have : IsOpenImmersion q1 := MorphismProperty.pullback_fst i m inferInstance
  have hi1_closed : IsClosedImmersion i1 :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback i m) hClosed
  have hpb_WU : IsPullback q1 (i1 ≫ pullback.fst U.struct X.struct)
      (i ≫ pullback.fst S.struct X.struct) j.hom :=
    (IsPullback.of_hasPullback i m).paste_vert (isPullback_prodMap_left j)
  have hfin1 : IsFinite (i1 ≫ pullback.fst U.struct X.struct) :=
    MorphismProperty.of_isPullback hpb_WU hFin
  have hsurj1 : Surjective (i1 ≫ pullback.fst U.struct X.struct) :=
    MorphismProperty.of_isPullback hpb_WU hSurj
  have : Nonempty WU := by
    obtain ⟨u⟩ : Nonempty U.scheme := inferInstance
    obtain ⟨w, _⟩ := hsurj1.surj u
    exact ⟨w⟩
  have hint1 : IsIntegral WU := isIntegral_of_isOpenImmersion q1
  have hrange1 : Set.range i1 = preimageCorSet j W.1 := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      change m (i1 w) ∈ W.1
      rw [← hRange]
      refine ⟨q1 w, ?_⟩
      exact congrArg (fun (f : WU ⟶ prodScheme S X) => f w)
        (pullback.condition (f := i) (g := m))
    · intro hz
      change m z ∈ W.1 at hz
      rw [← hRange] at hz
      obtain ⟨w, hw⟩ := hz
      obtain ⟨x, _, hx⟩ := Scheme.Pullback.exists_preimage_pullback w z hw
      exact ⟨x, hx⟩
  exact ⟨WU, i1, hint1, hi1_closed, hrange1, hfin1, hsurj1⟩

/-- Finsupp-level refutation of `SatisfiesCdhBlowupGluing` from two morphisms `f₁, f₂ : Y' ⟶ X`
agreeing on `E`, differing on `U`, whose first graph on `U` does not extend to any elementary
correspondence on `Y`. -/
lemma not_satisfiesCdhBlowupGluing_of_non_liftable_graph {k : Type} [Field k]
    {X : SmScheme k} (sq : SmoothBlowupSquare k) (f₁ f₂ : SmHom sq.Y' X)
    (hE : SmHom.comp sq.iE f₁ = SmHom.comp sq.iE f₂)
    (hU_ne : graphSet (SmHom.comp sq.j' f₁) ≠ graphSet (SmHom.comp sq.j' f₂))
    (hNoLift : ∀ W : ElemCor sq.Y X,
      preimageCorSet sq.j W.1 ≠ graphSet (SmHom.comp sq.j' f₁))
    (F : ZtrPresheaf k X) : ¬ SatisfiesCdhBlowupGluing F := by
  intro hGlue
  have h1 : IsElemCor sq.Y' X (graphSet f₁) := isElemCor_graph f₁
  have h2 : IsElemCor sq.Y' X (graphSet f₂) := isElemCor_graph f₂
  have hE1 : IsElemCor sq.E X (graphSet (SmHom.comp sq.iE f₁)) := isElemCor_graph _
  have hE2 : IsElemCor sq.E X (graphSet (SmHom.comp sq.iE f₂)) := isElemCor_graph _
  have hU1 : IsElemCor sq.U X (graphSet (SmHom.comp sq.j' f₁)) := isElemCor_graph _
  have hU2 : IsElemCor sq.U X (graphSet (SmHom.comp sq.j' f₂)) := isElemCor_graph _
  let α : ZtrGroup sq.Y' X :=
    Finsupp.single ⟨graphSet f₁, h1⟩ 1 - Finsupp.single ⟨graphSet f₂, h2⟩ 1
  have hCompat : F.map sq.iE α = F.map sq.q 0 := by
    rw [map_zero, map_sub, F.map_graph sq.iE f₁ h1 hE1, F.map_graph sq.iE f₂ h2 hE2]
    have hEq : (⟨graphSet (SmHom.comp sq.iE f₁), hE1⟩ : ElemCor sq.E X) =
        ⟨graphSet (SmHom.comp sq.iE f₂), hE2⟩ :=
      Subtype.ext (congrArg graphSet hE)
    rw [hEq, sub_self]
  obtain ⟨β, hβp, _⟩ := hGlue sq α 0 hCompat
  have hjp : SmHom.comp sq.j' sq.p = sq.j := smHom_ext sq.comp_open
  have hLHS_eq : F.map sq.j β = F.map sq.j' α := by
    rw [← hjp, F.map_comp sq.j' sq.p, AddMonoidHom.comp_apply, hβp]
  let g₁ : ElemCor sq.U X := ⟨graphSet (SmHom.comp sq.j' f₁), hU1⟩
  let g₂ : ElemCor sq.U X := ⟨graphSet (SmHom.comp sq.j' f₂), hU2⟩
  have hg_ne : g₁ ≠ g₂ := fun h => hU_ne (congrArg Subtype.val h)
  have hRHS_val : (F.map sq.j' α) g₁ = 1 := by
    rw [map_sub, F.map_graph sq.j' f₁ h1 hU1, F.map_graph sq.j' f₂ h2 hU2]
    simp [g₁, g₂, hg_ne.symm]
  have hLHS_val : (F.map sq.j β) g₁ = 0 := by
    have hsum : β = ∑ W ∈ β.support, β W • Finsupp.single W (1 : ℤ) := by
      ext W
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    conv_lhs => rw [hsum]
    rw [map_sum]
    simp only [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun W _ => ?_
    rw [map_zsmul, F.map_open sq.j W (isElemCor_preimageCorSet sq.j W)]
    have hne : (⟨preimageCorSet sq.j W.1, isElemCor_preimageCorSet sq.j W⟩ : ElemCor sq.U X) ≠ g₁ :=
      fun h => hNoLift W (congrArg Subtype.val h)
    simp [hne]
  have : (0 : ℤ) = 1 := by rw [← hLHS_val, hLHS_eq, hRHS_val]
  omega

/-! ## Section 2: Incomparability for `IsFinite` morphisms over affine targets -/

/-- A finite morphism to an affine scheme cannot have a strict specialization inside the fiber
over a closed point (maximal ideal). -/
lemma not_isFinite_of_strict_specialization_over_maximal {R : CommRingCat.{0}}
    {W : Scheme.{0}} (g : W ⟶ Spec R) [IsFinite g]
    {w₁ w₂ : W} (hne : w₁ ≠ w₂) (hspec : w₂ ∈ closure ({w₁} : Set W))
    (hmax : (g w₁).asIdeal.IsMaximal) : False := by
  have : IsAffine W := isAffine_of_isAffineHom g
  let e : W ≅ Spec Γ(W, ⊤) := W.isoSpec
  let φ : R ⟶ Γ(W, ⊤) := (Scheme.ΓSpecIso R).inv ≫ g.appTop
  have hg_eq : g = e.hom ≫ Spec.map φ := by
    change g = W.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop)
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      ← SpecMap_ΓSpecIso_hom, Category.assoc, ← Spec.map_comp]
    simp
  have hSpecInt : IsIntegralHom (Spec.map φ) := by
    have h1 : Spec.map φ = e.inv ≫ g := by rw [hg_eq, Iso.inv_hom_id_assoc]
    rw [h1]; infer_instance
  have hint_φ : φ.hom.IsIntegral := (IsIntegralHom.SpecMap_iff (φ := φ)).mp hSpecInt
  let p₁ : PrimeSpectrum Γ(W, ⊤) := e.hom w₁
  let p₂ : PrimeSpectrum Γ(W, ⊤) := e.hom w₂
  have hp_ne : p₁ ≠ p₂ := fun h => hne ((Scheme.Hom.homeomorph e.hom).injective h)
  have hp_le : p₁.asIdeal ≤ p₂.asIdeal := by
    have hc : p₂ ∈ closure ({p₁} : Set (PrimeSpectrum Γ(W, ⊤))) := by
      have hsub := image_closure_subset_closure_image (Scheme.Hom.continuous e.hom)
        (s := ({w₁} : Set W))
      rw [Set.image_singleton] at hsub
      exact hsub ⟨w₂, hspec, rfl⟩
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at hc
    exact hc
  have hcomap : p₁.asIdeal.comap φ.hom = (g w₁).asIdeal := by
    have h1 : Spec.map φ p₁ = g w₁ := by
      change (e.hom ≫ Spec.map φ) w₁ = g w₁
      rw [← hg_eq]
    rw [← h1]
    rfl
  have hp1_max : p₁.asIdeal.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' φ.hom hint_φ p₁.asIdeal (hcomap.symm ▸ hmax)
  have heq : p₁.asIdeal = p₂.asIdeal :=
    hp1_max.eq_of_le p₂.isPrime.ne_top hp_le
  exact hp_ne (PrimeSpectrum.ext heq)

/-! ## Section 3: Explicit geometry of `ℙ¹_k`, `𝔸²_k`, `U = 𝔸²_k \ {0}`, and `Bl₀ 𝔸²_k` -/

section Geometry

variable (k : Type) [Field k]

abbrev R2 : Type := MvPolynomial (Fin 2) k

abbrev Ahom : ℕ → Submodule k (R2 k) := MvPolynomial.homogeneousSubmodule (Fin 2) k

noncomputable instance : GradedAlgebra (Ahom k) := MvPolynomial.gradedAlgebra

noncomputable def I0 : Ideal (R2 k) := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

abbrev Rees : Type := reesAlgebra (I0 k)

/-- The `n`-th homogeneous component of the Rees algebra `Rees k ⊆ R2[T]`. -/
def Bhom (n : ℕ) : Submodule (R2 k) (Rees k) where
  carrier := { f : Rees k | ∀ m, m ≠ n → f.1.coeff m = 0 }
  add_mem' ha hb m hm := by simp [ha m hm, hb m hm]
  zero_mem' m _ := by simp
  smul_mem' r f hf m hm := by
    change (r • f.1).coeff m = 0
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hf m hm, mul_zero]

lemma Bhom_mem_iff (n : ℕ) (f : Rees k) :
    f ∈ Bhom k n ↔ ∀ m, m ≠ n → f.1.coeff m = 0 := Iff.rfl

lemma eq_monomial_of_mem_Bhom {n : ℕ} {f : Rees k} (hf : f ∈ Bhom k n) :
    f.1 = Polynomial.monomial n (f.1.coeff n) := by
  ext m
  by_cases h : m = n
  · subst h; simp
  · simp [Polynomial.coeff_monomial, Ne.symm h, hf m h]

lemma monomial_mem_Bhom (n : ℕ) (r : R2 k) (hr : r ∈ (I0 k) ^ n) :
    (⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : Rees k) ∈ Bhom k n := by
  intro m hm
  simp [Polynomial.coeff_monomial, Ne.symm hm]

instance : SetLike.GradedMonoid (Bhom k) where
  one_mem := by
    intro m hm
    change (1 : Polynomial (R2 k)).coeff m = 0
    rw [Polynomial.coeff_one, if_neg hm]
  mul_mem i j f g hf hg := by
    intro m hm
    change (f.1 * g.1).coeff m = 0
    rw [eq_monomial_of_mem_Bhom k hf, eq_monomial_of_mem_Bhom k hg,
      Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial, if_neg (Ne.symm hm)]

noncomputable def BhomDecompose (f : Rees k) : DirectSum ℕ (fun n => Bhom k n) :=
  ∑ i ∈ f.1.support,
    DirectSum.of (fun n => Bhom k n) i
      ⟨⟨Polynomial.monomial i (f.1.coeff i),
        reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff (I0 k) f.1).mp f.2 i)⟩,
        monomial_mem_Bhom k i _ ((mem_reesAlgebra_iff (I0 k) f.1).mp f.2 i)⟩

noncomputable instance : DirectSum.Decomposition (Bhom k) where
  decompose' := BhomDecompose k
  left_inv f := by
    apply Subtype.ext
    simp only [BhomDecompose, map_sum, DirectSum.coeAddMonoidHom_of]
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (Polynomial.as_sum_support f.1).symm
  right_inv x := by
    refine DirectSum.induction_on x ?_ ?_ ?_
    · rw [map_zero]
      simp [BhomDecompose]
    · intro i ⟨f, hf⟩
      simp only [DirectSum.coeAddMonoidHom_of]
      have hfm : f.1 = Polynomial.monomial i (f.1.coeff i) := eq_monomial_of_mem_Bhom k hf
      by_cases hc : f.1.coeff i = 0
      · have hf0 : f = 0 := Subtype.ext (by rw [hfm, hc, map_zero]; rfl)
        subst hf0
        have hzero : (⟨0, hf⟩ : Bhom k i) = 0 := rfl
        rw [hzero, map_zero]
        simp [BhomDecompose]
      · have hsupp : f.1.support = {i} := by
          rw [hfm, Polynomial.support_monomial i hc]
        simp only [BhomDecompose, hsupp, Finset.sum_singleton]
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        exact hfm.symm
    · intro x y hx hy
      have hadd : ∀ a b : Rees k, BhomDecompose k (a + b) =
          BhomDecompose k a + BhomDecompose k b := by
        intro a b
        refine DFinsupp.ext fun n => ?_
        simp only [DirectSum.add_apply]
        have hcomp : ∀ (g : Rees k) (n : ℕ),
            (BhomDecompose k g n : Rees k).1 = Polynomial.monomial n (g.1.coeff n) := by
          intro g n
          change
            ((DirectSum.component ℕ ℕ (fun m => Bhom k m) n (BhomDecompose k g)) : Rees k).1 = _
          simp only [BhomDecompose, map_sum]
          by_cases hn : n ∈ g.1.support
          · rw [Finset.sum_eq_single n]
            · change ((DirectSum.of (fun m => Bhom k m) n _ n) : Rees k).1 = _
              rw [DirectSum.of_eq_same]
            · intro j _ hj
              change DirectSum.of (fun m => Bhom k m) j _ n = 0
              exact DirectSum.of_eq_of_ne _ _ _ hj.symm
            · intro h; exact absurd hn h
          · rw [Finset.sum_eq_zero]
            · rw [Polynomial.notMem_support_iff.mp hn, map_zero]; rfl
            · intro j hj
              have hne : j ≠ n := fun h => hn (h ▸ hj)
              change DirectSum.of (fun m => Bhom k m) j _ n = 0
              exact DirectSum.of_eq_of_ne _ _ _ hne.symm
        apply Subtype.ext
        apply Subtype.ext
        change (BhomDecompose k (a + b) n : Rees k).1 =
          (BhomDecompose k a n : Rees k).1 + (BhomDecompose k b n : Rees k).1
        rw [hcomp, hcomp, hcomp]
        change Polynomial.monomial n ((a.1 + b.1).coeff n) = _
        rw [Polynomial.coeff_add, map_add]
      rw [map_add, hadd, hx, hy]

noncomputable instance : GradedRing (Bhom k) where

/-- Degree-0 ring equivalence `Ahom k 0 ≃+* k`. -/
noncomputable def eA0 : Ahom k 0 ≃+* k where
  toFun a := MvPolynomial.constantCoeff a.1
  invFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 2) c⟩
  left_inv a := by
    apply Subtype.ext
    change MvPolynomial.C (MvPolynomial.constantCoeff a.1) = a.1
    by_cases h : a.1 = 0
    · simp [h]
    · have htd : a.1.totalDegree = 0 := a.2.totalDegree h
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
      simpa [MvPolynomial.constantCoeff_eq] using hC.symm
  right_inv c := by simp
  map_mul' a b := by simp [map_mul]
  map_add' a b := by simp [map_add]

/-- Degree-0 ring equivalence `Bhom k 0 ≃+* R2 k`. -/
noncomputable def eB0 : Bhom k 0 ≃+* R2 k where
  toFun b := b.1.1.coeff 0
  invFun r := ⟨⟨Polynomial.C r, by
    rw [mem_reesAlgebra_iff]
    intro i
    cases i with
    | zero => simp
    | succ n => simp⟩, by
    intro m hm
    simp [Polynomial.coeff_C, hm]⟩
  left_inv b := by
    apply Subtype.ext; apply Subtype.ext
    have := eq_monomial_of_mem_Bhom k b.2
    simpa [Polynomial.monomial_zero_left] using this.symm
  right_inv r := by simp
  map_mul' a b := by
    change (a.1.1 * b.1.1).coeff 0 = a.1.1.coeff 0 * b.1.1.coeff 0
    exact Polynomial.mul_coeff_zero a.1.1 b.1.1
  map_add' a b := by
    change (a.1.1 + b.1.1).coeff 0 = a.1.1.coeff 0 + b.1.1.coeff 0
    simp

/-- Degree-1 generators `uB = x T` and `vB = y T` of `Rees k`. -/
noncomputable def uB : Rees k :=
  ⟨Polynomial.monomial 1 (MvPolynomial.X 0),
    reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact Ideal.subset_span (by simp))⟩

noncomputable def vB : Rees k :=
  ⟨Polynomial.monomial 1 (MvPolynomial.X 1),
    reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact Ideal.subset_span (by simp))⟩

lemma eA0_symm_val (c : k) : ((eA0 k).symm.toRingHom c : R2 k) = MvPolynomial.C c := rfl

lemma eB0_symm_val (r : R2 k) : ((eB0 k).symm r).1.1 = Polynomial.C r := rfl

lemma uB_val : (uB k).1 = Polynomial.monomial 1 (MvPolynomial.X 0) := rfl

lemma vB_val : (vB k).1 = Polynomial.monomial 1 (MvPolynomial.X 1) := rfl

lemma uB_mem : uB k ∈ Bhom k 1 :=
  monomial_mem_Bhom k 1 _ (by rw [pow_one]; exact Ideal.subset_span (by simp))

lemma vB_mem : vB k ∈ Bhom k 1 :=
  monomial_mem_Bhom k 1 _ (by rw [pow_one]; exact Ideal.subset_span (by simp))

lemma uA_mem : (MvPolynomial.X 0 : R2 k) ∈ Ahom k 1 :=
  MvPolynomial.isHomogeneous_X k (0 : Fin 2)

lemma vA_mem : (MvPolynomial.X 1 : R2 k) ∈ Ahom k 1 :=
  MvPolynomial.isHomogeneous_X k (1 : Fin 2)

/-- `Ahom k` is finitely generated over `Ahom k 0`. -/
instance : Algebra.FiniteType (Ahom k 0) (R2 k) := by
  classical
  refine ⟨⟨{MvPolynomial.X 0, MvPolynomial.X 1}, ?_⟩⟩
  rw [eq_top_iff]
  intro p hp_top
  clear hp_top
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : (algebraMap (Ahom k 0) (R2 k)) ((eA0 k).symm a) = MvPolynomial.C a := rfl
    rw [← this]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    have hi : MvPolynomial.X i ∈ (Algebra.adjoin (Ahom k 0)
        (({MvPolynomial.X 0, MvPolynomial.X 1} : Finset (R2 k)) : Set (R2 k))) := by
      apply Algebra.subset_adjoin
      fin_cases i <;> simp
    exact Subalgebra.mul_mem _ hp hi

/-- `Rees k` is finitely generated over `Bhom k 0`. -/
instance : Algebra.FiniteType (Bhom k 0) (Rees k) := by
  classical
  refine ⟨⟨{uB k, vB k}, ?_⟩⟩
  rw [eq_top_iff]
  intro f _
  have hfg : f.1 ∈ Algebra.adjoin (R2 k) ({(uB k).1, (vB k).1} : Set (Polynomial (R2 k))) := by
    have h1 : Algebra.adjoin (R2 k)
        (Submodule.map (Polynomial.monomial 1 : R2 k →ₗ[R2 k] Polynomial (R2 k)) (I0 k) :
          Set (Polynomial (R2 k))) = reesAlgebra (I0 k) :=
      adjoin_monomial_eq_reesAlgebra (I := I0 k)
    have h2 : f.1 ∈ Algebra.adjoin (R2 k)
        (Submodule.map (Polynomial.monomial 1 : R2 k →ₗ[R2 k] Polynomial (R2 k)) (I0 k) :
          Set (Polynomial (R2 k))) := by
      rw [h1]; exact f.2
    refine Algebra.adjoin_le ?_ h2
    rintro _ ⟨r, hr, rfl⟩
    change r ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} at hr
    rw [Ideal.mem_span_pair] at hr
    rcases hr with ⟨a, b, rfl⟩
    change Polynomial.monomial 1 (a * MvPolynomial.X 0 + b * MvPolynomial.X 1) ∈ _
    rw [map_add, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      pow_one, map_mul, map_mul, mul_assoc, mul_assoc]
    have hu : Polynomial.C (MvPolynomial.X 0) * Polynomial.X ∈
        Algebra.adjoin (R2 k) ({(uB k).1, (vB k).1} : Set (Polynomial (R2 k))) := by
      rw [← pow_one Polynomial.X, Polynomial.C_mul_X_pow_eq_monomial]
      exact Algebra.subset_adjoin (by simp [uB])
    have hv : Polynomial.C (MvPolynomial.X 1) * Polynomial.X ∈
        Algebra.adjoin (R2 k) ({(uB k).1, (vB k).1} : Set (Polynomial (R2 k))) := by
      rw [← pow_one Polynomial.X, Polynomial.C_mul_X_pow_eq_monomial]
      exact Algebra.subset_adjoin (by simp [vB])
    have ha' : Polynomial.C a ∈
        Algebra.adjoin (R2 k) ({(uB k).1, (vB k).1} : Set (Polynomial (R2 k))) :=
      Subalgebra.algebraMap_mem _ a
    have hb' : Polynomial.C b ∈
        Algebra.adjoin (R2 k) ({(uB k).1, (vB k).1} : Set (Polynomial (R2 k))) :=
      Subalgebra.algebraMap_mem _ b
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha' hu) (Subalgebra.mul_mem _ hb' hv)
  have hpull : ∀ p : Polynomial (R2 k),
      p ∈ Algebra.adjoin (R2 k) ({(uB k).1, (vB k).1} : Set (Polynomial (R2 k))) →
      ∃ g : Rees k, g ∈ Algebra.adjoin (Bhom k 0) ({uB k, vB k} : Set (Rees k)) ∧ g.1 = p := by
    intro p hp
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · rintro _ (rfl | rfl)
      · exact ⟨uB k, Algebra.subset_adjoin (by simp), rfl⟩
      · exact ⟨vB k, Algebra.subset_adjoin (by simp), rfl⟩
    · intro r
      exact ⟨(algebraMap (Bhom k 0) (Rees k)) ((eB0 k).symm r),
        Subalgebra.algebraMap_mem _ _, rfl⟩
    · rintro _ _ _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
      exact ⟨g₁ + g₂, Subalgebra.add_mem _ hg₁ hg₂, rfl⟩
    · rintro _ _ _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
      exact ⟨g₁ * g₂, Subalgebra.mul_mem _ hg₁ hg₂, rfl⟩
  rcases hpull f.1 hfg with ⟨g, hg, hgf⟩
  have heq : g = f := Subtype.ext hgf
  rw [← heq]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using hg

/-! ### Affine chart ring equivalences for `ℙ¹_k` and `Bl₀ 𝔸²_k` -/

lemma val_fromZero {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Submonoid A) (a : 𝒜 0) :
    (HomogeneousLocalization.fromZeroRingHom 𝒜 x a).val = Localization.mk a.1 (1 : x) := rfl

lemma val_fromZero_eq_algebraMap {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Submonoid A) (a : 𝒜 0) :
    (HomogeneousLocalization.fromZeroRingHom 𝒜 x a).val = algebraMap A (Localization x) a.1 :=
  Localization.mk_one_eq_algebraMap a.1

/-- Forward map `k[t] →+* Away (Ahom k) (X 0)` sending `t ↦ X 1 / X 0`. -/
noncomputable def awayA0Hom :
    Polynomial k →+* HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 0) :=
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom (Ahom k) _).comp (eA0 k).symm.toRingHom)
    (HomogeneousLocalization.Away.mk (Ahom k) (uA_mem k) 1 (MvPolynomial.X 1) (vA_mem k))

/-- Inverse map `Away (Ahom k) (X 0) →+* k[t]` evaluating `X 0 ↦ 1, X 1 ↦ t`. -/
noncomputable def evA0 : R2 k →+* Polynomial k :=
  (MvPolynomial.aeval ![1, Polynomial.X] : R2 k →ₐ[k] Polynomial k).toRingHom

lemma isUnit_evA0_X0 : IsUnit (evA0 k (MvPolynomial.X 0)) := by
  change IsUnit (MvPolynomial.aeval ![1, Polynomial.X] (MvPolynomial.X 0))
  simp

noncomputable def awayA0Inv :
    HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 0) →+* Polynomial k :=
  (IsLocalization.Away.lift (MvPolynomial.X 0 : R2 k) (isUnit_evA0_X0 k)).comp
    (algebraMap (HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 0))
      (Localization.Away (MvPolynomial.X 0 : R2 k)))

/-- Forward map `k[s] →+* Away (Ahom k) (X 1)` sending `s ↦ X 0 / X 1`. -/
noncomputable def awayA1Hom :
    Polynomial k →+* HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 1) :=
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom (Ahom k) _).comp (eA0 k).symm.toRingHom)
    (HomogeneousLocalization.Away.mk (Ahom k) (vA_mem k) 1 (MvPolynomial.X 0) (uA_mem k))

/-- Inverse map `Away (Ahom k) (X 1) →+* k[s]` evaluating `X 0 ↦ s, X 1 ↦ 1`. -/
noncomputable def evA1 : R2 k →+* Polynomial k :=
  (MvPolynomial.aeval ![Polynomial.X, 1] : R2 k →ₐ[k] Polynomial k).toRingHom

lemma isUnit_evA1_X1 : IsUnit (evA1 k (MvPolynomial.X 1)) := by
  change IsUnit (MvPolynomial.aeval ![Polynomial.X, 1] (MvPolynomial.X 1))
  simp

noncomputable def awayA1Inv :
    HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 1) →+* Polynomial k :=
  (IsLocalization.Away.lift (MvPolynomial.X 1 : R2 k) (isUnit_evA1_X1 k)).comp
    (algebraMap (HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 1))
      (Localization.Away (MvPolynomial.X 1 : R2 k)))

lemma awayA0_left_inv (p : Polynomial k) : awayA0Inv k (awayA0Hom k p) = p := by
  have h : (awayA0Inv k).comp (awayA0Hom k) = RingHom.id (Polynomial k) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.id_apply, awayA0Hom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, awayA0Inv, RingHom.comp_apply, RingHom.comp_apply]
      change IsLocalization.Away.lift (MvPolynomial.X 0 : R2 k) (isUnit_evA0_X0 k)
        ((HomogeneousLocalization.fromZeroRingHom (Ahom k) _ ((eA0 k).symm c)).val) =
        Polynomial.C c
      rw [val_fromZero_eq_algebraMap, IsLocalization.Away.lift_eq]
      change MvPolynomial.aeval ![1, Polynomial.X] (MvPolynomial.C c) = Polynomial.C c
      simp
    · rw [RingHom.comp_apply, RingHom.id_apply, awayA0Hom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, awayA0Inv, RingHom.comp_apply]
      let s0 : Submonoid.powers (MvPolynomial.X 0 : R2 k) :=
        ⟨(MvPolynomial.X 0 : R2 k) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩
      change IsLocalization.Away.lift (MvPolynomial.X 0 : R2 k) (isUnit_evA0_X0 k)
        (Localization.mk (MvPolynomial.X 1) s0) = Polynomial.X
      rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
      simp [evA0, s0]
  exact RingHom.congr_fun h p

lemma awayA0_right_inv (z : HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 0)) :
    awayA0Hom k (awayA0Inv k z) = z := by
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (Ahom k) (uA_mem k) z
  rw [smul_eq_mul, mul_one] at hp
  apply HomogeneousLocalization.val_injective
  let den0 : Submonoid.powers (MvPolynomial.X 0 : R2 k) :=
    ⟨(MvPolynomial.X 0 : R2 k) ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers _) n⟩
  have hval : awayA0Inv k (HomogeneousLocalization.Away.mk (Ahom k) (uA_mem k) n p
      (by simpa using hp)) = evA0 k p := by
    rw [awayA0Inv, RingHom.comp_apply]
    change IsLocalization.Away.lift (MvPolynomial.X 0 : R2 k) (isUnit_evA0_X0 k)
      (Localization.mk p den0) = evA0 k p
    rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp [evA0, den0]
  rw [hval, HomogeneousLocalization.Away.val_mk]
  have hsum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := MvPolynomial.as_sum p
  have hmk_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → R2 k),
      Localization.mk (∑ d ∈ s, g d) den0 = ∑ d ∈ s, Localization.mk (g d) den0 := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [Localization.mk_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Localization.add_mk_self]
  change (algebraMap (HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 0))
    (Localization.Away (MvPolynomial.X 0 : R2 k))) (awayA0Hom k (evA0 k p)) = Localization.mk p den0
  conv_lhs => rw [hsum, map_sum, map_sum, map_sum]
  conv_rhs => rw [hsum, hmk_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 = n := by
    have h0 := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Fin.sum_univ_two] using h0
  have hmon : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    ring
  have hevC : evA0 k (MvPolynomial.C (p.coeff d)) = Polynomial.C (p.coeff d) := by simp [evA0]
  have hev0 : evA0 k (MvPolynomial.X 0) = 1 := by simp [evA0]
  have hev1 : evA0 k (MvPolynomial.X 1) = Polynomial.X := by simp [evA0]
  rw [hmon]
  simp only [map_mul, map_pow, hevC, hev0, hev1, one_pow, mul_one]
  change (awayA0Hom k (Polynomial.C (p.coeff d))).val * (awayA0Hom k Polynomial.X).val ^ d 1 = _
  rw [awayA0Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  simp only [RingHom.comp_apply, val_fromZero, HomogeneousLocalization.Away.val_mk, pow_one]
  rw [Localization.mk_pow, Localization.mk_mul, one_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, eA0_symm_val, den0]
  have hpow : (MvPolynomial.X 0 : R2 k) ^ n = MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 0 ^ d 1 := by
    rw [← pow_add, hdeg]
  rw [hpow]
  ring

/-- Affine chart equivalence `k[t] ≃+* Away (Ahom k) (X 0)` for `D_+(x) ⊆ ℙ¹_k`. -/
noncomputable def awayA0Equiv :
    Polynomial k ≃+* HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 0) where
  toFun := awayA0Hom k
  invFun := awayA0Inv k
  left_inv := awayA0_left_inv k
  right_inv := awayA0_right_inv k
  map_mul' := (awayA0Hom k).map_mul
  map_add' := (awayA0Hom k).map_add

lemma awayA1_left_inv (p : Polynomial k) : awayA1Inv k (awayA1Hom k p) = p := by
  have h : (awayA1Inv k).comp (awayA1Hom k) = RingHom.id (Polynomial k) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.id_apply, awayA1Hom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, awayA1Inv, RingHom.comp_apply, RingHom.comp_apply]
      change IsLocalization.Away.lift (MvPolynomial.X 1 : R2 k) (isUnit_evA1_X1 k)
        ((HomogeneousLocalization.fromZeroRingHom (Ahom k) _ ((eA0 k).symm c)).val) =
        Polynomial.C c
      rw [val_fromZero_eq_algebraMap, IsLocalization.Away.lift_eq]
      change MvPolynomial.aeval ![Polynomial.X, 1] (MvPolynomial.C c) = Polynomial.C c
      simp
    · rw [RingHom.comp_apply, RingHom.id_apply, awayA1Hom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, awayA1Inv, RingHom.comp_apply]
      let s1 : Submonoid.powers (MvPolynomial.X 1 : R2 k) :=
        ⟨(MvPolynomial.X 1 : R2 k) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩
      change IsLocalization.Away.lift (MvPolynomial.X 1 : R2 k) (isUnit_evA1_X1 k)
        (Localization.mk (MvPolynomial.X 0) s1) = Polynomial.X
      rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
      simp [evA1, s1]
  exact RingHom.congr_fun h p

lemma awayA1_right_inv (z : HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 1)) :
    awayA1Hom k (awayA1Inv k z) = z := by
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (Ahom k) (vA_mem k) z
  rw [smul_eq_mul, mul_one] at hp
  apply HomogeneousLocalization.val_injective
  let den1 : Submonoid.powers (MvPolynomial.X 1 : R2 k) :=
    ⟨(MvPolynomial.X 1 : R2 k) ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers _) n⟩
  have hval : awayA1Inv k (HomogeneousLocalization.Away.mk (Ahom k) (vA_mem k) n p
      (by simpa using hp)) = evA1 k p := by
    rw [awayA1Inv, RingHom.comp_apply]
    change IsLocalization.Away.lift (MvPolynomial.X 1 : R2 k) (isUnit_evA1_X1 k)
      (Localization.mk p den1) = evA1 k p
    rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp [evA1, den1]
  rw [hval, HomogeneousLocalization.Away.val_mk]
  have hsum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := MvPolynomial.as_sum p
  have hmk_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → R2 k),
      Localization.mk (∑ d ∈ s, g d) den1 = ∑ d ∈ s, Localization.mk (g d) den1 := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [Localization.mk_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Localization.add_mk_self]
  change (algebraMap (HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 1))
    (Localization.Away (MvPolynomial.X 1 : R2 k))) (awayA1Hom k (evA1 k p)) = Localization.mk p den1
  conv_lhs => rw [hsum, map_sum, map_sum, map_sum]
  conv_rhs => rw [hsum, hmk_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 = n := by
    have h0 := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Fin.sum_univ_two] using h0
  have hmon : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    ring
  have hevC : evA1 k (MvPolynomial.C (p.coeff d)) = Polynomial.C (p.coeff d) := by simp [evA1]
  have hev0 : evA1 k (MvPolynomial.X 0) = Polynomial.X := by simp [evA1]
  have hev1 : evA1 k (MvPolynomial.X 1) = 1 := by simp [evA1]
  rw [hmon]
  simp only [map_mul, map_pow, hevC, hev0, hev1, one_pow, mul_one]
  change (awayA1Hom k (Polynomial.C (p.coeff d))).val * (awayA1Hom k Polynomial.X).val ^ d 0 = _
  rw [awayA1Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  simp only [RingHom.comp_apply, val_fromZero, HomogeneousLocalization.Away.val_mk, pow_one]
  rw [Localization.mk_pow, Localization.mk_mul, one_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, eA0_symm_val, den1]
  have hpow : (MvPolynomial.X 1 : R2 k) ^ n = MvPolynomial.X 1 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    rw [← pow_add, hdeg]
  rw [hpow]
  ring

/-- Affine chart equivalence `k[s] ≃+* Away (Ahom k) (X 1)` for `D_+(y) ⊆ ℙ¹_k`. -/
noncomputable def awayA1Equiv :
    Polynomial k ≃+* HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 1) where
  toFun := awayA1Hom k
  invFun := awayA1Inv k
  left_inv := awayA1_left_inv k
  right_inv := awayA1_right_inv k
  map_mul' := (awayA1Hom k).map_mul
  map_add' := (awayA1Hom k).map_add

/-- Forward map `k[x, t] →+* Away (Bhom k) (uB k)` sending `X 0 ↦ x, X 1 ↦ vB / uB`. -/
noncomputable def awayBuHom : R2 k →+* HomogeneousLocalization.Away (Bhom k) (uB k) :=
  MvPolynomial.eval₂Hom
    ((HomogeneousLocalization.fromZeroRingHom (Bhom k) _).comp
      ((eB0 k).symm.toRingHom.comp MvPolynomial.C))
    ![HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm (MvPolynomial.X 0)),
      HomogeneousLocalization.Away.mk (Bhom k) (uB_mem k) 1 (vB k) (vB_mem k)]

/-- Forward map `k[s, y] →+* Away (Bhom k) (vB k)` sending `X 0 ↦ uB / vB, X 1 ↦ y`. -/
noncomputable def awayBvHom : R2 k →+* HomogeneousLocalization.Away (Bhom k) (vB k) :=
  MvPolynomial.eval₂Hom
    ((HomogeneousLocalization.fromZeroRingHom (Bhom k) _).comp
      ((eB0 k).symm.toRingHom.comp MvPolynomial.C))
    ![HomogeneousLocalization.Away.mk (Bhom k) (vB_mem k) 1 (uB k) (uB_mem k),
      HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm (MvPolynomial.X 1))]

lemma awayBuHom_injective : Function.Injective (awayBuHom k) := by
  let ι : R2 k →+* Localization.Away (MvPolynomial.X 0 : R2 k) :=
    algebraMap (R2 k) (Localization.Away (MvPolynomial.X 0 : R2 k))
  let sX0 : Submonoid.powers (MvPolynomial.X 0 : R2 k) :=
    ⟨MvPolynomial.X 0, Submonoid.mem_powers _⟩
  let invX0 : Localization.Away (MvPolynomial.X 0 : R2 k) :=
    Localization.mk (1 : R2 k) sX0
  have hmulX0 : ι (MvPolynomial.X 0) * invX0 = 1 := by
    change Localization.mk (MvPolynomial.X 0) 1 * Localization.mk 1 sX0 = 1
    rw [Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self sX0
  let φ0 : R2 k →+* Localization.Away (MvPolynomial.X 0 : R2 k) :=
    MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C)
      ![ι (MvPolynomial.X 0), ι (MvPolynomial.X 0 * MvPolynomial.X 1)]
  let φ : Polynomial (R2 k) →+* Localization.Away (MvPolynomial.X 0 : R2 k) :=
    Polynomial.eval₂RingHom φ0 invX0
  let φR : Rees k →+* Localization.Away (MvPolynomial.X 0 : R2 k) :=
    φ.comp (Subalgebra.val (reesAlgebra (I0 k))).toRingHom
  have hu1 : φR (uB k) = 1 := by
    change Polynomial.eval₂ φ0 invX0 (Polynomial.monomial 1 (MvPolynomial.X 0)) = 1
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    have hφ0 : φ0 (MvPolynomial.X 0) = ι (MvPolynomial.X 0) := by simp [φ0]
    rw [hφ0, hmulX0]
  have hu : IsUnit (φR (uB k)) := by rw [hu1]; exact isUnit_one
  let ev : HomogeneousLocalization.Away (Bhom k) (uB k) →+*
      Localization.Away (MvPolynomial.X 0 : R2 k) :=
    (IsLocalization.Away.lift (uB k) hu).comp
      (algebraMap (HomogeneousLocalization.Away (Bhom k) (uB k))
        (Localization.Away (uB k)))
  have hcomp : ev.comp (awayBuHom k) = ι := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, awayBuHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        RingHom.comp_apply]
      change IsLocalization.Away.lift (uB k) hu
        ((HomogeneousLocalization.fromZeroRingHom (Bhom k) _
          ((eB0 k).symm (MvPolynomial.C c))).val) =
        ι (MvPolynomial.C c)
      rw [val_fromZero_eq_algebraMap, IsLocalization.Away.lift_eq]
      change Polynomial.eval₂ φ0 invX0 (Polynomial.C (MvPolynomial.C c)) = ι (MvPolynomial.C c)
      rw [Polynomial.eval₂_C]
      simp [φ0]
    · intro i
      fin_cases i
      · rw [RingHom.comp_apply, awayBuHom, MvPolynomial.eval₂Hom_X']
        change IsLocalization.Away.lift (uB k) hu
          ((HomogeneousLocalization.fromZeroRingHom (Bhom k) _
            ((eB0 k).symm (MvPolynomial.X 0))).val) =
          ι (MvPolynomial.X 0)
        rw [val_fromZero_eq_algebraMap, IsLocalization.Away.lift_eq]
        change Polynomial.eval₂ φ0 invX0 (Polynomial.C (MvPolynomial.X 0)) = ι (MvPolynomial.X 0)
        rw [Polynomial.eval₂_C]
        simp [φ0]
      · rw [RingHom.comp_apply, awayBuHom, MvPolynomial.eval₂Hom_X']
        let suB : Submonoid.powers (uB k) :=
          ⟨(uB k) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩
        change IsLocalization.Away.lift (uB k) hu
          (Localization.mk (vB k) suB) = ι (MvPolynomial.X 1)
        rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
        simp only [suB, pow_one, hu1, one_mul]
        change Polynomial.eval₂ φ0 invX0 (Polynomial.monomial 1 (MvPolynomial.X 1)) =
          ι (MvPolynomial.X 1)
        rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X]
        have hφ1 : φ0 (MvPolynomial.X 1) = ι (MvPolynomial.X 0) * ι (MvPolynomial.X 1) := by
          simp [φ0, map_mul]
        rw [hφ1, mul_comm (ι (MvPolynomial.X 0)), mul_assoc, hmulX0, mul_one]
  have hinj : Function.Injective ι :=
    IsLocalization.injective (Localization.Away (MvPolynomial.X 0 : R2 k))
      (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (0 : Fin 2))))
  exact Function.Injective.of_comp (f := ev) (by rwa [← RingHom.coe_comp, hcomp])

lemma awayBuHom_fromZero (r : R2 k) :
    HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers (uB k)) ((eB0 k).symm r) =
      awayBuHom k (MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] r) := by
  have h : (HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers (uB k))).comp
        (eB0 k).symm.toRingHom =
      (awayBuHom k).comp
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [awayBuHom]
    · intro i
      fin_cases i
      · simp [awayBuHom]
      · change HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers (uB k))
            ((eB0 k).symm (MvPolynomial.X 1)) =
          awayBuHom k (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]
            (MvPolynomial.X 1))
        rw [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul]
        rw [awayBuHom, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul]
        simp only [val_fromZero, HomogeneousLocalization.Away.val_mk, pow_one]
        rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        apply Subtype.ext
        simp only [Submonoid.coe_one, Subalgebra.coe_mul, one_mul,
          eB0_symm_val, uB_val, vB_val, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
        ring
  exact RingHom.congr_fun h r

lemma awayBuHom_surjective : Function.Surjective (awayBuHom k) := by
  intro z
  obtain ⟨n, f, hf, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (Bhom k) (uB_mem k) z
  rw [smul_eq_mul, mul_one] at hf
  have hfm : f.1 = Polynomial.monomial n (f.1.coeff n) := eq_monomial_of_mem_Bhom k hf
  have hcoeff : f.1.coeff n ∈ (I0 k) ^ n := (mem_reesAlgebra_iff (I0 k) f.1).mp f.2 n
  have hgen : ∀ (m : ℕ) (r : R2 k) (hr : r ∈ (I0 k) ^ m),
      HomogeneousLocalization.Away.mk (Bhom k) (uB_mem k) m
        ⟨Polynomial.monomial m r, reesAlgebra.monomial_mem.mpr hr⟩
        (by simpa using monomial_mem_Bhom k m r hr) ∈ Set.range (awayBuHom k) := by
    intro m
    induction m with
    | zero =>
      intro r hr
      refine ⟨MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] r, ?_⟩
      rw [← awayBuHom_fromZero]
      apply HomogeneousLocalization.val_injective
      change Localization.mk ((eB0 k).symm r).1 1 =
        Localization.mk ⟨Polynomial.monomial 0 r, _⟩ ⟨(uB k) ^ 0, _⟩
      simp only [pow_zero]
      congr 1
    | succ m ih =>
      intro r hr
      have hr' : r ∈ (I0 k) ^ m * I0 k := by rwa [← pow_succ]
      have hC : ∃ hr0 : r ∈ (I0 k) ^ (m + 1),
          HomogeneousLocalization.Away.mk (Bhom k) (uB_mem k) (m + 1)
            ⟨Polynomial.monomial (m + 1) r, reesAlgebra.monomial_mem.mpr hr0⟩
            (by simpa using monomial_mem_Bhom k (m + 1) r hr0) ∈ Set.range (awayBuHom k) := by
        refine Submodule.mul_induction_on
          (C := fun x => ∃ hx : x ∈ (I0 k) ^ (m + 1),
            HomogeneousLocalization.Away.mk (Bhom k) (uB_mem k) (m + 1)
              ⟨Polynomial.monomial (m + 1) x, reesAlgebra.monomial_mem.mpr hx⟩
              (by simpa using monomial_mem_Bhom k (m + 1) x hx) ∈ Set.range (awayBuHom k))
          hr' ?_ ?_
        · intro a ha b hb
          have hmul : a * b ∈ (I0 k) ^ (m + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb
          refine ⟨hmul, ?_⟩
          rcases Ideal.mem_span_pair.mp hb with ⟨c, d, rfl⟩
          rcases ih a ha with ⟨pa, hpa⟩
          let pc : R2 k :=
            MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] c
          let pd : R2 k :=
            MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] d
          refine ⟨pa * (pc + pd * MvPolynomial.X 1), ?_⟩
          rw [map_mul, map_add, map_mul, hpa, ← awayBuHom_fromZero k c, ← awayBuHom_fromZero k d]
          apply HomogeneousLocalization.val_injective
          simp only [awayBuHom, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero,
            HomogeneousLocalization.val_mul, HomogeneousLocalization.val_add,
            val_fromZero, HomogeneousLocalization.Away.val_mk, pow_one]
          rw [Localization.mk_mul, one_mul, Localization.add_mk, Localization.mk_mul,
            Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          apply Subtype.ext
          simp only [Submonoid.coe_mul, Submonoid.coe_one, Subalgebra.coe_mul, Subalgebra.coe_add,
            Subalgebra.coe_pow, one_mul, eB0_symm_val, uB_val, vB_val,
            ← Polynomial.C_mul_X_pow_eq_monomial, map_add, map_mul, pow_succ]
          ring
        · rintro x y ⟨hx, px, hpx⟩ ⟨hy, py, hpy⟩
          refine ⟨(I0 k ^ (m + 1)).add_mem hx hy, px + py, ?_⟩
          rw [map_add, hpx, hpy]
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_add]
          simp only [HomogeneousLocalization.Away.val_mk]
          rw [Localization.add_mk_self]
          congr 1
          apply Subtype.ext
          exact (map_add (Polynomial.monomial (m + 1)) x y).symm
      exact hC.2
  rcases hgen n (f.1.coeff n) hcoeff with ⟨p, hp⟩
  refine ⟨p, hp.trans ?_⟩
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk]
  congr 1
  exact Subtype.ext hfm.symm

/-- Affine chart equivalence `k[x, t] ≃+* Away (Bhom k) (uB k)` for `D_+(uB) ⊆ Bl₀ 𝔸²_k`. -/
noncomputable def awayBuEquiv : R2 k ≃+* HomogeneousLocalization.Away (Bhom k) (uB k) :=
  RingEquiv.ofBijective (awayBuHom k) ⟨awayBuHom_injective k, awayBuHom_surjective k⟩

lemma awayBvHom_injective : Function.Injective (awayBvHom k) := by
  let ι : R2 k →+* Localization.Away (MvPolynomial.X 1 : R2 k) :=
    algebraMap (R2 k) (Localization.Away (MvPolynomial.X 1 : R2 k))
  let sX1 : Submonoid.powers (MvPolynomial.X 1 : R2 k) :=
    ⟨MvPolynomial.X 1, Submonoid.mem_powers _⟩
  let invX1 : Localization.Away (MvPolynomial.X 1 : R2 k) :=
    Localization.mk (1 : R2 k) sX1
  have hmulX1 : ι (MvPolynomial.X 1) * invX1 = 1 := by
    change Localization.mk (MvPolynomial.X 1) 1 * Localization.mk 1 sX1 = 1
    rw [Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self sX1
  let φ0 : R2 k →+* Localization.Away (MvPolynomial.X 1 : R2 k) :=
    MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C)
      ![ι (MvPolynomial.X 0 * MvPolynomial.X 1), ι (MvPolynomial.X 1)]
  let φ : Polynomial (R2 k) →+* Localization.Away (MvPolynomial.X 1 : R2 k) :=
    Polynomial.eval₂RingHom φ0 invX1
  let φR : Rees k →+* Localization.Away (MvPolynomial.X 1 : R2 k) :=
    φ.comp (Subalgebra.val (reesAlgebra (I0 k))).toRingHom
  have hv1 : φR (vB k) = 1 := by
    change Polynomial.eval₂ φ0 invX1 (Polynomial.monomial 1 (MvPolynomial.X 1)) = 1
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    have hφ1 : φ0 (MvPolynomial.X 1) = ι (MvPolynomial.X 1) := by simp [φ0]
    rw [hφ1, hmulX1]
  have hv : IsUnit (φR (vB k)) := by rw [hv1]; exact isUnit_one
  let ev : HomogeneousLocalization.Away (Bhom k) (vB k) →+*
      Localization.Away (MvPolynomial.X 1 : R2 k) :=
    (IsLocalization.Away.lift (vB k) hv).comp
      (algebraMap (HomogeneousLocalization.Away (Bhom k) (vB k))
        (Localization.Away (vB k)))
  have hcomp : ev.comp (awayBvHom k) = ι := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, awayBvHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        RingHom.comp_apply]
      change IsLocalization.Away.lift (vB k) hv
        ((HomogeneousLocalization.fromZeroRingHom (Bhom k) _
          ((eB0 k).symm (MvPolynomial.C c))).val) =
        ι (MvPolynomial.C c)
      rw [val_fromZero_eq_algebraMap, IsLocalization.Away.lift_eq]
      change Polynomial.eval₂ φ0 invX1 (Polynomial.C (MvPolynomial.C c)) = ι (MvPolynomial.C c)
      rw [Polynomial.eval₂_C]
      simp [φ0]
    · intro i
      fin_cases i
      · rw [RingHom.comp_apply, awayBvHom, MvPolynomial.eval₂Hom_X']
        let svB : Submonoid.powers (vB k) :=
          ⟨(vB k) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩
        change IsLocalization.Away.lift (vB k) hv
          (Localization.mk (uB k) svB) = ι (MvPolynomial.X 0)
        rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
        simp only [svB, pow_one, hv1, one_mul]
        change Polynomial.eval₂ φ0 invX1 (Polynomial.monomial 1 (MvPolynomial.X 0)) =
          ι (MvPolynomial.X 0)
        rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X]
        have hφ0 : φ0 (MvPolynomial.X 0) = ι (MvPolynomial.X 0) * ι (MvPolynomial.X 1) := by
          simp [φ0, map_mul]
        rw [hφ0, mul_assoc, hmulX1, mul_one]
      · rw [RingHom.comp_apply, awayBvHom, MvPolynomial.eval₂Hom_X']
        change IsLocalization.Away.lift (vB k) hv
          ((HomogeneousLocalization.fromZeroRingHom (Bhom k) _
            ((eB0 k).symm (MvPolynomial.X 1))).val) =
          ι (MvPolynomial.X 1)
        rw [val_fromZero_eq_algebraMap, IsLocalization.Away.lift_eq]
        change Polynomial.eval₂ φ0 invX1 (Polynomial.C (MvPolynomial.X 1)) = ι (MvPolynomial.X 1)
        rw [Polynomial.eval₂_C]
        simp [φ0]
  have hinj : Function.Injective ι :=
    IsLocalization.injective (Localization.Away (MvPolynomial.X 1 : R2 k))
      (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (1 : Fin 2))))
  exact Function.Injective.of_comp (f := ev) (by rwa [← RingHom.coe_comp, hcomp])

lemma awayBvHom_fromZero (r : R2 k) :
    HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers (vB k)) ((eB0 k).symm r) =
      awayBvHom k (MvPolynomial.aeval
        ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] r) := by
  have h : (HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers (vB k))).comp
        (eB0 k).symm.toRingHom =
      (awayBvHom k).comp
        (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [awayBvHom]
    · intro i
      fin_cases i
      · change HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers (vB k))
            ((eB0 k).symm (MvPolynomial.X 0)) =
          awayBvHom k (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
            (MvPolynomial.X 0))
        rw [MvPolynomial.aeval_X, Matrix.cons_val_zero, map_mul]
        rw [awayBvHom, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul]
        simp only [val_fromZero, HomogeneousLocalization.Away.val_mk, pow_one]
        rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        apply Subtype.ext
        simp only [Submonoid.coe_one, Subalgebra.coe_mul, one_mul,
          eB0_symm_val, uB_val, vB_val, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
        ring
      · simp [awayBvHom]
  exact RingHom.congr_fun h r

lemma awayBvHom_surjective : Function.Surjective (awayBvHom k) := by
  intro z
  obtain ⟨n, f, hf, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (Bhom k) (vB_mem k) z
  rw [smul_eq_mul, mul_one] at hf
  have hfm : f.1 = Polynomial.monomial n (f.1.coeff n) := eq_monomial_of_mem_Bhom k hf
  have hcoeff : f.1.coeff n ∈ (I0 k) ^ n := (mem_reesAlgebra_iff (I0 k) f.1).mp f.2 n
  have hgen : ∀ (m : ℕ) (r : R2 k) (hr : r ∈ (I0 k) ^ m),
      HomogeneousLocalization.Away.mk (Bhom k) (vB_mem k) m
        ⟨Polynomial.monomial m r, reesAlgebra.monomial_mem.mpr hr⟩
        (by simpa using monomial_mem_Bhom k m r hr) ∈ Set.range (awayBvHom k) := by
    intro m
    induction m with
    | zero =>
      intro r hr
      refine ⟨MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] r, ?_⟩
      rw [← awayBvHom_fromZero]
      apply HomogeneousLocalization.val_injective
      change Localization.mk ((eB0 k).symm r).1 1 =
        Localization.mk ⟨Polynomial.monomial 0 r, _⟩ ⟨(vB k) ^ 0, _⟩
      simp only [pow_zero]
      congr 1
    | succ m ih =>
      intro r hr
      have hr' : r ∈ (I0 k) ^ m * I0 k := by rwa [← pow_succ]
      have hC : ∃ hr0 : r ∈ (I0 k) ^ (m + 1),
          HomogeneousLocalization.Away.mk (Bhom k) (vB_mem k) (m + 1)
            ⟨Polynomial.monomial (m + 1) r, reesAlgebra.monomial_mem.mpr hr0⟩
            (by simpa using monomial_mem_Bhom k (m + 1) r hr0) ∈ Set.range (awayBvHom k) := by
        refine Submodule.mul_induction_on
          (C := fun x => ∃ hx : x ∈ (I0 k) ^ (m + 1),
            HomogeneousLocalization.Away.mk (Bhom k) (vB_mem k) (m + 1)
              ⟨Polynomial.monomial (m + 1) x, reesAlgebra.monomial_mem.mpr hx⟩
              (by simpa using monomial_mem_Bhom k (m + 1) x hx) ∈ Set.range (awayBvHom k))
          hr' ?_ ?_
        · intro a ha b hb
          have hmul : a * b ∈ (I0 k) ^ (m + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb
          refine ⟨hmul, ?_⟩
          rcases Ideal.mem_span_pair.mp hb with ⟨c, d, rfl⟩
          rcases ih a ha with ⟨pa, hpa⟩
          let pc : R2 k :=
            MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] c
          let pd : R2 k :=
            MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] d
          refine ⟨pa * (pc * MvPolynomial.X 0 + pd), ?_⟩
          rw [map_mul, map_add, map_mul, hpa, ← awayBvHom_fromZero k c, ← awayBvHom_fromZero k d]
          apply HomogeneousLocalization.val_injective
          simp only [awayBvHom, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
            HomogeneousLocalization.val_mul, HomogeneousLocalization.val_add,
            val_fromZero, HomogeneousLocalization.Away.val_mk, pow_one]
          rw [Localization.mk_mul, one_mul, Localization.add_mk, Localization.mk_mul,
            Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          apply Subtype.ext
          simp only [Submonoid.coe_mul, Submonoid.coe_one, Subalgebra.coe_mul, Subalgebra.coe_add,
            Subalgebra.coe_pow, one_mul, mul_one, eB0_symm_val, uB_val, vB_val,
            ← Polynomial.C_mul_X_pow_eq_monomial, map_add, map_mul, pow_succ]
          ring
        · rintro x y ⟨hx, px, hpx⟩ ⟨hy, py, hpy⟩
          refine ⟨(I0 k ^ (m + 1)).add_mem hx hy, px + py, ?_⟩
          rw [map_add, hpx, hpy]
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_add]
          simp only [HomogeneousLocalization.Away.val_mk]
          rw [Localization.add_mk_self]
          congr 1
          apply Subtype.ext
          exact (map_add (Polynomial.monomial (m + 1)) x y).symm
      exact hC.2
  rcases hgen n (f.1.coeff n) hcoeff with ⟨p, hp⟩
  refine ⟨p, hp.trans ?_⟩
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk]
  congr 1
  exact Subtype.ext hfm.symm

/-- Affine chart equivalence `k[s, y] ≃+* Away (Bhom k) (vB k)` for `D_+(vB) ⊆ Bl₀ 𝔸²_k`. -/
noncomputable def awayBvEquiv : R2 k ≃+* HomogeneousLocalization.Away (Bhom k) (vB k) :=
  RingEquiv.ofBijective (awayBvHom k) ⟨awayBvHom_injective k, awayBvHom_surjective k⟩

/-! ### Irrelevant ideal spans, affine covers, and `SmScheme` instances -/

/-- Transport `Away 𝒜 f ≃+* Away 𝒜 g` along an equality `f = g`. -/
def awayEquivOfEq {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} (h : f = g) :
    HomogeneousLocalization.Away 𝒜 f ≃+* HomogeneousLocalization.Away 𝒜 g :=
  h ▸ RingEquiv.refl _

lemma awayι_eq_of_eq {A : Type} [CommRing A] {σ : Type} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {m : ℕ} {f g : A} (hf : f ∈ 𝒜 m) (hm : 0 < m) (h : f = g) :
    Spec.map (CommRingCat.ofHom (awayEquivOfEq 𝒜 h).toRingHom) ≫ Proj.awayι 𝒜 f hf hm =
      Proj.awayι 𝒜 g (h ▸ hf) hm := by
  subst h
  simp [awayEquivOfEq]

lemma irrelevant_Ahom_le :
    (HomogeneousIdeal.irrelevant (Ahom k)).toIdeal ≤
      Ideal.span (Set.range ![(MvPolynomial.X 0 : R2 k), MvPolynomial.X 1]) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi p hp
  rw [MvPolynomial.as_sum p]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hdeg : d 0 + d 1 = i := by
    have h0 := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Fin.sum_univ_two] using h0
  have hmon : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    ring
  rw [hmon]
  by_cases h0 : d 0 = 0
  · have h1 : 0 < d 1 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
    rw [hm, pow_succ, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmem : (MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ d 1) *
        (MvPolynomial.X 0 : R2 k) ∈
        Ideal.span (Set.range ![(MvPolynomial.X 0 : R2 k), MvPolynomial.X 1]) :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    convert hmem using 1
    rw [hm, pow_succ]
    ring

lemma irrelevant_Bhom_le :
    (HomogeneousIdeal.irrelevant (Bhom k)).toIdeal ≤
      Ideal.span (Set.range ![uB k, vB k]) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi f hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have hfm : f.1 = Polynomial.monomial (m + 1) (f.1.coeff (m + 1)) :=
    eq_monomial_of_mem_Bhom k hf
  have hcoeff : f.1.coeff (m + 1) ∈ (I0 k) ^ (m + 1) :=
    (mem_reesAlgebra_iff (I0 k) f.1).mp f.2 (m + 1)
  have hr' : f.1.coeff (m + 1) ∈ (I0 k) ^ m * I0 k := by rwa [← pow_succ]
  have hC : ∃ hr0 : f.1.coeff (m + 1) ∈ (I0 k) ^ (m + 1),
      (⟨Polynomial.monomial (m + 1) (f.1.coeff (m + 1)),
        reesAlgebra.monomial_mem.mpr hr0⟩ : Rees k) ∈
        Ideal.span (Set.range ![uB k, vB k]) := by
    refine Submodule.mul_induction_on
      (C := fun x => ∃ hx : x ∈ (I0 k) ^ (m + 1),
        (⟨Polynomial.monomial (m + 1) x, reesAlgebra.monomial_mem.mpr hx⟩ : Rees k) ∈
          Ideal.span (Set.range ![uB k, vB k]))
      hr' ?_ ?_
    · intro a ha b hb
      have hmul : a * b ∈ (I0 k) ^ (m + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb
      refine ⟨hmul, ?_⟩
      rcases Ideal.mem_span_pair.mp hb with ⟨c, d, rfl⟩
      let ga : Rees k := ⟨Polynomial.monomial m a, reesAlgebra.monomial_mem.mpr ha⟩
      let gc : Rees k := ((eB0 k).symm c).1
      let gd : Rees k := ((eB0 k).symm d).1
      have heq : (⟨Polynomial.monomial (m + 1) (a * (c * MvPolynomial.X 0 + d * MvPolynomial.X 1)),
          reesAlgebra.monomial_mem.mpr hmul⟩ : Rees k) =
          (ga * gc) * uB k + (ga * gd) * vB k := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, ga, gc, gd, eB0_symm_val, uB_val, vB_val,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_add, map_mul, pow_succ]
        ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    · rintro x y ⟨hx, hmx⟩ ⟨hy, hmy⟩
      refine ⟨(I0 k ^ (m + 1)).add_mem hx hy, ?_⟩
      have heq : (⟨Polynomial.monomial (m + 1) (x + y),
          reesAlgebra.monomial_mem.mpr ((I0 k ^ (m + 1)).add_mem hx hy)⟩ : Rees k) =
          ⟨Polynomial.monomial (m + 1) x, reesAlgebra.monomial_mem.mpr hx⟩ +
          ⟨Polynomial.monomial (m + 1) y, reesAlgebra.monomial_mem.mpr hy⟩ := by
        apply Subtype.ext; exact map_add (Polynomial.monomial (m + 1)) x y
      rw [heq]
      exact Ideal.add_mem _ hmx hmy
  have hf_eq : f = ⟨Polynomial.monomial (m + 1) (f.1.coeff (m + 1)),
      reesAlgebra.monomial_mem.mpr hC.1⟩ := Subtype.ext hfm
  rw [hf_eq]
  exact hC.2

/-- Two-chart affine open cover of `ℙ¹_k = Proj (Ahom k)` by `D_+(X 0)` and `D_+(X 1)`. -/
noncomputable def P1Cover : (Proj (Ahom k)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (Ahom k)
    ![(MvPolynomial.X 0 : R2 k), MvPolynomial.X 1] (m := fun _ => 1)
    (fun i => by fin_cases i; exact uA_mem k; exact vA_mem k)
    (fun _ => zero_lt_one)
    (irrelevant_Ahom_le k)

/-- Two-chart affine open cover of `Bl₀ 𝔸²_k = Proj (Bhom k)` by `D_+(uB)` and `D_+(vB)`. -/
noncomputable def Bl0Cover : (Proj (Bhom k)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (Bhom k)
    ![uB k, vB k] (m := fun _ => 1)
    (fun i => by fin_cases i; exact uB_mem k; exact vB_mem k)
    (fun _ => zero_lt_one)
    (irrelevant_Bhom_le k)

/-- Helper: smoothness of `Spec.map f` when `f` is isomorphic to `algebraMap R T` for a
formally smooth, finitely presented `R`-algebra `T`. -/
lemma smooth_specMap_of_equiv {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (e : T ≃+* S) [Algebra R T]
    (hcomp : e.toRingHom.comp (algebraMap R T) = f)
    [Algebra.FormallySmooth R T] [Algebra.FinitePresentation R T] :
    Smooth (Spec.map (CommRingCat.ofHom f)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change f.Smooth
  rw [← hcomp]
  exact RingHom.Smooth.comp
    (RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩)
    (RingHom.Smooth.of_bijective e.bijective)

/-- Helper: a scheme covered by two integral open subschemes with nonempty intersection is
integral. -/
lemma isIntegral_of_two_integral_opens {X U₀ U₁ : Scheme.{0}}
    (f₀ : U₀ ⟶ X) (f₁ : U₁ ⟶ X) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    [IsIntegral U₀] [IsIntegral U₁]
    (hcov : ∀ x : X, x ∈ Set.range f₀ ∨ x ∈ Set.range f₁)
    (hinter : (Set.range f₀ ∩ Set.range f₁).Nonempty) : IsIntegral X := by
  let 𝒰 : X.OpenCover :=
    { I₀ := Fin 2
      X := fun i => match i with | 0 => U₀ | 1 => U₁
      f := fun i => match i with | 0 => f₀ | 1 => f₁
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun i => by fin_cases i <;> dsimp <;> infer_instance⟩
        rcases hcov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact ⟨0, y, rfl⟩
        · exact ⟨1, y, rfl⟩ }
  have hred : IsReduced X := by
    have : ∀ i : 𝒰.I₀, IsReduced (𝒰.X i) := fun i => by
      fin_cases i <;> dsimp [𝒰] <;> infer_instance
    exact IsReduced.of_openCover (X := X) 𝒰
  have hne : Nonempty X := ⟨f₀ (Classical.arbitrary U₀)⟩
  have hirr0 : IsIrreducible (Set.range f₀) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ U₀).image f₀ (Scheme.Hom.continuous f₀).continuousOn
  have hirr1 : IsIrreducible (Set.range f₁) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ U₁).image f₁ (Scheme.Hom.continuous f₁).continuousOn
  have hopen0 : IsOpen (Set.range f₀) := f₀.isOpenEmbedding.isOpen_range
  have hopen1 : IsOpen (Set.range f₁) := f₁.isOpenEmbedding.isOpen_range
  have hirr : IrreducibleSpace X :=
    { toNonempty := hne
      isPreirreducible_univ := by
        intro V W hV hW ⟨x, _, hxV⟩ ⟨y, _, hyW⟩
        have hmeet0 : ∀ S : Set X, IsOpen S → S.Nonempty → (Set.range f₀ ∩ S).Nonempty := by
          intro S hS ⟨z, hzS⟩
          rcases hcov z with hz0 | hz1
          · exact ⟨z, hz0, hzS⟩
          · have hmeet1 : (Set.range f₁ ∩ (Set.range f₀ ∩ S)).Nonempty := by
              have hS1 : (Set.range f₁ ∩ S).Nonempty := ⟨z, hz1, hzS⟩
              have h01 : (Set.range f₁ ∩ Set.range f₀).Nonempty := by
                rcases hinter with ⟨w, hw0, hw1⟩; exact ⟨w, hw1, hw0⟩
              have := hirr1.isPreirreducible (Set.range f₀) S hopen0 hS h01 hS1
              simpa [Set.inter_assoc] using this
            rcases hmeet1 with ⟨w, _, hw0, hwS⟩
            exact ⟨w, hw0, hwS⟩
        have hV0 := hmeet0 V hV ⟨x, hxV⟩
        have hW0 := hmeet0 W hW ⟨y, hyW⟩
        rcases hirr0.isPreirreducible V W hV hW hV0 hW0 with ⟨w, _, hwV, hwW⟩
        exact ⟨w, trivial, hwV, hwW⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- `𝔸²_k = Spec k[x, y]` as a smooth separated `k`-scheme. -/
noncomputable def A2Sm : SmScheme k where
  scheme := Spec (CommRingCat.of (R2 k))
  struct := Spec.map (CommRingCat.ofHom MvPolynomial.C)
  smooth := smooth_specMap_of_equiv (T := R2 k) MvPolynomial.C (RingEquiv.refl (R2 k)) rfl
  separated := inferInstance

instance : IsIntegral (A2Sm k).scheme := by
  dsimp [A2Sm]; infer_instance

/-- `Z = Spec k` (the origin) as a smooth separated `k`-scheme. -/
noncomputable def ZSm : SmScheme k where
  scheme := Spec (CommRingCat.of k)
  struct := 𝟙 (Spec (CommRingCat.of k))
  smooth := inferInstance
  separated := inferInstance

instance : IsIntegral (ZSm k).scheme := by
  dsimp [ZSm]; infer_instance

/-- The punctured plane open `U = D(x) ∪ D(y) ⊆ 𝔸²_k`. -/
noncomputable def UOpens : (A2Sm k).scheme.Opens :=
  PrimeSpectrum.basicOpen (MvPolynomial.X 0 : R2 k) ⊔
    PrimeSpectrum.basicOpen (MvPolynomial.X 1 : R2 k)

instance : CompactSpace (UOpens k).toScheme := by
  have hcomp : IsCompact
      ((PrimeSpectrum.basicOpen (MvPolynomial.X 0 : R2 k) : Set (PrimeSpectrum (R2 k))) ∪
        (PrimeSpectrum.basicOpen (MvPolynomial.X 1 : R2 k) : Set (PrimeSpectrum (R2 k)))) :=
    (PrimeSpectrum.isCompact_basicOpen (MvPolynomial.X 0 : R2 k)).union
      (PrimeSpectrum.isCompact_basicOpen (MvPolynomial.X 1 : R2 k))
  exact isCompact_iff_compactSpace.mp hcomp

/-- `U = 𝔸²_k \ {0}` as a smooth separated `k`-scheme. -/
noncomputable def USm : SmScheme k where
  scheme := (UOpens k).toScheme
  struct := (UOpens k).ι ≫ (A2Sm k).struct
  smooth := inferInstance
  separated := inferInstance
  qc := ⟨fun V _ _ => by
    by_cases hV : V.Nonempty
    · have huniv : V = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        rcases hV with ⟨y, hy⟩
        have hxy : x = y := PrimeSpectrum.ext
          ((@Ideal.eq_bot_of_prime k _ x.asIdeal x.isPrime).trans
            (@Ideal.eq_bot_of_prime k _ y.asIdeal y.isPrime).symm)
        exact hxy.symm ▸ hy
      rw [huniv, Set.preimage_univ]
      exact isCompact_univ
    · rw [Set.not_nonempty_iff_eq_empty.mp hV, Set.preimage_empty]
      exact isCompact_empty⟩

instance : Nonempty (USm k).scheme := by
  change Nonempty (UOpens k).toScheme
  refine ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩⟩
  change (MvPolynomial.X 0 : R2 k) ∉ (⊥ : Ideal (R2 k)) ∨
    (MvPolynomial.X 1 : R2 k) ∉ (⊥ : Ideal (R2 k))
  left
  simp [MvPolynomial.X_ne_zero]

instance : IsIntegral (USm k).scheme := by
  have : Nonempty (UOpens k).toScheme := inferInstanceAs (Nonempty (USm k).scheme)
  change IsIntegral (UOpens k).toScheme
  exact isIntegral_of_isOpenImmersion (UOpens k).ι

/-- `ℙ¹_k = Proj (Ahom k)` as a smooth separated `k`-scheme. -/
noncomputable def P1Struct : Proj (Ahom k) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (Ahom k) ≫ Spec.map (eA0 k).toCommRingCatIso.inv

instance : IsProper (P1Struct k) := by
  dsimp [P1Struct]
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)
    (Proj.toSpecZero (Ahom k)) (Spec.map (eA0 k).toCommRingCatIso.inv)).mpr inferInstance

lemma smooth_P1Struct : Smooth (P1Struct k) := by
  have : ∀ i, IsAffine ((P1Cover k).openCover.X i) := fun _ =>
    inferInstanceAs (IsAffine (Spec _))
  refine (HasRingHomProperty.iff_of_source_openCover (P := @Smooth)
    (P1Cover k).openCover).mpr fun i => (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp ?_
  change Fin 2 at i
  fin_cases i
  · change Smooth (Proj.awayι (Ahom k) (MvPolynomial.X 0) (uA_mem k) zero_lt_one ≫ P1Struct k)
    rw [P1Struct, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    refine smooth_specMap_of_equiv (T := MvPolynomial Unit k) _
      ((MvPolynomial.uniqueAlgEquiv k Unit).toRingEquiv.trans (awayA0Equiv k)) ?_
    apply RingHom.ext
    intro c
    change awayA0Hom k ((MvPolynomial.uniqueAlgEquiv k Unit) (MvPolynomial.C c)) =
      HomogeneousLocalization.fromZeroRingHom (Ahom k) _ ((eA0 k).symm c)
    have hc : (MvPolynomial.uniqueAlgEquiv k Unit) (MvPolynomial.C c) = Polynomial.C c := by
      simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using
        (MvPolynomial.uniqueAlgEquiv k Unit).commutes c
    rw [hc, awayA0Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  · change Smooth (Proj.awayι (Ahom k) (MvPolynomial.X 1) (vA_mem k) zero_lt_one ≫ P1Struct k)
    rw [P1Struct, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    refine smooth_specMap_of_equiv (T := MvPolynomial Unit k) _
      ((MvPolynomial.uniqueAlgEquiv k Unit).toRingEquiv.trans (awayA1Equiv k)) ?_
    apply RingHom.ext
    intro c
    change awayA1Hom k ((MvPolynomial.uniqueAlgEquiv k Unit) (MvPolynomial.C c)) =
      HomogeneousLocalization.fromZeroRingHom (Ahom k) _ ((eA0 k).symm c)
    have hc : (MvPolynomial.uniqueAlgEquiv k Unit) (MvPolynomial.C c) = Polynomial.C c := by
      simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using
        (MvPolynomial.uniqueAlgEquiv k Unit).commutes c
    rw [hc, awayA1Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl

noncomputable def P1Sm : SmScheme k where
  scheme := Proj (Ahom k)
  struct := P1Struct k
  smooth := smooth_P1Struct k
  separated := inferInstance

instance : IsIntegral (P1Sm k).scheme := by
  change IsIntegral (Proj (Ahom k))
  have : IsDomain (HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 0)) :=
    (awayA0Equiv k).symm.toMulEquiv.isDomain (Polynomial k)
  have : IsDomain (HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 1)) :=
    (awayA1Equiv k).symm.toMulEquiv.isDomain (Polynomial k)
  let f₀ := Proj.awayι (Ahom k) (MvPolynomial.X 0) (uA_mem k) zero_lt_one
  let f₁ := Proj.awayι (Ahom k) (MvPolynomial.X 1) (vA_mem k) zero_lt_one
  refine isIntegral_of_two_integral_opens
    (Proj.awayι (Ahom k) (MvPolynomial.X 0) (uA_mem k) zero_lt_one)
    (Proj.awayι (Ahom k) (MvPolynomial.X 1) (vA_mem k) zero_lt_one) ?_ ?_
  · intro x
    have hc := (P1Cover k).covers x
    rcases hc with ⟨y, hy⟩
    revert y hy
    refine (fun (hi : Fin 2) (y : Spec ((P1Cover k).X hi))
        (hy : (P1Cover k).f hi y = x) => ?_) ((P1Cover k).idx x)
    fin_cases hi
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨y, hy⟩
  · let p₀ : PrimeSpectrum (HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 0)) :=
      ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨f₀ p₀, ⟨p₀, rfl⟩, ?_⟩
    change f₀ p₀ ∈ (f₁.opensRange : Set (Proj (Ahom k)))
    rw [Proj.opensRange_awayι]
    change p₀ ∈ f₀ ⁻¹ᵁ Proj.basicOpen (Ahom k) (MvPolynomial.X 1)
    rw [Proj.awayι_preimage_basicOpen (Ahom k) (uA_mem k) zero_lt_one (vA_mem k) zero_lt_one]
    change HomogeneousLocalization.Away.isLocalizationElem (uA_mem k) (vA_mem k) ∉
      (⊥ : Ideal (HomogeneousLocalization.Away (Ahom k) (MvPolynomial.X 0)))
    rw [Ideal.mem_bot]
    intro h0
    have hX : awayA0Inv k
        (HomogeneousLocalization.Away.isLocalizationElem (uA_mem k) (vA_mem k)) = Polynomial.X := by
      have : HomogeneousLocalization.Away.isLocalizationElem (uA_mem k) (vA_mem k) =
          awayA0Hom k Polynomial.X := by
        rw [awayA0Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.Away.isLocalizationElem]
      rw [this, awayA0_left_inv]
    rw [h0, map_zero] at hX
    exact Polynomial.X_ne_zero hX.symm

/-- The blowup morphism `p : Bl₀ 𝔸²_k ⟶ 𝔸²_k`. -/
noncomputable def pBl : Proj (Bhom k) ⟶ (A2Sm k).scheme :=
  Proj.toSpecZero (Bhom k) ≫ Spec.map (eB0 k).toCommRingCatIso.inv

instance : IsProper (pBl k) := by
  have hf : IsProper (Proj.toSpecZero (Bhom k)) := inferInstance
  let e : Spec (CommRingCat.of (R2 k)) ≅ Spec (CommRingCat.of (Bhom k 0)) :=
    Scheme.Spec.mapIso (eB0 k).toCommRingCatIso.op
  change IsProper (Proj.toSpecZero (Bhom k) ≫ e.inv)
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)
    (Proj.toSpecZero (Bhom k)) e.inv).mpr hf

noncomputable def Bl0Struct : Proj (Bhom k) ⟶ Spec (CommRingCat.of k) :=
  pBl k ≫ (A2Sm k).struct

lemma smooth_Bl0Struct_chart0 :
    Smooth (Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one ≫ Bl0Struct k) := by
  dsimp only [Bl0Struct, pBl, A2Sm]
  rw [← Category.assoc, Proj.awayι_toSpecZero_assoc, Category.assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  refine smooth_specMap_of_equiv (T := R2 k) _ (awayBuEquiv k) ?_
  apply RingHom.ext
  intro c
  change awayBuHom k (MvPolynomial.C c) =
    HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm (MvPolynomial.C c))
  simp [awayBuHom]

lemma smooth_Bl0Struct_chart1 :
    Smooth (Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one ≫ Bl0Struct k) := by
  dsimp only [Bl0Struct, pBl, A2Sm]
  rw [← Category.assoc, Proj.awayι_toSpecZero_assoc, Category.assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  refine smooth_specMap_of_equiv (T := R2 k) _ (awayBvEquiv k) ?_
  apply RingHom.ext
  intro c
  change awayBvHom k (MvPolynomial.C c) =
    HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm (MvPolynomial.C c))
  simp [awayBvHom]

lemma smooth_Bl0Struct : Smooth (Bl0Struct k) := by
  have : ∀ i, IsAffine ((Bl0Cover k).openCover.X i) := fun _ =>
    inferInstanceAs (IsAffine (Spec _))
  refine (HasRingHomProperty.iff_of_source_openCover (P := @Smooth)
    (Bl0Cover k).openCover).mpr fun i => (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp ?_
  change Fin 2 at i
  fin_cases i
  · exact smooth_Bl0Struct_chart0 k
  · exact smooth_Bl0Struct_chart1 k

noncomputable def Bl0Sm : SmScheme k where
  scheme := Proj (Bhom k)
  struct := Bl0Struct k
  smooth := smooth_Bl0Struct k
  separated := inferInstance
  qc := by dsimp [Bl0Struct]; infer_instance

instance : IsIntegral (Bl0Sm k).scheme := by
  change IsIntegral (Proj (Bhom k))
  have : IsDomain (HomogeneousLocalization.Away (Bhom k) (uB k)) :=
    (awayBuEquiv k).symm.toMulEquiv.isDomain (R2 k)
  have : IsDomain (HomogeneousLocalization.Away (Bhom k) (vB k)) :=
    (awayBvEquiv k).symm.toMulEquiv.isDomain (R2 k)
  let f₀ := Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one
  let f₁ := Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one
  refine isIntegral_of_two_integral_opens
    (Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one)
    (Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one) ?_ ?_
  · intro x
    have hc := (Bl0Cover k).covers x
    rcases hc with ⟨y, hy⟩
    revert y hy
    refine (fun (hi : Fin 2) (y : Spec ((Bl0Cover k).X hi))
        (hy : (Bl0Cover k).f hi y = x) => ?_) ((Bl0Cover k).idx x)
    fin_cases hi
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨y, hy⟩
  · let p₀ : PrimeSpectrum (HomogeneousLocalization.Away (Bhom k) (uB k)) :=
      ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨f₀ p₀, ⟨p₀, rfl⟩, ?_⟩
    change f₀ p₀ ∈ (f₁.opensRange : Set (Proj (Bhom k)))
    rw [Proj.opensRange_awayι]
    change p₀ ∈ f₀ ⁻¹ᵁ Proj.basicOpen (Bhom k) (vB k)
    rw [Proj.awayι_preimage_basicOpen (Bhom k) (uB_mem k) zero_lt_one (vB_mem k) zero_lt_one]
    change HomogeneousLocalization.Away.isLocalizationElem (uB_mem k) (vB_mem k) ∉
      (⊥ : Ideal (HomogeneousLocalization.Away (Bhom k) (uB k)))
    rw [Ideal.mem_bot]
    intro h0
    have hX : HomogeneousLocalization.Away.isLocalizationElem (uB_mem k) (vB_mem k) =
        awayBuHom k (MvPolynomial.X 1) := by
      rw [awayBuHom, MvPolynomial.eval₂Hom_X']
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.isLocalizationElem]
    rw [hX] at h0
    have h1 : (MvPolynomial.X 1 : R2 k) = 0 :=
      awayBuHom_injective k (h0.trans (map_zero _).symm)
    exact MvPolynomial.X_ne_zero (1 : Fin 2) h1

/-! ### Closed immersions `iZ : Spec k ⟶ 𝔸²_k`, `iE : ℙ¹_k ⟶ Bl₀ 𝔸²_k`, and the Cartesian square -/

noncomputable def ev00 : R2 k →+* k :=
  (MvPolynomial.aeval ![(0 : k), 0] : R2 k →ₐ[k] k).toRingHom

noncomputable def iZHom : SmHom (ZSm k) (A2Sm k) where
  hom := Spec.map (CommRingCat.ofHom (ev00 k))
  comm := by
    dsimp [ZSm, A2Sm]
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    change MvPolynomial.aeval ![(0 : k), 0] (MvPolynomial.C c) = c
    simp

instance : IsClosedImmersion (iZHom k).hom :=
  IsClosedImmersion.spec_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp [ev00]⟩)

lemma coeff_eq_zero_of_mem_I0_pow :
    ∀ {n : ℕ} {r : R2 k}, r ∈ (I0 k) ^ n → ∀ {d : Fin 2 →₀ ℕ}, d.degree < n → r.coeff d = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ hd; omega
  | succ m ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on
      (C := fun x => ∀ {d : Fin 2 →₀ ℕ}, d.degree < m + 1 → x.coeff d = 0) hr ?_ ?_
    · intro a ha b hb d hd
      rcases Ideal.mem_span_pair.mp hb with ⟨c, e, rfl⟩
      rw [mul_add, MvPolynomial.coeff_add]
      have hterm : ∀ (p : R2 k) (j : Fin 2), (a * (p * MvPolynomial.X j)).coeff d = 0 := by
        intro p j
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        by_cases h1 : (p * MvPolynomial.X j).coeff uv.2 = 0
        · rw [h1, mul_zero]
        · have hvj : 1 ≤ uv.2 j := by
            by_contra hlt
            have h0 : uv.2 j = 0 := by omega
            have hzero : (p * MvPolynomial.X j).coeff uv.2 = 0 := by
              rw [MvPolynomial.coeff_mul_X']
              simp [h0]
            exact h1 hzero
          have hvdeg : 1 ≤ uv.2.degree := by
            have hle : uv.2 j ≤ uv.2.degree := by
              rw [Finsupp.degree]
              exact Finset.single_le_sum (f := fun i => uv.2 i) (fun _ _ => Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr (by omega))
            omega
          have hsumdeg : uv.1.degree + uv.2.degree = d.degree := by
            rw [← huv, map_add]
          have hudeg : uv.1.degree < m := by omega
          rw [ih ha hudeg, zero_mul]
      rw [hterm c 0, hterm e 1, add_zero]
    · intro x y hx hy d hd
      rw [MvPolynomial.coeff_add, hx hd, hy hd, add_zero]

lemma homogeneousComponent_mul_of_mem_I0_pow {i j : ℕ} {a b : R2 k}
    (ha : a ∈ (I0 k) ^ i) (hb : b ∈ (I0 k) ^ j) :
    MvPolynomial.homogeneousComponent (i + j) (a * b) =
      MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul]
  by_cases hdeg : d.degree = i + j
  · rw [if_pos hdeg, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hsum : uv.1.degree + uv.2.degree = i + j := by
      rw [← hdeg, ← huv, map_add]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases hu : uv.1.degree = i
    · have hv : uv.2.degree = j := by omega
      rw [if_pos hu, if_pos hv]
    · rw [if_neg hu, zero_mul]
      by_cases hlt : uv.1.degree < i
      · rw [coeff_eq_zero_of_mem_I0_pow k ha hlt, zero_mul]
      · have hvlt : uv.2.degree < j := by omega
        rw [coeff_eq_zero_of_mem_I0_pow k hb hvlt, mul_zero]
  · rw [if_neg hdeg, MvPolynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hsum : uv.1.degree + uv.2.degree = d.degree := by rw [← huv, map_add]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases hu : uv.1.degree = i
    · have hv : uv.2.degree ≠ j := by omega
      rw [if_neg hv, mul_zero]
    · rw [if_neg hu, zero_mul]

/-- The graded ring hom `π_E : Rees(I0) →+*ᵍ k[x, y]` defining the exceptional divisor `E ↪ Bl₀`. -/
noncomputable def piEFun (f : Rees k) : R2 k :=
  ∑ i ∈ f.1.support, MvPolynomial.homogeneousComponent i (f.1.coeff i)

lemma piEFun_eq_sum_range (f : Rees k) {N : ℕ} (hN : ∀ i, N ≤ i → f.1.coeff i = 0) :
    piEFun k f = ∑ i ∈ Finset.range N, MvPolynomial.homogeneousComponent i (f.1.coeff i) := by
  unfold piEFun
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    rw [Finset.mem_range]
    by_contra hge
    exact Polynomial.mem_support_iff.mp hi (hN i (by omega))
  · intro i _ hi
    rw [Polynomial.notMem_support_iff.mp hi, map_zero]

noncomputable def piE : Bhom k →+*ᵍ Ahom k where
  toFun := piEFun k
  map_one' := by
    rw [piEFun_eq_sum_range k (1 : Rees k) (N := 1) (fun i hi => by
      change (1 : Polynomial (R2 k)).coeff i = 0
      rw [Polynomial.coeff_one, if_neg (by omega)])]
    simp
  map_zero' := by
    change ∑ i ∈ (0 : Polynomial (R2 k)).support,
      MvPolynomial.homogeneousComponent i ((0 : Polynomial (R2 k)).coeff i) = 0
    simp
  map_add' f g := by
    let N := max f.1.natDegree g.1.natDegree + 1
    have hfN : ∀ i, N ≤ i → f.1.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hgN : ∀ i, N ≤ i → g.1.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hfgN : ∀ i, N ≤ i → (f + g).1.coeff i = 0 := fun i hi => by
      change (f.1 + g.1).coeff i = 0
      rw [Polynomial.coeff_add, hfN i hi, hgN i hi, add_zero]
    rw [piEFun_eq_sum_range k (f + g) hfgN, piEFun_eq_sum_range k f hfN,
      piEFun_eq_sum_range k g hgN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change MvPolynomial.homogeneousComponent i ((f.1 + g.1).coeff i) = _
    rw [Polynomial.coeff_add, map_add]
  map_mul' f g := by
    let N := f.1.natDegree + g.1.natDegree + 1
    have hmulN : ∀ n, N ≤ n → (f * g).1.coeff n = 0 := fun n hn => by
      change (f.1 * g.1).coeff n = 0
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      by_cases hu : f.1.natDegree < uv.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hu, zero_mul]
      · have hv : g.1.natDegree < uv.2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hv, mul_zero]
    rw [piEFun_eq_sum_range k (f * g) hmulN]
    have hRHS : piEFun k f * piEFun k g =
        ∑ i ∈ Finset.range (f.1.natDegree + 1), ∑ j ∈ Finset.range (g.1.natDegree + 1),
          MvPolynomial.homogeneousComponent (i + j) (f.1.coeff i * g.1.coeff j) := by
      rw [piEFun_eq_sum_range k f (N := f.1.natDegree + 1) (fun i hi =>
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)),
          piEFun_eq_sum_range k g (N := g.1.natDegree + 1) (fun j hj =>
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)),
          Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (homogeneousComponent_mul_of_mem_I0_pow k
        ((mem_reesAlgebra_iff (I0 k) f.1).mp f.2 i)
        ((mem_reesAlgebra_iff (I0 k) g.1).mp g.2 j)).symm
    rw [hRHS]
    have hLHS : ∀ n ∈ Finset.range N,
        MvPolynomial.homogeneousComponent n ((f * g).1.coeff n) =
        ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal n,
          MvPolynomial.homogeneousComponent (uv.1 + uv.2) (f.1.coeff uv.1 * g.1.coeff uv.2) := by
      intro n _
      change MvPolynomial.homogeneousComponent n ((f.1 * g.1).coeff n) = _
      rw [Polynomial.coeff_mul, map_sum]
      refine Finset.sum_congr rfl fun uv huv => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal.mp huv]
    rw [Finset.sum_congr rfl hLHS]
    let F : ℕ × ℕ → R2 k := fun uv =>
      MvPolynomial.homogeneousComponent (uv.1 + uv.2) (f.1.coeff uv.1 * g.1.coeff uv.2)
    rw [← Finset.sum_product']
    have hL : ∑ n ∈ Finset.range N, ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal n, F uv =
        ∑ uv ∈ (Finset.range N ×ˢ Finset.range N).filter (fun uv => uv.1 + uv.2 < N), F uv := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ⟨i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨n, hn, rfl⟩; exact ⟨⟨by omega, by omega⟩, hn⟩
        · rintro ⟨_, hij⟩; exact ⟨i + j, hij, rfl⟩
      · intro a _ b _ hab
        change Disjoint (Finset.HasAntidiagonal.antidiagonal a)
          (Finset.HasAntidiagonal.antidiagonal b)
        rw [Finset.disjoint_left]
        intro uv ha hb
        exact hab ((Finset.HasAntidiagonal.mem_antidiagonal.mp ha).symm.trans
          (Finset.HasAntidiagonal.mem_antidiagonal.mp hb))
    rw [hL]
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_product, Finset.mem_range] at hij
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        not_and] at hij
      by_cases hi : i < f.1.natDegree + 1
      · have hj : g.1.natDegree < j := by
          have := hij.2 hi; omega
        dsimp only [F]
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      · dsimp only [F]
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.1.natDegree < i)]
  map_mem {n} f hf := by
    change piEFun k f ∈ Ahom k n
    rw [piEFun_eq_sum_range k f (N := n + 1) (fun i hi => hf i (by omega))]
    rw [Finset.sum_eq_single n]
    · exact MvPolynomial.homogeneousComponent_mem n (f.1.coeff n)
    · intro j _ hj; rw [hf j hj, map_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma piE_uB : piE k (uB k) = MvPolynomial.X 0 := by
  change piEFun k (uB k) = MvPolynomial.X 0
  rw [piEFun_eq_sum_range k (uB k) (N := 2) (fun i hi => by
    simp [uB, Polynomial.coeff_monomial]; omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, uB_val,
    Polynomial.coeff_monomial, if_neg (by decide : (1 : ℕ) ≠ 0), map_zero, zero_add]
  exact MvPolynomial.homogeneousComponent_eq_self (uA_mem k)

lemma piE_vB : piE k (vB k) = MvPolynomial.X 1 := by
  change piEFun k (vB k) = MvPolynomial.X 1
  rw [piEFun_eq_sum_range k (vB k) (N := 2) (fun i hi => by
    simp [vB, Polynomial.coeff_monomial]; omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, vB_val,
    Polynomial.coeff_monomial, if_neg (by decide : (1 : ℕ) ≠ 0), map_zero, zero_add]
  exact MvPolynomial.homogeneousComponent_eq_self (vA_mem k)

lemma piE_eB0_symm (r : R2 k) : piE k ((eB0 k).symm r).1 = MvPolynomial.C (ev00 k r) := by
  change piEFun k ((eB0 k).symm r).1 = MvPolynomial.C (ev00 k r)
  rw [piEFun_eq_sum_range k ((eB0 k).symm r).1 (N := 1) (fun i hi => by
    rw [eB0_symm_val, Polynomial.coeff_C, if_neg (by omega)])]
  rw [Finset.sum_range_one, eB0_symm_val, Polynomial.coeff_C_zero,
    MvPolynomial.homogeneousComponent_zero]
  congr 1
  have h : ev00 k r = MvPolynomial.coeff 0 r := by
    rw [← MvPolynomial.constantCoeff_eq]
    have hhom : ev00 k = MvPolynomial.constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev00]
      · intro i; fin_cases i <;> simp [ev00]
    exact RingHom.congr_fun hhom r
  exact h.symm

lemma irrelevant_Ahom_le_map_piE :
    HomogeneousIdeal.irrelevant (Ahom k) ≤
      (HomogeneousIdeal.irrelevant (Bhom k)).map (piE k) := by
  change (HomogeneousIdeal.irrelevant (Ahom k)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (Bhom k)).map (piE k)).toIdeal
  refine (irrelevant_Ahom_le k).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · change MvPolynomial.X 0 ∈
      Ideal.map (piE k).toRingHom (HomogeneousIdeal.irrelevant (Bhom k)).toIdeal
    rw [← piE_uB k]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem (Bhom k) zero_lt_one (uB_mem k))
  · change MvPolynomial.X 1 ∈
      Ideal.map (piE k).toRingHom (HomogeneousIdeal.irrelevant (Bhom k)).toIdeal
    rw [← piE_vB k]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem (Bhom k) zero_lt_one (vB_mem k))

/-- Exceptional divisor inclusion `iE : ℙ¹_k ⟶ Bl₀ 𝔸²_k`. -/
noncomputable def iEMap : Proj (Ahom k) ⟶ Proj (Bhom k) :=
  Proj.map (piE k) (irrelevant_Ahom_le_map_piE k)

lemma awayMap_fromZero {A B : Type*} [CommRing A] [CommRing B]
    {σ τ : Type*} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (g : 𝒜 →+*ᵍ ℬ) (s : A) (a : 𝒜 0) :
    HomogeneousLocalization.Away.map g s
      (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s) a) =
    HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers (g s)) ⟨g a.1, g.map_mem a.2⟩ := by
  change HomogeneousLocalization.map g _ (HomogeneousLocalization.mk ⟨0, a, 1, one_mem _⟩) =
    HomogeneousLocalization.mk ⟨0, ⟨g a.1, g.map_mem a.2⟩, 1, one_mem _⟩
  rw [HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp

lemma awayMap_piE_uB (p : R2 k) :
    awayEquivOfEq (Ahom k) (piE_uB k)
        (HomogeneousLocalization.Away.map (piE k) (uB k) (awayBuHom k p)) =
      awayA0Hom k (MvPolynomial.aeval ![0, Polynomial.X] p) := by
  have h : ((awayEquivOfEq (Ahom k) (piE_uB k)).toRingHom.comp
        (HomogeneousLocalization.Away.map (piE k) (uB k))).comp (awayBuHom k) =
      (awayA0Hom k).comp
        (MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X] :
          R2 k →ₐ[k] Polynomial k).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one,
        awayBuHom, MvPolynomial.eval₂Hom_C, awayA0Hom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        awayMap_fromZero]
      have hsub : ∀ (g : R2 k) (hg : piE k (uB k) = g),
          awayEquivOfEq (Ahom k) hg
            (HomogeneousLocalization.fromZeroRingHom (Ahom k) (Submonoid.powers (piE k (uB k)))
              ⟨piE k ((eB0 k).symm (MvPolynomial.C c)).1,
                (piE k).map_mem ((eB0 k).symm (MvPolynomial.C c)).2⟩) =
          HomogeneousLocalization.fromZeroRingHom (Ahom k) (Submonoid.powers g)
            ((eA0 k).symm c) := by
        intro g hg; subst hg
        simp only [awayEquivOfEq, RingEquiv.refl_apply]
        congr 1
        apply Subtype.ext
        dsimp only
        rw [piE_eB0_symm]; simp [ev00]; rfl
      exact hsub _ (piE_uB k)
    · intro i
      fin_cases i
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        change awayEquivOfEq (Ahom k) (piE_uB k)
            (HomogeneousLocalization.Away.map (piE k) (uB k) (awayBuHom k (MvPolynomial.X 0))) =
          awayA0Hom k (MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X] (MvPolynomial.X 0))
        rw [MvPolynomial.aeval_X, Matrix.cons_val_zero, map_zero, awayBuHom,
          MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, awayMap_fromZero]
        have hzero : (⟨piE k ((eB0 k).symm (MvPolynomial.X 0)).1,
            (piE k).map_mem ((eB0 k).symm (MvPolynomial.X 0)).2⟩ : Ahom k 0) = 0 := by
          apply Subtype.ext
          dsimp only
          rw [piE_eB0_symm]
          have h0 : ev00 k (MvPolynomial.X 0) = 0 := by simp [ev00]
          rw [h0, map_zero]; rfl
        rw [hzero, map_zero, map_zero]
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        change awayEquivOfEq (Ahom k) (piE_uB k)
            (HomogeneousLocalization.Away.map (piE k) (uB k) (awayBuHom k (MvPolynomial.X 1))) =
          awayA0Hom k (MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X] (MvPolynomial.X 1))
        rw [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, awayBuHom,
          MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero,
          awayA0Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rw [HomogeneousLocalization.Away.map_mk]
        have hsub : ∀ (g : R2 k) (hg : piE k (uB k) = g) (hgm : g ∈ Ahom k 1),
            awayEquivOfEq (Ahom k) hg
              (HomogeneousLocalization.Away.mk (Ahom k) ((piE k).map_mem (uB_mem k)) 1
                (piE k (vB k)) ((piE k).map_mem (vB_mem k))) =
            HomogeneousLocalization.Away.mk (Ahom k) hgm 1 (MvPolynomial.X 1) (vA_mem k) := by
          intro g hg hgm; subst hg
          apply HomogeneousLocalization.val_injective
          simp only [awayEquivOfEq, RingEquiv.refl_apply, HomogeneousLocalization.Away.val_mk,
            pow_one, piE_vB]
        exact hsub _ (piE_uB k) (uA_mem k)
  exact RingHom.congr_fun h p

lemma awayMap_piE_vB (p : R2 k) :
    awayEquivOfEq (Ahom k) (piE_vB k)
        (HomogeneousLocalization.Away.map (piE k) (vB k) (awayBvHom k p)) =
      awayA1Hom k (MvPolynomial.aeval ![Polynomial.X, 0] p) := by
  have h : ((awayEquivOfEq (Ahom k) (piE_vB k)).toRingHom.comp
        (HomogeneousLocalization.Away.map (piE k) (vB k))).comp (awayBvHom k) =
      (awayA1Hom k).comp
        (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] :
          R2 k →ₐ[k] Polynomial k).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one,
        awayBvHom, MvPolynomial.eval₂Hom_C, awayA1Hom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        awayMap_fromZero]
      have hsub : ∀ (g : R2 k) (hg : piE k (vB k) = g),
          awayEquivOfEq (Ahom k) hg
            (HomogeneousLocalization.fromZeroRingHom (Ahom k) (Submonoid.powers (piE k (vB k)))
              ⟨piE k ((eB0 k).symm (MvPolynomial.C c)).1,
                (piE k).map_mem ((eB0 k).symm (MvPolynomial.C c)).2⟩) =
          HomogeneousLocalization.fromZeroRingHom (Ahom k) (Submonoid.powers g)
            ((eA0 k).symm c) := by
        intro g hg; subst hg
        simp only [awayEquivOfEq, RingEquiv.refl_apply]
        congr 1
        apply Subtype.ext
        dsimp only
        rw [piE_eB0_symm]; simp [ev00]; rfl
      exact hsub _ (piE_vB k)
    · intro i
      fin_cases i
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        change awayEquivOfEq (Ahom k) (piE_vB k)
            (HomogeneousLocalization.Away.map (piE k) (vB k) (awayBvHom k (MvPolynomial.X 0))) =
          awayA1Hom k (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] (MvPolynomial.X 0))
        rw [MvPolynomial.aeval_X, Matrix.cons_val_zero, awayBvHom, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero, awayA1Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rw [HomogeneousLocalization.Away.map_mk]
        have hsub : ∀ (g : R2 k) (hg : piE k (vB k) = g) (hgm : g ∈ Ahom k 1),
            awayEquivOfEq (Ahom k) hg
              (HomogeneousLocalization.Away.mk (Ahom k) ((piE k).map_mem (vB_mem k)) 1
                (piE k (uB k)) ((piE k).map_mem (uB_mem k))) =
            HomogeneousLocalization.Away.mk (Ahom k) hgm 1 (MvPolynomial.X 0) (uA_mem k) := by
          intro g hg hgm; subst hg
          apply HomogeneousLocalization.val_injective
          simp only [awayEquivOfEq, RingEquiv.refl_apply, HomogeneousLocalization.Away.val_mk,
            pow_one, piE_uB]
        exact hsub _ (piE_vB k) (vA_mem k)
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        change awayEquivOfEq (Ahom k) (piE_vB k)
            (HomogeneousLocalization.Away.map (piE k) (vB k) (awayBvHom k (MvPolynomial.X 1))) =
          awayA1Hom k (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] (MvPolynomial.X 1))
        rw [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_zero, awayBvHom,
          MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero, awayMap_fromZero]
        have hzero : (⟨piE k ((eB0 k).symm (MvPolynomial.X 1)).1,
            (piE k).map_mem ((eB0 k).symm (MvPolynomial.X 1)).2⟩ : Ahom k 0) = 0 := by
          apply Subtype.ext
          dsimp only
          rw [piE_eB0_symm]
          have h0 : ev00 k (MvPolynomial.X 1) = 0 := by simp [ev00]
          rw [h0, map_zero]; rfl
        rw [hzero, map_zero, map_zero]
  exact RingHom.congr_fun h p

lemma awayι_comp_iEMap_uB :
    Proj.awayι (Ahom k) (MvPolynomial.X 0) (uA_mem k) zero_lt_one ≫ iEMap k =
      Spec.map (CommRingCat.ofHom
        ((awayEquivOfEq (Ahom k) (piE_uB k)).toRingHom.comp
          (HomogeneousLocalization.Away.map (piE k) (uB k)))) ≫
        Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one := by
  rw [← awayι_eq_of_eq (Ahom k) ((piE k).map_mem (uB_mem k)) zero_lt_one (piE_uB k),
    Category.assoc, iEMap]
  erw [Proj.awayι_comp_map (piE k) (irrelevant_Ahom_le_map_piE k) zero_lt_one (uB k) (uB_mem k)]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

lemma awayι_comp_iEMap_vB :
    Proj.awayι (Ahom k) (MvPolynomial.X 1) (vA_mem k) zero_lt_one ≫ iEMap k =
      Spec.map (CommRingCat.ofHom
        ((awayEquivOfEq (Ahom k) (piE_vB k)).toRingHom.comp
          (HomogeneousLocalization.Away.map (piE k) (vB k)))) ≫
        Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one := by
  rw [← awayι_eq_of_eq (Ahom k) ((piE k).map_mem (vB_mem k)) zero_lt_one (piE_vB k),
    Category.assoc, iEMap]
  erw [Proj.awayι_comp_map (piE k) (irrelevant_Ahom_le_map_piE k) zero_lt_one (vB k) (vB_mem k)]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

lemma iEMap_comp_pBl : iEMap k ≫ pBl k = P1Struct k ≫ (iZHom k).hom := by
  refine (P1Cover k).openCover.hom_ext _ _ fun i => ?_
  change Fin 2 at i
  fin_cases i
  · change Proj.awayι (Ahom k) (MvPolynomial.X 0) (uA_mem k) zero_lt_one ≫ iEMap k ≫
        (Proj.toSpecZero (Bhom k) ≫ Spec.map (eB0 k).toCommRingCatIso.inv) =
      Proj.awayι (Ahom k) (MvPolynomial.X 0) (uA_mem k) zero_lt_one ≫ P1Struct k ≫
        Spec.map (CommRingCat.ofHom (ev00 k))
    rw [← Category.assoc, awayι_comp_iEMap_uB, Category.assoc, Proj.awayι_toSpecZero_assoc,
      ← Spec.map_comp, ← Spec.map_comp, P1Struct, Category.assoc (Proj.toSpecZero (Ahom k)),
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      RingEquiv.coe_toRingHom, RingEquiv.toCommRingCatIso_inv]
    change awayEquivOfEq (Ahom k) (piE_uB k)
        (HomogeneousLocalization.Away.map (piE k) (uB k)
          (HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm r))) =
      HomogeneousLocalization.fromZeroRingHom (Ahom k) _ ((eA0 k).symm (ev00 k r))
    rw [awayBuHom_fromZero, awayMap_piE_uB]
    have h1 : MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X]
        ((MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k) r) =
        Polynomial.C (ev00 k r) := by
      have hh : ((MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X] :
            R2 k →ₐ[k] Polynomial k).toRingHom.comp
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
            R2 k →ₐ[k] R2 k).toRingHom) =
          Polynomial.C.comp (ev00 k) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ev00]
        · intro j; fin_cases j <;> simp [ev00]
      exact RingHom.congr_fun hh r
    rw [h1, awayA0Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  · change Proj.awayι (Ahom k) (MvPolynomial.X 1) (vA_mem k) zero_lt_one ≫ iEMap k ≫
        (Proj.toSpecZero (Bhom k) ≫ Spec.map (eB0 k).toCommRingCatIso.inv) =
      Proj.awayι (Ahom k) (MvPolynomial.X 1) (vA_mem k) zero_lt_one ≫ P1Struct k ≫
        Spec.map (CommRingCat.ofHom (ev00 k))
    rw [← Category.assoc, awayι_comp_iEMap_vB, Category.assoc, Proj.awayι_toSpecZero_assoc,
      ← Spec.map_comp, ← Spec.map_comp, P1Struct, Category.assoc (Proj.toSpecZero (Ahom k)),
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      RingEquiv.coe_toRingHom, RingEquiv.toCommRingCatIso_inv]
    change awayEquivOfEq (Ahom k) (piE_vB k)
        (HomogeneousLocalization.Away.map (piE k) (vB k)
          (HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm r))) =
      HomogeneousLocalization.fromZeroRingHom (Ahom k) _ ((eA0 k).symm (ev00 k r))
    rw [awayBvHom_fromZero, awayMap_piE_vB]
    have h1 : MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)]
        ((MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k) r) =
        Polynomial.C (ev00 k r) := by
      have hh : ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] :
            R2 k →ₐ[k] Polynomial k).toRingHom.comp
          (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
            R2 k →ₐ[k] R2 k).toRingHom) =
          Polynomial.C.comp (ev00 k) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ev00]
        · intro j; fin_cases j <;> simp [ev00]
      exact RingHom.congr_fun hh r
    rw [h1, awayA1Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl

/-- Direct pushout in `CommRingCat` for the first blowup chart `k[x, y] → k[x, t] → k[t]`. -/
lemma isPushout_blowup_chart0 :
    IsPushout
      (CommRingCat.ofHom (MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
        R2 k →ₐ[k] R2 k).toRingHom)
      (CommRingCat.ofHom (ev00 k))
      (CommRingCat.ofHom (MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X] :
        R2 k →ₐ[k] Polynomial k).toRingHom)
      (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) := by
  have hcomm :
      CommRingCat.ofHom (MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k).toRingHom ≫
        CommRingCat.ofHom (MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X] :
          R2 k →ₐ[k] Polynomial k).toRingHom =
      CommRingCat.ofHom (ev00 k) ≫ CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k) := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ev00]
    · intro i; fin_cases i <;> simp [ev00]
  refine ⟨⟨hcomm⟩, ⟨PushoutCocone.IsColimit.mk hcomm ?_ ?_ ?_ ?_⟩⟩
  · intro s
    exact CommRingCat.ofHom (Polynomial.eval₂RingHom s.inr.hom (s.inl.hom (MvPolynomial.X 1)))
  · intro s
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (MvPolynomial.C c)
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
        Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C,
        Polynomial.coe_eval₂RingHom] at hc ⊢
      simpa [ev00] using hc.symm
    · intro i
      fin_cases i
      · have h0 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (MvPolynomial.X 0)
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X,
          Matrix.cons_val_zero] at h0 ⊢
        simpa [ev00] using h0.symm
      · simp
  · intro s
    apply CommRingCat.hom_ext
    ext c
    simp
  · intro s m hml hmr
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      have hc := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hmr) c
      simpa using hc
    · have hx := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hml) (MvPolynomial.X 1)
      simpa using hx

/-- Direct pushout in `CommRingCat` for the second blowup chart `k[x, y] → k[s, y] → k[s]`. -/
lemma isPushout_blowup_chart1 :
    IsPushout
      (CommRingCat.ofHom (MvPolynomial.aeval
        ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
        R2 k →ₐ[k] R2 k).toRingHom)
      (CommRingCat.ofHom (ev00 k))
      (CommRingCat.ofHom (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] :
        R2 k →ₐ[k] Polynomial k).toRingHom)
      (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) := by
  have hcomm :
      CommRingCat.ofHom (MvPolynomial.aeval
        ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k).toRingHom ≫
        CommRingCat.ofHom (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] :
          R2 k →ₐ[k] Polynomial k).toRingHom =
      CommRingCat.ofHom (ev00 k) ≫ CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k) := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ev00]
    · intro i; fin_cases i <;> simp [ev00]
  refine ⟨⟨hcomm⟩, ⟨PushoutCocone.IsColimit.mk hcomm ?_ ?_ ?_ ?_⟩⟩
  · intro s
    exact CommRingCat.ofHom (Polynomial.eval₂RingHom s.inr.hom (s.inl.hom (MvPolynomial.X 0)))
  · intro s
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (MvPolynomial.C c)
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
        Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C,
        Polynomial.coe_eval₂RingHom] at hc ⊢
      simpa [ev00] using hc.symm
    · intro i
      fin_cases i
      · simp
      · have h1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (MvPolynomial.X 1)
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero] at h1 ⊢
        simpa [ev00] using h1.symm
  · intro s
    apply CommRingCat.hom_ext
    ext c
    simp
  · intro s m hml hmr
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      have hc := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hmr) c
      simpa using hc
    · have hx := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hml) (MvPolynomial.X 0)
      simpa using hx

lemma isPullback_iE_chart0 :
    let fB := Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one
    IsPullback (pullback.snd (iEMap k) fB) (pullback.fst (iEMap k) fB ≫ P1Struct k)
      (fB ≫ pBl k) (iZHom k).hom := by
  intro fB
  let fA := Proj.awayι (Ahom k) (MvPolynomial.X 0) (uA_mem k) zero_lt_one
  have hsq : fA ≫ iEMap k =
      Spec.map (CommRingCat.ofHom
        ((awayEquivOfEq (Ahom k) (piE_uB k)).toRingHom.comp
          (HomogeneousLocalization.Away.map (piE k) (uB k)))) ≫ fB :=
    awayι_comp_iEMap_uB k
  have hrange : Set.range (pullback.fst (iEMap k) fB) = Set.range fA := by
    rw [IsOpenImmersion.range_pullbackFst]
    change (iEMap k ⁻¹ᵁ fB.opensRange : Set (Proj (Ahom k))) = (fA.opensRange : Set (Proj (Ahom k)))
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι, iEMap, Proj.map_preimage_basicOpen, piE_uB]
  let ePb : pullback (iEMap k) fB ≅ Spec (CommRingCat.of (Polynomial k)) :=
    (IsOpenImmersion.isoOfRangeEq (pullback.fst (iEMap k) fB) fA hrange) ≪≫
      Scheme.Spec.mapIso (awayA0Equiv k).toCommRingCatIso.op
  let eB : Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (uB k))) ≅
      Spec (CommRingCat.of (R2 k)) :=
    Scheme.Spec.mapIso (awayBuEquiv k).toCommRingCatIso.op
  have hpb_spec : IsPullback
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X] :
        R2 k →ₐ[k] Polynomial k).toRingHom))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] : R2 k →ₐ[k] R2 k).toRingHom))
      (Spec.map (CommRingCat.ofHom (ev00 k))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_blowup_chart0 k)
  refine IsPullback.of_iso hpb_spec ePb.symm eB.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · symm
    rw [← cancel_mono fB]
    have hfst : (IsOpenImmersion.isoOfRangeEq (pullback.fst (iEMap k) fB) fA hrange).inv ≫
        pullback.fst (iEMap k) fB = fA := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    change (Spec.map (awayA0Equiv k).toCommRingCatIso.inv ≫
        (IsOpenImmersion.isoOfRangeEq (pullback.fst (iEMap k) fB) fA hrange).inv ≫
        pullback.snd (iEMap k) fB) ≫ fB =
      (Spec.map _ ≫ Spec.map (awayBuEquiv k).toCommRingCatIso.inv) ≫ fB
    simp only [Category.assoc]
    rw [← pullback.condition, ← Category.assoc (IsOpenImmersion.isoOfRangeEq _ _ _).inv,
      hfst, hsq, ← Category.assoc, ← Spec.map_comp,
      ← Category.assoc (Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X] :
          R2 k →ₐ[k] Polynomial k).toRingHom)),
      ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.toCommRingCatIso_inv]
    show (awayA0Equiv k).symm (awayEquivOfEq (Ahom k) (piE_uB k)
      (HomogeneousLocalization.Away.map (piE k) (uB k) p)) =
      MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X] ((awayBuEquiv k).symm p)
    rw [RingEquiv.symm_apply_eq]
    have hp : p = awayBuHom k ((awayBuEquiv k).symm p) := ((awayBuEquiv k).apply_symm_apply p).symm
    conv_lhs => rw [hp]
    exact awayMap_piE_uB k ((awayBuEquiv k).symm p)
  · symm
    have hfst : (IsOpenImmersion.isoOfRangeEq (pullback.fst (iEMap k) fB) fA hrange).inv ≫
        pullback.fst (iEMap k) fB = fA := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    change Spec.map (awayA0Equiv k).toCommRingCatIso.inv ≫
        (IsOpenImmersion.isoOfRangeEq (pullback.fst (iEMap k) fB) fA hrange).inv ≫
        pullback.fst (iEMap k) fB ≫ P1Struct k =
      Spec.map _ ≫ 𝟙 _
    rw [← Category.assoc (IsOpenImmersion.isoOfRangeEq _ _ _).inv, hfst, Category.comp_id,
      P1Struct, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toCommRingCatIso_inv]
    show (awayA0Equiv k).symm
      (HomogeneousLocalization.fromZeroRingHom (Ahom k) _ ((eA0 k).symm c)) = Polynomial.C c
    rw [RingEquiv.symm_apply_eq]
    show _ = awayA0Hom k (Polynomial.C c)
    rw [awayA0Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
  · symm
    change Spec.map (awayBuEquiv k).toCommRingCatIso.inv ≫ fB ≫
        (Proj.toSpecZero (Bhom k) ≫ Spec.map (eB0 k).toCommRingCatIso.inv) =
      Spec.map _ ≫ 𝟙 _
    rw [Category.comp_id, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toCommRingCatIso_inv]
    show (awayBuEquiv k).symm
        (HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm r)) =
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] r
    rw [RingEquiv.symm_apply_eq]
    exact awayBuHom_fromZero k r
  · dsimp [iZHom, A2Sm, ZSm]; simp

lemma isPullback_iE_chart1 :
    let fB := Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one
    IsPullback (pullback.snd (iEMap k) fB) (pullback.fst (iEMap k) fB ≫ P1Struct k)
      (fB ≫ pBl k) (iZHom k).hom := by
  intro fB
  let fA := Proj.awayι (Ahom k) (MvPolynomial.X 1) (vA_mem k) zero_lt_one
  have hsq : fA ≫ iEMap k =
      Spec.map (CommRingCat.ofHom
        ((awayEquivOfEq (Ahom k) (piE_vB k)).toRingHom.comp
          (HomogeneousLocalization.Away.map (piE k) (vB k)))) ≫ fB :=
    awayι_comp_iEMap_vB k
  have hrange : Set.range (pullback.fst (iEMap k) fB) = Set.range fA := by
    rw [IsOpenImmersion.range_pullbackFst]
    change (iEMap k ⁻¹ᵁ fB.opensRange : Set (Proj (Ahom k))) = (fA.opensRange : Set (Proj (Ahom k)))
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι, iEMap, Proj.map_preimage_basicOpen, piE_vB]
  let ePb : pullback (iEMap k) fB ≅ Spec (CommRingCat.of (Polynomial k)) :=
    (IsOpenImmersion.isoOfRangeEq (pullback.fst (iEMap k) fB) fA hrange) ≪≫
      Scheme.Spec.mapIso (awayA1Equiv k).toCommRingCatIso.op
  let eB : Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (vB k))) ≅
      Spec (CommRingCat.of (R2 k)) :=
    Scheme.Spec.mapIso (awayBvEquiv k).toCommRingCatIso.op
  have hpb_spec : IsPullback
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] :
        R2 k →ₐ[k] Polynomial k).toRingHom))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
        ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] : R2 k →ₐ[k] R2 k).toRingHom))
      (Spec.map (CommRingCat.ofHom (ev00 k))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_blowup_chart1 k)
  refine IsPullback.of_iso hpb_spec ePb.symm eB.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · symm
    rw [← cancel_mono fB]
    have hfst : (IsOpenImmersion.isoOfRangeEq (pullback.fst (iEMap k) fB) fA hrange).inv ≫
        pullback.fst (iEMap k) fB = fA := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    change (Spec.map (awayA1Equiv k).toCommRingCatIso.inv ≫
        (IsOpenImmersion.isoOfRangeEq (pullback.fst (iEMap k) fB) fA hrange).inv ≫
        pullback.snd (iEMap k) fB) ≫ fB =
      (Spec.map _ ≫ Spec.map (awayBvEquiv k).toCommRingCatIso.inv) ≫ fB
    simp only [Category.assoc]
    rw [← pullback.condition, ← Category.assoc (IsOpenImmersion.isoOfRangeEq _ _ _).inv,
      hfst, hsq, ← Category.assoc, ← Spec.map_comp,
      ← Category.assoc (Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] :
          R2 k →ₐ[k] Polynomial k).toRingHom)),
      ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.toCommRingCatIso_inv]
    show (awayA1Equiv k).symm (awayEquivOfEq (Ahom k) (piE_vB k)
      (HomogeneousLocalization.Away.map (piE k) (vB k) p)) =
      MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] ((awayBvEquiv k).symm p)
    rw [RingEquiv.symm_apply_eq]
    have hp : p = awayBvHom k ((awayBvEquiv k).symm p) := ((awayBvEquiv k).apply_symm_apply p).symm
    conv_lhs => rw [hp]
    exact awayMap_piE_vB k ((awayBvEquiv k).symm p)
  · symm
    have hfst : (IsOpenImmersion.isoOfRangeEq (pullback.fst (iEMap k) fB) fA hrange).inv ≫
        pullback.fst (iEMap k) fB = fA := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    change Spec.map (awayA1Equiv k).toCommRingCatIso.inv ≫
        (IsOpenImmersion.isoOfRangeEq (pullback.fst (iEMap k) fB) fA hrange).inv ≫
        pullback.fst (iEMap k) fB ≫ P1Struct k =
      Spec.map _ ≫ 𝟙 _
    rw [← Category.assoc (IsOpenImmersion.isoOfRangeEq _ _ _).inv, hfst, Category.comp_id,
      P1Struct, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toCommRingCatIso_inv]
    show (awayA1Equiv k).symm
      (HomogeneousLocalization.fromZeroRingHom (Ahom k) _ ((eA0 k).symm c)) = Polynomial.C c
    rw [RingEquiv.symm_apply_eq]
    show _ = awayA1Hom k (Polynomial.C c)
    rw [awayA1Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
  · symm
    change Spec.map (awayBvEquiv k).toCommRingCatIso.inv ≫ fB ≫
        (Proj.toSpecZero (Bhom k) ≫ Spec.map (eB0 k).toCommRingCatIso.inv) =
      Spec.map _ ≫ 𝟙 _
    rw [Category.comp_id, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toCommRingCatIso_inv]
    show (awayBvEquiv k).symm
        (HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm r)) =
      MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] r
    rw [RingEquiv.symm_apply_eq]
    exact awayBvHom_fromZero k r
  · dsimp [iZHom, A2Sm, ZSm]; simp

lemma isPullback_iE : IsPullback (iEMap k) (P1Struct k) (pBl k) (iZHom k).hom := by
  refine Scheme.isPullback_of_openCover (iEMap k) (P1Struct k) (pBl k) (iZHom k).hom
    (Bl0Cover k).openCover fun i => ?_
  change Fin 2 at i
  fin_cases i
  · exact isPullback_iE_chart0 k
  · exact isPullback_iE_chart1 k

instance : IsClosedImmersion (iEMap k) :=
  MorphismProperty.of_isPullback (isPullback_iE k).flip
    (inferInstanceAs (IsClosedImmersion (iZHom k).hom))

/-! ### Open complement `U = 𝔸²_k \ {0}` and isomorphism `p⁻¹(U) ≅ U` -/

lemma range_UOpens_eq_compl_range_iZ :
    Set.range (UOpens k).ι = (Set.range (iZHom k).hom)ᶜ := by
  ext P
  simp only [Scheme.Opens.range_ι, Set.mem_compl_iff]
  change (MvPolynomial.X 0 ∉ P.asIdeal ∨ MvPolynomial.X 1 ∉ P.asIdeal) ↔
    P ∉ Set.range (Spec.map (CommRingCat.ofHom (ev00 k)))
  have hker : RingHom.ker (ev00 k) = I0 k := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hconst : MvPolynomial.coeff 0 p = 0 := by
        have hhom : ev00 k = MvPolynomial.constantCoeff := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [ev00]
          · intro i; fin_cases i <;> simp [ev00]
        rw [← MvPolynomial.constantCoeff_eq, ← hhom]
        exact hp
      rw [MvPolynomial.as_sum p]
      refine Ideal.sum_mem _ fun d hd => ?_
      have hd0 : d ≠ 0 := by
        intro h0; subst h0; exact MvPolynomial.mem_support_iff.mp hd hconst
      have hmon : MvPolynomial.monomial d (p.coeff d) =
          MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        ring
      rw [hmon]
      by_cases h0 : d 0 = 0
      · have h1 : d 1 ≠ 0 := by
          intro h1; apply hd0; ext j; fin_cases j <;> simp [h0, h1]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h1
        rw [hm, pow_succ, ← mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hmem : (MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ d 1) *
            (MvPolynomial.X 0 : R2 k) ∈ I0 k :=
          Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        convert hmem using 1
        rw [hm, pow_succ]
        ring
    · rw [I0, Ideal.span_le]
      rintro _ (rfl | rfl) <;> simp [ev00]
  have hmax : (I0 k).IsMaximal := by
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective (ev00 k) (fun c => ⟨MvPolynomial.C c, by simp [ev00]⟩)
  have hrange : P ∈ Set.range (Spec.map (CommRingCat.ofHom (ev00 k))) ↔
      MvPolynomial.X 0 ∈ P.asIdeal ∧ MvPolynomial.X 1 ∈ P.asIdeal := by
    constructor
    · rintro ⟨Q, rfl⟩
      have : Q.asIdeal.IsPrime := Q.isPrime
      have hQ : Q.asIdeal = ⊥ := Ideal.eq_bot_of_prime Q.asIdeal
      change ev00 k (MvPolynomial.X 0) ∈ Q.asIdeal ∧ ev00 k (MvPolynomial.X 1) ∈ Q.asIdeal
      simp [ev00]
    · rintro ⟨h0, h1⟩
      have hle : I0 k ≤ P.asIdeal := by
        rw [I0, Ideal.span_le]
        rintro _ (rfl | rfl) <;> assumption
      have heq : I0 k = P.asIdeal := hmax.eq_of_le P.isPrime.ne_top hle
      refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
      change Ideal.comap (ev00 k) ⊥ = P.asIdeal
      rw [← RingHom.ker_eq_comap_bot, hker, heq]
  rw [hrange]
  tauto

/-- Affine chart `𝔸²_k ≅ D_+(uB) ↪ Bl₀ 𝔸²_k`. -/
noncomputable def chartBl0 : Spec (CommRingCat.of (R2 k)) ⟶ Proj (Bhom k) :=
  (Scheme.Spec.mapIso (awayBuEquiv k).toCommRingCatIso.op).inv ≫
    Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one

/-- Affine chart `𝔸²_k ≅ D_+(vB) ↪ Bl₀ 𝔸²_k`. -/
noncomputable def chartBl1 : Spec (CommRingCat.of (R2 k)) ⟶ Proj (Bhom k) :=
  (Scheme.Spec.mapIso (awayBvEquiv k).toCommRingCatIso.op).inv ≫
    Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one

instance : IsOpenImmersion (chartBl0 k) := by dsimp [chartBl0]; infer_instance
instance : IsOpenImmersion (chartBl1 k) := by dsimp [chartBl1]; infer_instance

lemma chartBl0_comp_pBl :
    chartBl0 k ≫ pBl k =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] : R2 k →ₐ[k] R2 k).toRingHom) := by
  dsimp [chartBl0, pBl, A2Sm]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.toCommRingCatIso_inv]
  change (awayBuEquiv k).symm
      (HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm r)) =
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] r
  rw [RingEquiv.symm_apply_eq]
  exact awayBuHom_fromZero k r

lemma chartBl1_comp_pBl :
    chartBl1 k ≫ pBl k =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
        ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] : R2 k →ₐ[k] R2 k).toRingHom) := by
  dsimp [chartBl1, pBl, A2Sm]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.toCommRingCatIso_inv]
  change (awayBvEquiv k).symm
      (HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm r)) =
    MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] r
  rw [RingEquiv.symm_apply_eq]
  exact awayBvHom_fromZero k r

lemma pBl_preimage_D0_le_uB :
    pBl k ⁻¹ᵁ (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : R2 k) : (A2Sm k).scheme.Opens) ≤
      Proj.basicOpen (Bhom k) (uB k) := by
  intro P hP
  have hcov := (Bl0Cover k).covers P
  rcases hcov with ⟨Q, hQ⟩
  revert Q hQ
  refine (fun (idx : Fin 2) (Q : Spec ((Bl0Cover k).X idx))
      (hQ : (Bl0Cover k).f idx Q = P) => ?_) ((Bl0Cover k).idx P)
  fin_cases idx
  · change P ∈ Proj.basicOpen (Bhom k) (uB k)
    rw [← Proj.opensRange_awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one]
    exact ⟨Q, hQ⟩
  · change Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (vB k))) at Q
    change P ∈ Proj.basicOpen (Bhom k) (uB k)
    rw [← hQ]
    change Q ∈ Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one ⁻¹ᵁ Proj.basicOpen (Bhom k) (uB k)
    rw [Proj.awayι_preimage_basicOpen (Bhom k) (vB_mem k) zero_lt_one (uB_mem k) zero_lt_one]
    change HomogeneousLocalization.Away.isLocalizationElem (vB_mem k) (uB_mem k) ∉ Q.asIdeal
    let eBv : Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (vB k))) ≅
        Spec (CommRingCat.of (R2 k)) :=
      Scheme.Spec.mapIso (awayBvEquiv k).toCommRingCatIso.op
    let Q' : Spec (CommRingCat.of (R2 k)) := eBv.hom Q
    have hQeq : chartBl1 k Q' = Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one Q := by
      have h1 := congrArg
        (fun (f : Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (vB k))) ⟶
          Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (vB k)))) => f Q)
        eBv.hom_inv_id
      simp only [Scheme.Hom.comp_apply] at h1
      change Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one (eBv.inv (eBv.hom Q)) = _
      rw [h1]; rfl
    have hQ' : Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one Q = P := hQ
    have hP' : MvPolynomial.X 0 ∉ (pBl k (chartBl1 k Q')).asIdeal :=
      (congrArg (fun x => MvPolynomial.X 0 ∉ (pBl k x).asIdeal) (hQeq.trans hQ')).mpr hP
    have hpt := congrArg (fun (f : _ ⟶ (A2Sm k).scheme) => f Q') (chartBl1_comp_pBl k)
    have hP'' : MvPolynomial.X 0 ∉
        (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
          ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k).toRingHom) Q').asIdeal :=
      (congrArg (fun x => MvPolynomial.X 0 ∉ (x : PrimeSpectrum (R2 k)).asIdeal) hpt).mp hP'
    change (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
      R2 k →ₐ[k] R2 k) (MvPolynomial.X 0) ∉ Q'.asIdeal at hP''
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero] at hP''
    have hX0 : (MvPolynomial.X 0 : R2 k) ∉ Q'.asIdeal :=
      fun hmem => hP'' (Q'.asIdeal.mul_mem_right _ hmem)
    have hfac : awayBvHom k (MvPolynomial.X 0) =
        HomogeneousLocalization.Away.isLocalizationElem (vB_mem k) (uB_mem k) := by
      rw [awayBvHom, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.isLocalizationElem]
    rw [← hfac]
    exact hX0

lemma pBl_preimage_D1_le_vB :
    pBl k ⁻¹ᵁ (PrimeSpectrum.basicOpen (MvPolynomial.X 1 : R2 k) : (A2Sm k).scheme.Opens) ≤
      Proj.basicOpen (Bhom k) (vB k) := by
  intro P hP
  have hcov := (Bl0Cover k).covers P
  rcases hcov with ⟨Q, hQ⟩
  revert Q hQ
  refine (fun (idx : Fin 2) (Q : Spec ((Bl0Cover k).X idx))
      (hQ : (Bl0Cover k).f idx Q = P) => ?_) ((Bl0Cover k).idx P)
  fin_cases idx
  · change Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (uB k))) at Q
    change P ∈ Proj.basicOpen (Bhom k) (vB k)
    rw [← hQ]
    change Q ∈ Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one ⁻¹ᵁ Proj.basicOpen (Bhom k) (vB k)
    rw [Proj.awayι_preimage_basicOpen (Bhom k) (uB_mem k) zero_lt_one (vB_mem k) zero_lt_one]
    change HomogeneousLocalization.Away.isLocalizationElem (uB_mem k) (vB_mem k) ∉ Q.asIdeal
    let eBu : Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (uB k))) ≅
        Spec (CommRingCat.of (R2 k)) :=
      Scheme.Spec.mapIso (awayBuEquiv k).toCommRingCatIso.op
    let Q' : Spec (CommRingCat.of (R2 k)) := eBu.hom Q
    have hQeq : chartBl0 k Q' = Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one Q := by
      have h1 := congrArg
        (fun (f : Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (uB k))) ⟶
          Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (uB k)))) => f Q)
        eBu.hom_inv_id
      simp only [Scheme.Hom.comp_apply] at h1
      change Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one (eBu.inv (eBu.hom Q)) = _
      rw [h1]; rfl
    have hQ' : Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one Q = P := hQ
    have hP' : MvPolynomial.X 1 ∉ (pBl k (chartBl0 k Q')).asIdeal :=
      (congrArg (fun x => MvPolynomial.X 1 ∉ (pBl k x).asIdeal) (hQeq.trans hQ')).mpr hP
    have hpt := congrArg (fun (f : _ ⟶ (A2Sm k).scheme) => f Q') (chartBl0_comp_pBl k)
    have hP'' : MvPolynomial.X 1 ∉
        (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
          ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k).toRingHom) Q').asIdeal :=
      (congrArg (fun x => MvPolynomial.X 1 ∉ (x : PrimeSpectrum (R2 k)).asIdeal) hpt).mp hP'
    change (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
      R2 k →ₐ[k] R2 k) (MvPolynomial.X 1) ∉ Q'.asIdeal at hP''
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hP''
    have hX1 : (MvPolynomial.X 1 : R2 k) ∉ Q'.asIdeal :=
      fun hmem => hP'' (Q'.asIdeal.mul_mem_left _ hmem)
    have hfac : awayBuHom k (MvPolynomial.X 1) =
        HomogeneousLocalization.Away.isLocalizationElem (uB_mem k) (vB_mem k) := by
      rw [awayBuHom, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero]
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.isLocalizationElem]
    rw [← hfac]
    exact hX1
  · change P ∈ Proj.basicOpen (Bhom k) (vB k)
    rw [← Proj.opensRange_awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one]
    exact ⟨Q, hQ⟩

/-- On `D(x)`, `x ↦ x, y ↦ x * t` is a ring equivalence `k[x, y][x⁻¹] ≃+* k[x, t][x⁻¹]`. -/
noncomputable def locEquiv0 :
    Localization.Away (MvPolynomial.X 0 : R2 k) ≃+*
      Localization.Away (MvPolynomial.X 0 : R2 k) := by
  let ι : R2 k →+* Localization.Away (MvPolynomial.X 0 : R2 k) :=
    algebraMap (R2 k) (Localization.Away (MvPolynomial.X 0 : R2 k))
  let sX0 : Submonoid.powers (MvPolynomial.X 0 : R2 k) :=
    ⟨MvPolynomial.X 0, Submonoid.mem_powers _⟩
  let invX0 : Localization.Away (MvPolynomial.X 0 : R2 k) := Localization.mk 1 sX0
  have hmul : ι (MvPolynomial.X 0) * invX0 = 1 := by
    change Localization.mk (MvPolynomial.X 0) 1 * Localization.mk 1 sX0 = 1
    rw [Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self sX0
  have hu : IsUnit (ι (MvPolynomial.X 0)) := IsUnit.of_mul_eq_one invX0 hmul
  let f0 : R2 k →+* Localization.Away (MvPolynomial.X 0 : R2 k) :=
    MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C)
      ![ι (MvPolynomial.X 0), ι (MvPolynomial.X 0 * MvPolynomial.X 1)]
  let g0 : R2 k →+* Localization.Away (MvPolynomial.X 0 : R2 k) :=
    MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C)
      ![ι (MvPolynomial.X 0), ι (MvPolynomial.X 1) * invX0]
  have hfu : IsUnit (f0 (MvPolynomial.X 0)) := by simpa [f0] using hu
  have hgu : IsUnit (g0 (MvPolynomial.X 0)) := by simpa [g0] using hu
  let F : Localization.Away (MvPolynomial.X 0 : R2 k) →+*
      Localization.Away (MvPolynomial.X 0 : R2 k) :=
    IsLocalization.Away.lift (MvPolynomial.X 0 : R2 k) hfu
  let G : Localization.Away (MvPolynomial.X 0 : R2 k) →+*
      Localization.Away (MvPolynomial.X 0 : R2 k) :=
    IsLocalization.Away.lift (MvPolynomial.X 0 : R2 k) hgu
  have hGF : G.comp F = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 0 : R2 k)) ?_
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, F, G, ι, IsLocalization.Away.lift_eq,
        f0, g0, MvPolynomial.eval₂Hom_C]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change G (F (ι (MvPolynomial.X 0))) = ι (MvPolynomial.X 0)
        simp only [F, G, ι, IsLocalization.Away.lift_eq, f0, g0, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero]
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change G (F (ι (MvPolynomial.X 1))) = ι (MvPolynomial.X 1)
        have hF1 : F (ι (MvPolynomial.X 1)) = ι (MvPolynomial.X 0 * MvPolynomial.X 1) := by
          simp [F, f0, ι, IsLocalization.Away.lift_eq]
        rw [hF1]
        have hG1 : G (ι (MvPolynomial.X 0 * MvPolynomial.X 1)) =
            ι (MvPolynomial.X 0) * (ι (MvPolynomial.X 1) * invX0) := by
          simp [G, g0, ι, IsLocalization.Away.lift_eq, map_mul]
        rw [hG1, mul_comm (ι (MvPolynomial.X 1)), ← mul_assoc, hmul, one_mul]
  have hFG : F.comp G = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 0 : R2 k)) ?_
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, F, G, ι, IsLocalization.Away.lift_eq,
        f0, g0, MvPolynomial.eval₂Hom_C]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change F (G (ι (MvPolynomial.X 0))) = ι (MvPolynomial.X 0)
        simp only [F, G, ι, IsLocalization.Away.lift_eq, f0, g0, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero]
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change F (G (ι (MvPolynomial.X 1))) = ι (MvPolynomial.X 1)
        have hG1 : G (ι (MvPolynomial.X 1)) = ι (MvPolynomial.X 1) * invX0 := by
          simp [G, g0, ι, IsLocalization.Away.lift_eq]
        have hFinv : F invX0 = invX0 := by
          change IsLocalization.Away.lift (MvPolynomial.X 0 : R2 k) hfu (Localization.mk 1 sX0) =
            invX0
          rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
          simp only [map_one, sX0]
          have : f0 (MvPolynomial.X 0) = ι (MvPolynomial.X 0) := by simp [f0]
          rw [this, hmul]
        rw [hG1, map_mul, hFinv]
        have hF1 : F (ι (MvPolynomial.X 1)) = ι (MvPolynomial.X 0 * MvPolynomial.X 1) := by
          simp [F, f0, ι, IsLocalization.Away.lift_eq]
        rw [hF1, map_mul, mul_comm (ι (MvPolynomial.X 0)), mul_assoc, hmul, mul_one]
  exact
    { toFun := F
      invFun := G
      left_inv := RingHom.congr_fun hGF
      right_inv := RingHom.congr_fun hFG
      map_mul' := F.map_mul
      map_add' := F.map_add }

/-- On `D(y)`, `x ↦ s * y, y ↦ y` is a ring equivalence `k[x, y][y⁻¹] ≃+* k[s, y][y⁻¹]`. -/
noncomputable def locEquiv1 :
    Localization.Away (MvPolynomial.X 1 : R2 k) ≃+*
      Localization.Away (MvPolynomial.X 1 : R2 k) := by
  let ι : R2 k →+* Localization.Away (MvPolynomial.X 1 : R2 k) :=
    algebraMap (R2 k) (Localization.Away (MvPolynomial.X 1 : R2 k))
  let sX1 : Submonoid.powers (MvPolynomial.X 1 : R2 k) :=
    ⟨MvPolynomial.X 1, Submonoid.mem_powers _⟩
  let invX1 : Localization.Away (MvPolynomial.X 1 : R2 k) := Localization.mk 1 sX1
  have hmul : ι (MvPolynomial.X 1) * invX1 = 1 := by
    change Localization.mk (MvPolynomial.X 1) 1 * Localization.mk 1 sX1 = 1
    rw [Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self sX1
  have hu : IsUnit (ι (MvPolynomial.X 1)) := IsUnit.of_mul_eq_one invX1 hmul
  let f1 : R2 k →+* Localization.Away (MvPolynomial.X 1 : R2 k) :=
    MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C)
      ![ι (MvPolynomial.X 0 * MvPolynomial.X 1), ι (MvPolynomial.X 1)]
  let g1 : R2 k →+* Localization.Away (MvPolynomial.X 1 : R2 k) :=
    MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C)
      ![ι (MvPolynomial.X 0) * invX1, ι (MvPolynomial.X 1)]
  have hfu : IsUnit (f1 (MvPolynomial.X 1)) := by simpa [f1] using hu
  have hgu : IsUnit (g1 (MvPolynomial.X 1)) := by simpa [g1] using hu
  let F : Localization.Away (MvPolynomial.X 1 : R2 k) →+*
      Localization.Away (MvPolynomial.X 1 : R2 k) :=
    IsLocalization.Away.lift (MvPolynomial.X 1 : R2 k) hfu
  let G : Localization.Away (MvPolynomial.X 1 : R2 k) →+*
      Localization.Away (MvPolynomial.X 1 : R2 k) :=
    IsLocalization.Away.lift (MvPolynomial.X 1 : R2 k) hgu
  have hGF : G.comp F = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 1 : R2 k)) ?_
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, F, G, ι, IsLocalization.Away.lift_eq,
        f1, g1, MvPolynomial.eval₂Hom_C]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change G (F (ι (MvPolynomial.X 0))) = ι (MvPolynomial.X 0)
        have hF0 : F (ι (MvPolynomial.X 0)) = ι (MvPolynomial.X 0 * MvPolynomial.X 1) := by
          simp [F, f1, ι, IsLocalization.Away.lift_eq]
        rw [hF0]
        have hG0 : G (ι (MvPolynomial.X 0 * MvPolynomial.X 1)) =
            (ι (MvPolynomial.X 0) * invX1) * ι (MvPolynomial.X 1) := by
          simp [G, g1, ι, IsLocalization.Away.lift_eq, map_mul]
        rw [hG0, mul_assoc, mul_comm invX1, hmul, mul_one]
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change G (F (ι (MvPolynomial.X 1))) = ι (MvPolynomial.X 1)
        simp only [F, G, ι, IsLocalization.Away.lift_eq, f1, g1, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_one, Matrix.cons_val_zero]
  have hFG : F.comp G = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 1 : R2 k)) ?_
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, F, G, ι, IsLocalization.Away.lift_eq,
        f1, g1, MvPolynomial.eval₂Hom_C]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change F (G (ι (MvPolynomial.X 0))) = ι (MvPolynomial.X 0)
        have hG0 : G (ι (MvPolynomial.X 0)) = ι (MvPolynomial.X 0) * invX1 := by
          simp [G, g1, ι, IsLocalization.Away.lift_eq]
        have hFinv : F invX1 = invX1 := by
          change IsLocalization.Away.lift (MvPolynomial.X 1 : R2 k) hfu (Localization.mk 1 sX1) =
            invX1
          rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
          simp only [map_one, sX1]
          have : f1 (MvPolynomial.X 1) = ι (MvPolynomial.X 1) := by simp [f1]
          rw [this, hmul]
        rw [hG0, map_mul, hFinv]
        have hF0 : F (ι (MvPolynomial.X 0)) = ι (MvPolynomial.X 0 * MvPolynomial.X 1) := by
          simp [F, f1, ι, IsLocalization.Away.lift_eq]
        rw [hF0, map_mul, mul_assoc, hmul, mul_one]
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change F (G (ι (MvPolynomial.X 1))) = ι (MvPolynomial.X 1)
        simp only [F, G, ι, IsLocalization.Away.lift_eq, f1, g1, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_one, Matrix.cons_val_zero]
  exact
    { toFun := F
      invFun := G
      left_inv := RingHom.congr_fun hGF
      right_inv := RingHom.congr_fun hFG
      map_mul' := F.map_mul
      map_add' := F.map_add }

lemma isIso_pBl_resLE_D0 :
    let D0 : (A2Sm k).scheme.Opens := PrimeSpectrum.basicOpen (MvPolynomial.X 0 : R2 k)
    IsIso ((pBl k).resLE D0 (pBl k ⁻¹ᵁ D0) le_rfl) := by
  intro D0
  let ι0 : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 0 : R2 k))) ⟶
      (A2Sm k).scheme :=
    Spec.map (CommRingCat.ofHom (algebraMap (R2 k) (Localization.Away (MvPolynomial.X 0 : R2 k))))
  have hι0_open : IsOpenImmersion ι0 :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (R2 k)) (MvPolynomial.X 0)
  have hrange0 : Set.range ι0 = Set.range D0.ι := by
    rw [Scheme.Opens.range_ι]
    exact PrimeSpectrum.localization_away_comap_range
      (Localization.Away (MvPolynomial.X 0 : R2 k)) (MvPolynomial.X 0 : R2 k)
  let eD0 : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 0 : R2 k))) ≅ D0.toScheme :=
    IsOpenImmersion.isoOfRangeEq ι0 D0.ι hrange0
  let eBu : Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (uB k))) ≅
      Spec (CommRingCat.of (R2 k)) :=
    Scheme.Spec.mapIso (awayBuEquiv k).toCommRingCatIso.op
  let ιBl0 : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 0 : R2 k))) ⟶
      Proj (Bhom k) :=
    ι0 ≫ eBu.inv ≫ Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one
  have hBl0_comp : ιBl0 ≫ pBl k = Spec.map (locEquiv0 k).toCommRingCatIso.hom ≫ ι0 := by
    dsimp [ιBl0, ι0, eBu, pBl, A2Sm]
    rw [Category.assoc, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      RingEquiv.toCommRingCatIso_inv, RingEquiv.toCommRingCatIso_hom]
    change algebraMap (R2 k) (Localization.Away (MvPolynomial.X 0 : R2 k))
        ((awayBuEquiv k).symm
          (HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm r))) =
      (locEquiv0 k) (algebraMap (R2 k) (Localization.Away (MvPolynomial.X 0 : R2 k)) r)
    rw [awayBuHom_fromZero]
    have hinv : (awayBuEquiv k).symm (awayBuHom k
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] r)) =
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] r :=
      (awayBuEquiv k).symm_apply_apply _
    rw [hinv]
    rw [locEquiv0]
    dsimp only [RingEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [IsLocalization.Away.lift_eq]
    have hh : (algebraMap (R2 k) (Localization.Away (MvPolynomial.X 0 : R2 k))).comp
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k).toRingHom =
        MvPolynomial.eval₂Hom
          ((algebraMap (R2 k) (Localization.Away (MvPolynomial.X 0 : R2 k))).comp MvPolynomial.C)
          ![algebraMap (R2 k) _ (MvPolynomial.X 0),
            algebraMap (R2 k) _ (MvPolynomial.X 0 * MvPolynomial.X 1)] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro j; fin_cases j <;> simp
    exact RingHom.congr_fun hh r
  have hrangeBl0 : Set.range ιBl0 = Set.range (pBl k ⁻¹ᵁ D0).ι := by
    ext P
    rw [Scheme.Opens.range_ι]
    constructor
    · rintro ⟨x, rfl⟩
      change pBl k (ιBl0 x) ∈ (D0 : Set (A2Sm k).scheme)
      have h1 := congrArg (fun (f : _ ⟶ (A2Sm k).scheme) => f x) hBl0_comp
      simp only [Scheme.Hom.comp_apply] at h1
      rw [h1, ← Scheme.Opens.range_ι, ← hrange0]
      exact ⟨_, rfl⟩
    · intro hP
      have hPu : P ∈ Proj.basicOpen (Bhom k) (uB k) := pBl_preimage_D0_le_uB k hP
      rw [← Proj.opensRange_awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one] at hPu
      rcases hPu with ⟨Q, rfl⟩
      let Q' : Spec (CommRingCat.of (R2 k)) := eBu.hom Q
      have hQeq : chartBl0 k Q' = Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one Q := by
        have h1 := congrArg
          (fun (f : Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (uB k))) ⟶
            Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (uB k)))) => f Q)
          eBu.hom_inv_id
        simp only [Scheme.Hom.comp_apply] at h1
        change Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one (eBu.inv (eBu.hom Q)) = _
        rw [h1]; rfl
      have hQ' : MvPolynomial.X 0 ∉ Q'.asIdeal := by
        have hP' : MvPolynomial.X 0 ∉ (pBl k (chartBl0 k Q')).asIdeal :=
          (congrArg (fun x => MvPolynomial.X 0 ∉ (pBl k x).asIdeal) hQeq).mpr hP
        have h1 := congrArg (fun (f : _ ⟶ (A2Sm k).scheme) => f Q') (chartBl0_comp_pBl k)
        have hP'' : MvPolynomial.X 0 ∉
            (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
              ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
              R2 k →ₐ[k] R2 k).toRingHom) Q').asIdeal :=
          (congrArg (fun x => MvPolynomial.X 0 ∉ (x : PrimeSpectrum (R2 k)).asIdeal) h1).mp hP'
        change (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k) (MvPolynomial.X 0) ∉ Q'.asIdeal at hP''
        simpa only [MvPolynomial.aeval_X, Matrix.cons_val_zero] using hP''
      have hQ'range : Q' ∈ Set.range ι0 := by
        rw [hrange0, Scheme.Opens.range_ι]
        exact hQ'
      rcases hQ'range with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change chartBl0 k (ι0 x) = _
      rw [hx, hQeq]
  have : IsOpenImmersion ιBl0 := by
    have h2 : IsOpenImmersion (eBu.inv ≫ Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one) :=
      IsOpenImmersion.comp _ _
    exact @IsOpenImmersion.comp _ _ _ ι0
      (eBu.inv ≫ Proj.awayι (Bhom k) (uB k) (uB_mem k) zero_lt_one) hι0_open h2
  let eBl0 : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 0 : R2 k))) ≅
      (pBl k ⁻¹ᵁ D0).toScheme :=
    IsOpenImmersion.isoOfRangeEq ιBl0 (pBl k ⁻¹ᵁ D0).ι hrangeBl0
  have hfac : eBl0.hom ≫ (pBl k).resLE D0 (pBl k ⁻¹ᵁ D0) le_rfl =
      Spec.map (locEquiv0 k).toCommRingCatIso.hom ≫ eD0.hom := by
    rw [← cancel_mono D0.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, hBl0_comp]
  have hEq : (pBl k).resLE D0 (pBl k ⁻¹ᵁ D0) le_rfl =
      eBl0.inv ≫ Spec.map (locEquiv0 k).toCommRingCatIso.hom ≫ eD0.hom := by
    rw [← hfac, Iso.inv_hom_id_assoc]
  rw [hEq]
  infer_instance

lemma isIso_pBl_resLE_D1 :
    let D1 : (A2Sm k).scheme.Opens := PrimeSpectrum.basicOpen (MvPolynomial.X 1 : R2 k)
    IsIso ((pBl k).resLE D1 (pBl k ⁻¹ᵁ D1) le_rfl) := by
  intro D1
  let ι1 : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : R2 k))) ⟶
      (A2Sm k).scheme :=
    Spec.map (CommRingCat.ofHom (algebraMap (R2 k) (Localization.Away (MvPolynomial.X 1 : R2 k))))
  have hι1_open : IsOpenImmersion ι1 :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (R2 k)) (MvPolynomial.X 1)
  have hrange1 : Set.range ι1 = Set.range D1.ι := by
    rw [Scheme.Opens.range_ι]
    exact PrimeSpectrum.localization_away_comap_range
      (Localization.Away (MvPolynomial.X 1 : R2 k)) (MvPolynomial.X 1 : R2 k)
  let eD1 : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : R2 k))) ≅ D1.toScheme :=
    IsOpenImmersion.isoOfRangeEq ι1 D1.ι hrange1
  let eBv : Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (vB k))) ≅
      Spec (CommRingCat.of (R2 k)) :=
    Scheme.Spec.mapIso (awayBvEquiv k).toCommRingCatIso.op
  let ιBl1 : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : R2 k))) ⟶
      Proj (Bhom k) :=
    ι1 ≫ eBv.inv ≫ Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one
  have hBl1_comp : ιBl1 ≫ pBl k = Spec.map (locEquiv1 k).toCommRingCatIso.hom ≫ ι1 := by
    dsimp [ιBl1, ι1, eBv, pBl, A2Sm]
    rw [Category.assoc, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      RingEquiv.toCommRingCatIso_inv, RingEquiv.toCommRingCatIso_hom]
    change algebraMap (R2 k) (Localization.Away (MvPolynomial.X 1 : R2 k))
        ((awayBvEquiv k).symm
          (HomogeneousLocalization.fromZeroRingHom (Bhom k) _ ((eB0 k).symm r))) =
      (locEquiv1 k) (algebraMap (R2 k) (Localization.Away (MvPolynomial.X 1 : R2 k)) r)
    rw [awayBvHom_fromZero]
    have hinv : (awayBvEquiv k).symm (awayBvHom k
        (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] r)) =
        MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] r :=
      (awayBvEquiv k).symm_apply_apply _
    rw [hinv]
    rw [locEquiv1]
    dsimp only [RingEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [IsLocalization.Away.lift_eq]
    have hh : (algebraMap (R2 k) (Localization.Away (MvPolynomial.X 1 : R2 k))).comp
        (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k).toRingHom =
        MvPolynomial.eval₂Hom
          ((algebraMap (R2 k) (Localization.Away (MvPolynomial.X 1 : R2 k))).comp MvPolynomial.C)
          ![algebraMap (R2 k) _ (MvPolynomial.X 0 * MvPolynomial.X 1),
            algebraMap (R2 k) _ (MvPolynomial.X 1)] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro j; fin_cases j <;> simp
    exact RingHom.congr_fun hh r
  have hrangeBl1 : Set.range ιBl1 = Set.range (pBl k ⁻¹ᵁ D1).ι := by
    ext P
    rw [Scheme.Opens.range_ι]
    constructor
    · rintro ⟨x, rfl⟩
      change pBl k (ιBl1 x) ∈ (D1 : Set (A2Sm k).scheme)
      have h1 := congrArg (fun (f : _ ⟶ (A2Sm k).scheme) => f x) hBl1_comp
      simp only [Scheme.Hom.comp_apply] at h1
      rw [h1, ← Scheme.Opens.range_ι, ← hrange1]
      exact ⟨_, rfl⟩
    · intro hP
      have hPv : P ∈ Proj.basicOpen (Bhom k) (vB k) := pBl_preimage_D1_le_vB k hP
      rw [← Proj.opensRange_awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one] at hPv
      rcases hPv with ⟨Q, rfl⟩
      let Q' : Spec (CommRingCat.of (R2 k)) := eBv.hom Q
      have hQeq : chartBl1 k Q' = Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one Q := by
        have h1 := congrArg
          (fun (f : Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (vB k))) ⟶
            Spec (CommRingCat.of (HomogeneousLocalization.Away (Bhom k) (vB k)))) => f Q)
          eBv.hom_inv_id
        simp only [Scheme.Hom.comp_apply] at h1
        change Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one (eBv.inv (eBv.hom Q)) = _
        rw [h1]; rfl
      have hQ' : MvPolynomial.X 1 ∉ Q'.asIdeal := by
        have hP' : MvPolynomial.X 1 ∉ (pBl k (chartBl1 k Q')).asIdeal :=
          (congrArg (fun x => MvPolynomial.X 1 ∉ (pBl k x).asIdeal) hQeq).mpr hP
        have h1 := congrArg (fun (f : _ ⟶ (A2Sm k).scheme) => f Q') (chartBl1_comp_pBl k)
        have hP'' : MvPolynomial.X 1 ∉
            (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
              ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
              R2 k →ₐ[k] R2 k).toRingHom) Q').asIdeal :=
          (congrArg (fun x => MvPolynomial.X 1 ∉ (x : PrimeSpectrum (R2 k)).asIdeal) h1).mp hP'
        change (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
          R2 k →ₐ[k] R2 k) (MvPolynomial.X 1) ∉ Q'.asIdeal at hP''
        simpa only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] using hP''
      have hQ'range : Q' ∈ Set.range ι1 := by
        rw [hrange1, Scheme.Opens.range_ι]
        exact hQ'
      rcases hQ'range with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change chartBl1 k (ι1 x) = _
      rw [hx, hQeq]
  have : IsOpenImmersion ιBl1 := by
    have h2 : IsOpenImmersion (eBv.inv ≫ Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one) :=
      IsOpenImmersion.comp _ _
    exact @IsOpenImmersion.comp _ _ _ ι1
      (eBv.inv ≫ Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one) hι1_open h2
  let eBl1 : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : R2 k))) ≅
      (pBl k ⁻¹ᵁ D1).toScheme :=
    IsOpenImmersion.isoOfRangeEq ιBl1 (pBl k ⁻¹ᵁ D1).ι hrangeBl1
  have hfac : eBl1.hom ≫ (pBl k).resLE D1 (pBl k ⁻¹ᵁ D1) le_rfl =
      Spec.map (locEquiv1 k).toCommRingCatIso.hom ≫ eD1.hom := by
    rw [← cancel_mono D1.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, hBl1_comp]
  have hEq : (pBl k).resLE D1 (pBl k ⁻¹ᵁ D1) le_rfl =
      eBl1.inv ≫ Spec.map (locEquiv1 k).toCommRingCatIso.hom ≫ eD1.hom := by
    rw [← hfac, Iso.inv_hom_id_assoc]
  rw [hEq]
  infer_instance

lemma isIso_pBl_resLE_U :
    IsIso ((pBl k).resLE (UOpens k) (pBl k ⁻¹ᵁ UOpens k) le_rfl) := by
  let D0 : (A2Sm k).scheme.Opens := PrimeSpectrum.basicOpen (MvPolynomial.X 0 : R2 k)
  let D1 : (A2Sm k).scheme.Opens := PrimeSpectrum.basicOpen (MvPolynomial.X 1 : R2 k)
  have h0 : D0 ≤ UOpens k := le_sup_left
  have h1 : D1 ≤ UOpens k := le_sup_right
  let fU0 : D0.toScheme ⟶ (UOpens k).toScheme := (A2Sm k).scheme.homOfLE h0
  let fU1 : D1.toScheme ⟶ (UOpens k).toScheme := (A2Sm k).scheme.homOfLE h1
  let 𝒰 : (UOpens k).toScheme.OpenCover :=
    { I₀ := Fin 2
      X := fun i => match i with | 0 => D0.toScheme | 1 => D1.toScheme
      f := fun i => match i with | 0 => fU0 | 1 => fU1
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun i => by fin_cases i <;> dsimp <;> infer_instance⟩
        rcases x.2 with hx0 | hx1
        · refine ⟨0, ⟨x.1, hx0⟩, ?_⟩
          apply (UOpens k).ι.isOpenEmbedding.injective
          change (fU0 ≫ (UOpens k).ι) ⟨x.1, hx0⟩ = (UOpens k).ι x
          rw [Scheme.homOfLE_ι]; rfl
        · refine ⟨1, ⟨x.1, hx1⟩, ?_⟩
          apply (UOpens k).ι.isOpenEmbedding.injective
          change (fU1 ≫ (UOpens k).ι) ⟨x.1, hx1⟩ = (UOpens k).ι x
          rw [Scheme.homOfLE_ι]; rfl }
  refine MorphismProperty.of_zeroHypercover_target (P := .isomorphisms Scheme) 𝒰 fun i => ?_
  let pU := (pBl k).resLE (UOpens k) (pBl k ⁻¹ᵁ UOpens k) le_rfl
  fin_cases i
  · change IsIso (pullback.snd pU fU0)
    have hrange : Set.range (pullback.fst pU fU0 ≫ (pBl k ⁻¹ᵁ UOpens k).ι) =
        Set.range (pBl k ⁻¹ᵁ D0).ι := by
      ext P
      rw [Scheme.Opens.range_ι]
      constructor
      · rintro ⟨w, rfl⟩
        have hcond := congrArg (fun (g : _ ⟶ (UOpens k).toScheme) => g w)
          (pullback.condition (f := pU) (g := fU0))
        have hcomp : pU ≫ (UOpens k).ι = (pBl k ⁻¹ᵁ UOpens k).ι ≫ pBl k :=
          Scheme.Hom.resLE_comp_ι (pBl k) le_rfl
        have heq0 : pBl k ((pBl k ⁻¹ᵁ UOpens k).ι (pullback.fst pU fU0 w)) =
            (UOpens k).ι (fU0 (pullback.snd pU fU0 w)) := by
          have hL := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g (pullback.fst pU fU0 w)) hcomp
          simp only [Scheme.Hom.comp_apply] at hL hcond
          rw [← hL, hcond]
        change pBl k ((pBl k ⁻¹ᵁ UOpens k).ι (pullback.fst pU fU0 w)) ∈ (D0 : Set _)
        rw [heq0]
        have hf0 : fU0 ≫ (UOpens k).ι = D0.ι := Scheme.homOfLE_ι _ h0
        have hR := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g (pullback.snd pU fU0 w)) hf0
        simp only [Scheme.Hom.comp_apply] at hR
        rw [hR]
        exact (pullback.snd pU fU0 w).2
      · intro hP
        let a : (pBl k ⁻¹ᵁ UOpens k).toScheme := ⟨P, h0 hP⟩
        let b : D0.toScheme := ⟨pBl k P, hP⟩
        have hab : pU a = fU0 b := by
          apply (UOpens k).ι.isOpenEmbedding.injective
          have hcomp : pU ≫ (UOpens k).ι = (pBl k ⁻¹ᵁ UOpens k).ι ≫ pBl k :=
            Scheme.Hom.resLE_comp_ι (pBl k) le_rfl
          have hf0 : fU0 ≫ (UOpens k).ι = D0.ι := Scheme.homOfLE_ι _ h0
          have hL := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g a) hcomp
          have hR := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g b) hf0
          simp only [Scheme.Hom.comp_apply] at hL hR
          exact hL.trans hR.symm
        obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback a b hab
        exact ⟨w, congrArg (pBl k ⁻¹ᵁ UOpens k).ι hw⟩
    let e0 : pullback pU fU0 ≅ (pBl k ⁻¹ᵁ D0).toScheme :=
      IsOpenImmersion.isoOfRangeEq (pullback.fst pU fU0 ≫ (pBl k ⁻¹ᵁ UOpens k).ι)
        (pBl k ⁻¹ᵁ D0).ι hrange
    have hfac : pullback.snd pU fU0 = e0.hom ≫ (pBl k).resLE D0 (pBl k ⁻¹ᵁ D0) le_rfl := by
      rw [← cancel_mono D0.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, ← Scheme.homOfLE_ι (A2Sm k).scheme h0,
        ← Category.assoc, ← pullback.condition, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc]
    rw [hfac]
    have := isIso_pBl_resLE_D0 k
    infer_instance
  · change IsIso (pullback.snd pU fU1)
    have hrange : Set.range (pullback.fst pU fU1 ≫ (pBl k ⁻¹ᵁ UOpens k).ι) =
        Set.range (pBl k ⁻¹ᵁ D1).ι := by
      ext P
      rw [Scheme.Opens.range_ι]
      constructor
      · rintro ⟨w, rfl⟩
        have hcond := congrArg (fun (g : _ ⟶ (UOpens k).toScheme) => g w)
          (pullback.condition (f := pU) (g := fU1))
        have hcomp : pU ≫ (UOpens k).ι = (pBl k ⁻¹ᵁ UOpens k).ι ≫ pBl k :=
          Scheme.Hom.resLE_comp_ι (pBl k) le_rfl
        have heq1 : pBl k ((pBl k ⁻¹ᵁ UOpens k).ι (pullback.fst pU fU1 w)) =
            (UOpens k).ι (fU1 (pullback.snd pU fU1 w)) := by
          have hL := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g (pullback.fst pU fU1 w)) hcomp
          simp only [Scheme.Hom.comp_apply] at hL hcond
          rw [← hL, hcond]
        change pBl k ((pBl k ⁻¹ᵁ UOpens k).ι (pullback.fst pU fU1 w)) ∈ (D1 : Set _)
        rw [heq1]
        have hf1 : fU1 ≫ (UOpens k).ι = D1.ι := Scheme.homOfLE_ι _ h1
        have hR := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g (pullback.snd pU fU1 w)) hf1
        simp only [Scheme.Hom.comp_apply] at hR
        rw [hR]
        exact (pullback.snd pU fU1 w).2
      · intro hP
        let a : (pBl k ⁻¹ᵁ UOpens k).toScheme := ⟨P, h1 hP⟩
        let b : D1.toScheme := ⟨pBl k P, hP⟩
        have hab : pU a = fU1 b := by
          apply (UOpens k).ι.isOpenEmbedding.injective
          have hcomp : pU ≫ (UOpens k).ι = (pBl k ⁻¹ᵁ UOpens k).ι ≫ pBl k :=
            Scheme.Hom.resLE_comp_ι (pBl k) le_rfl
          have hf1 : fU1 ≫ (UOpens k).ι = D1.ι := Scheme.homOfLE_ι _ h1
          have hL := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g a) hcomp
          have hR := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g b) hf1
          simp only [Scheme.Hom.comp_apply] at hL hR
          exact hL.trans hR.symm
        obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback a b hab
        exact ⟨w, congrArg (pBl k ⁻¹ᵁ UOpens k).ι hw⟩
    let e1 : pullback pU fU1 ≅ (pBl k ⁻¹ᵁ D1).toScheme :=
      IsOpenImmersion.isoOfRangeEq (pullback.fst pU fU1 ≫ (pBl k ⁻¹ᵁ UOpens k).ι)
        (pBl k ⁻¹ᵁ D1).ι hrange
    have hfac : pullback.snd pU fU1 = e1.hom ≫ (pBl k).resLE D1 (pBl k ⁻¹ᵁ D1) le_rfl := by
      rw [← cancel_mono D1.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, ← Scheme.homOfLE_ι (A2Sm k).scheme h1,
        ← Category.assoc, ← pullback.condition, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc]
    rw [hfac]
    have := isIso_pBl_resLE_D1 k
    infer_instance

/-- The open immersion `j' : U ↪ Bl₀ 𝔸²_k` lifting `j : U ↪ 𝔸²_k`. -/
noncomputable def jPrimeMap : (UOpens k).toScheme ⟶ Proj (Bhom k) :=
  @inv _ _ _ _ ((pBl k).resLE (UOpens k) (pBl k ⁻¹ᵁ UOpens k) le_rfl) (isIso_pBl_resLE_U k) ≫
    (pBl k ⁻¹ᵁ UOpens k).ι

instance : IsOpenImmersion (jPrimeMap k) := by
  have := isIso_pBl_resLE_U k
  dsimp [jPrimeMap]
  exact IsOpenImmersion.comp _ _

lemma jPrimeMap_comp_pBl : jPrimeMap k ≫ pBl k = (UOpens k).ι := by
  have := isIso_pBl_resLE_U k
  dsimp [jPrimeMap]
  rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι (pBl k) le_rfl, IsIso.inv_hom_id_assoc]

lemma range_jPrimeMap_eq_preimage_U :
    Set.range (jPrimeMap k) = (pBl k) ⁻¹' Set.range (UOpens k).ι := by
  have := isIso_pBl_resLE_U k
  have hsurj : Function.Surjective
      (TopCat.Hom.hom (inv ((pBl k).resLE (UOpens k) (pBl k ⁻¹ᵁ UOpens k) le_rfl)).base) :=
    (inv ((pBl k).resLE (UOpens k) (pBl k ⁻¹ᵁ UOpens k) le_rfl)).homeomorph.surjective
  dsimp [jPrimeMap]
  rw [Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ, Scheme.Opens.range_ι (UOpens k)]
  exact Scheme.Opens.range_ι (pBl k ⁻¹ᵁ UOpens k)

lemma range_jPrimeMap_eq_compl_range_iE :
    Set.range (jPrimeMap k) = (Set.range (iEMap k))ᶜ := by
  rw [range_jPrimeMap_eq_preimage_U, range_UOpens_eq_compl_range_iZ, Set.preimage_compl]
  congr 1
  ext P
  constructor
  · rintro ⟨z, hz⟩
    let iZSpec : Spec (CommRingCat.of k) ⟶ (A2Sm k).scheme := (iZHom k).hom
    obtain ⟨w, hw1, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := pBl k) (g := iZSpec)
      P z hz.symm
    let eIso := (isPullback_iE k).isoPullback
    refine ⟨eIso.inv w, ?_⟩
    have hfst : eIso.inv ≫ iEMap k = pullback.fst (pBl k) iZSpec := by
      rw [Iso.inv_comp_eq]; exact (isPullback_iE k).isoPullback_hom_fst.symm
    have h1 := congrArg (fun (g : _ ⟶ Proj (Bhom k)) => g w) hfst
    exact h1.trans hw1
  · rintro ⟨e, rfl⟩
    refine ⟨P1Struct k e, ?_⟩
    have h1 := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g e) (iEMap_comp_pBl k)
    simp only [Scheme.Hom.comp_apply] at h1
    exact h1.symm

/-- The concrete smooth blowup square of `𝔸²_k` at the origin `Z = Spec k`. -/
noncomputable def blowupSq : SmoothBlowupSquare k where
  Y := A2Sm k
  Y' := Bl0Sm k
  Z := ZSm k
  E := P1Sm k
  U := USm k
  intY := inferInstance
  intY' := inferInstance
  intZ := inferInstance
  intE := inferInstance
  intU := inferInstance
  p := ⟨pBl k, rfl⟩
  iZ := iZHom k
  iE := ⟨iEMap k, by
    have h1 : iEMap k ≫ pBl k = P1Struct k ≫ (iZHom k).hom := iEMap_comp_pBl k
    have h2 : (iZHom k).hom ≫ (A2Sm k).struct = 𝟙 (Spec (CommRingCat.of k)) := (iZHom k).comm
    change iEMap k ≫ pBl k ≫ (A2Sm k).struct = P1Struct k
    rw [← Category.assoc, h1]
    exact (Category.assoc (P1Struct k)
        ((iZHom k).hom : Spec (CommRingCat.of k) ⟶ (A2Sm k).scheme) (A2Sm k).struct).trans
      ((congrArg (P1Struct k ≫ ·) h2).trans (Category.comp_id _))⟩
  q := ⟨P1Struct k, Category.comp_id _⟩
  j := ⟨(UOpens k).ι, rfl⟩
  j' := ⟨jPrimeMap k, by
    dsimp only [USm, Bl0Sm, Bl0Struct]
    rw [← Category.assoc, jPrimeMap_comp_pBl]⟩
  proper_p := inferInstanceAs (IsProper (pBl k))
  closed_iZ := inferInstanceAs (IsClosedImmersion (iZHom k).hom)
  open_j := inferInstanceAs (IsOpenImmersion (UOpens k).ι)
  open_j' := by dsimp; exact inferInstanceAs (IsOpenImmersion (jPrimeMap k))
  isPullback_sq := isPullback_iE k
  comp_open := jPrimeMap_comp_pBl k
  range_j := range_UOpens_eq_compl_range_iZ k
  range_j' := range_jPrimeMap_eq_compl_range_iE k

/-! ## Section 4: Two morphisms `f₁, f₂ : Bl₀ 𝔸²_k ⟶ ℙ¹_k` and non-liftability of `Γ_{f₁|U}` -/

lemma gradedRingHom_ext {A B : Type*} [CommRing A] [CommRing B]
    {σ τ : Type*} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {f g : 𝒜 →+*ᵍ ℬ} (h : f.toRingHom = g.toRingHom) : f = g := by
  cases f; cases g; cases h; rfl

lemma eB0_symm_eq_algebraMap (r : R2 k) :
    ((eB0 k).symm r).1 = algebraMap (R2 k) (Rees k) r :=
  Subtype.ext (eB0_symm_val k r)

lemma eval₂Hom_mem_Bhom (g0 g1 : Rees k) (h0 : g0 ∈ Bhom k 1) (h1 : g1 ∈ Bhom k 1)
    {n : ℕ} {p : R2 k} (hp : p ∈ Ahom k n) :
    MvPolynomial.eval₂Hom ((algebraMap (R2 k) (Rees k)).comp MvPolynomial.C) ![g0, g1] p ∈
      Bhom k n := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hdeg : d 0 + d 1 = n := by
    have h := hp (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply] at h
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at h
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    exact h
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    map_mul, map_mul, map_pow, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    RingHom.comp_apply]
  have hc : algebraMap (R2 k) (Rees k) (MvPolynomial.C (p.coeff d)) ∈ Bhom k 0 := by
    rw [← eB0_symm_eq_algebraMap]; exact ((eB0 k).symm _).2
  have hg0 : g0 ^ d 0 ∈ Bhom k (d 0) := by
    have := SetLike.pow_mem_graded (d 0) h0
    simpa only [smul_eq_mul, mul_one] using this
  have hg1 : g1 ^ d 1 ∈ Bhom k (d 1) := by
    have := SetLike.pow_mem_graded (d 1) h1
    simpa only [smul_eq_mul, mul_one] using this
  have hmul := SetLike.mul_mem_graded hc (SetLike.mul_mem_graded hg0 hg1)
  simpa only [zero_add, hdeg] using hmul

/-- First graded hom `φ₁ : k[x, y] →+*ᵍ Rees(I0)` sending `X 0 ↦ uB`, `X 1 ↦ vB`. -/
noncomputable def phi1 : Ahom k →+*ᵍ Bhom k where
  toRingHom :=
    MvPolynomial.eval₂Hom ((algebraMap (R2 k) (Rees k)).comp MvPolynomial.C) ![uB k, vB k]
  map_mem := eval₂Hom_mem_Bhom k (uB k) (vB k) (uB_mem k) (vB_mem k)

lemma phi2_X0_mem : uB k + algebraMap (R2 k) (Rees k) (MvPolynomial.X 0) * vB k ∈ Bhom k 1 := by
  refine Submodule.add_mem _ (uB_mem k) ?_
  have hx : algebraMap (R2 k) (Rees k) (MvPolynomial.X 0) ∈ Bhom k 0 := by
    rw [← eB0_symm_eq_algebraMap]; exact ((eB0 k).symm _).2
  simpa only [zero_add] using SetLike.mul_mem_graded hx (vB_mem k)

/-- Second graded hom `φ₂ : k[x, y] →+*ᵍ Rees(I0)` sending `X 0 ↦ uB + x * vB`, `X 1 ↦ vB`. -/
noncomputable def phi2 : Ahom k →+*ᵍ Bhom k where
  toRingHom :=
    MvPolynomial.eval₂Hom ((algebraMap (R2 k) (Rees k)).comp MvPolynomial.C)
      ![uB k + algebraMap (R2 k) (Rees k) (MvPolynomial.X 0) * vB k, vB k]
  map_mem := eval₂Hom_mem_Bhom k _ (vB k) (phi2_X0_mem k) (vB_mem k)

lemma phi1_C (c : k) : phi1 k (MvPolynomial.C c) = ((eB0 k).symm (MvPolynomial.C c)).1 := by
  rw [eB0_symm_eq_algebraMap]
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = _
  simp

lemma phi1_X0 : phi1 k (MvPolynomial.X 0) = uB k := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = uB k
  simp

lemma phi1_X1 : phi1 k (MvPolynomial.X 1) = vB k := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = vB k
  simp

lemma phi2_C (c : k) : phi2 k (MvPolynomial.C c) = ((eB0 k).symm (MvPolynomial.C c)).1 := by
  rw [eB0_symm_eq_algebraMap]
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = _
  simp

lemma phi2_X0 :
    phi2 k (MvPolynomial.X 0) = uB k + algebraMap (R2 k) (Rees k) (MvPolynomial.X 0) * vB k := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _
  simp

lemma phi2_X1 : phi2 k (MvPolynomial.X 1) = vB k := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = vB k
  simp

lemma irrelevant_Bhom_le_map_phi1 :
    HomogeneousIdeal.irrelevant (Bhom k) ≤
      (HomogeneousIdeal.irrelevant (Ahom k)).map (phi1 k) := by
  change (HomogeneousIdeal.irrelevant (Bhom k)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (Ahom k)).map (phi1 k)).toIdeal
  refine (irrelevant_Bhom_le k).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · change uB k ∈ Ideal.map (phi1 k).toRingHom (HomogeneousIdeal.irrelevant (Ahom k)).toIdeal
    rw [← phi1_X0 k]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem (Ahom k) zero_lt_one (uA_mem k))
  · change vB k ∈ Ideal.map (phi1 k).toRingHom (HomogeneousIdeal.irrelevant (Ahom k)).toIdeal
    rw [← phi1_X1 k]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem (Ahom k) zero_lt_one (vA_mem k))

lemma irrelevant_Bhom_le_map_phi2 :
    HomogeneousIdeal.irrelevant (Bhom k) ≤
      (HomogeneousIdeal.irrelevant (Ahom k)).map (phi2 k) := by
  change (HomogeneousIdeal.irrelevant (Bhom k)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (Ahom k)).map (phi2 k)).toIdeal
  refine (irrelevant_Bhom_le k).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have hv : vB k ∈ Ideal.map (phi2 k).toRingHom (HomogeneousIdeal.irrelevant (Ahom k)).toIdeal := by
    rw [← phi2_X1 k]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem (Ahom k) zero_lt_one (vA_mem k))
  fin_cases i
  · change uB k ∈ Ideal.map (phi2 k).toRingHom (HomogeneousIdeal.irrelevant (Ahom k)).toIdeal
    have hu_eq : uB k = phi2 k (MvPolynomial.X 0) -
        algebraMap (R2 k) (Rees k) (MvPolynomial.X 0) * vB k := by
      rw [phi2_X0]; ring
    rw [hu_eq]
    refine Ideal.sub_mem _ ?_ (Ideal.mul_mem_left _ _ hv)
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem (Ahom k) zero_lt_one (uA_mem k))
  · exact hv

lemma proj_map_comp_P1Struct (φ : Ahom k →+*ᵍ Bhom k)
    (hφ : HomogeneousIdeal.irrelevant (Bhom k) ≤
      (HomogeneousIdeal.irrelevant (Ahom k)).map φ)
    (hC : ∀ c : k, φ (MvPolynomial.C c) = ((eB0 k).symm (MvPolynomial.C c)).1) :
    Proj.map φ hφ ≫ P1Struct k = Bl0Struct k := by
  refine (Proj.mapAffineOpenCover φ hφ).openCover.hom_ext _ _ fun s => ?_
  let m : ℕ := (s.1 : ℕ)
  have hm : 0 < m := s.1.2
  let x : R2 k := s.2.1
  have hx : x ∈ Ahom k m := s.2.2
  change Proj.awayι (Bhom k) (φ x) (φ.map_mem hx) hm ≫ Proj.map φ hφ ≫
      (Proj.toSpecZero (Ahom k) ≫ Spec.map (eA0 k).toCommRingCatIso.inv) =
    Proj.awayι (Bhom k) (φ x) (φ.map_mem hx) hm ≫
      (Proj.toSpecZero (Bhom k) ≫ Spec.map (eB0 k).toCommRingCatIso.inv) ≫
      Spec.map (CommRingCat.ofHom MvPolynomial.C)
  rw [Proj.awayι_comp_map_assoc φ hφ hm x hx, Proj.awayι_toSpecZero_assoc,
    Category.assoc (Proj.toSpecZero (Bhom k)), Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.toCommRingCatIso_inv]
  change HomogeneousLocalization.Away.map φ x
      (HomogeneousLocalization.fromZeroRingHom (Ahom k) (Submonoid.powers x)
        ((eA0 k).symm c)) =
    HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers (φ x))
      ((eB0 k).symm (MvPolynomial.C c))
  rw [awayMap_fromZero]
  congr 1
  apply Subtype.ext
  exact hC c

/-- First morphism `f₁ : Bl₀ 𝔸²_k ⟶ ℙ¹_k`. -/
noncomputable def f1Hom : SmHom (Bl0Sm k) (P1Sm k) :=
  ⟨Proj.map (phi1 k) (irrelevant_Bhom_le_map_phi1 k),
    proj_map_comp_P1Struct k (phi1 k) (irrelevant_Bhom_le_map_phi1 k) (phi1_C k)⟩

/-- Second morphism `f₂ : Bl₀ 𝔸²_k ⟶ ℙ¹_k`. -/
noncomputable def f2Hom : SmHom (Bl0Sm k) (P1Sm k) :=
  ⟨Proj.map (phi2 k) (irrelevant_Bhom_le_map_phi2 k),
    proj_map_comp_P1Struct k (phi2 k) (irrelevant_Bhom_le_map_phi2 k) (phi2_C k)⟩

lemma piE_comp_phi1 : (piE k).comp (phi1 k) = GradedRingHom.id (Ahom k) := by
  refine gradedRingHom_ext ?_
  apply MvPolynomial.ringHom_ext
  · intro c
    change piE k (phi1 k (MvPolynomial.C c)) = MvPolynomial.C c
    rw [phi1_C, piE_eB0_symm]; simp [ev00]
  · intro i
    fin_cases i
    · change piE k (phi1 k (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [phi1_X0, piE_uB]
    · change piE k (phi1 k (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [phi1_X1, piE_vB]

lemma piE_comp_phi2 : (piE k).comp (phi2 k) = GradedRingHom.id (Ahom k) := by
  refine gradedRingHom_ext ?_
  apply MvPolynomial.ringHom_ext
  · intro c
    change piE k (phi2 k (MvPolynomial.C c)) = MvPolynomial.C c
    rw [phi2_C, piE_eB0_symm]; simp [ev00]
  · intro i
    fin_cases i
    · change piE k (phi2 k (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [phi2_X0, ← eB0_symm_eq_algebraMap, map_add, map_mul, piE_uB, piE_eB0_symm, piE_vB]
      simp [ev00]
    · change piE k (phi2 k (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [phi2_X1, piE_vB]

lemma iE_comp_f1_eq_iE_comp_f2 :
    SmHom.comp (blowupSq k).iE (f1Hom k) = SmHom.comp (blowupSq k).iE (f2Hom k) := by
  apply smHom_ext
  change iEMap k ≫ (f1Hom k).hom = iEMap k ≫ (f2Hom k).hom
  have hsub : ∀ (h : Ahom k →+*ᵍ Ahom k)
      (hh : HomogeneousIdeal.irrelevant (Ahom k) ≤
        (HomogeneousIdeal.irrelevant (Ahom k)).map h),
      h = GradedRingHom.id (Ahom k) → Proj.map h hh = 𝟙 (Proj (Ahom k)) := by
    rintro _ _ rfl
    exact Proj.map_id
  have h1 : iEMap k ≫ (f1Hom k).hom = 𝟙 (Proj (Ahom k)) := by
    change Proj.map (piE k) _ ≫ Proj.map (phi1 k) _ = _
    rw [← Proj.map_comp]
    exact hsub _ _ (piE_comp_phi1 k)
  have h2 : iEMap k ≫ (f2Hom k).hom = 𝟙 (Proj (Ahom k)) := by
    change Proj.map (piE k) _ ≫ Proj.map (phi2 k) _ = _
    rw [← Proj.map_comp]
    exact hsub _ _ (piE_comp_phi2 k)
  exact h1.trans h2.symm

lemma awayMap_phi1_X1 (p : Polynomial k) :
    awayEquivOfEq (Bhom k) (phi1_X1 k)
        (HomogeneousLocalization.Away.map (phi1 k) (MvPolynomial.X 1) (awayA1Hom k p)) =
      awayBvHom k (Polynomial.aeval (MvPolynomial.X 0 : R2 k) p) := by
  have h : ((awayEquivOfEq (Bhom k) (phi1_X1 k)).toRingHom.comp
        (HomogeneousLocalization.Away.map (phi1 k) (MvPolynomial.X 1))).comp (awayA1Hom k) =
      (awayBvHom k).comp
        (Polynomial.aeval (MvPolynomial.X 0 : R2 k) : Polynomial k →ₐ[k] R2 k).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Polynomial.aeval_C, MvPolynomial.algebraMap_eq, awayA1Hom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, awayBvHom, MvPolynomial.eval₂Hom_C, awayMap_fromZero]
      have hsub : ∀ (g : Rees k) (hg : phi1 k (MvPolynomial.X 1) = g),
          awayEquivOfEq (Bhom k) hg
            (HomogeneousLocalization.fromZeroRingHom (Bhom k)
              (Submonoid.powers (phi1 k (MvPolynomial.X 1)))
              ⟨phi1 k ((eA0 k).symm c).1, (phi1 k).map_mem ((eA0 k).symm c).2⟩) =
          HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers g)
            ((eB0 k).symm (MvPolynomial.C c)) := by
        intro g hg; subst hg
        simp only [awayEquivOfEq, RingEquiv.refl_apply]
        congr 1; apply Subtype.ext; exact phi1_C k c
      exact hsub _ (phi1_X1 k)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Polynomial.aeval_X, awayA1Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        awayBvHom, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
        HomogeneousLocalization.Away.map_mk]
      have hsub : ∀ (g : Rees k) (hg : phi1 k (MvPolynomial.X 1) = g) (hgm : g ∈ Bhom k 1),
          awayEquivOfEq (Bhom k) hg
            (HomogeneousLocalization.Away.mk (Bhom k) ((phi1 k).map_mem (vA_mem k)) 1
              (phi1 k (MvPolynomial.X 0)) ((phi1 k).map_mem (uA_mem k))) =
          HomogeneousLocalization.Away.mk (Bhom k) hgm 1 (uB k) (uB_mem k) := by
        intro g hg hgm; subst hg
        apply HomogeneousLocalization.val_injective
        simp only [awayEquivOfEq, RingEquiv.refl_apply, HomogeneousLocalization.Away.val_mk,
          pow_one, phi1_X0]
      exact hsub _ (phi1_X1 k) (vB_mem k)
  exact RingHom.congr_fun h p

lemma awayMap_phi2_X1 (p : Polynomial k) :
    awayEquivOfEq (Bhom k) (phi2_X1 k)
        (HomogeneousLocalization.Away.map (phi2 k) (MvPolynomial.X 1) (awayA1Hom k p)) =
      awayBvHom k
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 : R2 k) p) := by
  have h : ((awayEquivOfEq (Bhom k) (phi2_X1 k)).toRingHom.comp
        (HomogeneousLocalization.Away.map (phi2 k) (MvPolynomial.X 1))).comp (awayA1Hom k) =
      (awayBvHom k).comp
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 : R2 k) :
          Polynomial k →ₐ[k] R2 k).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Polynomial.aeval_C, MvPolynomial.algebraMap_eq, awayA1Hom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, awayBvHom, MvPolynomial.eval₂Hom_C, awayMap_fromZero]
      have hsub : ∀ (g : Rees k) (hg : phi2 k (MvPolynomial.X 1) = g),
          awayEquivOfEq (Bhom k) hg
            (HomogeneousLocalization.fromZeroRingHom (Bhom k)
              (Submonoid.powers (phi2 k (MvPolynomial.X 1)))
              ⟨phi2 k ((eA0 k).symm c).1, (phi2 k).map_mem ((eA0 k).symm c).2⟩) =
          HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers g)
            ((eB0 k).symm (MvPolynomial.C c)) := by
        intro g hg; subst hg
        simp only [awayEquivOfEq, RingEquiv.refl_apply]
        congr 1; apply Subtype.ext; exact phi2_C k c
      exact hsub _ (phi2_X1 k)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Polynomial.aeval_X, awayA1Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        HomogeneousLocalization.Away.map_mk]
      have hX01 : awayBvHom k (MvPolynomial.X 0 * MvPolynomial.X 1) =
          HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers (vB k))
            ((eB0 k).symm (MvPolynomial.X 0)) := by
        have h := awayBvHom_fromZero k (MvPolynomial.X 0)
        simpa only [MvPolynomial.aeval_X, Matrix.cons_val_zero] using h.symm
      rw [map_add, hX01]
      have hX0 : awayBvHom k (MvPolynomial.X 0) =
          HomogeneousLocalization.Away.mk (Bhom k) (vB_mem k) 1 (uB k) (uB_mem k) := by
        simp [awayBvHom]
      rw [hX0]
      have hsub : ∀ (g : Rees k) (hg : phi2 k (MvPolynomial.X 1) = g) (hgm : g ∈ Bhom k 1),
          awayEquivOfEq (Bhom k) hg
            (HomogeneousLocalization.Away.mk (Bhom k) ((phi2 k).map_mem (vA_mem k)) 1
              (phi2 k (MvPolynomial.X 0)) ((phi2 k).map_mem (uA_mem k))) =
          HomogeneousLocalization.Away.mk (Bhom k) hgm 1 (uB k) (uB_mem k) +
            HomogeneousLocalization.fromZeroRingHom (Bhom k) (Submonoid.powers g)
              ((eB0 k).symm (MvPolynomial.X 0)) := by
        intro g hg hgm; subst hg
        apply HomogeneousLocalization.val_injective
        simp only [awayEquivOfEq, RingEquiv.refl_apply, HomogeneousLocalization.val_add,
          HomogeneousLocalization.Away.val_mk, val_fromZero, pow_one, phi2_X0,
          ← eB0_symm_eq_algebraMap, Localization.add_mk]
        congr 1
        · simp only [OneMemClass.coe_one, phi2_X1]; ring
        · ext; simp
      exact hsub _ (phi2_X1 k) (vB_mem k)
  exact RingHom.congr_fun h p

/-- Affine chart `𝔸¹_k ≅ D_+(X 1) ↪ ℙ¹_k`. -/
noncomputable def chartP1_1 : Spec (CommRingCat.of (Polynomial k)) ⟶ Proj (Ahom k) :=
  (Scheme.Spec.mapIso (awayA1Equiv k).toCommRingCatIso.op).inv ≫
    Proj.awayι (Ahom k) (MvPolynomial.X 1) (vA_mem k) zero_lt_one

instance : IsOpenImmersion (chartP1_1 k) := by dsimp [chartP1_1]; infer_instance

lemma chartP1_1_comp_struct :
    chartP1_1 k ≫ P1Struct k =
      Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) := by
  dsimp [chartP1_1, P1Struct]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.toCommRingCatIso_inv]
  change (awayA1Equiv k).symm
    (HomogeneousLocalization.fromZeroRingHom (Ahom k) _ ((eA0 k).symm c)) = Polynomial.C c
  rw [RingEquiv.symm_apply_eq]
  change _ = awayA1Hom k (Polynomial.C c)
  rw [awayA1Hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl

lemma chartBl1_comp_f1 :
    chartBl1 k ≫ (f1Hom k).hom =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (MvPolynomial.X 0 : R2 k) : Polynomial k →ₐ[k] R2 k).toRingHom) ≫
        chartP1_1 k := by
  change (Spec.map (awayBvEquiv k).toCommRingCatIso.inv ≫
      Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one) ≫
      Proj.map (phi1 k) (irrelevant_Bhom_le_map_phi1 k) =
    Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (MvPolynomial.X 0 : R2 k) : Polynomial k →ₐ[k] R2 k).toRingHom) ≫
      Spec.map (awayA1Equiv k).toCommRingCatIso.inv ≫
      Proj.awayι (Ahom k) (MvPolynomial.X 1) (vA_mem k) zero_lt_one
  rw [Category.assoc,
    ← awayι_eq_of_eq (Bhom k) ((phi1 k).map_mem (vA_mem k)) zero_lt_one (phi1_X1 k),
    Category.assoc]
  erw [Proj.awayι_comp_map (phi1 k) (irrelevant_Bhom_le_map_phi1 k) zero_lt_one
      (MvPolynomial.X 1) (vA_mem k)]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro q
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.coe_toRingHom, RingEquiv.toCommRingCatIso_inv]
  show (awayBvEquiv k).symm (awayEquivOfEq (Bhom k) (phi1_X1 k)
      (HomogeneousLocalization.Away.map (phi1 k) (MvPolynomial.X 1) q)) =
    Polynomial.aeval (MvPolynomial.X 0 : R2 k) ((awayA1Equiv k).symm q)
  rw [RingEquiv.symm_apply_eq]
  have hq : q = awayA1Hom k ((awayA1Equiv k).symm q) := ((awayA1Equiv k).apply_symm_apply q).symm
  conv_lhs => rw [hq]
  exact awayMap_phi1_X1 k ((awayA1Equiv k).symm q)

lemma chartBl1_comp_f2 :
    chartBl1 k ≫ (f2Hom k).hom =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 : R2 k) :
          Polynomial k →ₐ[k] R2 k).toRingHom) ≫
        chartP1_1 k := by
  change (Spec.map (awayBvEquiv k).toCommRingCatIso.inv ≫
      Proj.awayι (Bhom k) (vB k) (vB_mem k) zero_lt_one) ≫
      Proj.map (phi2 k) (irrelevant_Bhom_le_map_phi2 k) =
    Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 : R2 k) :
        Polynomial k →ₐ[k] R2 k).toRingHom) ≫
      Spec.map (awayA1Equiv k).toCommRingCatIso.inv ≫
      Proj.awayι (Ahom k) (MvPolynomial.X 1) (vA_mem k) zero_lt_one
  rw [Category.assoc,
    ← awayι_eq_of_eq (Bhom k) ((phi2 k).map_mem (vA_mem k)) zero_lt_one (phi2_X1 k),
    Category.assoc]
  erw [Proj.awayι_comp_map (phi2 k) (irrelevant_Bhom_le_map_phi2 k) zero_lt_one
      (MvPolynomial.X 1) (vA_mem k)]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro q
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.coe_toRingHom, RingEquiv.toCommRingCatIso_inv]
  show (awayBvEquiv k).symm (awayEquivOfEq (Bhom k) (phi2_X1 k)
      (HomogeneousLocalization.Away.map (phi2 k) (MvPolynomial.X 1) q)) =
    Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 : R2 k)
      ((awayA1Equiv k).symm q)
  rw [RingEquiv.symm_apply_eq]
  have hq : q = awayA1Hom k ((awayA1Equiv k).symm q) := ((awayA1Equiv k).apply_symm_apply q).symm
  conv_lhs => rw [hq]
  exact awayMap_phi2_X1 k ((awayA1Equiv k).symm q)

lemma graphSet_j'_f1_ne_f2 :
    graphSet (SmHom.comp (blowupSq k).j' (f1Hom k)) ≠
      graphSet (SmHom.comp (blowupSq k).j' (f2Hom k)) := by
  intro heq
  let ev11 : R2 k →+* k := (MvPolynomial.aeval ![(1 : k), 1] : R2 k →ₐ[k] k).toRingHom
  let pt0 : Spec (CommRingCat.of k) := ⟨⊥, Ideal.isPrime_bot⟩
  let Q1 : Spec (CommRingCat.of (R2 k)) := Spec.map (CommRingCat.ofHom ev11) pt0
  let P1 : Proj (Bhom k) := chartBl1 k Q1
  have hP1_in_U : pBl k P1 ∈ Set.range (UOpens k).ι := by
    rw [Scheme.Opens.range_ι]
    change MvPolynomial.X 0 ∉ (pBl k P1).asIdeal ∨ MvPolynomial.X 1 ∉ (pBl k P1).asIdeal
    right
    have hpt := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g Q1) (chartBl1_comp_pBl k)
    simp only [Scheme.Hom.comp_apply] at hpt
    change MvPolynomial.X 1 ∉ (pBl k (chartBl1 k Q1)).asIdeal
    rw [hpt]
    change ev11 (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
      (MvPolynomial.X 1)) ∉ (⊥ : Ideal k)
    simp [ev11]
  have hP1_range : P1 ∈ Set.range (jPrimeMap k) := by
    rw [range_jPrimeMap_eq_preimage_U]
    exact hP1_in_U
  rcases hP1_range with ⟨u1, hu1⟩
  let g1 := pullback.lift (𝟙 (USm k).scheme) (SmHom.comp (blowupSq k).j' (f1Hom k)).hom
    ((Category.id_comp (USm k).struct).trans (SmHom.comp (blowupSq k).j' (f1Hom k)).comm.symm)
  let g2 := pullback.lift (𝟙 (USm k).scheme) (SmHom.comp (blowupSq k).j' (f2Hom k)).hom
    ((Category.id_comp (USm k).struct).trans (SmHom.comp (blowupSq k).j' (f2Hom k)).comm.symm)
  have hmem : g1 u1 ∈ Set.range g2 := by
    change g1 u1 ∈ graphSet (SmHom.comp (blowupSq k).j' (f2Hom k))
    rw [← heq]; exact ⟨u1, rfl⟩
  rcases hmem with ⟨u2, hu2⟩
  have hu_eq : u2 = u1 := by
    have h1 := congrArg (pullback.fst (USm k).struct (P1Sm k).struct) hu2
    have hfst1 : g1 ≫ pullback.fst (USm k).struct (P1Sm k).struct = 𝟙 _ := pullback.lift_fst _ _ _
    have hfst2 : g2 ≫ pullback.fst (USm k).struct (P1Sm k).struct = 𝟙 _ := pullback.lift_fst _ _ _
    have e1 := congrArg (fun (m : _ ⟶ (USm k).scheme) => m u1) hfst1
    have e2 := congrArg (fun (m : _ ⟶ (USm k).scheme) => m u2) hfst2
    simp only [Scheme.Hom.comp_apply] at e1 e2
    change pullback.fst (USm k).struct (P1Sm k).struct (g1 u1) = u1 at e1
    change pullback.fst (USm k).struct (P1Sm k).struct (g2 u2) = u2 at e2
    rw [← e2, h1, e1]
  rw [hu_eq] at hu2
  have hf_eq : (f2Hom k).hom P1 = (f1Hom k).hom P1 := by
    have h1 := congrArg (pullback.snd (USm k).struct (P1Sm k).struct) hu2
    have hsnd1 : g1 ≫ pullback.snd (USm k).struct (P1Sm k).struct =
        jPrimeMap k ≫ (f1Hom k).hom := pullback.lift_snd _ _ _
    have hsnd2 : g2 ≫ pullback.snd (USm k).struct (P1Sm k).struct =
        jPrimeMap k ≫ (f2Hom k).hom := pullback.lift_snd _ _ _
    have e1 := congrArg (fun (m : _ ⟶ (P1Sm k).scheme) => m u1) hsnd1
    have e2 := congrArg (fun (m : _ ⟶ (P1Sm k).scheme) => m u1) hsnd2
    have h' : (f2Hom k).hom (jPrimeMap k u1) = (f1Hom k).hom (jPrimeMap k u1) :=
      (e2.symm.trans h1).trans e1
    exact hu1 ▸ h'
  have h1c := congrArg (fun (m : _ ⟶ Proj (Ahom k)) => m Q1) (chartBl1_comp_f1 k)
  have h2c := congrArg (fun (m : _ ⟶ Proj (Ahom k)) => m Q1) (chartBl1_comp_f2 k)
  simp only [Scheme.Hom.comp_apply] at h1c h2c
  have hchart_eq : chartP1_1 k
      (Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 : R2 k) :
          Polynomial k →ₐ[k] R2 k).toRingHom) Q1) =
      chartP1_1 k
      (Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (MvPolynomial.X 0 : R2 k) : Polynomial k →ₐ[k] R2 k).toRingHom) Q1) := by
    rw [← h2c, ← h1c]; exact hf_eq
  have hspec_eq := (chartP1_1 k).isOpenEmbedding.injective hchart_eq
  have hmem1 : (Polynomial.X - Polynomial.C 1 : Polynomial k) ∈
      (Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (MvPolynomial.X 0 : R2 k) : Polynomial k →ₐ[k] R2 k).toRingHom)
        Q1).asIdeal := by
    change ev11 (Polynomial.aeval (MvPolynomial.X 0 : R2 k) (Polynomial.X - Polynomial.C 1)) ∈
      (⊥ : Ideal k)
    simp [ev11]
  rw [← hspec_eq] at hmem1
  have hmem2 : ev11 (Polynomial.aeval
      (MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 : R2 k)
      (Polynomial.X - Polynomial.C 1 : Polynomial k)) = 0 := by
    change ev11 _ ∈ (⊥ : Ideal k) at hmem1
    exact Ideal.mem_bot.mp hmem1
  simp [ev11] at hmem2

abbrev R3 : Type := MvPolynomial (Fin 3) k

/-- Affine chart `chartV : 𝔸³_k ⟶ 𝔸²_k ×_k ℙ¹_k` over `𝔸²_k ×_k D_+(X 1)`. -/
noncomputable def chartV : Spec (CommRingCat.of (R3 k)) ⟶ prodScheme (A2Sm k) (P1Sm k) :=
  pullback.lift
    (Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] : R2 k →ₐ[k] R3 k).toRingHom))
    (Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (MvPolynomial.X 2 : R3 k) : Polynomial k →ₐ[k] R3 k).toRingHom) ≫
      chartP1_1 k)
    (by
      dsimp only [A2Sm, P1Sm]
      rw [Category.assoc, chartP1_1_comp_struct, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      simp [MvPolynomial.algebraMap_eq])

lemma chartV_eta_mem (W : Set (prodScheme (A2Sm k) (P1Sm k)))
    (hEq : preimageCorSet (blowupSq k).j W = graphSet (SmHom.comp (blowupSq k).j' (f1Hom k))) :
    chartV k (Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1,
        MvPolynomial.X 0] : R3 k →ₐ[k] R2 k).toRingHom) ⟨⊥, Ideal.isPrime_bot⟩) ∈ W := by
  let hR3 : R3 k →+* R2 k :=
    (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1,
      MvPolynomial.X 0] : R3 k →ₐ[k] R2 k).toRingHom
  let ι1 : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : R2 k))) ⟶
      Spec (CommRingCat.of (R2 k)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (R2 k) (Localization.Away (MvPolynomial.X 1 : R2 k))))
  have hrange_sub : Set.range (ι1 ≫ chartBl1 k) ⊆ Set.range (jPrimeMap k) := by
    rintro _ ⟨x, rfl⟩
    rw [range_jPrimeMap_eq_preimage_U]
    change pBl k (chartBl1 k (ι1 x)) ∈ Set.range (UOpens k).ι
    rw [Scheme.Opens.range_ι]
    change MvPolynomial.X 0 ∉ (pBl k (chartBl1 k (ι1 x))).asIdeal ∨
      MvPolynomial.X 1 ∉ (pBl k (chartBl1 k (ι1 x))).asIdeal
    right
    have hpt := congrArg (fun (g : _ ⟶ (A2Sm k).scheme) => g (ι1 x)) (chartBl1_comp_pBl k)
    simp only [Scheme.Hom.comp_apply] at hpt
    rw [hpt]
    have hX1_eval : (MvPolynomial.aeval
        ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] : R2 k →ₐ[k] R2 k).toRingHom
        (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp
    change (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
        R2 k →ₐ[k] R2 k).toRingHom (MvPolynomial.X 1) ∉ (ι1 x).asIdeal
    rw [hX1_eval]
    change algebraMap (R2 k) (Localization.Away (MvPolynomial.X 1 : R2 k)) (MvPolynomial.X 1) ∉
      x.asIdeal
    intro hmem
    exact x.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem (IsLocalization.Away.algebraMap_isUnit _))
  let α : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : R2 k))) ⟶
      (UOpens k).toScheme :=
    IsOpenImmersion.lift (jPrimeMap k) (ι1 ≫ chartBl1 k) hrange_sub
  let αU : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : R2 k))) ⟶
      (USm k).scheme := α
  have hα : α ≫ jPrimeMap k = ι1 ≫ chartBl1 k :=
    IsOpenImmersion.lift_fac (jPrimeMap k) (ι1 ≫ chartBl1 k) hrange_sub
  let g1 := pullback.lift (𝟙 (USm k).scheme) (SmHom.comp (blowupSq k).j' (f1Hom k)).hom
    ((Category.id_comp (USm k).struct).trans (SmHom.comp (blowupSq k).j' (f1Hom k)).comm.symm)
  let m := pullback.map (USm k).struct (P1Sm k).struct (A2Sm k).struct (P1Sm k).struct
    (UOpens k).ι (𝟙 (P1Sm k).scheme) (𝟙 (Spec (CommRingCat.of k)))
    ((Category.comp_id (USm k).struct).trans rfl)
    ((Category.comp_id (P1Sm k).struct).trans (Category.id_comp (P1Sm k).struct).symm)
  have h1_spec : Spec.map (CommRingCat.ofHom hR3) ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] : R2 k →ₐ[k] R3 k).toRingHom) =
      chartBl1 k ≫ pBl k := by
    rw [← Spec.map_comp, chartBl1_comp_pBl]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp [hR3]
    · intro j; fin_cases j <;> simp [hR3]
  have h2_spec : Spec.map (CommRingCat.ofHom hR3) ≫
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (MvPolynomial.X 2 : R3 k) : Polynomial k →ₐ[k] R3 k).toRingHom) ≫
        chartP1_1 k =
      chartBl1 k ≫ (f1Hom k).hom := by
    rw [← Category.assoc, ← Spec.map_comp, chartBl1_comp_f1]
    congr 2
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c; simp [hR3, MvPolynomial.algebraMap_eq]
    · simp [hR3]
  let jU : (USm k).scheme ⟶ (A2Sm k).scheme := (UOpens k).ι
  have hgm_fst : (g1 ≫ m) ≫ pullback.fst (A2Sm k).struct (P1Sm k).struct = jU := by
    have hm1 : m ≫ pullback.fst (A2Sm k).struct (P1Sm k).struct =
        pullback.fst (USm k).struct (P1Sm k).struct ≫ jU := pullback.lift_fst _ _ _
    have hfst1 : g1 ≫ pullback.fst (USm k).struct (P1Sm k).struct = 𝟙 _ :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, hm1, ← Category.assoc, hfst1, Category.id_comp]
  have hgm_snd : (g1 ≫ m) ≫ pullback.snd (A2Sm k).struct (P1Sm k).struct =
      (SmHom.comp (blowupSq k).j' (f1Hom k)).hom := by
    have hm2 : m ≫ pullback.snd (A2Sm k).struct (P1Sm k).struct =
        pullback.snd (USm k).struct (P1Sm k).struct ≫ 𝟙 (P1Sm k).scheme :=
      pullback.lift_snd _ _ _
    have hsnd1 : g1 ≫ pullback.snd (USm k).struct (P1Sm k).struct =
        (SmHom.comp (blowupSq k).j' (f1Hom k)).hom := pullback.lift_snd _ _ _
    rw [Category.assoc, hm2, Category.comp_id, hsnd1]
  have hcomp_mor : ι1 ≫ Spec.map (CommRingCat.ofHom hR3) ≫ chartV k = αU ≫ g1 ≫ m := by
    apply pullback.hom_ext
    · have hfstV : chartV k ≫ pullback.fst (A2Sm k).struct (P1Sm k).struct =
          Spec.map (CommRingCat.ofHom
            (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] :
              R2 k →ₐ[k] R3 k).toRingHom) := pullback.lift_fst _ _ _
      have hLHS : (ι1 ≫ Spec.map (CommRingCat.ofHom hR3) ≫ chartV k) ≫
            pullback.fst (A2Sm k).struct (P1Sm k).struct =
          ι1 ≫ chartBl1 k ≫ pBl k := by
        rw [Category.assoc, Category.assoc, hfstV]
        exact congrArg (ι1 ≫ ·) h1_spec
      have hRHS : (αU ≫ g1 ≫ m) ≫ pullback.fst (A2Sm k).struct (P1Sm k).struct =
          ι1 ≫ chartBl1 k ≫ pBl k := by
        rw [Category.assoc, hgm_fst]
        change α ≫ (UOpens k).ι = ι1 ≫ chartBl1 k ≫ pBl k
        rw [← jPrimeMap_comp_pBl, ← Category.assoc, hα, Category.assoc]
      exact hLHS.trans hRHS.symm
    · have hsndV : chartV k ≫ pullback.snd (A2Sm k).struct (P1Sm k).struct =
          Spec.map (CommRingCat.ofHom
            (Polynomial.aeval (MvPolynomial.X 2 : R3 k) : Polynomial k →ₐ[k] R3 k).toRingHom) ≫
            chartP1_1 k := pullback.lift_snd _ _ _
      have hLHS : (ι1 ≫ Spec.map (CommRingCat.ofHom hR3) ≫ chartV k) ≫
            pullback.snd (A2Sm k).struct (P1Sm k).struct =
          ι1 ≫ chartBl1 k ≫ (f1Hom k).hom := by
        rw [Category.assoc, Category.assoc, hsndV]
        exact congrArg (ι1 ≫ ·) h2_spec
      have hRHS : (αU ≫ g1 ≫ m) ≫ pullback.snd (A2Sm k).struct (P1Sm k).struct =
          ι1 ≫ chartBl1 k ≫ (f1Hom k).hom := by
        rw [Category.assoc, hgm_snd]
        let f1P : Proj (Bhom k) ⟶ (P1Sm k).scheme := (f1Hom k).hom
        change α ≫ jPrimeMap k ≫ f1P = ι1 ≫ chartBl1 k ≫ f1P
        rw [← Category.assoc, hα, Category.assoc]
      exact hLHS.trans hRHS.symm
  have hX1_nzd : (MvPolynomial.X (1 : Fin 2) : R2 k) ∈ nonZeroDivisors (R2 k) :=
    mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (R := k) (1 : Fin 2))
  have : IsDomain (Localization.Away (MvPolynomial.X 1 : R2 k)) :=
    IsLocalization.isDomain_localization (Submonoid.powers_le.mpr hX1_nzd)
  let botLoc : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : R2 k))) :=
    ⟨⊥, Ideal.isPrime_bot⟩
  have hι1_bot : ι1 botLoc = ⟨⊥, Ideal.isPrime_bot⟩ := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap (R2 k) (Localization.Away (MvPolynomial.X 1 : R2 k))) ⊥ = ⊥
    rw [← RingHom.ker_eq_comap_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    exact IsLocalization.injective (Localization.Away (MvPolynomial.X 1 : R2 k))
      (Submonoid.powers_le.mpr hX1_nzd) (hx.trans (map_zero _).symm)
  have hpt := congrArg (fun (f : _ ⟶ prodScheme (A2Sm k) (P1Sm k)) => f botLoc) hcomp_mor
  simp only [Scheme.Hom.comp_apply, hι1_bot] at hpt
  have hmem_graph : g1 (αU botLoc) ∈ graphSet (SmHom.comp (blowupSq k).j' (f1Hom k)) :=
    ⟨αU botLoc, rfl⟩
  rw [← hEq] at hmem_graph
  change m (g1 (αU botLoc)) ∈ W at hmem_graph
  have hη_eq : chartV k (Spec.map (CommRingCat.ofHom hR3) ⟨⊥, Ideal.isPrime_bot⟩) =
      m (g1 (αU botLoc)) := hpt
  rwa [hη_eq]

lemma no_lift_graph_f1 :
    ∀ W : ElemCor (blowupSq k).Y (P1Sm k),
      preimageCorSet (blowupSq k).j W.1 ≠ graphSet (SmHom.comp (blowupSq k).j' (f1Hom k)) := by
  intro W hEq
  have hη_mem : chartV k (Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1,
        MvPolynomial.X 0] : R3 k →ₐ[k] R2 k).toRingHom) ⟨⊥, Ideal.isPrime_bot⟩) ∈ W.1 :=
    chartV_eta_mem k W.1 hEq
  dsimp only [blowupSq] at W hEq
  rcases W.2 with ⟨Wsch, i, hWint, hiClosed, hiRange, hFin, _⟩
  let hR3 : R3 k →+* R2 k :=
    (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1,
      MvPolynomial.X 0] : R3 k →ₐ[k] R2 k).toRingHom
  let hq1 : R3 k →+* Polynomial k :=
    (MvPolynomial.aeval ![(0 : Polynomial k), 0, Polynomial.X] : R3 k →ₐ[k] Polynomial k).toRingHom
  let hq2 : R3 k →+* k :=
    (MvPolynomial.aeval ![(0 : k), 0, 0] : R3 k →ₐ[k] k).toRingHom
  let η : Spec (CommRingCat.of (R3 k)) :=
    Spec.map (CommRingCat.ofHom hR3) ⟨⊥, Ideal.isPrime_bot⟩
  let q1 : Spec (CommRingCat.of (R3 k)) :=
    Spec.map (CommRingCat.ofHom hq1) ⟨⊥, Ideal.isPrime_bot⟩
  let q2 : Spec (CommRingCat.of (R3 k)) :=
    Spec.map (CommRingCat.ofHom hq2) ⟨⊥, Ideal.isPrime_bot⟩
  -- Step 2: `q1 ∈ closure {η}` and `q2 ∈ closure {q1}`
  have hq1_spec : q1 ∈ closure ({η} : Set (Spec (CommRingCat.of (R3 k)))) := by
    let ηP : PrimeSpectrum (R3 k) := η
    let q1P : PrimeSpectrum (R3 k) := q1
    change q1P ∈ closure ({ηP} : Set (PrimeSpectrum (R3 k)))
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
    intro p hp
    have hfac : hq1 = (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] :
        R2 k →ₐ[k] Polynomial k).toRingHom.comp hR3 := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [hq1, hR3, MvPolynomial.algebraMap_eq]
      · intro j; fin_cases j <;> simp [hq1, hR3]
    change hR3 p ∈ (⊥ : Ideal (R2 k)) at hp
    rw [Ideal.mem_bot] at hp
    change hq1 p ∈ (⊥ : Ideal (Polynomial k))
    rw [hfac, RingHom.comp_apply, hp, map_zero, Ideal.mem_bot]
  have hq2_spec : q2 ∈ closure ({q1} : Set (Spec (CommRingCat.of (R3 k)))) := by
    let q1P : PrimeSpectrum (R3 k) := q1
    let q2P : PrimeSpectrum (R3 k) := q2
    change q2P ∈ closure ({q1P} : Set (PrimeSpectrum (R3 k)))
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
    intro p hp
    have hfac : hq2 = (Polynomial.aeval (0 : k) : Polynomial k →ₐ[k] k).toRingHom.comp hq1 := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [hq1, hq2]
      · intro j; fin_cases j <;> simp [hq1, hq2]
    change hq1 p ∈ (⊥ : Ideal (Polynomial k)) at hp
    rw [Ideal.mem_bot] at hp
    change hq2 p ∈ (⊥ : Ideal k)
    rw [hfac, RingHom.comp_apply, hp, map_zero, Ideal.mem_bot]
  -- Step 3: `chartV k q1 ∈ W.1`, `chartV k q2 ∈ closure {chartV k q1} ⊆ W.1`
  have hW_closed : IsClosed W.1 := hiRange ▸ hiClosed.isClosedEmbedding.isClosed_range
  have hq1_cl : chartV k q1 ∈ closure ({chartV k η} : Set (prodScheme (A2Sm k) (P1Sm k))) := by
    have hsub := image_closure_subset_closure_image (Scheme.Hom.continuous (chartV k))
      (s := ({η} : Set (Spec (CommRingCat.of (R3 k)))))
    rw [Set.image_singleton] at hsub
    exact hsub ⟨q1, hq1_spec, rfl⟩
  have hq2_cl : chartV k q2 ∈ closure ({chartV k q1} : Set (prodScheme (A2Sm k) (P1Sm k))) := by
    have hsub := image_closure_subset_closure_image (Scheme.Hom.continuous (chartV k))
      (s := ({q1} : Set (Spec (CommRingCat.of (R3 k)))))
    rw [Set.image_singleton] at hsub
    exact hsub ⟨q2, hq2_spec, rfl⟩
  have hq1_W : chartV k q1 ∈ W.1 :=
    (hW_closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη_mem)) hq1_cl
  have hq2_W : chartV k q2 ∈ W.1 :=
    (hW_closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hq1_W)) hq2_cl
  -- Step 4: `chartV k q1 ≠ chartV k q2`
  have hq_ne : chartV k q1 ≠ chartV k q2 := by
    intro h
    have hsnd : chartV k ≫ pullback.snd (A2Sm k).struct (P1Sm k).struct =
        Spec.map (CommRingCat.ofHom
          (Polynomial.aeval (MvPolynomial.X 2 : R3 k) : Polynomial k →ₐ[k] R3 k).toRingHom) ≫
          chartP1_1 k := pullback.lift_snd _ _ _
    have h1 := congrArg (fun (f : _ ⟶ (P1Sm k).scheme) => f q1) hsnd
    have h2 := congrArg (fun (f : _ ⟶ (P1Sm k).scheme) => f q2) hsnd
    have hchart : chartP1_1 k
        (Spec.map (CommRingCat.ofHom
          (Polynomial.aeval (MvPolynomial.X 2 : R3 k) : Polynomial k →ₐ[k] R3 k).toRingHom) q1) =
        chartP1_1 k
        (Spec.map (CommRingCat.ofHom
          (Polynomial.aeval (MvPolynomial.X 2 : R3 k) : Polynomial k →ₐ[k] R3 k).toRingHom) q2) :=
      (h1.symm.trans (congrArg (pullback.snd (A2Sm k).struct (P1Sm k).struct) h)).trans h2
    have hspec := (chartP1_1 k).isOpenEmbedding.injective hchart
    have hX_in_q2 : (Polynomial.X : Polynomial k) ∈
        (Spec.map (CommRingCat.ofHom
          (Polynomial.aeval (MvPolynomial.X 2 : R3 k) : Polynomial k →ₐ[k] R3 k).toRingHom)
          q2).asIdeal := by
      change hq2 (Polynomial.aeval (MvPolynomial.X 2 : R3 k) Polynomial.X) ∈ (⊥ : Ideal k)
      simp [hq2]
    rw [← hspec] at hX_in_q2
    have hX0 : hq1 (Polynomial.aeval (MvPolynomial.X 2 : R3 k)
        (Polynomial.X : Polynomial k)) = 0 := by
      change hq1 _ ∈ (⊥ : Ideal (Polynomial k)) at hX_in_q2
      exact Ideal.mem_bot.mp hX_in_q2
    rw [Polynomial.aeval_X] at hX0
    have hX0' : hq1 (MvPolynomial.X 2) = Polynomial.X := by simp [hq1]
    exact Polynomial.X_ne_zero (hX0'.symm.trans hX0)
  -- Step 5: Pull back to `Wsch` and apply `not_isFinite_of_strict_specialization_over_maximal`
  rw [← hiRange] at hq1_W hq2_W
  rcases hq1_W with ⟨w1, hw1⟩
  rcases hq2_W with ⟨w2, hw2⟩
  have hw_ne : w1 ≠ w2 := fun h => hq_ne (by rw [← hw1, ← hw2, h])
  have hw_spec : w2 ∈ closure ({w1} : Set Wsch) := by
    rw [hiClosed.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
      Set.mem_preimage, Set.image_singleton, hw1, hw2]
    exact hq2_cl
  have hmax : ((i ≫ pullback.fst (A2Sm k).struct (P1Sm k).struct) w1).asIdeal.IsMaximal := by
    have hfst : chartV k ≫ pullback.fst (A2Sm k).struct (P1Sm k).struct =
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] :
            R2 k →ₐ[k] R3 k).toRingHom) := pullback.lift_fst _ _ _
    have h1 := congrArg (fun (f : _ ⟶ (A2Sm k).scheme) => f q1) hfst
    simp only [Scheme.Hom.comp_apply] at h1
    change (pullback.fst (A2Sm k).struct (P1Sm k).struct (i w1)).asIdeal.IsMaximal
    rw [hw1, h1]
    have hker : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] : R2 k →ₐ[k] R3 k).toRingHom)
        q1).asIdeal = RingHom.ker (ev00 k) := by
      ext r
      change hq1 ((MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] :
          R2 k →ₐ[k] R3 k).toRingHom r) ∈ (⊥ : Ideal (Polynomial k)) ↔ ev00 k r = 0
      rw [Ideal.mem_bot]
      have hh : hq1.comp
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] :
            R2 k →ₐ[k] R3 k).toRingHom = Polynomial.C.comp (ev00 k) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [hq1, ev00, MvPolynomial.algebraMap_eq]
        · intro j; fin_cases j <;> simp [hq1, ev00]
      have hr := RingHom.congr_fun hh r
      simp only [RingHom.comp_apply] at hr
      rw [hr, Polynomial.C_eq_zero]
    have hmax' : (RingHom.ker (ev00 k)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective (ev00 k)
        (fun c => ⟨MvPolynomial.C c, by simp [ev00]⟩)
    exact hker.symm ▸ hmax'
  exact @not_isFinite_of_strict_specialization_over_maximal (CommRingCat.of (R2 k)) Wsch
    (i ≫ pullback.fst (A2Sm k).struct (P1Sm k).struct) hFin w1 w2 hw_ne hw_spec hmax

end Geometry

theorem disproof_aux :
    ¬ (∃ (k : Type) (_ : Field k),
      ∀ (X : SmScheme k),
        ∃ F : ZtrPresheaf k X, SatisfiesCdhBlowupGluing F) := by
  rintro ⟨k, hk, hAll⟩
  obtain ⟨F, hGlue⟩ := hAll (P1Sm k)
  exact not_satisfiesCdhBlowupGluing_of_non_liftable_graph
    (blowupSq k) (f1Hom k) (f2Hom k)
    (iE_comp_f1_eq_iE_comp_f2 k) (graphSet_j'_f1_ne_f2 k) (no_lift_graph_f1 k) F hGlue

end OMA.P_mo_433573

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433573.main) :=
  OMA.P_mo_433573.disproof_aux
