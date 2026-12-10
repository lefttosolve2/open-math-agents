import OMAStatements.S_mo_104336

/-!
Disproof of MathOverflow 104336 via the smooth quadric 4-fold `Q4 ⊂ ℂℙ^5`, its singular hyperplane
section `Y4 = Q4 ∩ {x₅ = 0}` with a single ordinary double point, and its Segre small resolution
`fRes : Ytilde1 ⊂ ℂℙ^11 → Y4` in degree `i = 2`.
-/

namespace MO104336Proof

open CategoryTheory AlgebraicTopology Limits OMA.S_mo_104336

noncomputable def mapChain {α β : Type*} (f : α → β) : (α →₀ ℚ) →ₗ[ℚ] (β →₀ ℚ) :=
  Finsupp.lsum ℚ fun a => Finsupp.lsingle (f a)

@[simp]
lemma mapChain_single {α β : Type*} (f : α → β) (a : α) (q : ℚ) :
    mapChain f (Finsupp.single a q) = Finsupp.single (f a) q := by
  simp [mapChain]

abbrev TopSimplex (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

noncomputable def faceMap {n : ℕ} (i : Fin (n + 2)) : C(TopSimplex n, TopSimplex (n + 1)) :=
  ⟨stdSimplex.map (Fin.succAbove i), stdSimplex.continuous_map (Fin.succAbove i)⟩

abbrev SingChain (Z : Type) [TopologicalSpace Z] (n : ℕ) : Type :=
  C(TopSimplex n, Z) →₀ ℚ

noncomputable def singBoundary (Z : Type) [TopologicalSpace Z] (n : ℕ) :
    SingChain Z (n + 1) →ₗ[ℚ] SingChain Z n :=
  Finsupp.lsum ℚ fun σ =>
    LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (∑ i : Fin (n + 2), (-1 : ℚ) ^ (i : ℕ) • Finsupp.single (σ.comp (faceMap i)) 1)

@[simp]
lemma singBoundary_single {Z : Type} [TopologicalSpace Z] (n : ℕ)
    (σ : C(TopSimplex (n + 1), Z)) (q : ℚ) :
    singBoundary Z n (Finsupp.single σ q) =
      q • ∑ i : Fin (n + 2), (-1 : ℚ) ^ (i : ℕ) • Finsupp.single (σ.comp (faceMap i)) 1 := by
  simp [singBoundary]

noncomputable def singMap {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (n : ℕ) :
    SingChain Z₁ n →ₗ[ℚ] SingChain Z₂ n :=
  mapChain (fun σ : C(TopSimplex n, Z₁) => (⟨f, hf⟩ : C(Z₁, Z₂)).comp σ)

@[simp]
lemma singMap_single {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (n : ℕ) (σ : C(TopSimplex n, Z₁)) (q : ℚ) :
    singMap f hf n (Finsupp.single σ q) = Finsupp.single ((⟨f, hf⟩ : C(Z₁, Z₂)).comp σ) q := by
  simp [singMap]

lemma singMap_id (Z : Type) [TopologicalSpace Z] (n : ℕ) :
    singMap (id : Z → Z) continuous_id n = LinearMap.id := by
  ext σ
  simp [singMap]
  rfl

lemma singMap_comp {Z₁ Z₂ Z₃ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace Z₃] (g : Z₂ → Z₃) (hg : Continuous g) (f : Z₁ → Z₂) (hf : Continuous f)
    (n : ℕ) :
    singMap (g ∘ f) (hg.comp hf) n = (singMap g hg n).comp (singMap f hf n) := by
  ext σ
  simp [singMap]
  rfl

lemma singMap_comm_boundary {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (n : ℕ) (c : SingChain Z₁ (n + 1)) :
    singBoundary Z₂ n (singMap f hf (n + 1) c) = singMap f hf n (singBoundary Z₁ n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ q =>
    simp [singBoundary_single, singMap_single, map_smul, map_sum]

noncomputable def toSingChainQ (Z : Type) [TopologicalSpace Z] (n : ℕ) :
    SingChain Z n →ₗ[ℚ] (singChainQ Z).X n :=
  Finsupp.lsum ℚ fun σ =>
    (SSet.ιChainComplex (TopCat.toSSet.obj (TopCat.of Z))
      ((TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk n))).symm σ) :
      ModuleCat.of ℚ ℚ ⟶ (singChainQ Z).X n).hom

@[simp]
lemma toSingChainQ_single (Z : Type) [TopologicalSpace Z] (n : ℕ)
    (σ : C(TopSimplex n, Z)) (q : ℚ) :
    toSingChainQ Z n (Finsupp.single σ q) =
      (SSet.ιChainComplex (TopCat.toSSet.obj (TopCat.of Z))
        ((TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk n))).symm σ) :
        ModuleCat.of ℚ ℚ ⟶ (singChainQ Z).X n).hom q := by
  dsimp only [toSingChainQ]
  exact Finsupp.lsum_single ℚ (fun σ =>
    (SSet.ιChainComplex (TopCat.toSSet.obj (TopCat.of Z))
      ((TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk n))).symm σ) :
      ModuleCat.of ℚ ℚ ⟶ (singChainQ Z).X n).hom) σ q

noncomputable def fromSingChainQ (Z : Type) [TopologicalSpace Z] (n : ℕ) :
    (singChainQ Z).X n →ₗ[ℚ] SingChain Z n :=
  (Limits.Sigma.desc
    (f := fun _ : (TopCat.toSSet.obj (TopCat.of Z)).obj (Opposite.op (SimplexCategory.mk n)) =>
      ModuleCat.of ℚ ℚ)
    (fun x => ModuleCat.ofHom
      (Finsupp.lsingle
        (TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk n)) x)))).hom

lemma fromSingChainQ_toSingChainQ (Z : Type) [TopologicalSpace Z] (n : ℕ) (c : SingChain Z n) :
    fromSingChainQ Z n (toSingChainQ Z n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ q =>
    rw [toSingChainQ_single]
    let fobj : (TopCat.toSSet.obj (TopCat.of Z)).obj (Opposite.op (SimplexCategory.mk n)) →
        ModuleCat.{0} ℚ := fun _ => ModuleCat.of ℚ ℚ
    let descHom : ∐ fobj ⟶ ModuleCat.of ℚ (SingChain Z n) :=
      Limits.Sigma.desc (f := fobj) fun x =>
        ModuleCat.ofHom
          (Finsupp.lsingle
            (TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk n)) x))
    have h : Sigma.ι fobj
        ((TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk n))).symm σ) ≫
        descHom = ModuleCat.ofHom (Finsupp.lsingle σ) := by
      simp [descHom]
    have hq := congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom h)) q
    change descHom.hom ((Sigma.ι fobj _).hom q) = Finsupp.single σ q
    exact hq

lemma toSingChainQ_fromSingChainQ (Z : Type) [TopologicalSpace Z] (n : ℕ) (x : (singChainQ Z).X n) :
    toSingChainQ Z n (fromSingChainQ Z n x) = x := by
  let fobj : (TopCat.toSSet.obj (TopCat.of Z)).obj (Opposite.op (SimplexCategory.mk n)) →
      ModuleCat.{0} ℚ := fun _ => ModuleCat.of ℚ ℚ
  let descHom : ∐ fobj ⟶ ModuleCat.of ℚ (SingChain Z n) :=
    Limits.Sigma.desc (f := fobj) fun s =>
      ModuleCat.ofHom
        (Finsupp.lsingle
          (TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk n)) s))
  let toHom : ModuleCat.of ℚ (SingChain Z n) ⟶ ∐ fobj :=
    ModuleCat.ofHom (toSingChainQ Z n)
  have hcomp : descHom ≫ toHom = 𝟙 (∐ fobj) := by
    apply Limits.Sigma.hom_ext
    intro s
    rw [← Category.assoc, Category.comp_id]
    have h1 : Sigma.ι fobj s ≫ descHom =
        ModuleCat.ofHom (Finsupp.lsingle
          (TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk n)) s)) :=
      Limits.Sigma.ι_desc (f := fobj) _ s
    rw [h1]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change toSingChainQ Z n (Finsupp.single
      (TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk n)) s) q) =
      (Sigma.ι fobj s).hom q
    rw [toSingChainQ_single, Equiv.symm_apply_apply]
    rfl
  exact congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom hcomp)) x

noncomputable def singChainEquiv (Z : Type) [TopologicalSpace Z] (n : ℕ) :
    SingChain Z n ≃ₗ[ℚ] (singChainQ Z).X n :=
  LinearEquiv.ofLinearMap (toSingChainQ Z n) (fromSingChainQ Z n)
    (LinearMap.ext (toSingChainQ_fromSingChainQ Z n))
    (LinearMap.ext (fromSingChainQ_toSingChainQ Z n))

lemma toSSetObjEquiv_δ {Z : Type} [TopologicalSpace Z] {n : ℕ} (i : Fin (n + 2))
    (σ : C(TopSimplex (n + 1), Z)) :
    TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk n))
      ((TopCat.toSSet.obj (TopCat.of Z)).δ i
        ((TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk (n + 1)))).symm σ)) =
      σ.comp (faceMap i) := by
  ext t
  change σ (stdSimplex.map (SimplexCategory.δ i) t) = σ (stdSimplex.map (Fin.succAbove i) t)
  rfl

lemma toSingChainQ_boundary (Z : Type) [TopologicalSpace Z] (n : ℕ) (c : SingChain Z (n + 1)) :
    ((singChainQ Z).d (n + 1) n).hom (toSingChainQ Z (n + 1) c) =
      toSingChainQ Z n (singBoundary Z n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ q =>
    rw [toSingChainQ_single, singBoundary_single, map_smul, map_sum]
    have hd := SSet.ιChainComplex_d (TopCat.toSSet.obj (TopCat.of Z)) (ModuleCat.of ℚ ℚ)
      ((TopCat.toSSetObjEquiv (TopCat.of Z) (Opposite.op (SimplexCategory.mk (n + 1)))).symm σ)
    have hdq := congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom hd)) q
    change ((SSet.ιChainComplex (TopCat.toSSet.obj (TopCat.of Z)) _ ≫
      ((TopCat.toSSet.obj (TopCat.of Z)).chainComplex (ModuleCat.of ℚ ℚ)).d (n + 1) n).hom q) = _
    rw [hdq]
    simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, toSingChainQ_single]
    have hq : ((TopCat.toSSetObjEquiv (TopCat.of Z)
        (Opposite.op (SimplexCategory.mk n))).symm (σ.comp (faceMap i))) =
        (TopCat.toSSet.obj (TopCat.of Z)).δ i
          ((TopCat.toSSetObjEquiv (TopCat.of Z)
            (Opposite.op (SimplexCategory.mk (n + 1)))).symm σ) := by
      rw [← toSSetObjEquiv_δ i σ, Equiv.symm_apply_apply]
    rw [hq]
    have h1 : ((-1 : ℚ) ^ (i : ℕ)) • (SSet.ιChainComplex (TopCat.toSSet.obj (TopCat.of Z))
        ((TopCat.toSSet.obj (TopCat.of Z)).δ i
          ((TopCat.toSSetObjEquiv (TopCat.of Z)
            (Opposite.op (SimplexCategory.mk (n + 1)))).symm σ)) :
        ModuleCat.of ℚ ℚ ⟶ (singChainQ Z).X n).hom q =
        q • ((-1 : ℚ) ^ (i : ℕ) • (SSet.ιChainComplex (TopCat.toSSet.obj (TopCat.of Z))
        ((TopCat.toSSet.obj (TopCat.of Z)).δ i
          ((TopCat.toSSetObjEquiv (TopCat.of Z)
            (Opposite.op (SimplexCategory.mk (n + 1)))).symm σ)) :
        ModuleCat.of ℚ ℚ ⟶ (singChainQ Z).X n).hom 1) := by
      rw [← map_smul, ← map_smul, ← map_smul]
      congr 1
      ring
    rw [← Int.cast_smul_eq_zsmul ℚ]
    push_cast
    exact h1

lemma toSingChainQ_map {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (n : ℕ) (c : SingChain Z₁ n) :
    ((singChainMapQ f hf).f n).hom (toSingChainQ Z₁ n c) =
      toSingChainQ Z₂ n (singMap f hf n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ q =>
    rw [toSingChainQ_single, singMap_single, toSingChainQ_single]
    have hm := SSet.ι_chainComplexMap_f
      (X := TopCat.toSSet.obj (TopCat.of Z₁)) (Y := TopCat.toSSet.obj (TopCat.of Z₂))
      (f := TopCat.toSSet.map (TopCat.ofHom ⟨f, hf⟩)) (R := ModuleCat.of ℚ ℚ)
      ((TopCat.toSSetObjEquiv (TopCat.of Z₁) (Opposite.op (SimplexCategory.mk n))).symm σ)
    have hmq := congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom hm)) q
    change ((SSet.ιChainComplex (TopCat.toSSet.obj (TopCat.of Z₁)) _ ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf⟩))
        (ModuleCat.of ℚ ℚ)).f n).hom q) = _
    rw [hmq]
    congr 2

lemma singBoundary_comp_singBoundary (Z : Type) [TopologicalSpace Z] (n : ℕ)
    (c : SingChain Z (n + 2)) :
    singBoundary Z n (singBoundary Z (n + 1) c) = 0 := by
  apply (singChainEquiv Z n).injective
  change toSingChainQ Z n (singBoundary Z n (singBoundary Z (n + 1) c)) = 0
  rw [← toSingChainQ_boundary, ← toSingChainQ_boundary]
  have h := (singChainQ Z).d_comp_d (n + 2) (n + 1) n
  exact congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom h)) (toSingChainQ Z (n + 2) c)

noncomputable def singCycles (Z : Type) [TopologicalSpace Z] :
    (k : ℕ) → Submodule ℚ (SingChain Z k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (singBoundary Z k)

noncomputable def singBoundaries (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    Submodule ℚ (SingChain Z k) :=
  LinearMap.range (singBoundary Z k)

lemma singBoundaries_le_singCycles (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    singBoundaries Z k ≤ singCycles Z k := by
  cases k with
  | zero => exact le_top
  | succ k =>
    rintro _ ⟨c, rfl⟩
    exact singBoundary_comp_singBoundary Z k c

noncomputable abbrev SingHom (Z : Type) [TopologicalSpace Z] (k : ℕ) : Type :=
  singCycles Z k ⧸ (singBoundaries Z k).comap (singCycles Z k).subtype

noncomputable def singHomMap {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (k : ℕ) :
    SingHom Z₁ k →ₗ[ℚ] SingHom Z₂ k :=
  Submodule.mapQ _ _
    (LinearMap.codRestrict (singCycles Z₂ k) ((singMap f hf k).comp (singCycles Z₁ k).subtype)
      (fun z => by
        cases k with
        | zero => trivial
        | succ k =>
          change singBoundary Z₂ k (singMap f hf (k + 1) z.1) = 0
          rw [singMap_comm_boundary, z.2, map_zero]))
    (by
      rintro z ⟨c, hc⟩
      dsimp at hc
      refine ⟨singMap f hf (k + 1) c, ?_⟩
      change singBoundary Z₂ k (singMap f hf (k + 1) c) = singMap f hf k z.1
      rw [singMap_comm_boundary, hc])

lemma singHomMap_id (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    singHomMap (id : Z → Z) continuous_id k = LinearMap.id := by
  ext z
  change Submodule.Quotient.mk ⟨singMap id continuous_id k z.1, _⟩ = Submodule.Quotient.mk z
  congr 1
  ext
  simp [singMap_id]

lemma singHomMap_comp {Z₁ Z₂ Z₃ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace Z₃] (g : Z₂ → Z₃) (hg : Continuous g) (f : Z₁ → Z₂) (hf : Continuous f)
    (k : ℕ) :
    singHomMap (g ∘ f) (hg.comp hf) k = (singHomMap g hg k).comp (singHomMap f hf k) := by
  ext z
  have h1 : singMap (g ∘ f) (hg.comp hf) k z.1 = singMap g hg k (singMap f hf k z.1) := by
    rw [singMap_comp]
    rfl
  apply congrArg (Submodule.Quotient.mk : singCycles Z₃ k → SingHom Z₃ k)
  exact Subtype.ext h1

noncomputable def uctEval (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    SingularCohomology Z k →ₗ[ℚ] Module.Dual ℚ (SingHom Z k) :=
  Submodule.liftQ _
    { toFun := fun α =>
        Submodule.liftQ _
          (α.1.comp ((toSingChainQ Z k).comp (singCycles Z k).subtype))
          (by
            rintro z ⟨c, hc⟩
            dsimp at hc
            change α.1 (toSingChainQ Z k z.1) = 0
            rw [← hc, ← toSingChainQ_boundary]
            exact congrFun (congrArg DFunLike.coe α.2) (toSingChainQ Z (k + 1) c))
      map_add' := fun α β => by ext z; rfl
      map_smul' := fun q α => by ext z; rfl }
    (by
      intro α hα
      ext z
      cases k with
      | zero =>
        have h0 : α.1 = 0 := hα
        change α.1 (toSingChainQ Z 0 z.1) = 0
        rw [h0]
        rfl
      | succ k =>
        rcases hα with ⟨β, hβ⟩
        change α.1 (toSingChainQ Z (k + 1) z.1) = 0
        have h1 : α.1 (toSingChainQ Z (k + 1) z.1) =
            β (((singChainQ Z).d (k + 1) k).hom (toSingChainQ Z (k + 1) z.1)) :=
          (congrFun (congrArg DFunLike.coe hβ) (toSingChainQ Z (k + 1) z.1)).symm
        rw [h1, toSingChainQ_boundary, z.2, map_zero, map_zero])

lemma uctEval_bijective (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    Function.Bijective (uctEval Z k) := by
  constructor
  · -- Injective
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H α =>
      change Submodule.Quotient.mk α =
        (0 : singCocycles Z k ⧸ (singCoboundaries Z k).comap (singCocycles Z k).subtype)
      rw [Submodule.Quotient.mk_eq_zero]
      cases k with
      | zero =>
        change α.1 = 0
        ext y
        have h := congrFun (congrArg DFunLike.coe hx)
          (Submodule.Quotient.mk ⟨fromSingChainQ Z 0 y, trivial⟩)
        change α.1 (toSingChainQ Z 0 (fromSingChainQ Z 0 y)) = 0 at h
        rwa [toSingChainQ_fromSingChainQ] at h
      | succ k =>

        have hvan : ∀ y ∈ LinearMap.ker (((singChainQ Z).d (k + 1) k).hom), α.1 y = 0 := by
          intro y hy
          have hcy : fromSingChainQ Z (k + 1) y ∈ singCycles Z (k + 1) := by
            change singBoundary Z k (fromSingChainQ Z (k + 1) y) = 0
            apply (singChainEquiv Z k).injective
            change toSingChainQ Z k (singBoundary Z k (fromSingChainQ Z (k + 1) y)) = 0
            rw [← toSingChainQ_boundary, toSingChainQ_fromSingChainQ]
            exact hy
          have h := congrFun (congrArg DFunLike.coe hx)
            (Submodule.Quotient.mk ⟨fromSingChainQ Z (k + 1) y, hcy⟩)
          change α.1 (toSingChainQ Z (k + 1) (fromSingChainQ Z (k + 1) y)) = 0 at h
          rwa [toSingChainQ_fromSingChainQ] at h

        let d := ((singChainQ Z).d (k + 1) k).hom
        obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker d)
        obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range d)

        let dW : W →ₗ[ℚ] LinearMap.range d :=
          LinearMap.codRestrict (LinearMap.range d) (d.comp W.subtype)
            (fun w => ⟨w.1, rfl⟩)
        have hdW_bij : Function.Bijective dW := by
          constructor
          · intro w₁ w₂ h
            apply Subtype.ext
            have hsub : w₁.1 - w₂.1 ∈ LinearMap.ker d ⊓ W := by
              refine ⟨?_, W.sub_mem w₁.2 w₂.2⟩
              change d (w₁.1 - w₂.1) = 0
              rw [map_sub, sub_eq_zero]
              exact congrArg Subtype.val h
            rw [hW.inf_eq_bot] at hsub
            exact sub_eq_zero.mp hsub
          · rintro ⟨_, ⟨y, rfl⟩⟩
            have hmem : y ∈ LinearMap.ker d ⊔ W := by rw [hW.sup_eq_top]; trivial
            rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, rfl⟩
            refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
            change d w = d (u + w)
            rw [map_add, hu, zero_add]
        let eW : W ≃ₗ[ℚ] LinearMap.range d := LinearEquiv.ofBijective dW hdW_bij
        let projR : (singChainQ Z).X k →ₗ[ℚ] LinearMap.range d :=
          Submodule.projectionOnto _ _ hU
        let β : Module.Dual ℚ ((singChainQ Z).X k) :=
          (α.1.comp W.subtype).comp (eW.symm.toLinearMap.comp projR)
        refine ⟨β, LinearMap.ext fun y => ?_⟩
        have hmem : y ∈ LinearMap.ker d ⊔ W := by rw [hW.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, rfl⟩
        change β (d (u + w)) = α.1 (u + w)
        rw [map_add, hu, zero_add, map_add, hvan u hu, zero_add]
        have hproj : projR (d w) = dW ⟨w, hw⟩ :=
          Submodule.projectionOnto_apply_of_mem_left hU ⟨w, rfl⟩
        change α.1 (eW.symm (projR (d w))).1 = α.1 w
        rw [hproj]
        change α.1 (eW.symm (eW ⟨w, hw⟩)).1 = α.1 w
        rw [eW.symm_apply_apply]
  · -- Surjective
    intro φ
    let K : Submodule ℚ ((singChainQ Z).X k) := (singCycles Z k).map (toSingChainQ Z k)
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl K
    let projK : (singChainQ Z).X k →ₗ[ℚ] K := Submodule.projectionOnto _ _ hW
    let toCyc : K →ₗ[ℚ] singCycles Z k :=
      LinearMap.codRestrict (singCycles Z k) ((fromSingChainQ Z k).comp K.subtype)
        (by
          rintro ⟨_, ⟨z, hz, rfl⟩⟩
          simpa [fromSingChainQ_toSingChainQ] using hz)
    let α : Module.Dual ℚ ((singChainQ Z).X k) :=
      φ.comp ((Submodule.mkQ _).comp (toCyc.comp projK))
    have hα : α ∈ singCocycles Z k := by
      apply LinearMap.ext
      intro c
      change φ (Submodule.Quotient.mk (toCyc (projK (((singChainQ Z).d (k + 1) k).hom c)))) = 0
      have hb : singBoundary Z k (fromSingChainQ Z (k + 1) c) ∈ singCycles Z k :=
        singBoundaries_le_singCycles Z k ⟨fromSingChainQ Z (k + 1) c, rfl⟩
      have hdK : ((singChainQ Z).d (k + 1) k).hom c ∈ K := by
        refine ⟨singBoundary Z k (fromSingChainQ Z (k + 1) c), hb, ?_⟩
        rw [← toSingChainQ_boundary, toSingChainQ_fromSingChainQ]
      have hproj : projK (((singChainQ Z).d (k + 1) k).hom c) = ⟨_, hdK⟩ :=
        Submodule.projectionOnto_apply_of_mem_left hW hdK
      rw [hproj]
      have hbd : toCyc ⟨_, hdK⟩ ∈ (singBoundaries Z k).comap (singCycles Z k).subtype := by
        refine ⟨fromSingChainQ Z (k + 1) c, ?_⟩
        change singBoundary Z k (fromSingChainQ Z (k + 1) c) =
          fromSingChainQ Z k (((singChainQ Z).d (k + 1) k).hom c)
        apply (singChainEquiv Z k).injective
        change toSingChainQ Z k _ = toSingChainQ Z k _
        rw [← toSingChainQ_boundary, toSingChainQ_fromSingChainQ, toSingChainQ_fromSingChainQ]
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hbd, map_zero]
    refine ⟨Submodule.Quotient.mk ⟨α, hα⟩, ?_⟩
    ext z
    change α (toSingChainQ Z k z.1) = φ (Submodule.Quotient.mk z)
    have hzK : toSingChainQ Z k z.1 ∈ K := ⟨z.1, z.2, rfl⟩
    have hproj : projK (toSingChainQ Z k z.1) = ⟨toSingChainQ Z k z.1, hzK⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hW hzK
    change φ (Submodule.Quotient.mk (toCyc (projK (toSingChainQ Z k z.1)))) = _
    rw [hproj]
    congr 2
    apply Subtype.ext
    exact fromSingChainQ_toSingChainQ Z k z.1

noncomputable def uctEquiv (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    SingularCohomology Z k ≃ₗ[ℚ] Module.Dual ℚ (SingHom Z k) :=
  LinearEquiv.ofBijective (uctEval Z k) (uctEval_bijective Z k)

lemma singHomMap_eq_of_homotopy {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {f g : Z₁ → Z₂} (hf : Continuous f) (hg : Continuous g)
    (H : ContinuousMap.Homotopy (⟨f, hf⟩ : C(Z₁, Z₂)) (⟨g, hg⟩ : C(Z₁, Z₂))) (k : ℕ) :
    singHomMap f hf k = singHomMap g hg k := by
  let Ht : TopCat.Homotopy (TopCat.ofHom ⟨f, hf⟩) (TopCat.ofHom ⟨g, hg⟩) := H
  let h : _root_.Homotopy (singChainMapQ f hf) (singChainMapQ g hg) :=
    Ht.singularChainComplexFunctorObjMap (ModuleCat.of ℚ ℚ)
  ext z
  have hfz : singMap f hf k z.1 ∈ singCycles Z₂ k := by
    cases k with
    | zero => trivial
    | succ k => change singBoundary Z₂ k _ = 0; rw [singMap_comm_boundary, z.2, map_zero]
  have hgz : singMap g hg k z.1 ∈ singCycles Z₂ k := by
    cases k with
    | zero => trivial
    | succ k => change singBoundary Z₂ k _ = 0; rw [singMap_comm_boundary, z.2, map_zero]
  change (Submodule.Quotient.mk (⟨singMap f hf k z.1, hfz⟩ : singCycles Z₂ k) : SingHom Z₂ k) =
    Submodule.Quotient.mk ⟨singMap g hg k z.1, hgz⟩
  rw [Submodule.Quotient.eq]
  have hcomm := h.comm k
  have hc := congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom hcomm))
    (toSingChainQ Z₁ k z.1)
  simp only [ModuleCat.hom_add, LinearMap.add_apply] at hc
  rw [toSingChainQ_map, toSingChainQ_map] at hc
  cases k with
  | zero =>
    have hd0 : dNext 0 h.hom = 0 := dNext_eq_zero h.hom 0 (fun hrel => by cases hrel)
    have hp0 : prevD 0 h.hom = h.hom 0 1 ≫ (singChainQ Z₂).d 1 0 :=
      prevD_eq h.hom (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
    rw [hd0, hp0] at hc
    refine ⟨fromSingChainQ Z₂ 1 ((h.hom 0 1).hom (toSingChainQ Z₁ 0 z.1)), ?_⟩
    apply (singChainEquiv Z₂ 0).injective
    change toSingChainQ Z₂ 0 (singBoundary Z₂ 0 _) =
      toSingChainQ Z₂ 0 (singMap f hf 0 z.1 - singMap g hg 0 z.1)
    rw [← toSingChainQ_boundary, toSingChainQ_fromSingChainQ, map_sub]
    have hc' : toSingChainQ Z₂ 0 (singMap f hf 0 z.1) =
        ((singChainQ Z₂).d 1 0).hom ((h.hom 0 1).hom (toSingChainQ Z₁ 0 z.1)) +
          toSingChainQ Z₂ 0 (singMap g hg 0 z.1) := by
      simpa [ModuleCat.hom_comp] using hc
    rw [hc', add_sub_cancel_right]
  | succ k =>
    have hdk : dNext (k + 1) h.hom = (singChainQ Z₁).d (k + 1) k ≫ h.hom k (k + 1) :=
      dNext_eq h.hom (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)
    have hpk : prevD (k + 1) h.hom = h.hom (k + 1) (k + 2) ≫ (singChainQ Z₂).d (k + 2) (k + 1) :=
      prevD_eq h.hom (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) from rfl)
    rw [hdk, hpk] at hc
    refine ⟨fromSingChainQ Z₂ (k + 2) ((h.hom (k + 1) (k + 2)).hom (toSingChainQ Z₁ (k + 1) z.1)),
      ?_⟩
    apply (singChainEquiv Z₂ (k + 1)).injective
    change toSingChainQ Z₂ (k + 1) (singBoundary Z₂ (k + 1) _) =
      toSingChainQ Z₂ (k + 1) (singMap f hf (k + 1) z.1 - singMap g hg (k + 1) z.1)
    rw [← toSingChainQ_boundary, toSingChainQ_fromSingChainQ, map_sub]
    have hdz : ((singChainQ Z₁).d (k + 1) k).hom (toSingChainQ Z₁ (k + 1) z.1) = 0 := by
      rw [toSingChainQ_boundary, z.2, map_zero]
    have hc' : toSingChainQ Z₂ (k + 1) (singMap f hf (k + 1) z.1) =
        (h.hom k (k + 1)).hom (((singChainQ Z₁).d (k + 1) k).hom (toSingChainQ Z₁ (k + 1) z.1)) +
        ((singChainQ Z₂).d (k + 2) (k + 1)).hom
          ((h.hom (k + 1) (k + 2)).hom (toSingChainQ Z₁ (k + 1) z.1)) +
        toSingChainQ Z₂ (k + 1) (singMap g hg (k + 1) z.1) := by
      simpa [ModuleCat.hom_comp] using hc
    rw [hdz, map_zero, zero_add] at hc'
    rw [hc', add_sub_cancel_right]

noncomputable def singHomEquivOfHomotopyEquiv {Z₁ Z₂ : Type} [TopologicalSpace Z₁]
    [TopologicalSpace Z₂] (e : ContinuousMap.HomotopyEquiv Z₁ Z₂) (k : ℕ) :
    SingHom Z₁ k ≃ₗ[ℚ] SingHom Z₂ k :=
  LinearEquiv.ofLinearMap
    (singHomMap e.toFun e.toFun.continuous k)
    (singHomMap e.invFun e.invFun.continuous k)
    (by
      rw [← singHomMap_comp, ← singHomMap_id]
      exact singHomMap_eq_of_homotopy _ continuous_id e.right_inv.some k)
    (by
      rw [← singHomMap_comp, ← singHomMap_id]
      exact singHomMap_eq_of_homotopy _ continuous_id e.left_inv.some k)

noncomputable def singHomEquivOfHomeomorph {Z₁ Z₂ : Type} [TopologicalSpace Z₁]
    [TopologicalSpace Z₂] (e : Z₁ ≃ₜ Z₂) (k : ℕ) :
    SingHom Z₁ k ≃ₗ[ℚ] SingHom Z₂ k :=
  LinearEquiv.ofLinearMap
    (singHomMap e e.continuous k)
    (singHomMap e.symm e.symm.continuous k)
    (by
      rw [← singHomMap_comp]
      have h : (e ∘ e.symm) = id := funext e.apply_symm_apply
      simpa [h] using singHomMap_id Z₂ k)
    (by
      rw [← singHomMap_comp]
      have h : (e.symm ∘ e) = id := funext e.symm_apply_apply
      simpa [h] using singHomMap_id Z₁ k)

abbrev AffSimplex (m k : ℕ) : Type := Fin (k + 1) → TopSimplex m

abbrev AffChain (m k : ℕ) : Type := AffSimplex m k →₀ ℚ

noncomputable def stdVerts (m : ℕ) : AffSimplex m m :=
  fun i => ⟨Pi.single i (1 : ℝ),
    ⟨fun j => by by_cases h : j = i <;> simp [h],
     by simp⟩⟩

noncomputable def realizeAff {m k : ℕ} (v : AffSimplex m k) : C(TopSimplex k, TopSimplex m) :=
  ⟨fun t => ⟨fun j => ∑ i : Fin (k + 1), t.1 i * (v i).1 j,
    ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((v i).2.1 j),
     by
      rw [Finset.sum_comm]
      calc ∑ i : Fin (k + 1), ∑ j : Fin (m + 1), t.1 i * (v i).1 j
          = ∑ i : Fin (k + 1), t.1 i * ∑ j : Fin (m + 1), (v i).1 j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ i : Fin (k + 1), t.1 i * 1 := by
            refine Finset.sum_congr rfl fun i _ => by rw [(v i).2.2]
        _ = 1 := by simp [t.2.2]⟩⟩,
   Continuous.subtype_mk
    (continuous_pi fun j => continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _⟩

lemma realizeAff_stdVerts (m : ℕ) : realizeAff (stdVerts m) = ContinuousMap.id _ := by
  ext t j
  simp [realizeAff, stdVerts, Pi.single_apply]

lemma realizeAff_comp_face {m k : ℕ} (v : AffSimplex m (k + 1)) (i : Fin (k + 2)) :
    (realizeAff v).comp (faceMap i) = realizeAff (v ∘ Fin.succAbove i) := by
  ext t j
  change ∑ a : Fin (k + 2), (stdSimplex.map (Fin.succAbove i) t).1 a * (v a).1 j =
    ∑ x : Fin (k + 1), t.1 x * (v (Fin.succAbove i x)).1 j
  have hmap : ∀ a : Fin (k + 2), (stdSimplex.map (Fin.succAbove i) t).1 a =
      ∑ x : Fin (k + 1) with Fin.succAbove i x = a, t.1 x := fun a => by
    change (stdSimplex.map (Fin.succAbove i) t : Fin (k + 2) → ℝ) a = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    convert rfl
    rfl
  simp_rw [hmap, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Fin.succAbove i) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

noncomputable def affBoundary (m k : ℕ) : AffChain m (k + 1) →ₗ[ℚ] AffChain m k :=
  Finsupp.lsum ℚ fun v =>
    LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (∑ i : Fin (k + 2), (-1 : ℚ) ^ (i : ℕ) • Finsupp.single (v ∘ Fin.succAbove i) 1)

@[simp]
lemma affBoundary_single {m k : ℕ} (v : AffSimplex m (k + 1)) (q : ℚ) :
    affBoundary m k (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), (-1 : ℚ) ^ (i : ℕ) • Finsupp.single (v ∘ Fin.succAbove i) 1 := by
  simp [affBoundary]

noncomputable def evalAff {Z : Type} [TopologicalSpace Z] {m : ℕ}
    (σ : C(TopSimplex m, Z)) (k : ℕ) : AffChain m k →ₗ[ℚ] SingChain Z k :=
  mapChain (fun v : AffSimplex m k => σ.comp (realizeAff v))

@[simp]
lemma evalAff_single {Z : Type} [TopologicalSpace Z] {m k : ℕ}
    (σ : C(TopSimplex m, Z)) (v : AffSimplex m k) (q : ℚ) :
    evalAff σ k (Finsupp.single v q) = Finsupp.single (σ.comp (realizeAff v)) q := by
  simp [evalAff]

lemma evalAff_boundary {Z : Type} [TopologicalSpace Z] {m k : ℕ}
    (σ : C(TopSimplex m, Z)) (c : AffChain m (k + 1)) :
    singBoundary Z k (evalAff σ (k + 1) c) = evalAff σ k (affBoundary m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    simp only [evalAff_single, singBoundary_single, affBoundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [ContinuousMap.comp_assoc, realizeAff_comp_face]

noncomputable def affCone {m k : ℕ} (b : TopSimplex m) :
    AffChain m k →ₗ[ℚ] AffChain m (k + 1) :=
  mapChain (fun v : AffSimplex m k => Fin.cons b v)

@[simp]
lemma affCone_single {m k : ℕ} (b : TopSimplex m) (v : AffSimplex m k) (q : ℚ) :
    affCone b (Finsupp.single v q) = Finsupp.single (Fin.cons b v) q := by
  simp [affCone]

noncomputable def affAug (m : ℕ) : AffChain m 0 →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ fun _ => LinearMap.id

@[simp]
lemma affAug_single {m : ℕ} (v : AffSimplex m 0) (q : ℚ) :
    affAug m (Finsupp.single v q) = q := by
  simp [affAug]

lemma affBoundary_affCone_zero {m : ℕ} (b : TopSimplex m) (c : AffChain m 0) :
    affBoundary m 0 (affCone b c) = c - affAug m c • Finsupp.single (fun _ => b) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_smul]; abel
  | single v q =>
    rw [affCone_single, affBoundary_single, affAug_single, Fin.sum_univ_two]
    have h0 : (Fin.cons b v : AffSimplex m 1) ∘ Fin.succAbove 0 = v := by
      ext i; simp
    have h1 : (Fin.cons b v : AffSimplex m 1) ∘ Fin.succAbove 1 = fun _ => b := by
      ext i; fin_cases i; simp [Fin.succAbove]
    rw [h0, h1]
    simp [Finsupp.smul_single, sub_eq_add_neg]

lemma affBoundary_affCone_succ {m k : ℕ} (b : TopSimplex m) (c : AffChain m (k + 1)) :
    affBoundary m (k + 1) (affCone b c) = c - affCone b (affBoundary m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]; abel
  | single v q =>
    rw [affCone_single, affBoundary_single, affBoundary_single, map_smul, map_sum,
      Fin.sum_univ_succ]
    have h0 : (Fin.cons b v : AffSimplex m (k + 2)) ∘ Fin.succAbove 0 = v := by
      ext i; simp
    have hs : ∀ i : Fin (k + 2),
        (Fin.cons b v : AffSimplex m (k + 2)) ∘ Fin.succAbove i.succ =
          Fin.cons b (v ∘ Fin.succAbove i) := by
      intro i; ext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Fin.succAbove]
      · simp only [Function.comp_apply, Fin.succAbove, Fin.cons_succ]
        by_cases h : j'.castSucc < i <;> simp [h]
    rw [h0]
    simp_rw [hs, map_smul, affCone_single, Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
      pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, smul_add, smul_neg,
      Finsupp.smul_single, smul_eq_mul, mul_one, sub_eq_add_neg]

lemma affAug_affBoundary {m : ℕ} (c : AffChain m 1) :
    affAug m (affBoundary m 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, Fin.sum_univ_two, map_smul, map_add, map_smul, map_smul,
      affAug_single, affAug_single]
    norm_num

noncomputable def bary {m k : ℕ} (v : AffSimplex m k) : TopSimplex m :=
  ⟨fun j => (∑ i : Fin (k + 1), (v i).1 j) / (k + 1 : ℝ),
   ⟨fun j => div_nonneg (Finset.sum_nonneg fun i _ => (v i).2.1 j) (by positivity),
    by
      rw [← Finset.sum_div, Finset.sum_comm]
      have h : ∑ i : Fin (k + 1), ∑ j : Fin (m + 1), (v i).1 j = (k + 1 : ℝ) := by
        simp [fun i => (v i).2.2]
      rw [h, div_self (by positivity)]⟩⟩

noncomputable def sdAff (m : ℕ) : (k : ℕ) → AffChain m k →ₗ[ℚ] AffChain m k
  | 0 => LinearMap.id
  | k + 1 => Finsupp.lsum ℚ fun v =>
      LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
        (affCone (bary v) (sdAff m k (affBoundary m k (Finsupp.single v 1))))

lemma succAbove_succAbove_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (hle : i ≤ j.castSucc) (x : Fin n) :
    i.succAbove (j.succAbove x) = j.succ.succAbove (i.castPred
      (Fin.ne_last_of_lt (lt_of_le_of_lt hle j.castSucc_lt_last)) |>.succAbove x) := by
  simp only [Fin.succAbove, Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ,
    Fin.coe_castPred] at hle ⊢
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

lemma affBoundary_comp_affBoundary (m k : ℕ) (c : AffChain m (k + 2)) :
    affBoundary m k (affBoundary m (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    simp only [affBoundary_single, map_smul, map_sum, smul_eq_zero]
    right
    simp_rw [Finset.smul_sum, smul_smul, one_mul]
    rw [← Finset.sum_product']
    have hinv : ∀ p : Fin (k + 3) × Fin (k + 2),
        let p' : Fin (k + 3) × Fin (k + 2) :=
          if h : p.2.castSucc < p.1 then
            (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt h))
          else
            (p.2.succ, p.1.castPred (Fin.ne_last_of_lt
              (lt_of_le_of_lt (not_lt.mp h) p.2.castSucc_lt_last)))
        (if h' : p'.2.castSucc < p'.1 then
            (p'.2.castSucc, p'.1.pred (Fin.ne_zero_of_lt h'))
          else
            (p'.2.succ, p'.1.castPred (Fin.ne_last_of_lt
              (lt_of_le_of_lt (not_lt.mp h') p'.2.castSucc_lt_last)))) = p ∧
        ((-1 : ℚ) ^ (p'.1 : ℕ) * (-1 : ℚ) ^ (p'.2 : ℕ)) •
          Finsupp.single ((w ∘ Fin.succAbove p'.1) ∘ Fin.succAbove p'.2) (1 : ℚ) =
        - (((-1 : ℚ) ^ (p.1 : ℕ) * (-1 : ℚ) ^ (p.2 : ℕ)) •
          Finsupp.single ((w ∘ Fin.succAbove p.1) ∘ Fin.succAbove p.2) (1 : ℚ)) := by
      intro ⟨i, j⟩
      by_cases h : j.castSucc < i
      · have hnot : ¬ (i.pred (Fin.ne_zero_of_lt h)).castSucc < j.castSucc := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at h ⊢
          omega
        refine ⟨?_, ?_⟩
        · simp only [h, ↓reduceDIte, hnot]
          ext
          · simp
          · simp
        · simp only [h, ↓reduceDIte]
          have hface : (w ∘ Fin.succAbove j.castSucc) ∘
              Fin.succAbove (i.pred (Fin.ne_zero_of_lt h)) =
              (w ∘ Fin.succAbove i) ∘ Fin.succAbove j := by
            funext x
            change w (j.castSucc.succAbove ((i.pred _).succAbove x)) =
              w (i.succAbove (j.succAbove x))
            congr 1
            have hle : j.castSucc ≤ (i.pred (Fin.ne_zero_of_lt h)).castSucc := by
              simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at h ⊢
              omega
            have hs := succAbove_succAbove_le hle x
            have his : (i.pred (Fin.ne_zero_of_lt h)).succ = i := Fin.succ_pred _ _
            simpa [his] using hs
          rw [hface, ← neg_smul]
          congr 1
          have hi0 : 1 ≤ (i : ℕ) := by
            simp only [Fin.lt_def, Fin.val_castSucc] at h; omega
          have hpow : (i : ℕ) = (i.pred (Fin.ne_zero_of_lt h) : ℕ) + 1 := by
            simp [Fin.val_pred]; omega
          rw [Fin.val_castSucc, hpow, pow_succ]
          ring
      · have hle : i ≤ j.castSucc := not_lt.mp h
        have hlt' : (i.castPred (Fin.ne_last_of_lt
            (lt_of_le_of_lt hle j.castSucc_lt_last))).castSucc < j.succ := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ,
            Fin.le_def] at hle ⊢
          omega
        refine ⟨?_, ?_⟩
        · simp only [h, ↓reduceDIte, hlt']
          ext <;> simp
        · simp only [h, ↓reduceDIte]
          have hface : (w ∘ Fin.succAbove j.succ) ∘
              Fin.succAbove (i.castPred (Fin.ne_last_of_lt
                (lt_of_le_of_lt hle j.castSucc_lt_last))) =
              (w ∘ Fin.succAbove i) ∘ Fin.succAbove j := by
            funext x
            change w (j.succ.succAbove ((i.castPred _).succAbove x)) =
              w (i.succAbove (j.succAbove x))
            congr 1
            exact (succAbove_succAbove_le hle x).symm
          rw [hface, ← neg_smul]
          congr 1
          rw [Fin.val_succ, Fin.coe_castPred, pow_succ]
          ring
    let f : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) := fun p =>
      if h : p.2.castSucc < p.1 then
        (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt h))
      else
        (p.2.succ, p.1.castPred (Fin.ne_last_of_lt
          (lt_of_le_of_lt (not_lt.mp h) p.2.castSucc_lt_last)))
    let g : Fin (k + 3) × Fin (k + 2) → AffChain m k := fun p =>
      ((-1 : ℚ) ^ (p.1 : ℕ) * (-1 : ℚ) ^ (p.2 : ℕ)) •
        Finsupp.single ((w ∘ Fin.succAbove p.1) ∘ Fin.succAbove p.2) (1 : ℚ)
    have hsum : ∑ p, g (f p) = ∑ p, g p :=
      Fintype.sum_equiv
        { toFun := f, invFun := f,
          left_inv := fun p => (hinv p).1,
          right_inv := fun p => (hinv p).1 } (fun p => g (f p)) g (fun _ => rfl)
    have hneg : ∑ p, g (f p) = - ∑ p, g p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => (hinv p).2
    have h2 : (2 : ℚ) • ∑ p, g p = 0 := by
      rw [two_smul]
      calc ∑ p, g p + ∑ p, g p = ∑ p, g p + ∑ p, g (f p) := by rw [hsum]
        _ = ∑ p, g p + (- ∑ p, g p) := by rw [hneg]
        _ = 0 := add_neg_cancel _
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp h2).resolve_left h2ne

lemma sdAff_zero_apply (m : ℕ) (c : AffChain m 0) : sdAff m 0 c = c := rfl

lemma sdAff_succ_single (m k : ℕ) (v : AffSimplex m (k + 1)) (q : ℚ) :
    sdAff m (k + 1) (Finsupp.single v q) =
      q • affCone (bary v) (sdAff m k (affBoundary m k (Finsupp.single v 1))) := by
  change (Finsupp.lsum ℚ fun v =>
    LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (affCone (bary v) (sdAff m k (affBoundary m k (Finsupp.single v 1)))))
    (Finsupp.single v q) = _
  rw [Finsupp.lsum_single]
  rfl

lemma sdAff_comm_boundary (m : ℕ) : ∀ (k : ℕ) (c : AffChain m (k + 1)),
    affBoundary m k (sdAff m (k + 1) c) = sdAff m k (affBoundary m k c)
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v q =>
      rw [sdAff_succ_single, map_smul, affBoundary_affCone_zero, sdAff_zero_apply,
        affAug_affBoundary, zero_smul, sub_zero, sdAff_zero_apply, ← map_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v q =>
      rw [sdAff_succ_single, map_smul, affBoundary_affCone_succ, sdAff_comm_boundary m k,
        affBoundary_comp_affBoundary, map_zero, map_zero, sub_zero, ← map_smul, ← map_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]

noncomputable def TAff (m : ℕ) : (k : ℕ) → AffChain m k →ₗ[ℚ] AffChain m (k + 1)
  | 0 => 0
  | k + 1 => Finsupp.lsum ℚ fun v =>
      LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
        (affCone (bary v)
          (Finsupp.single v 1 - sdAff m (k + 1) (Finsupp.single v 1) -
            TAff m k (affBoundary m k (Finsupp.single v 1))))

lemma TAff_zero_apply (m : ℕ) (c : AffChain m 0) : TAff m 0 c = 0 := rfl

lemma TAff_succ_single (m k : ℕ) (v : AffSimplex m (k + 1)) (q : ℚ) :
    TAff m (k + 1) (Finsupp.single v q) =
      q • affCone (bary v)
        (Finsupp.single v 1 - sdAff m (k + 1) (Finsupp.single v 1) -
          TAff m k (affBoundary m k (Finsupp.single v 1))) := by
  change (Finsupp.lsum ℚ fun v =>
    LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (affCone (bary v)
        (Finsupp.single v 1 - sdAff m (k + 1) (Finsupp.single v 1) -
          TAff m k (affBoundary m k (Finsupp.single v 1)))))
    (Finsupp.single v q) = _
  rw [Finsupp.lsum_single]
  rfl

lemma TAff_homotopy (m : ℕ) : ∀ (k : ℕ) (c : AffChain m k),
    (match k with
      | 0 => affBoundary m 0 (TAff m 0 c)
      | k + 1 => affBoundary m (k + 1) (TAff m (k + 1) c) + TAff m k (affBoundary m k c)) =
      c - sdAff m k c
  | 0, c => by simp [TAff_zero_apply, sdAff_zero_apply]
  | 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      calc _ = (affBoundary m 1 (TAff m 1 x) + TAff m 0 (affBoundary m 0 x)) +
              (affBoundary m 1 (TAff m 1 y) + TAff m 0 (affBoundary m 0 y)) := by abel
        _ = (x - sdAff m 1 x) + (y - sdAff m 1 y) := by rw [hx, hy]
        _ = x + y - (sdAff m 1 x + sdAff m 1 y) := by abel
    | single v q =>
      dsimp only
      rw [TAff_succ_single, TAff_zero_apply, TAff_zero_apply, add_zero, sub_zero, map_smul,
        affBoundary_affCone_succ, map_sub, sdAff_comm_boundary, sdAff_zero_apply, sub_self,
        map_zero, sub_zero, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, ← map_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  | k + 2, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      calc _ = (affBoundary m (k + 2) (TAff m (k + 2) x) +
                TAff m (k + 1) (affBoundary m (k + 1) x)) +
              (affBoundary m (k + 2) (TAff m (k + 2) y) +
                TAff m (k + 1) (affBoundary m (k + 1) y)) := by abel
        _ = (x - sdAff m (k + 2) x) + (y - sdAff m (k + 2) y) := by rw [hx, hy]
        _ = x + y - (sdAff m (k + 2) x + sdAff m (k + 2) y) := by abel
    | single v q =>
      dsimp only
      rw [TAff_succ_single, map_smul, affBoundary_affCone_succ, map_sub, map_sub, map_sub,
        sdAff_comm_boundary]
      have ih := TAff_homotopy m (k + 1) (affBoundary m (k + 1) (Finsupp.single v 1))
      dsimp only at ih
      rw [affBoundary_comp_affBoundary, map_zero, add_zero] at ih
      rw [ih, sub_self, sub_zero, smul_sub, smul_sub]
      have h1 : q • TAff m (k + 1) (affBoundary m (k + 1) (Finsupp.single v 1)) =
          TAff m (k + 1) (affBoundary m (k + 1) (Finsupp.single v q)) := by
        rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      have h2 : q • sdAff m (k + 2) (Finsupp.single v 1) =
          sdAff m (k + 2) (Finsupp.single v q) := by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, h2, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel

noncomputable def mapAff {m r : ℕ} (w : AffSimplex m r) (k : ℕ) :
    AffChain r k →ₗ[ℚ] AffChain m k :=
  mapChain (fun v : AffSimplex r k => fun i => realizeAff w (v i))

@[simp]
lemma mapAff_single {m r k : ℕ} (w : AffSimplex m r) (v : AffSimplex r k) (q : ℚ) :
    mapAff w k (Finsupp.single v q) = Finsupp.single (fun i => realizeAff w (v i)) q := by
  simp [mapAff]

lemma realizeAff_comp {m r k : ℕ} (w : AffSimplex m r) (v : AffSimplex r k) :
    (realizeAff w).comp (realizeAff v) = realizeAff (fun i => realizeAff w (v i)) := by
  ext t j
  change ∑ a : Fin (r + 1), (∑ i : Fin (k + 1), t.1 i * (v i).1 a) * (w a).1 j =
    ∑ i : Fin (k + 1), t.1 i * (∑ a : Fin (r + 1), (v i).1 a * (w a).1 j)
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma realizeAff_bary {m r k : ℕ} (w : AffSimplex m r) (v : AffSimplex r k) :
    realizeAff w (bary v) = bary (fun i => realizeAff w (v i)) := by
  ext j
  change ∑ a : Fin (r + 1), ((∑ i : Fin (k + 1), (v i).1 a) / (k + 1 : ℝ)) * (w a).1 j =
    (∑ i : Fin (k + 1), ∑ a : Fin (r + 1), (v i).1 a * (w a).1 j) / (k + 1 : ℝ)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma mapAff_affCone {m r k : ℕ} (w : AffSimplex m r) (b : TopSimplex r) (c : AffChain r k) :
    mapAff w (k + 1) (affCone b c) = affCone (realizeAff w b) (mapAff w k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    simp only [affCone_single, mapAff_single]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma mapAff_affBoundary {m r k : ℕ} (w : AffSimplex m r) (c : AffChain r (k + 1)) :
    mapAff w k (affBoundary r k c) = affBoundary m k (mapAff w (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    simp only [affBoundary_single, mapAff_single, map_smul, map_sum]
    rfl

lemma mapAff_sdAff {m r : ℕ} (w : AffSimplex m r) : ∀ (k : ℕ) (c : AffChain r k),
    mapAff w k (sdAff r k c) = sdAff m k (mapAff w k c)
  | 0, c => rfl
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v q =>
      rw [sdAff_succ_single, mapAff_single, sdAff_succ_single, map_smul, mapAff_affCone,
        realizeAff_bary, mapAff_sdAff w k, mapAff_affBoundary, mapAff_single]

lemma mapAff_TAff {m r : ℕ} (w : AffSimplex m r) : ∀ (k : ℕ) (c : AffChain r k),
    mapAff w (k + 1) (TAff r k c) = TAff m k (mapAff w k c)
  | 0, c => by simp [TAff_zero_apply]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v q =>
      rw [TAff_succ_single, mapAff_single, TAff_succ_single, map_smul, mapAff_affCone,
        realizeAff_bary, map_sub, map_sub, map_sub, mapAff_single, mapAff_sdAff, mapAff_single,
        mapAff_TAff w k, mapAff_affBoundary, mapAff_single, ← map_sub]

lemma evalAff_mapAff {Z : Type} [TopologicalSpace Z] {m r k : ℕ}
    (σ : C(TopSimplex m, Z)) (w : AffSimplex m r) (c : AffChain r k) :
    evalAff (σ.comp (realizeAff w)) k c = evalAff σ k (mapAff w k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [evalAff_single, mapAff_single, evalAff_single, ContinuousMap.comp_assoc, realizeAff_comp]

noncomputable def sdSing (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    SingChain Z k →ₗ[ℚ] SingChain Z k :=
  Finsupp.lsum ℚ fun σ =>
    LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (evalAff σ k (sdAff k k (Finsupp.single (stdVerts k) 1)))

@[simp]
lemma sdSing_single {Z : Type} [TopologicalSpace Z] (k : ℕ)
    (σ : C(TopSimplex k, Z)) (q : ℚ) :
    sdSing Z k (Finsupp.single σ q) =
      q • evalAff σ k (sdAff k k (Finsupp.single (stdVerts k) 1)) := by
  simp [sdSing]

noncomputable def TSing (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    SingChain Z k →ₗ[ℚ] SingChain Z (k + 1) :=
  Finsupp.lsum ℚ fun σ =>
    LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (evalAff σ (k + 1) (TAff k k (Finsupp.single (stdVerts k) 1)))

@[simp]
lemma TSing_single {Z : Type} [TopologicalSpace Z] (k : ℕ)
    (σ : C(TopSimplex k, Z)) (q : ℚ) :
    TSing Z k (Finsupp.single σ q) =
      q • evalAff σ (k + 1) (TAff k k (Finsupp.single (stdVerts k) 1)) := by
  simp [TSing]

lemma singMap_evalAff {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) {m k : ℕ} (σ : C(TopSimplex m, Z₁)) (c : AffChain m k) :
    singMap f hf k (evalAff σ k c) = evalAff ((⟨f, hf⟩ : C(Z₁, Z₂)).comp σ) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [evalAff_single, singMap_single, evalAff_single, ContinuousMap.comp_assoc]

lemma sdSing_natural {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (k : ℕ) (c : SingChain Z₁ k) :
    singMap f hf k (sdSing Z₁ k c) = sdSing Z₂ k (singMap f hf k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ q =>
    rw [sdSing_single, singMap_single, sdSing_single, map_smul, singMap_evalAff]

lemma TSing_natural {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (k : ℕ) (c : SingChain Z₁ k) :
    singMap f hf (k + 1) (TSing Z₁ k c) = TSing Z₂ k (singMap f hf k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ q =>
    rw [TSing_single, singMap_single, TSing_single, map_smul, singMap_evalAff]

lemma realizeAff_stdVerts_comp_succAbove {k : ℕ} (i : Fin (k + 2)) :
    realizeAff (stdVerts (k + 1) ∘ Fin.succAbove i) = faceMap i := by
  rw [← realizeAff_comp_face, realizeAff_stdVerts, ContinuousMap.id_comp]

lemma mapAff_stdVerts_face {k : ℕ} (i : Fin (k + 2)) :
    mapAff (stdVerts (k + 1) ∘ Fin.succAbove i) k (Finsupp.single (stdVerts k) 1) =
      Finsupp.single (stdVerts (k + 1) ∘ Fin.succAbove i) 1 := by
  rw [mapAff_single]
  congr 1
  funext j
  ext a
  change (∑ x : Fin (k + 1), (stdVerts k j).1 x * (stdVerts (k + 1) (i.succAbove x)).1 a) =
    (stdVerts (k + 1) (i.succAbove j)).1 a
  rw [Finset.sum_eq_single j]
  · simp [stdVerts, Pi.single_apply]
  · intro x _ hx; simp [stdVerts, Pi.single_apply, hx]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma sdSing_comm_boundary (Z : Type) [TopologicalSpace Z] (k : ℕ) (c : SingChain Z (k + 1)) :
    singBoundary Z k (sdSing Z (k + 1) c) = sdSing Z k (singBoundary Z k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ q =>
    rw [sdSing_single, singBoundary_single, map_smul, map_smul, map_sum, evalAff_boundary,
      sdAff_comm_boundary, affBoundary_single, one_smul, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, sdSing_single, one_smul]
    congr 1
    rw [← realizeAff_stdVerts_comp_succAbove i, evalAff_mapAff, mapAff_sdAff,
      mapAff_stdVerts_face]

lemma TSing_homotopy (Z : Type) [TopologicalSpace Z] : ∀ (k : ℕ) (c : SingChain Z k),
    (match k with
      | 0 => singBoundary Z 0 (TSing Z 0 c)
      | k + 1 => singBoundary Z (k + 1) (TSing Z (k + 1) c) + TSing Z k (singBoundary Z k c)) =
      c - sdSing Z k c
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]; abel
    | single σ q =>
      simp only [TSing_single, sdSing_single, TAff_zero_apply, sdAff_zero_apply, map_zero,
        smul_zero, evalAff_single, realizeAff_stdVerts, ContinuousMap.comp_id, Finsupp.smul_single,
        smul_eq_mul, mul_one, sub_self]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      calc _ = (singBoundary Z (k + 1) (TSing Z (k + 1) x) + TSing Z k (singBoundary Z k x)) +
              (singBoundary Z (k + 1) (TSing Z (k + 1) y) + TSing Z k (singBoundary Z k y)) := by
            abel
        _ = (x - sdSing Z (k + 1) x) + (y - sdSing Z (k + 1) y) := by rw [hx, hy]
        _ = x + y - (sdSing Z (k + 1) x + sdSing Z (k + 1) y) := by abel
    | single σ q =>
      dsimp only
      rw [TSing_single, singBoundary_single, sdSing_single, map_smul, evalAff_boundary, map_smul]
      have hT : TSing Z k (∑ i : Fin (k + 2),
          (-1 : ℚ) ^ (i : ℕ) • Finsupp.single (σ.comp (faceMap i)) 1) =
          evalAff σ (k + 1) (TAff (k + 1) k (affBoundary (k + 1) k
            (Finsupp.single (stdVerts (k + 1)) 1))) := by
        rw [affBoundary_single, one_smul, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, map_smul, TSing_single, one_smul]
        congr 1
        rw [← realizeAff_stdVerts_comp_succAbove i, evalAff_mapAff, mapAff_TAff,
          mapAff_stdVerts_face]
      rw [hT, ← smul_add, ← map_add]
      have haff := TAff_homotopy (k + 1) (k + 1) (Finsupp.single (stdVerts (k + 1)) 1)
      dsimp only at haff
      rw [haff, map_sub, evalAff_single, realizeAff_stdVerts, ContinuousMap.comp_id, smul_sub,
        Finsupp.smul_single, smul_eq_mul, mul_one]

noncomputable def sdSingIter (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    ℕ → (SingChain Z k →ₗ[ℚ] SingChain Z k)
  | 0 => LinearMap.id
  | r + 1 => (sdSing Z k).comp (sdSingIter Z k r)

noncomputable def TSingIter (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    ℕ → (SingChain Z k →ₗ[ℚ] SingChain Z (k + 1))
  | 0 => 0
  | r + 1 => TSingIter Z k r + (TSing Z k).comp (sdSingIter Z k r)

lemma sdSingIter_comm_boundary (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    ∀ (r : ℕ) (c : SingChain Z (k + 1)),
      singBoundary Z k (sdSingIter Z (k + 1) r c) = sdSingIter Z k r (singBoundary Z k c)
  | 0, _ => rfl
  | r + 1, c => by
    change singBoundary Z k (sdSing Z (k + 1) (sdSingIter Z (k + 1) r c)) =
      sdSing Z k (sdSingIter Z k r (singBoundary Z k c))
    rw [sdSing_comm_boundary, sdSingIter_comm_boundary Z k r c]

lemma sdSingIter_natural {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (k : ℕ) :
    ∀ (r : ℕ) (c : SingChain Z₁ k),
      singMap f hf k (sdSingIter Z₁ k r c) = sdSingIter Z₂ k r (singMap f hf k c)
  | 0, _ => rfl
  | r + 1, c => by
    change singMap f hf k (sdSing Z₁ k (sdSingIter Z₁ k r c)) =
      sdSing Z₂ k (sdSingIter Z₂ k r (singMap f hf k c))
    rw [sdSing_natural, sdSingIter_natural f hf k r c]

lemma TSingIter_natural {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (k : ℕ) :
    ∀ (r : ℕ) (c : SingChain Z₁ k),
      singMap f hf (k + 1) (TSingIter Z₁ k r c) = TSingIter Z₂ k r (singMap f hf k c)
  | 0, _ => by simp [TSingIter]
  | r + 1, c => by
    change singMap f hf (k + 1) (TSingIter Z₁ k r c + TSing Z₁ k (sdSingIter Z₁ k r c)) =
      TSingIter Z₂ k r (singMap f hf k c) + TSing Z₂ k (sdSingIter Z₂ k r (singMap f hf k c))
    rw [map_add, TSingIter_natural f hf k r c, TSing_natural, sdSingIter_natural]

lemma TSingIter_homotopy (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    ∀ (r : ℕ) (c : SingChain Z k),
      (match k with
        | 0 => singBoundary Z 0 (TSingIter Z 0 r c)
        | k + 1 => singBoundary Z (k + 1) (TSingIter Z (k + 1) r c) +
            TSingIter Z k r (singBoundary Z k c)) =
        c - sdSingIter Z k r c
  | 0, c => by cases k <;> simp [TSingIter, sdSingIter]
  | r + 1, c => by
    cases k with
    | zero =>
      dsimp only
      change singBoundary Z 0 (TSingIter Z 0 r c + TSing Z 0 (sdSingIter Z 0 r c)) =
        c - sdSing Z 0 (sdSingIter Z 0 r c)
      have h1 := TSingIter_homotopy Z 0 r c
      have h2 := TSing_homotopy Z 0 (sdSingIter Z 0 r c)
      dsimp only at h1 h2
      rw [map_add, h1, h2]
      abel
    | succ k =>
      dsimp only
      change singBoundary Z (k + 1)
          (TSingIter Z (k + 1) r c + TSing Z (k + 1) (sdSingIter Z (k + 1) r c)) +
          (TSingIter Z k r (singBoundary Z k c) +
            TSing Z k (sdSingIter Z k r (singBoundary Z k c))) =
        c - sdSing Z (k + 1) (sdSingIter Z (k + 1) r c)
      rw [map_add, ← sdSingIter_comm_boundary Z k r c]
      have h1 := TSingIter_homotopy Z (k + 1) r c
      dsimp only at h1
      have h2 := TSing_homotopy Z (k + 1) (sdSingIter Z (k + 1) r c)
      dsimp only at h2
      calc _ = (singBoundary Z (k + 1) (TSingIter Z (k + 1) r c) +
              TSingIter Z k r (singBoundary Z k c)) +
            (singBoundary Z (k + 1) (TSing Z (k + 1) (sdSingIter Z (k + 1) r c)) +
              TSing Z k (singBoundary Z k (sdSingIter Z (k + 1) r c))) := by abel
        _ = (c - sdSingIter Z (k + 1) r c) +
            (sdSingIter Z (k + 1) r c - sdSing Z (k + 1) (sdSingIter Z (k + 1) r c)) := by
          rw [h1, h2]
        _ = c - sdSing Z (k + 1) (sdSingIter Z (k + 1) r c) := by abel

def affInHull {m r : ℕ} (u : AffSimplex m r) (x : TopSimplex m) : Prop :=
  ∀ (s : TopSimplex m) (D : ℝ), 0 ≤ D → (∀ i, dist (u i) s ≤ D) → dist x s ≤ D

def affDiam {m k : ℕ} (v : AffSimplex m k) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ i₁ i₂, dist (v i₁) (v i₂) ≤ D

lemma dist_topSimplex_le_iff {m : ℕ} (x y : TopSimplex m) {D : ℝ} (hD : 0 ≤ D) :
    dist x y ≤ D ↔ ∀ j : Fin (m + 1), |x.1 j - y.1 j| ≤ D := by
  change dist x.1 y.1 ≤ D ↔ _
  rw [dist_pi_le_iff hD]
  simp [Real.dist_eq]

lemma realizeAff_dist_le {m k : ℕ} (v : AffSimplex m k) (t : TopSimplex k)
    (s : TopSimplex m) {D : ℝ} (hD : 0 ≤ D) (hv : ∀ i, dist (v i) s ≤ D) :
    dist (realizeAff v t) s ≤ D := by
  rw [dist_topSimplex_le_iff _ _ hD]
  intro j
  have hsub : (realizeAff v t).1 j - s.1 j =
      ∑ i : Fin (k + 1), t.1 i * ((v i).1 j - s.1 j) := by
    simp only [realizeAff, ContinuousMap.coe_mk, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      t.2.2, one_mul]
  rw [hsub]
  calc |∑ i : Fin (k + 1), t.1 i * ((v i).1 j - s.1 j)|
      ≤ ∑ i : Fin (k + 1), |t.1 i * ((v i).1 j - s.1 j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (k + 1), t.1 i * |(v i).1 j - s.1 j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.2.1 i)]
    _ ≤ ∑ i : Fin (k + 1), t.1 i * D := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left ((dist_topSimplex_le_iff _ _ hD).mp (hv i) j) (t.2.1 i)
    _ = D := by rw [← Finset.sum_mul, t.2.2, one_mul]

lemma affInHull_bary {m r k : ℕ} (u : AffSimplex m r) (v : AffSimplex m k)
    (hv : ∀ i, affInHull u (v i)) :
    affInHull u (bary v) := by
  intro s D hD hu
  rw [dist_topSimplex_le_iff _ _ hD]
  intro j
  have hpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hsub : (bary v).1 j - s.1 j =
      (∑ i : Fin (k + 1), ((v i).1 j - s.1 j)) / (k + 1 : ℝ) := by
    simp only [bary, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div]
    push_cast
    rw [mul_div_cancel_left₀ _ (ne_of_gt hpos)]
  rw [hsub, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ i : Fin (k + 1), ((v i).1 j - s.1 j)|
      ≤ ∑ i : Fin (k + 1), |(v i).1 j - s.1 j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (k + 1), D := Finset.sum_le_sum fun i _ =>
        (dist_topSimplex_le_iff _ _ hD).mp (hv i s D hD hu) j
    _ = D * (k + 1 : ℝ) := by simp [mul_comm]

lemma dist_bary_vertex_le {m k : ℕ} (v : AffSimplex m (k + 1)) {D : ℝ} (hv : affDiam v D)
    (i₀ : Fin (k + 2)) :
    dist (bary v) (v i₀) ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * D := by
  have hpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  have hD : 0 ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * D := mul_nonneg (by positivity) hv.1
  rw [dist_topSimplex_le_iff _ _ hD]
  intro j
  have hsub : (bary v).1 j - (v i₀).1 j =
      (∑ i : Fin (k + 2), ((v i).1 j - (v i₀).1 j)) / (k + 2 : ℝ) := by
    simp only [bary, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div]
    push_cast
    rw [mul_div_cancel_left₀ _ (ne_of_gt hpos)]
    ring_nf
  rw [hsub, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hsplit : ∑ i : Fin (k + 2), ((v i).1 j - (v i₀).1 j) =
      ∑ i ∈ Finset.univ.erase i₀, ((v i).1 j - (v i₀).1 j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), sub_self, zero_add]
  rw [hsplit]
  calc |∑ i ∈ Finset.univ.erase i₀, ((v i).1 j - (v i₀).1 j)|
      ≤ ∑ i ∈ Finset.univ.erase i₀, |(v i).1 j - (v i₀).1 j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.univ.erase i₀, D := Finset.sum_le_sum fun i _ =>
        (dist_topSimplex_le_iff _ _ hv.1).mp (hv.2 i i₀) j
    _ = ((k + 1 : ℝ) / (k + 2 : ℝ)) * D * (k + 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hc : (k + 2 - 1 : ℕ) = k + 1 := by omega
        rw [hc]
        push_cast
        field_simp [ne_of_gt hpos]

lemma mem_support_mapChain {α β : Type*} (f : α → β) (c : α →₀ ℚ) {b : β}
    (hb : b ∈ (mapChain f c).support) : ∃ a ∈ c.support, f a = b := by
  classical
  have hsum : mapChain f c = ∑ a ∈ c.support, Finsupp.single (f a) (c a) := by
    rw [mapChain, Finsupp.lsum_apply, Finsupp.sum]
    rfl
  rw [hsum] at hb
  obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
  have hba' : f a = b := by
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hba
    by_contra h
    exact hba (if_neg h)
  exact ⟨a, ha, hba'⟩

lemma support_sdAff_bound (m : ℕ) : ∀ (k : ℕ) (u : AffSimplex m k) (D : ℝ),
    affDiam u D →
      ∀ v ∈ (sdAff m k (Finsupp.single u 1)).support,
        affDiam v (((k : ℝ) / (k + 1 : ℝ)) * D) ∧ ∀ i, affInHull u (v i)
  | 0, u, D, hu, v, hv => by
    have hvu : u = v := by
      rw [sdAff_zero_apply, Finsupp.mem_support_iff, Finsupp.single_apply] at hv
      by_contra h; exact hv (if_neg h)
    subst hvu
    refine ⟨⟨by simp, fun i₁ i₂ => ?_⟩, fun i s E _ hs => hs i⟩
    fin_cases i₁; fin_cases i₂; simp
  | k + 1, u, D, hu, v, hv => by
    classical
    rw [sdAff_succ_single, one_smul, affBoundary_single, one_smul, map_sum, map_sum] at hv
    obtain ⟨r, _, hvr⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv)
    rw [map_smul, map_smul] at hvr
    have hvr' : v ∈ (affCone (bary u) (sdAff m k
        (Finsupp.single (u ∘ Fin.succAbove r) 1))).support :=
      Finsupp.support_smul hvr
    obtain ⟨w, hw, rfl⟩ := mem_support_mapChain _ _ hvr'
    have hur : affDiam (u ∘ Fin.succAbove r) D := ⟨hu.1, fun i₁ i₂ => hu.2 _ _⟩
    obtain ⟨hw_diam, hw_hull⟩ := support_sdAff_bound m k (u ∘ Fin.succAbove r) D hur w hw
    have hw_hull_u : ∀ i, affInHull u (w i) := fun i s E hE hs =>
      hw_hull i s E hE (fun j => hs (Fin.succAbove r j))
    have hfrac : (k : ℝ) / (k + 1 : ℝ) ≤ (k + 1 : ℝ) / (k + 2 : ℝ) := by
      have h1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have h2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
    have hkk : ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) = (k + 1 : ℝ) / (k + 2 : ℝ) := by
      push_cast; ring
    have hD' : 0 ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * D := mul_nonneg (by positivity) hu.1
    rw [hkk]
    refine ⟨⟨hD', fun i₁ i₂ => ?_⟩, fun i => ?_⟩
    · refine Fin.cases ?_ (fun j₁ => ?_) i₁
      · refine Fin.cases ?_ (fun j₂ => ?_) i₂
        · simp; exact hD'
        · simp only [Fin.cons_zero, Fin.cons_succ]
          rw [dist_comm]
          exact hw_hull_u j₂ (bary u) (((k + 1 : ℝ) / (k + 2 : ℝ)) * D) hD'
            (fun i => by rw [dist_comm]; exact dist_bary_vertex_le u hu i)
      · refine Fin.cases ?_ (fun j₂ => ?_) i₂
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact hw_hull_u j₁ (bary u) (((k + 1 : ℝ) / (k + 2 : ℝ)) * D) hD'
            (fun i => by rw [dist_comm]; exact dist_bary_vertex_le u hu i)
        · simp only [Fin.cons_succ]
          exact le_trans (hw_diam.2 j₁ j₂) (mul_le_mul_of_nonneg_right hfrac hu.1)
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact affInHull_bary u u (fun a s E _ hs => hs a)
      · simp only [Fin.cons_succ]
        exact hw_hull_u j

noncomputable def sdAffIter (m k : ℕ) : ℕ → (AffChain m k →ₗ[ℚ] AffChain m k)
  | 0 => LinearMap.id
  | r + 1 => (sdAff m k).comp (sdAffIter m k r)

lemma support_sdAffIter_bound (m k : ℕ) (u : AffSimplex m k) (D : ℝ) (hu : affDiam u D) :
    ∀ (r : ℕ) (v : AffSimplex m k), v ∈ (sdAffIter m k r (Finsupp.single u 1)).support →
      affDiam v (((k : ℝ) / (k + 1 : ℝ)) ^ r * D)
  | 0, v, hv => by
    have hvu : u = v := by
      change v ∈ (Finsupp.single u (1 : ℚ)).support at hv
      rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hv
      by_contra h; exact hv (if_neg h)
    subst hvu; simpa using hu
  | r + 1, v, hv => by
    classical
    change v ∈ (sdAff m k (sdAffIter m k r (Finsupp.single u 1))).support at hv
    have hsum : sdAff m k (sdAffIter m k r (Finsupp.single u 1)) =
        ∑ w ∈ (sdAffIter m k r (Finsupp.single u 1)).support,
          (sdAffIter m k r (Finsupp.single u 1) w) • sdAff m k (Finsupp.single w 1) := by
      conv_lhs => rw [← Finsupp.sum_single (sdAffIter m k r (Finsupp.single u 1))]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsum] at hv
    obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv)
    have hvw' : v ∈ (sdAff m k (Finsupp.single w 1)).support := Finsupp.support_smul hvw
    have hw_diam := support_sdAffIter_bound m k u D hu r w hw
    have hv_diam := (support_sdAff_bound m k w _ hw_diam v hvw').1
    simpa [pow_succ', mul_assoc] using hv_diam

lemma sdSingIter_single {Z : Type} [TopologicalSpace Z] (k : ℕ) (σ : C(TopSimplex k, Z)) :
    ∀ r : ℕ, sdSingIter Z k r (Finsupp.single σ 1) =
      evalAff σ k (sdAffIter k k r (Finsupp.single (stdVerts k) 1))
  | 0 => by
    change Finsupp.single σ 1 = evalAff σ k (Finsupp.single (stdVerts k) 1)
    rw [evalAff_single, realizeAff_stdVerts, ContinuousMap.comp_id]
  | r + 1 => by
    change sdSing Z k (sdSingIter Z k r (Finsupp.single σ 1)) =
      evalAff σ k (sdAff k k (sdAffIter k k r (Finsupp.single (stdVerts k) 1)))
    rw [sdSingIter_single k σ r]
    set c := sdAffIter k k r (Finsupp.single (stdVerts k) 1)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single w q =>
      rw [evalAff_single, sdSing_single, evalAff_mapAff, mapAff_sdAff, mapAff_single]
      have hstd : (fun i => realizeAff w (stdVerts k i)) = w := by
        funext i; ext j
        simp [realizeAff, stdVerts, Pi.single_apply]
      rw [hstd, ← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

def IsSmallChain {Z : Type} [TopologicalSpace Z] (U V : Set Z) {k : ℕ}
    (c : SingChain Z k) : Prop :=
  ∀ σ ∈ c.support, (∀ t, σ t ∈ U) ∨ (∀ t, σ t ∈ V)

lemma isSmallChain_zero {Z : Type} [TopologicalSpace Z] (U V : Set Z) (k : ℕ) :
    IsSmallChain U V (0 : SingChain Z k) := fun _ h => by simp at h

lemma isSmallChain_add {Z : Type} [TopologicalSpace Z] {U V : Set Z} {k : ℕ}
    {x y : SingChain Z k} (hx : IsSmallChain U V x) (hy : IsSmallChain U V y) :
    IsSmallChain U V (x + y) := fun σ hσ => by
  classical
  rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
  · exact hx σ h
  · exact hy σ h

lemma isSmallChain_smul {Z : Type} [TopologicalSpace Z] {U V : Set Z} {k : ℕ}
    (q : ℚ) {x : SingChain Z k} (hx : IsSmallChain U V x) :
    IsSmallChain U V (q • x) := fun σ hσ => hx σ (Finsupp.support_smul hσ)

lemma isSmallChain_sub {Z : Type} [TopologicalSpace Z] {U V : Set Z} {k : ℕ}
    {x y : SingChain Z k} (hx : IsSmallChain U V x) (hy : IsSmallChain U V y) :
    IsSmallChain U V (x - y) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℚ y]
  exact isSmallChain_add hx (isSmallChain_smul (-1) hy)

lemma isSmallChain_sdSing {Z : Type} [TopologicalSpace Z] {U V : Set Z} {k : ℕ}
    {c : SingChain Z k} (hc : IsSmallChain U V c) :
    IsSmallChain U V (sdSing Z k c) := by
  classical
  have hsum : sdSing Z k c = ∑ σ ∈ c.support, c σ • sdSing Z k (Finsupp.single σ 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  intro τ hτ
  rw [hsum] at hτ
  obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ)
  have hτσ' : τ ∈ (sdSing Z k (Finsupp.single σ 1)).support := Finsupp.support_smul hτσ
  rw [sdSing_single, one_smul] at hτσ'
  obtain ⟨v, _, rfl⟩ := mem_support_mapChain _ _ hτσ'
  rcases hc σ hσ with hU | hV
  · left; intro t; exact hU (realizeAff v t)
  · right; intro t; exact hV (realizeAff v t)

lemma isSmallChain_sdSingIter {Z : Type} [TopologicalSpace Z] {U V : Set Z} {k : ℕ} :
    ∀ (r : ℕ) {c : SingChain Z k}, IsSmallChain U V c →
      IsSmallChain U V (sdSingIter Z k r c)
  | 0, _, hc => hc
  | r + 1, _, hc => isSmallChain_sdSing (isSmallChain_sdSingIter r hc)

lemma isSmallChain_TSing {Z : Type} [TopologicalSpace Z] {U V : Set Z} {k : ℕ}
    {c : SingChain Z k} (hc : IsSmallChain U V c) :
    IsSmallChain U V (TSing Z k c) := by
  classical
  have hsum : TSing Z k c = ∑ σ ∈ c.support, c σ • TSing Z k (Finsupp.single σ 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  intro τ hτ
  rw [hsum] at hτ
  obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ)
  have hτσ' : τ ∈ (TSing Z k (Finsupp.single σ 1)).support := Finsupp.support_smul hτσ
  rw [TSing_single, one_smul] at hτσ'
  obtain ⟨v, _, rfl⟩ := mem_support_mapChain _ _ hτσ'
  rcases hc σ hσ with hU | hV
  · left; intro t; exact hU (realizeAff v t)
  · right; intro t; exact hV (realizeAff v t)

lemma isSmallChain_TSingIter {Z : Type} [TopologicalSpace Z] {U V : Set Z} {k : ℕ} :
    ∀ (r : ℕ) {c : SingChain Z k}, IsSmallChain U V c →
      IsSmallChain U V (TSingIter Z k r c)
  | 0, _, _ => isSmallChain_zero U V (k + 1)
  | r + 1, _, hc =>
    isSmallChain_add (isSmallChain_TSingIter r hc)
      (isSmallChain_TSing (isSmallChain_sdSingIter r hc))

lemma isCompact_topSimplex (k : ℕ) : IsCompact (Set.univ : Set (TopSimplex k)) := by
  have h : IsCompact (stdSimplex ℝ (Fin (k + 1))) := isCompact_stdSimplex ℝ (Fin (k + 1))
  exact isCompact_iff_isCompact_univ.mp h

lemma exists_sdSingIter_small_single {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {k : ℕ}
    (σ : C(TopSimplex k, Z)) :
    ∃ r : ℕ, IsSmallChain U V (sdSingIter Z k r (Finsupp.single σ 1)) := by
  let cov : Bool → Set (TopSimplex k) := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
  have hopen : ∀ b, IsOpen (cov b) := fun b => by
    cases b
    · exact hV.preimage σ.continuous
    · exact hU.preimage σ.continuous
  have hcover : (Set.univ : Set (TopSimplex k)) ⊆ ⋃ b, cov b := by
    intro t _
    have ht : σ t ∈ U ∪ V := by rw [hUV]; trivial
    rcases ht with h | h
    · exact Set.mem_iUnion.mpr ⟨true, h⟩
    · exact Set.mem_iUnion.mpr ⟨false, h⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_topSimplex k) hopen hcover
  have hlt1 : (k : ℝ) / (k + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ hlt1
  refine ⟨r, fun τ hτ => ?_⟩
  rw [sdSingIter_single] at hτ
  obtain ⟨v, hv, rfl⟩ := mem_support_mapChain _ _ hτ
  have hstd_diam : affDiam (stdVerts k) 1 := by
    refine ⟨zero_le_one, fun i₁ i₂ => ?_⟩
    rw [dist_topSimplex_le_iff _ _ zero_le_one]
    intro j
    simp only [stdVerts, Pi.single_apply]
    split_ifs <;> norm_num
  have hv_diam := support_sdAffIter_bound k k (stdVerts k) 1 hstd_diam r v hv
  rw [mul_one] at hv_diam
  obtain ⟨b, hb⟩ := hleb (v 0) (Set.mem_univ _)
  have hball : ∀ t : TopSimplex k, realizeAff v t ∈ Metric.ball (v 0) δ := fun t => by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (realizeAff_dist_le v t (v 0) hv_diam.1 fun i => hv_diam.2 i 0) hr
  cases b
  · right; intro t; exact hb (hball t)
  · left; intro t; exact hb (hball t)

lemma exists_sdSingIter_small {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {k : ℕ}
    (c : SingChain Z k) :
    ∃ r : ℕ, IsSmallChain U V (sdSingIter Z k r c) := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, isSmallChain_zero U V k⟩
  | add x y hx hy =>
    obtain ⟨r₁, hr₁⟩ := hx
    obtain ⟨r₂, hr₂⟩ := hy
    refine ⟨max r₁ r₂, ?_⟩
    rw [map_add]
    have hsplit : ∀ (a b : ℕ) (z : SingChain Z k),
        sdSingIter Z k (a + b) z = sdSingIter Z k b (sdSingIter Z k a z) := by
      intro a b z
      induction b with
      | zero => rfl
      | succ b ih =>
        change sdSing Z k (sdSingIter Z k (a + b) z) =
          sdSing Z k (sdSingIter Z k b (sdSingIter Z k a z))
        rw [ih]
    have h1 : IsSmallChain U V (sdSingIter Z k (max r₁ r₂) x) := by
      rw [show max r₁ r₂ = r₁ + (max r₁ r₂ - r₁) by omega, hsplit]
      exact isSmallChain_sdSingIter _ hr₁
    have h2 : IsSmallChain U V (sdSingIter Z k (max r₁ r₂) y) := by
      rw [show max r₁ r₂ = r₂ + (max r₁ r₂ - r₂) by omega, hsplit]
      exact isSmallChain_sdSingIter _ hr₂
    exact isSmallChain_add h1 h2
  | single σ q =>
    obtain ⟨r, hr⟩ := exists_sdSingIter_small_single hU hV hUV σ
    refine ⟨r, ?_⟩
    have : Finsupp.single σ q = q • Finsupp.single σ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul]
    exact isSmallChain_smul q hr

noncomputable def liftToSubtype {Z : Type} [TopologicalSpace Z] (S : Set Z) {k : ℕ}
    (c : SingChain Z k) : SingChain ↥S k := by
  classical
  exact c.sum fun σ q =>
    if h : ∀ t, σ t ∈ S then
      Finsupp.single ⟨fun t => ⟨σ t, h t⟩, σ.continuous.subtype_mk h⟩ q
    else 0

lemma singMap_val_liftToSubtype {Z : Type} [TopologicalSpace Z] (S : Set Z) {k : ℕ}
    (c : SingChain Z k) (hc : ∀ σ ∈ c.support, ∀ t, σ t ∈ S) :
    singMap (Subtype.val : ↥S → Z) continuous_subtype_val k (liftToSubtype S c) = c := by
  classical
  dsimp only [liftToSubtype]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have h : ∀ t, σ t ∈ S := hc σ hσ
  rw [dif_pos h, singMap_single]
  rfl

lemma singMap_val_injective {Z : Type} [TopologicalSpace Z] (S : Set Z) (k : ℕ) :
    Function.Injective (singMap (Subtype.val : ↥S → Z) continuous_subtype_val k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  by_contra hne
  obtain ⟨σ, hσ⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hsum : singMap (Subtype.val : ↥S → Z) continuous_subtype_val k c =
      ∑ τ ∈ c.support, Finsupp.single
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, Z)).comp τ) (c τ) := by
    rw [singMap, mapChain, Finsupp.lsum_apply, Finsupp.sum]
    rfl
  have hval := congrFun (congrArg DFunLike.coe hc)
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, Z)).comp σ)
  rw [hsum, Finsupp.coe_finsetSum, Finset.sum_apply] at hval
  have huniq : ∑ τ ∈ c.support,
      (Finsupp.single ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, Z)).comp τ) (c τ))
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, Z)).comp σ) = c σ := by
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hne'
      rw [Finsupp.single_eq_of_ne]
      intro heq
      apply hne'
      ext t
      exact (congrFun (congrArg DFunLike.coe heq) t).symm
    · intro h; exact absurd hσ h
  rw [huniq] at hval
  exact (Finsupp.mem_support_iff.mp hσ) hval

lemma isSmallChain_split {Z : Type} [TopologicalSpace Z] {U V : Set Z} {k : ℕ}
    (c : SingChain Z k) (hc : IsSmallChain U V c) :
    ∃ (u : SingChain ↥U k) (v : SingChain ↥V k),
      singMap Subtype.val continuous_subtype_val k u +
        singMap Subtype.val continuous_subtype_val k v = c := by
  classical
  let cU : SingChain Z k := c.filter (fun σ => ∀ t, σ t ∈ U)
  let cV : SingChain Z k := c.filter (fun σ => ¬ ∀ t, σ t ∈ U)
  have hadd : cU + cV = c := Finsupp.filter_add_filter_not _ _
  have hcU : ∀ σ ∈ cU.support, ∀ t, σ t ∈ U := fun σ hσ => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hσ
    exact hσ.2
  have hcV : ∀ σ ∈ cV.support, ∀ t, σ t ∈ V := fun σ hσ => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hσ
    exact (hc σ hσ.1).resolve_left hσ.2
  refine ⟨liftToSubtype U cU, liftToSubtype V cV, ?_⟩
  rw [singMap_val_liftToSubtype U cU hcU, singMap_val_liftToSubtype V cV hcV, hadd]

lemma singMap_val_mem_support {Z : Type} [TopologicalSpace Z] (S : Set Z) {k : ℕ}
    (u : SingChain ↥S k) {σ : C(TopSimplex k, Z)}
    (hσ : σ ∈ (singMap (Subtype.val : ↥S → Z) continuous_subtype_val k u).support) :
    ∀ t, σ t ∈ S := by
  obtain ⟨τ, _, rfl⟩ := mem_support_mapChain _ _ hσ
  intro t
  exact (τ t).2

noncomputable def mvInc {Z : Type} [TopologicalSpace Z] (U V : Set Z) (k : ℕ) :
    SingHom ↥(U ∩ V) k →ₗ[ℚ] SingHom ↥U k × SingHom ↥V k :=
  LinearMap.prod
    (singHomMap (fun x : ↥(U ∩ V) => (⟨x.1, x.2.1⟩ : ↥U))
      (continuous_subtype_val.subtype_mk fun x => x.2.1) k)
    (-(singHomMap (fun x : ↥(U ∩ V) => (⟨x.1, x.2.2⟩ : ↥V))
      (continuous_subtype_val.subtype_mk fun x => x.2.2) k))

noncomputable def mvSum {Z : Type} [TopologicalSpace Z] (U V : Set Z) (k : ℕ) :
    SingHom ↥U k × SingHom ↥V k →ₗ[ℚ] SingHom Z k :=
  (singHomMap (Subtype.val : ↥U → Z) continuous_subtype_val k).coprod
    (singHomMap (Subtype.val : ↥V → Z) continuous_subtype_val k)

lemma exists_small_homologous_cycle {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {k : ℕ}
    (z : singCycles Z k) :
    ∃ (u : SingChain ↥U k) (v : SingChain ↥V k) (hz' :
      singMap Subtype.val continuous_subtype_val k u +
        singMap Subtype.val continuous_subtype_val k v ∈ singCycles Z k),
      (Submodule.Quotient.mk z : SingHom Z k) =
        Submodule.Quotient.mk ⟨_, hz'⟩ := by
  obtain ⟨r, hr⟩ := exists_sdSingIter_small hU hV hUV z.1
  obtain ⟨u, v, huv⟩ := isSmallChain_split (sdSingIter Z k r z.1) hr
  have hz' : singMap Subtype.val continuous_subtype_val k u +
      singMap Subtype.val continuous_subtype_val k v ∈ singCycles Z k := by
    rw [huv]
    cases k with
    | zero => trivial
    | succ k =>
      change singBoundary Z k (sdSingIter Z (k + 1) r z.1) = 0
      rw [sdSingIter_comm_boundary, z.2, map_zero]
  refine ⟨u, v, hz', ?_⟩
  rw [Submodule.Quotient.eq]
  refine ⟨TSingIter Z k r z.1, ?_⟩
  change singBoundary Z k (TSingIter Z k r z.1) =
    z.1 - (singMap Subtype.val continuous_subtype_val k u +
      singMap Subtype.val continuous_subtype_val k v)
  rw [huv]
  have hhom := TSingIter_homotopy Z k r z.1
  cases k with
  | zero => exact hhom
  | succ k =>
    dsimp only at hhom
    rw [z.2, map_zero, add_zero] at hhom
    exact hhom

lemma exists_small_boundary_of_small {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {k : ℕ}
    {c : SingChain Z k} (hc : IsSmallChain U V c)
    (hb : ∃ w : SingChain Z (k + 1), singBoundary Z k w = c) :
    ∃ w' : SingChain Z (k + 1), IsSmallChain U V w' ∧ singBoundary Z k w' = c := by
  obtain ⟨w, hw⟩ := hb
  obtain ⟨r, hr⟩ := exists_sdSingIter_small hU hV hUV w
  refine ⟨sdSingIter Z (k + 1) r w + TSingIter Z k r c,
    isSmallChain_add hr (isSmallChain_TSingIter r hc), ?_⟩
  rw [map_add, sdSingIter_comm_boundary, hw]
  have hhom := TSingIter_homotopy Z k r c
  cases k with
  | zero =>
    dsimp only at hhom
    rw [hhom]
    abel
  | succ k =>
    dsimp only at hhom
    have hdc : singBoundary Z k c = 0 := by rw [← hw, singBoundary_comp_singBoundary]
    rw [hdc, map_zero, add_zero] at hhom
    rw [hhom]
    abel

lemma mv_du_support_inter {Z : Type} [TopologicalSpace Z] {U V : Set Z} {k : ℕ}
    {u : SingChain ↥U (k + 1)} {v : SingChain ↥V (k + 1)}
    (hc : singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) u +
      singMap Subtype.val continuous_subtype_val (k + 1) v) = 0) :
    ∀ σ ∈ (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u)).support,
      ∀ t, σ t ∈ U ∩ V := fun σ hσ t => by
  refine ⟨singMap_val_mem_support U _ hσ t, ?_⟩
  have hneg : singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u) =
      singMap Subtype.val continuous_subtype_val k (- singBoundary ↥V k v) := by
    rw [map_add, singMap_comm_boundary, singMap_comm_boundary] at hc
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hc
  rw [hneg] at hσ
  exact singMap_val_mem_support V _ hσ t

lemma mv_lift_is_cycle {Z : Type} [TopologicalSpace Z] {U V : Set Z} {k : ℕ}
    {u : SingChain ↥U (k + 1)} {v : SingChain ↥V (k + 1)}
    (hc : singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) u +
      singMap Subtype.val continuous_subtype_val (k + 1) v) = 0) :
    liftToSubtype (U ∩ V) (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u)) ∈
      singCycles ↥(U ∩ V) k := by
  cases k with
  | zero => trivial
  | succ k =>
    change singBoundary ↥(U ∩ V) k _ = 0
    apply singMap_val_injective (U ∩ V) k
    rw [map_zero, ← singMap_comm_boundary, singMap_val_liftToSubtype _ _ (mv_du_support_inter hc),
      singMap_comm_boundary, singBoundary_comp_singBoundary, map_zero]

lemma mv_connecting_wellDefined {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {k : ℕ}
    {u₁ u₂ : SingChain ↥U (k + 1)} {v₁ v₂ : SingChain ↥V (k + 1)}
    (hc₁ : singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) u₁ +
      singMap Subtype.val continuous_subtype_val (k + 1) v₁) = 0)
    (hc₂ : singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) u₂ +
      singMap Subtype.val continuous_subtype_val (k + 1) v₂) = 0)
    (hdiff : ∃ w : SingChain Z (k + 2), singBoundary Z (k + 1) w =
      (singMap Subtype.val continuous_subtype_val (k + 1) u₁ +
        singMap Subtype.val continuous_subtype_val (k + 1) v₁) -
      (singMap Subtype.val continuous_subtype_val (k + 1) u₂ +
        singMap Subtype.val continuous_subtype_val (k + 1) v₂)) :
    ∃ wUV : SingChain ↥(U ∩ V) (k + 1), singBoundary ↥(U ∩ V) k wUV =
      liftToSubtype (U ∩ V) (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u₁)) -
      liftToSubtype (U ∩ V)
        (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u₂)) := by
  have hsmall_diff : IsSmallChain U V
      ((singMap Subtype.val continuous_subtype_val (k + 1) u₁ +
        singMap Subtype.val continuous_subtype_val (k + 1) v₁) -
      (singMap Subtype.val continuous_subtype_val (k + 1) u₂ +
        singMap Subtype.val continuous_subtype_val (k + 1) v₂)) :=
    isSmallChain_sub
      (isSmallChain_add (fun σ h => Or.inl (singMap_val_mem_support U u₁ h))
        (fun σ h => Or.inr (singMap_val_mem_support V v₁ h)))
      (isSmallChain_add (fun σ h => Or.inl (singMap_val_mem_support U u₂ h))
        (fun σ h => Or.inr (singMap_val_mem_support V v₂ h)))
  obtain ⟨w', hw'_small, hw'⟩ := exists_small_boundary_of_small hU hV hUV hsmall_diff hdiff
  obtain ⟨wU, wV, hwUV⟩ := isSmallChain_split w' hw'_small
  rw [← hwUV, map_add, singMap_comm_boundary, singMap_comm_boundary] at hw'
  have heq : singMap Subtype.val continuous_subtype_val (k + 1)
      (u₁ - u₂ - singBoundary ↥U (k + 1) wU) =
      singMap Subtype.val continuous_subtype_val (k + 1)
      (singBoundary ↥V (k + 1) wV - v₁ + v₂) := by
    simp only [map_sub, map_add]
    calc singMap Subtype.val continuous_subtype_val (k + 1) u₁ -
          singMap Subtype.val continuous_subtype_val (k + 1) u₂ -
          singMap Subtype.val continuous_subtype_val (k + 1) (singBoundary ↥U (k + 1) wU)
        = (singMap Subtype.val continuous_subtype_val (k + 1) (singBoundary ↥U (k + 1) wU) +
            singMap Subtype.val continuous_subtype_val (k + 1) (singBoundary ↥V (k + 1) wV)) -
          singMap Subtype.val continuous_subtype_val (k + 1) v₁ +
          singMap Subtype.val continuous_subtype_val (k + 1) v₂ -
          singMap Subtype.val continuous_subtype_val (k + 1) (singBoundary ↥U (k + 1) wU) := by
            rw [hw']; abel
      _ = singMap Subtype.val continuous_subtype_val (k + 1) (singBoundary ↥V (k + 1) wV) -
          singMap Subtype.val continuous_subtype_val (k + 1) v₁ +
          singMap Subtype.val continuous_subtype_val (k + 1) v₂ := by abel
  let cUV : SingChain Z (k + 1) :=
    singMap Subtype.val continuous_subtype_val (k + 1) (u₁ - u₂ - singBoundary ↥U (k + 1) wU)
  have hcUV_mem : ∀ σ ∈ cUV.support, ∀ t, σ t ∈ U ∩ V := fun σ hσ t =>
    ⟨singMap_val_mem_support U _ hσ t,
     singMap_val_mem_support V _ (by rwa [← heq]) t⟩
  refine ⟨liftToSubtype (U ∩ V) cUV, ?_⟩
  apply singMap_val_injective (U ∩ V) k
  rw [← singMap_comm_boundary, singMap_val_liftToSubtype _ _ hcUV_mem, map_sub,
    singMap_val_liftToSubtype _ _ (mv_du_support_inter hc₁),
    singMap_val_liftToSubtype _ _ (mv_du_support_inter hc₂)]
  change singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1)
    (u₁ - u₂ - singBoundary ↥U (k + 1) wU)) = _
  rw [singMap_comm_boundary, map_sub, map_sub, singBoundary_comp_singBoundary, map_zero,
    sub_zero, map_sub, map_sub]

lemma mv_exists_small_rep {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) (x : SingHom Z (k + 1)) :
    ∃ (u : SingChain ↥U (k + 1)) (v : SingChain ↥V (k + 1))
      (hc : singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) u +
        singMap Subtype.val continuous_subtype_val (k + 1) v) = 0),
      x = Submodule.Quotient.mk ⟨_, hc⟩ := by
  induction x using Submodule.Quotient.induction_on with
  | H z => exact exists_small_homologous_cycle hU hV hUV z

noncomputable def mvBoundaryFun {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ)
    (x : SingHom Z (k + 1)) : SingHom ↥(U ∩ V) k :=
  let h := mv_exists_small_rep hU hV hUV k x
  Submodule.Quotient.mk ⟨liftToSubtype (U ∩ V)
    (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k h.choose)),
    mv_lift_is_cycle h.choose_spec.choose_spec.choose⟩

lemma mvBoundaryFun_spec {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ)
    (x : SingHom Z (k + 1)) (u : SingChain ↥U (k + 1)) (v : SingChain ↥V (k + 1))
    (hc : singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) u +
      singMap Subtype.val continuous_subtype_val (k + 1) v) = 0)
    (hx : x = Submodule.Quotient.mk ⟨_, hc⟩) :
    mvBoundaryFun hU hV hUV k x =
      Submodule.Quotient.mk ⟨liftToSubtype (U ∩ V)
        (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u)),
        mv_lift_is_cycle hc⟩ := by
  dsimp only [mvBoundaryFun]
  rw [Submodule.Quotient.eq]
  have h := mv_exists_small_rep hU hV hUV k x
  have heq' : (Submodule.Quotient.mk ⟨_, h.choose_spec.choose_spec.choose⟩ :
      SingHom Z (k + 1)) = Submodule.Quotient.mk ⟨_, hc⟩ :=
    h.choose_spec.choose_spec.choose_spec.symm.trans hx
  rw [Submodule.Quotient.eq] at heq'
  exact mv_connecting_wellDefined hU hV hUV h.choose_spec.choose_spec.choose hc heq'

noncomputable def mvBoundary {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    SingHom Z (k + 1) →ₗ[ℚ] SingHom ↥(U ∩ V) k where
  toFun := mvBoundaryFun hU hV hUV k
  map_add' x y := by
    obtain ⟨u₁, v₁, hc₁, rfl⟩ := mv_exists_small_rep hU hV hUV k x
    obtain ⟨u₂, v₂, hc₂, rfl⟩ := mv_exists_small_rep hU hV hUV k y
    have hc12 : singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) (u₁ + u₂) +
        singMap Subtype.val continuous_subtype_val (k + 1) (v₁ + v₂)) = 0 := by
      simp only [map_add] at hc₁ hc₂ ⊢
      calc _ = (singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) u₁) +
                singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) v₁)) +
              (singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) u₂) +
                singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) v₂)) := by abel
        _ = 0 + 0 := by rw [hc₁, hc₂]
        _ = 0 := add_zero 0
    have hsum : (Submodule.Quotient.mk ⟨_, hc₁⟩ : SingHom Z (k + 1)) +
        Submodule.Quotient.mk ⟨_, hc₂⟩ = Submodule.Quotient.mk ⟨_, hc12⟩ := by
      rw [← Submodule.Quotient.mk_add]
      congr 1; apply Subtype.ext
      change (_ + _) + (_ + _) = _
      simp only [map_add]; abel
    rw [mvBoundaryFun_spec hU hV hUV k _ u₁ v₁ hc₁ rfl,
      mvBoundaryFun_spec hU hV hUV k _ u₂ v₂ hc₂ rfl,
      mvBoundaryFun_spec hU hV hUV k _ (u₁ + u₂) (v₁ + v₂) hc12 hsum,
      ← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext
    apply singMap_val_injective (U ∩ V) k
    change singMap Subtype.val continuous_subtype_val k
        (liftToSubtype (U ∩ V) (singMap Subtype.val continuous_subtype_val k
          (singBoundary ↥U k (u₁ + u₂)))) =
      singMap Subtype.val continuous_subtype_val k
        (liftToSubtype (U ∩ V)
           (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u₁)) +
         liftToSubtype (U ∩ V)
           (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u₂)))
    rw [singMap_val_liftToSubtype _ _ (mv_du_support_inter hc12), map_add, map_add, map_add,
      singMap_val_liftToSubtype _ _ (mv_du_support_inter hc₁),
      singMap_val_liftToSubtype _ _ (mv_du_support_inter hc₂)]
  map_smul' q x := by
    obtain ⟨u, v, hc, rfl⟩ := mv_exists_small_rep hU hV hUV k x
    have hcq : singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) (q • u) +
        singMap Subtype.val continuous_subtype_val (k + 1) (q • v)) = 0 := by
      simp only [map_smul, ← smul_add, hc, smul_zero]
    have hsm : q • (Submodule.Quotient.mk ⟨_, hc⟩ : SingHom Z (k + 1)) =
        Submodule.Quotient.mk ⟨_, hcq⟩ := by
      rw [← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext
      change q • (_ + _) = _
      simp only [map_smul, smul_add]
    rw [mvBoundaryFun_spec hU hV hUV k _ u v hc rfl,
      mvBoundaryFun_spec hU hV hUV k _ (q • u) (q • v) hcq hsm, ← Submodule.Quotient.mk_smul]
    congr 1; apply Subtype.ext
    apply singMap_val_injective (U ∩ V) k
    change singMap Subtype.val continuous_subtype_val k
        (liftToSubtype (U ∩ V) (singMap Subtype.val continuous_subtype_val k
          (singBoundary ↥U k (q • u)))) =
      singMap Subtype.val continuous_subtype_val k
        (q • liftToSubtype (U ∩ V) (singMap Subtype.val continuous_subtype_val k
          (singBoundary ↥U k u)))
    rw [singMap_val_liftToSubtype _ _ (mv_du_support_inter hcq), map_smul, map_smul, map_smul,
      singMap_val_liftToSubtype _ _ (mv_du_support_inter hc)]

lemma mvBoundary_apply {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ)
    (u : SingChain ↥U (k + 1)) (v : SingChain ↥V (k + 1))
    (hc : singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) u +
      singMap Subtype.val continuous_subtype_val (k + 1) v) = 0) :
    mvBoundary hU hV hUV k (Submodule.Quotient.mk ⟨_, hc⟩) =
      Submodule.Quotient.mk ⟨liftToSubtype (U ∩ V)
        (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u)),
        mv_lift_is_cycle hc⟩ :=
  mvBoundaryFun_spec hU hV hUV k _ u v hc rfl

theorem mv_exact_at_UV {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    LinearMap.range (mvBoundary hU hV hUV k) = LinearMap.ker (mvInc U V k) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨u, v, hc, rfl⟩ := mv_exists_small_rep hU hV hUV k y
    rw [mvBoundary_apply]
    have hcompU : singMap (fun x : ↥(U ∩ V) => (⟨x.1, x.2.1⟩ : ↥U))
        (continuous_subtype_val.subtype_mk fun x => x.2.1) k
        (liftToSubtype (U ∩ V)
          (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u))) =
        singBoundary ↥U k u := by
      apply singMap_val_injective U k
      rw [← LinearMap.comp_apply, ← singMap_comp]
      exact singMap_val_liftToSubtype (U ∩ V) _ (mv_du_support_inter hc)
    have hcompV : singMap (fun x : ↥(U ∩ V) => (⟨x.1, x.2.2⟩ : ↥V))
        (continuous_subtype_val.subtype_mk fun x => x.2.2) k
        (liftToSubtype (U ∩ V)
          (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u))) =
        - singBoundary ↥V k v := by
      apply singMap_val_injective V k
      rw [← LinearMap.comp_apply, ← singMap_comp]
      change singMap (Subtype.val : ↥(U ∩ V) → Z) continuous_subtype_val k _ = _
      rw [singMap_val_liftToSubtype (U ∩ V) _ (mv_du_support_inter hc), map_neg]
      rw [map_add, singMap_comm_boundary, singMap_comm_boundary] at hc
      exact eq_neg_of_add_eq_zero_left hc
    ext
    · change Submodule.Quotient.mk ⟨_, _⟩ = (0 : SingHom ↥U k)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨u, hcompU.symm⟩
    · change - (Submodule.Quotient.mk ⟨_, _⟩ : SingHom ↥V k) = 0
      rw [neg_eq_zero, Submodule.Quotient.mk_eq_zero]
      refine ⟨-v, ?_⟩
      change singBoundary ↥V k (-v) =
        singMap (fun x : ↥(U ∩ V) => (⟨x.1, x.2.2⟩ : ↥V))
          (continuous_subtype_val.subtype_mk fun x => x.2.2) k _
      rw [map_neg]
      exact hcompV.symm
  · intro hx
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      have hx1 : (mvInc U V k (Submodule.Quotient.mk z)).1 = 0 := congrArg Prod.fst hx
      have hx2 : (mvInc U V k (Submodule.Quotient.mk z)).2 = 0 := congrArg Prod.snd hx
      change (Submodule.Quotient.mk ⟨_, _⟩ : SingHom ↥U k) = 0 at hx1
      change - (Submodule.Quotient.mk ⟨_, _⟩ : SingHom ↥V k) = 0 at hx2
      rw [Submodule.Quotient.mk_eq_zero] at hx1
      rw [neg_eq_zero, Submodule.Quotient.mk_eq_zero] at hx2
      rcases hx1 with ⟨u, hu⟩
      rcases hx2 with ⟨v, hv⟩
      dsimp at hu hv
      have hc : singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) u +
          singMap Subtype.val continuous_subtype_val (k + 1) (-v)) = 0 := by
        rw [map_add, map_neg, map_neg, singMap_comm_boundary, singMap_comm_boundary, hu, hv,
          ← LinearMap.comp_apply, ← singMap_comp, ← LinearMap.comp_apply, ← singMap_comp]
        exact add_neg_cancel _
      refine ⟨Submodule.Quotient.mk ⟨_, hc⟩, ?_⟩
      rw [mvBoundary_apply]
      congr 1; apply Subtype.ext
      apply singMap_val_injective (U ∩ V) k
      rw [singMap_val_liftToSubtype _ _ (mv_du_support_inter hc), hu,
        ← LinearMap.comp_apply, ← singMap_comp]
      rfl

theorem mv_exact_at_prod {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    LinearMap.range (mvInc U V k) = LinearMap.ker (mvSum U V k) := by
  ext ⟨x, y⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, hw⟩
    rw [← hw]
    change singHomMap Subtype.val continuous_subtype_val k
        (singHomMap (fun a : ↥(U ∩ V) => (⟨a.1, a.2.1⟩ : ↥U)) _ k w) +
      singHomMap Subtype.val continuous_subtype_val k
        (- singHomMap (fun a : ↥(U ∩ V) => (⟨a.1, a.2.2⟩ : ↥V)) _ k w) = 0
    rw [map_neg, ← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply,
      ← singHomMap_comp]
    exact add_neg_cancel _
  · intro hxy
    induction x using Submodule.Quotient.induction_on with
    | H zu =>
      induction y using Submodule.Quotient.induction_on with
      | H zv =>
        change (Submodule.Quotient.mk ⟨_, _⟩ : SingHom Z k) +
          Submodule.Quotient.mk ⟨_, _⟩ = 0 at hxy
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero] at hxy
        rcases hxy with ⟨w, hw⟩
        dsimp at hw
        have hsmall : IsSmallChain U V
            (singMap Subtype.val continuous_subtype_val k zu.1 +
              singMap Subtype.val continuous_subtype_val k zv.1) :=
          isSmallChain_add (fun σ h => Or.inl (singMap_val_mem_support U _ h))
            (fun σ h => Or.inr (singMap_val_mem_support V _ h))
        obtain ⟨w', hw'_small, hw'⟩ := exists_small_boundary_of_small hU hV hUV hsmall ⟨w, hw⟩
        obtain ⟨wU, wV, hwUV⟩ := isSmallChain_split w' hw'_small
        rw [← hwUV, map_add, singMap_comm_boundary, singMap_comm_boundary] at hw'
        have heq : singMap Subtype.val continuous_subtype_val k (zu.1 - singBoundary ↥U k wU) =
            singMap Subtype.val continuous_subtype_val k (singBoundary ↥V k wV - zv.1) := by
          simp only [map_sub]
          calc singMap Subtype.val continuous_subtype_val k zu.1 -
                singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k wU)
              = (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k wU) +
                  singMap Subtype.val continuous_subtype_val k (singBoundary ↥V k wV)) -
                singMap Subtype.val continuous_subtype_val k zv.1 -
                singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k wU) := by
                  rw [hw']; abel
            _ = singMap Subtype.val continuous_subtype_val k (singBoundary ↥V k wV) -
                singMap Subtype.val continuous_subtype_val k zv.1 := by abel
        let cUV : SingChain Z k :=
          singMap Subtype.val continuous_subtype_val k (zu.1 - singBoundary ↥U k wU)
        have hcUV_mem : ∀ σ ∈ cUV.support, ∀ t, σ t ∈ U ∩ V := fun σ hσ t =>
          ⟨singMap_val_mem_support U _ hσ t,
           singMap_val_mem_support V _ (by rwa [← heq]) t⟩
        have hzUV : liftToSubtype (U ∩ V) cUV ∈ singCycles ↥(U ∩ V) k := by
          cases k with
          | zero => trivial
          | succ k =>
            change singBoundary ↥(U ∩ V) k _ = 0
            apply singMap_val_injective (U ∩ V) k
            rw [map_zero, ← singMap_comm_boundary, singMap_val_liftToSubtype _ _ hcUV_mem]
            change singBoundary Z k (singMap Subtype.val continuous_subtype_val (k + 1) _) = 0
            rw [singMap_comm_boundary, map_sub, zu.2, singBoundary_comp_singBoundary, sub_self,
              map_zero]
        refine ⟨Submodule.Quotient.mk ⟨liftToSubtype (U ∩ V) cUV, hzUV⟩, ?_⟩
        ext
        · change (Submodule.Quotient.mk ⟨_, _⟩ : SingHom ↥U k) = Submodule.Quotient.mk zu
          rw [Submodule.Quotient.eq]
          refine ⟨-wU, ?_⟩
          change singBoundary ↥U k (-wU) =
            singMap (fun a : ↥(U ∩ V) => (⟨a.1, a.2.1⟩ : ↥U))
              (continuous_subtype_val.subtype_mk fun a => a.2.1) k
              (liftToSubtype (U ∩ V) cUV) - zu.1
          have hcompU : singMap (fun a : ↥(U ∩ V) => (⟨a.1, a.2.1⟩ : ↥U))
              (continuous_subtype_val.subtype_mk fun a => a.2.1) k (liftToSubtype (U ∩ V) cUV) =
              zu.1 - singBoundary ↥U k wU := by
            apply singMap_val_injective U k
            rw [← LinearMap.comp_apply, ← singMap_comp]
            change singMap (Subtype.val : ↥(U ∩ V) → Z) continuous_subtype_val k
              (liftToSubtype (U ∩ V) cUV) = _
            exact singMap_val_liftToSubtype _ _ hcUV_mem
          rw [hcompU, map_neg]; abel
        · change - (Submodule.Quotient.mk ⟨_, _⟩ : SingHom ↥V k) = Submodule.Quotient.mk zv
          rw [← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]
          refine ⟨-wV, ?_⟩
          change singBoundary ↥V k (-wV) =
            - singMap (fun a : ↥(U ∩ V) => (⟨a.1, a.2.2⟩ : ↥V))
              (continuous_subtype_val.subtype_mk fun a => a.2.2) k
              (liftToSubtype (U ∩ V) cUV) - zv.1
          have hcompV : singMap (fun a : ↥(U ∩ V) => (⟨a.1, a.2.2⟩ : ↥V))
              (continuous_subtype_val.subtype_mk fun a => a.2.2) k (liftToSubtype (U ∩ V) cUV) =
              singBoundary ↥V k wV - zv.1 := by
            apply singMap_val_injective V k
            rw [← LinearMap.comp_apply, ← singMap_comp]
            change singMap (Subtype.val : ↥(U ∩ V) → Z) continuous_subtype_val k
              (liftToSubtype (U ∩ V) cUV) = _
            rw [singMap_val_liftToSubtype _ _ hcUV_mem]
            exact heq
          rw [hcompV, map_neg]; abel

theorem mv_exact_at_Z {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    LinearMap.range (mvSum U V (k + 1)) = LinearMap.ker (mvBoundary hU hV hUV k) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨xu, xv⟩, rfl⟩
    induction xu using Submodule.Quotient.induction_on with
    | H zu =>
      induction xv using Submodule.Quotient.induction_on with
      | H zv =>
        have hc : singBoundary Z k
            (singMap Subtype.val continuous_subtype_val (k + 1) zu.1 +
              singMap Subtype.val continuous_subtype_val (k + 1) zv.1) = 0 := by
          rw [map_add, singMap_comm_boundary, singMap_comm_boundary, zu.2, zv.2, map_zero,
            map_zero, add_zero]
        have hmk : mvSum U V (k + 1) (Submodule.Quotient.mk zu, Submodule.Quotient.mk zv) =
            Submodule.Quotient.mk ⟨_, hc⟩ := by
          change (Submodule.Quotient.mk ⟨_, _⟩ : SingHom Z (k + 1)) +
            Submodule.Quotient.mk ⟨_, _⟩ = _
          rw [← Submodule.Quotient.mk_add]
          rfl
        rw [hmk, mvBoundary_apply]
        change (Submodule.Quotient.mk ⟨_, _⟩ : SingHom ↥(U ∩ V) k) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨0, ?_⟩
        change singBoundary ↥(U ∩ V) k 0 =
          liftToSubtype (U ∩ V) (singMap Subtype.val continuous_subtype_val k
            (singBoundary ↥U k zu.1))
        rw [map_zero, zu.2, map_zero]
        simp [liftToSubtype]
  · intro hx
    obtain ⟨u, v, hc, rfl⟩ := mv_exists_small_rep hU hV hUV k x
    rw [mvBoundary_apply] at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    rcases hx with ⟨w, hw⟩
    dsimp at hw
    let iU : ↥(U ∩ V) → ↥U := fun a => ⟨a.1, a.2.1⟩
    let iV : ↥(U ∩ V) → ↥V := fun a => ⟨a.1, a.2.2⟩
    have hiU : Continuous iU := continuous_subtype_val.subtype_mk fun a => a.2.1
    have hiV : Continuous iV := continuous_subtype_val.subtype_mk fun a => a.2.2
    let u' : SingChain ↥U (k + 1) := u - singMap iU hiU (k + 1) w
    let v' : SingChain ↥V (k + 1) := v + singMap iV hiV (k + 1) w
    have hu' : u' ∈ singCycles ↥U (k + 1) := by
      change singBoundary ↥U k (u - singMap iU hiU (k + 1) w) = 0
      rw [map_sub, singMap_comm_boundary, hw]
      apply singMap_val_injective U k
      rw [map_zero, map_sub]
      have h1 : singMap Subtype.val continuous_subtype_val k (singMap iU hiU k
          (liftToSubtype (U ∩ V)
            (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u)))) =
          singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u) := by
        rw [← LinearMap.comp_apply, ← singMap_comp]
        exact singMap_val_liftToSubtype _ _ (mv_du_support_inter hc)
      rw [h1, sub_self]
    have hv' : v' ∈ singCycles ↥V (k + 1) := by
      change singBoundary ↥V k (v + singMap iV hiV (k + 1) w) = 0
      rw [map_add, singMap_comm_boundary, hw]
      apply singMap_val_injective V k
      rw [map_zero, map_add]
      have h1 : singMap Subtype.val continuous_subtype_val k (singMap iV hiV k
          (liftToSubtype (U ∩ V)
            (singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u)))) =
          singMap Subtype.val continuous_subtype_val k (singBoundary ↥U k u) := by
        rw [← LinearMap.comp_apply, ← singMap_comp]
        exact singMap_val_liftToSubtype _ _ (mv_du_support_inter hc)
      rw [h1]
      rw [map_add, singMap_comm_boundary, singMap_comm_boundary] at hc
      rw [add_comm]; exact hc
    refine ⟨(Submodule.Quotient.mk ⟨u', hu'⟩, Submodule.Quotient.mk ⟨v', hv'⟩), ?_⟩
    change (Submodule.Quotient.mk ⟨_, _⟩ : SingHom Z (k + 1)) + Submodule.Quotient.mk ⟨_, _⟩ = _
    rw [← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext
    change singMap Subtype.val continuous_subtype_val (k + 1) u' +
      singMap Subtype.val continuous_subtype_val (k + 1) v' = _
    simp only [u', v', map_sub, map_add, ← LinearMap.comp_apply, ← singMap_comp]
    have hsame : singMap (Subtype.val ∘ iU) (continuous_subtype_val.comp hiU) (k + 1) w =
        singMap (Subtype.val ∘ iV) (continuous_subtype_val.comp hiV) (k + 1) w := rfl
    rw [hsame]
    abel

theorem mvSum_zero_surjective {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    Function.Surjective (mvSum U V 0) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    obtain ⟨u, v, hz', heq⟩ := exists_small_homologous_cycle hU hV hUV z
    refine ⟨(Submodule.Quotient.mk ⟨u, trivial⟩, Submodule.Quotient.mk ⟨v, trivial⟩), ?_⟩
    rw [heq]
    change (Submodule.Quotient.mk ⟨_, _⟩ : SingHom Z 0) + Submodule.Quotient.mk ⟨_, _⟩ = _
    rw [← Submodule.Quotient.mk_add]
    rfl

lemma singHomEquivOfHomeomorph_apply {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (e : Z₁ ≃ₜ Z₂) (k : ℕ) (x : SingHom Z₁ k) :
    singHomEquivOfHomeomorph e k x = singHomMap e e.continuous k x := rfl

lemma singHomEquivOfHomeomorph_symm_apply {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (e : Z₁ ≃ₜ Z₂) (k : ℕ) (x : SingHom Z₂ k) :
    (singHomEquivOfHomeomorph e k).symm x = singHomMap e.symm e.symm.continuous k x := rfl

lemma singHomEquivOfHomotopyEquiv_apply {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (e : ContinuousMap.HomotopyEquiv Z₁ Z₂) (k : ℕ) (x : SingHom Z₁ k) :
    singHomEquivOfHomotopyEquiv e k x = singHomMap e.toFun e.toFun.continuous k x := rfl

lemma singHomEquivOfHomotopyEquiv_symm_apply {Z₁ Z₂ : Type} [TopologicalSpace Z₁]
    [TopologicalSpace Z₂] (e : ContinuousMap.HomotopyEquiv Z₁ Z₂) (k : ℕ) (x : SingHom Z₂ k) :
    (singHomEquivOfHomotopyEquiv e k).symm x = singHomMap e.invFun e.invFun.continuous k x := rfl

lemma singHom_subsingleton_of_isEmpty {Z : Type} [TopologicalSpace Z] [IsEmpty Z] (k : ℕ) :
    Subsingleton (SingHom Z k) := by
  have hempty : IsEmpty C(TopSimplex k, Z) :=
    ⟨fun σ => IsEmpty.false (σ (stdVerts k 0))⟩
  have hsub : Subsingleton (SingChain Z k) := ⟨fun a b => by ext σ; exact (IsEmpty.false σ).elim⟩
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    induction y using Submodule.Quotient.induction_on with
    | H b =>
      congr 1; apply Subtype.ext; exact Subsingleton.elim _ _

lemma altSum_neg_one : ∀ n : ℕ, (∑ i : Fin (n + 1), (-1 : ℚ) ^ (i : ℕ)) = if Even n then 1 else 0
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [altSum_neg_one n]
    by_cases h : Even n
    · have hnot : ¬ Even (n + 1) := by rwa [Nat.even_add_one, not_not]
      rw [if_pos h, if_neg hnot, pow_succ, h.neg_one_pow]
      ring
    · have hev : Even (n + 1) := by rwa [Nat.even_add_one]
      rw [if_neg h, if_pos hev, hev.neg_one_pow]
      ring

def punitSimplex (n : ℕ) : C(TopSimplex n, PUnit) := ContinuousMap.const _ PUnit.unit

lemma punitSimplex_unique (n : ℕ) (σ : C(TopSimplex n, PUnit)) : σ = punitSimplex n := by
  ext t

lemma singChain_punit_eq_single (n : ℕ) (c : SingChain PUnit n) :
    c = Finsupp.single (punitSimplex n) (c (punitSimplex n)) := by
  ext σ
  rw [punitSimplex_unique n σ, Finsupp.single_eq_same]

lemma singBoundary_punit (n : ℕ) (c : SingChain PUnit (n + 1)) :
    singBoundary PUnit n c =
      (if Even (n + 1) then c (punitSimplex (n + 1)) else 0) •
        Finsupp.single (punitSimplex n) 1 := by
  conv_lhs => rw [singChain_punit_eq_single (n + 1) c]
  rw [singBoundary_single]
  have hsum : (∑ i : Fin (n + 2), (-1 : ℚ) ^ (i : ℕ) •
        Finsupp.single ((punitSimplex (n + 1)).comp (faceMap i)) (1 : ℚ)) =
      (∑ i : Fin (n + 2), (-1 : ℚ) ^ (i : ℕ)) • Finsupp.single (punitSimplex n) (1 : ℚ) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [punitSimplex_unique n ((punitSimplex (n + 1)).comp (faceMap i))]
  rw [hsum, altSum_neg_one (n + 1)]
  by_cases h : Even (n + 1)
  · simp [h]
  · simp [h]

noncomputable def singHom_punit_zero : SingHom PUnit 0 ≃ₗ[ℚ] ℚ := by
  let eval0 : singCycles PUnit 0 →ₗ[ℚ] ℚ :=
    (Finsupp.lapply (punitSimplex 0)).comp (singCycles PUnit 0).subtype
  have hker :
      (singBoundaries PUnit 0).comap (singCycles PUnit 0).subtype ≤ LinearMap.ker eval0 := by
    rintro z ⟨c, hc⟩
    dsimp at hc
    change z.1 (punitSimplex 0) = 0
    rw [← hc, singBoundary_punit]
    have hnot : ¬ Even (0 + 1) := by decide
    simp [hnot]
  let toQ : SingHom PUnit 0 →ₗ[ℚ] ℚ := Submodule.liftQ _ eval0 hker
  let fromQ : ℚ →ₗ[ℚ] SingHom PUnit 0 :=
    { toFun := fun q => Submodule.Quotient.mk ⟨Finsupp.single (punitSimplex 0) q, trivial⟩
      map_add' := fun q₁ q₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact Finsupp.single_add _ _ _
      map_smul' := fun r q => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact (Finsupp.smul_single r _ q).symm }
  refine LinearEquiv.ofLinearMap toQ fromQ (LinearMap.ext fun q => ?_) (LinearMap.ext fun z => ?_)
  · change (Finsupp.single (punitSimplex 0) q) (punitSimplex 0) = q
    simp
  · induction z using Submodule.Quotient.induction_on with
    | H z =>
      change Submodule.Quotient.mk
        ⟨Finsupp.single (punitSimplex 0) (z.1 (punitSimplex 0)), trivial⟩ =
        Submodule.Quotient.mk z
      congr 1; apply Subtype.ext
      exact (singChain_punit_eq_single 0 z.1).symm

lemma singHom_punit_succ (k : ℕ) : Subsingleton (SingHom PUnit (k + 1)) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : SingHom PUnit (k + 1), z = 0 := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      rw [Submodule.Quotient.mk_eq_zero]
      by_cases h : Even k
      · have hev2 : Even (k + 2) := by rwa [Nat.even_add_one, Nat.even_add_one, not_not]
        refine ⟨Finsupp.single (punitSimplex (k + 2)) (z.1 (punitSimplex (k + 1))), ?_⟩
        change singBoundary PUnit (k + 1) _ = z.1
        rw [singBoundary_punit, if_pos hev2, Finsupp.single_eq_same, Finsupp.smul_single,
          smul_eq_mul, mul_one]
        exact (singChain_punit_eq_single (k + 1) z.1).symm
      · have hev1 : Even (k + 1) := by rwa [Nat.even_add_one]
        have hz : z.1 = 0 := by
          have hd : singBoundary PUnit k z.1 = 0 := z.2
          rw [singBoundary_punit, if_pos hev1, Finsupp.smul_single, smul_eq_mul, mul_one] at hd
          have hval := congrFun (congrArg DFunLike.coe hd) (punitSimplex k)
          rw [Finsupp.single_eq_same, Finsupp.zero_apply] at hval
          rw [singChain_punit_eq_single (k + 1) z.1, hval, Finsupp.single_zero]
        exact ⟨0, by change singBoundary PUnit (k + 1) 0 = z.1; rw [map_zero, hz]⟩
  rw [hzero x, hzero y]

noncomputable def homotopyEquivPUnitOfContractible {Z : Type} [TopologicalSpace Z]
    [ContractibleSpace Z] : ContinuousMap.HomotopyEquiv Z PUnit := by
  have h := ContractibleSpace.hequiv_unit Z
  exact h.some

lemma singHom_contractible_succ {Z : Type} [TopologicalSpace Z] [ContractibleSpace Z] (k : ℕ) :
    Subsingleton (SingHom Z (k + 1)) := by
  have := singHom_punit_succ k
  exact (singHomEquivOfHomotopyEquiv homotopyEquivPUnitOfContractible (k + 1)).toEquiv.subsingleton

lemma linearMap_eq_zero_of_subsingleton_dom {M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] [Subsingleton M] (f : M →ₗ[ℚ] N) : f = 0 := by
  ext x; rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

noncomputable def linearEquivOfKerRange {M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (f : M →ₗ[ℚ] N) (hker : LinearMap.ker f = ⊥)
    (hrange : LinearMap.range f = ⊤) : M ≃ₗ[ℚ] N :=
  LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩

noncomputable def singHomSumEquiv (A B : Type) [TopologicalSpace A] [TopologicalSpace B] (k : ℕ) :
    (SingHom A k × SingHom B k) ≃ₗ[ℚ] SingHom (A ⊕ B) k := by
  let U : Set (A ⊕ B) := Set.range Sum.inl
  let V : Set (A ⊕ B) := Set.range Sum.inr
  have hU : IsOpen U := isOpen_range_inl
  have hV : IsOpen V := isOpen_range_inr
  have hUV : U ∪ V = Set.univ := by
    ext x; cases x <;> simp [U, V]
  have hEmpty : IsEmpty ↥(U ∩ V) := ⟨fun ⟨_, ⟨_, ha⟩, ⟨_, hb⟩⟩ => by cases ha.trans hb.symm⟩
  have hSubUV : ∀ m, Subsingleton (SingHom ↥(U ∩ V) m) :=
    fun m => @singHom_subsingleton_of_isEmpty _ _ hEmpty m
  have hker : LinearMap.ker (mvSum U V k) = ⊥ := by
    rw [← mv_exact_at_prod hU hV hUV k]
    have := hSubUV k
    rw [linearMap_eq_zero_of_subsingleton_dom (mvInc U V k), LinearMap.range_zero]
  have hrange : LinearMap.range (mvSum U V k) = ⊤ := by
    cases k with
    | zero => exact LinearMap.range_eq_top.mpr (mvSum_zero_surjective hU hV hUV)
    | succ k =>
      rw [mv_exact_at_Z hU hV hUV k]
      have := hSubUV k
      rw [LinearMap.ker_eq_top]
      ext x; exact Subsingleton.elim _ _
  let eU : A ≃ₜ ↥U :=
    { toFun := fun a => ⟨Sum.inl a, ⟨a, rfl⟩⟩
      invFun := fun x =>
        match h : x.1 with
        | Sum.inl a => a
        | Sum.inr _ => absurd x.2 (by rintro ⟨_, ha⟩; rw [h] at ha; cases ha)
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨_, a, rfl⟩; rfl
      continuous_toFun := continuous_inl.subtype_mk _
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        rintro ⟨_, a, rfl⟩
        have hcont : Continuous (fun x : ↥U => Sum.elim id (fun _ : B => a) x.1) :=
          (continuous_id.sumElim continuous_const).comp continuous_subtype_val
        refine hcont.continuousAt.congr ?_
        filter_upwards with ⟨_, a', rfl⟩
        rfl }
  let eV : B ≃ₜ ↥V :=
    { toFun := fun b => ⟨Sum.inr b, ⟨b, rfl⟩⟩
      invFun := fun x =>
        match h : x.1 with
        | Sum.inl _ => absurd x.2 (by rintro ⟨_, hb⟩; rw [h] at hb; cases hb)
        | Sum.inr b => b
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨_, b, rfl⟩; rfl
      continuous_toFun := continuous_inr.subtype_mk _
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        rintro ⟨_, b, rfl⟩
        have hcont : Continuous (fun x : ↥V => Sum.elim (fun _ : A => b) id x.1) :=
          (continuous_const.sumElim continuous_id).comp continuous_subtype_val
        refine hcont.continuousAt.congr ?_
        filter_upwards with ⟨_, b', rfl⟩
        rfl }
  exact ((singHomEquivOfHomeomorph eU k).prodCongr (singHomEquivOfHomeomorph eV k)).trans
    (linearEquivOfKerRange (mvSum U V k) hker hrange)

lemma singHomSumEquiv_apply (A B : Type) [TopologicalSpace A] [TopologicalSpace B] (k : ℕ)
    (x : SingHom A k) (y : SingHom B k) :
    singHomSumEquiv A B k (x, y) =
      singHomMap Sum.inl continuous_inl k x + singHomMap Sum.inr continuous_inr k y := by
  dsimp only [singHomSumEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    linearEquivOfKerRange, LinearEquiv.ofBijective_apply]
  rw [singHomEquivOfHomeomorph_apply, singHomEquivOfHomeomorph_apply]
  change singHomMap Subtype.val continuous_subtype_val k (singHomMap _ _ k x) +
      singHomMap Subtype.val continuous_subtype_val k (singHomMap _ _ k y) = _
  rw [← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp]
  rfl

noncomputable def singHomProdSplit {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (b₀ : B) (k : ℕ) :
    SingHom (A × B) k ≃ₗ[ℚ]
      SingHom A k × LinearMap.ker (singHomMap (Prod.fst : A × B → A) continuous_fst k) := by
  let p := singHomMap (Prod.fst : A × B → A) continuous_fst k
  let s : A → A × B := fun a => (a, b₀)
  have hs : Continuous s := continuous_id.prodMk continuous_const
  let i := singHomMap s hs k
  have hpi : p.comp i = LinearMap.id := by
    rw [← singHomMap_comp]
    exact singHomMap_id A k
  have hpi_apply : ∀ a, p (i a) = a := fun a =>
    congrFun (congrArg DFunLike.coe hpi) a
  refine LinearEquiv.ofLinearMap
    (LinearMap.prod p
      (LinearMap.codRestrict (LinearMap.ker p) (LinearMap.id - i.comp p)
        (fun x => by simp [hpi_apply])))
    (i.coprod (LinearMap.ker p).subtype)
    (LinearMap.ext fun ⟨a, ⟨y, hy⟩⟩ => ?_)
    (LinearMap.ext fun x => ?_)
  · ext
    · change p (i a + y) = a
      rw [map_add, hpi_apply, hy, add_zero]
    · change (i a + y) - i (p (i a + y)) = y
      rw [map_add, hpi_apply, hy, add_zero, add_sub_cancel_left]
  · change i (p x) + (x - i (p x)) = x
    abel

abbrev Sphere (n : ℕ) : Type := {x : Fin (n + 1) → ℝ // ∑ i, (x i) ^ 2 = 1}

def baseSphere (n : ℕ) : Sphere n :=
  ⟨fun i => if i = 0 then 1 else 0, by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h⟩

def northPole (n : ℕ) : Sphere (n + 1) :=
  ⟨fun i => if i = Fin.last (n + 1) then 1 else 0, by
    rw [Finset.sum_eq_single (Fin.last (n + 1))]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

def southPole (n : ℕ) : Sphere (n + 1) :=
  ⟨fun i => if i = Fin.last (n + 1) then -1 else 0, by
    rw [Finset.sum_eq_single (Fin.last (n + 1))]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

noncomputable def homotopyNorthToSouth (A : Type) [TopologicalSpace A] (n : ℕ) :
    ContinuousMap.Homotopy
      (⟨fun a : A => (a, northPole n), continuous_id.prodMk continuous_const⟩ :
        C(A, A × Sphere (n + 1)))
      (⟨fun a : A => (a, southPole n), continuous_id.prodMk continuous_const⟩ :
        C(A, A × Sphere (n + 1))) where
  toFun p :=
    (p.2,
      ⟨fun i =>
        if i = Fin.last (n + 1) then Real.cos (Real.pi * p.1.1)
        else if i = 0 then Real.sin (Real.pi * p.1.1)
        else 0,
       by
        have h0ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; simp at this
        rw [Fin.sum_univ_castSucc]
        simp only [↓reduceIte, Fin.castSucc_ne_last]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [Real.sin_sq_add_cos_sq]
        · intro i _ hi
          have : i.castSucc ≠ (0 : Fin (n + 2)) := by
            intro h; apply hi; ext; simpa using congrArg Fin.val h
          simp [this]
        · intro h; exact absurd (Finset.mem_univ 0) h⟩)
  continuous_toFun := by
    refine continuous_snd.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    split_ifs
    · exact Real.continuous_cos.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    · exact Real.continuous_sin.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    · exact continuous_const
  map_zero_left a := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; funext i
      change (if i = Fin.last (n + 1) then Real.cos (Real.pi * 0)
        else if i = 0 then Real.sin (Real.pi * 0) else 0) = _
      simp [northPole]
  map_one_left a := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; funext i
      change (if i = Fin.last (n + 1) then Real.cos (Real.pi * 1)
        else if i = 0 then Real.sin (Real.pi * 1) else 0) = _
      simp [southPole]

noncomputable def sphere0Homeo : Sphere 0 ≃ₜ PUnit.{1} ⊕ PUnit.{1} where
  toFun x := if 0 ≤ x.1 0 then Sum.inl PUnit.unit else Sum.inr PUnit.unit
  invFun s := Sum.elim (fun _ => ⟨fun _ => 1, by simp⟩) (fun _ => ⟨fun _ => -1, by simp⟩) s
  left_inv x := by
    apply Subtype.ext; funext i; fin_cases i
    have hsq : (x.1 0) ^ 2 = 1 := by simpa using x.2
    rcases sq_eq_one_iff.mp hsq with h | h
    · simp [h]
    · simp [h]; norm_num
  right_inv s := by
    cases s with
    | inl u => cases u; simp
    | inr u => cases u; simp
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    have hsq : (x.1 0) ^ 2 = 1 := by simpa using x.2
    rcases sq_eq_one_iff.mp hsq with h | h
    · have hopen : IsOpen {y : Sphere 0 | 0 < y.1 0} :=
        isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
      have hx : x ∈ {y : Sphere 0 | 0 < y.1 0} := by show 0 < x.1 0; linarith
      refine (continuousAt_const (y := (Sum.inl PUnit.unit : PUnit.{1} ⊕ PUnit.{1}))).congr ?_
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [le_of_lt hy]
    · have hopen : IsOpen {y : Sphere 0 | y.1 0 < 0} :=
        isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const
      have hx : x ∈ {y : Sphere 0 | y.1 0 < 0} := by show x.1 0 < 0; linarith
      refine (continuousAt_const (y := (Sum.inr PUnit.unit : PUnit.{1} ⊕ PUnit.{1}))).congr ?_
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [not_le.mpr hy]
  continuous_invFun := continuous_const.sumElim continuous_const

noncomputable def kerProdSphereZero (A : Type) [TopologicalSpace A] (k : ℕ) :
    LinearMap.ker (singHomMap (Prod.fst : A × Sphere 0 → A) continuous_fst k) ≃ₗ[ℚ]
      SingHom A k := by
  let e : (A ⊕ A) ≃ₜ (A × Sphere 0) :=
    ((Homeomorph.prodPUnit.{0, 0} A).symm.sumCongr (Homeomorph.prodPUnit.{0, 0} A).symm).trans
      (((Homeomorph.prodSumDistrib :
          (A × (PUnit.{1} ⊕ PUnit.{1})) ≃ₜ (A × PUnit.{1} ⊕ A × PUnit.{1})).symm).trans
        (Homeomorph.prodCongr (Homeomorph.refl A) sphere0Homeo.symm))
  let hsum : (SingHom A k × SingHom A k) ≃ₗ[ℚ] SingHom (A × Sphere 0) k :=
    (singHomSumEquiv A A k).trans (singHomEquivOfHomeomorph e k)
  have hfst : ∀ (x y : SingHom A k),
      singHomMap (Prod.fst : A × Sphere 0 → A) continuous_fst k (hsum (x, y)) = x + y := by
    intro x y
    dsimp only [hsum, LinearEquiv.trans_apply]
    rw [singHomEquivOfHomeomorph_apply, singHomSumEquiv_apply, map_add, map_add,
      ← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp,
      ← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp]
    have h1 : singHomMap ((Prod.fst ∘ e) ∘ Sum.inl)
        ((continuous_fst.comp e.continuous).comp continuous_inl) k = LinearMap.id :=
      singHomMap_id A k
    have h2 : singHomMap ((Prod.fst ∘ e) ∘ Sum.inr)
        ((continuous_fst.comp e.continuous).comp continuous_inr) k = LinearMap.id :=
      singHomMap_id A k
    rw [h1, h2, LinearMap.id_apply, LinearMap.id_apply]
  let toA : LinearMap.ker (singHomMap (Prod.fst : A × Sphere 0 → A) continuous_fst k) →ₗ[ℚ]
      SingHom A k :=
    (LinearMap.fst ℚ (SingHom A k) (SingHom A k)).comp
      (hsum.symm.toLinearMap.comp (LinearMap.ker _).subtype)
  let fromA : SingHom A k →ₗ[ℚ]
      LinearMap.ker (singHomMap (Prod.fst : A × Sphere 0 → A) continuous_fst k) :=
    LinearMap.codRestrict _ (hsum.toLinearMap.comp (LinearMap.prod LinearMap.id (-LinearMap.id)))
      (fun a => by
        change singHomMap Prod.fst continuous_fst k (hsum (a, -a)) = 0
        rw [hfst, add_neg_cancel])
  refine LinearEquiv.ofLinearMap toA fromA (LinearMap.ext fun a => ?_)
    (LinearMap.ext fun ⟨z, hz⟩ => ?_)
  · change (hsum.symm (hsum (a, -a))).1 = a
    rw [hsum.symm_apply_apply]
  · apply Subtype.ext
    change hsum ((hsum.symm z).1, -(hsum.symm z).1) = z
    have h0 : (hsum.symm z).1 + (hsum.symm z).2 = 0 := by
      have := hfst (hsum.symm z).1 (hsum.symm z).2
      rw [hsum.apply_symm_apply] at this
      exact this.symm.trans hz
    have h2 : (hsum.symm z).2 = -(hsum.symm z).1 := eq_neg_of_add_eq_zero_right h0
    conv_rhs => rw [← hsum.apply_symm_apply z]
    congr 1; ext <;> [rfl; exact h2.symm]

def northOpen (n : ℕ) : Set (Sphere (n + 1)) := {x | x.1 (Fin.last (n + 1)) ≠ 1}

def southOpen (n : ℕ) : Set (Sphere (n + 1)) := {x | x.1 (Fin.last (n + 1)) ≠ -1}

lemma isOpen_northOpen (n : ℕ) : IsOpen (northOpen n) :=
  isOpen_ne_fun ((continuous_apply (Fin.last (n + 1))).comp continuous_subtype_val) continuous_const

lemma isOpen_southOpen (n : ℕ) : IsOpen (southOpen n) :=
  isOpen_ne_fun ((continuous_apply (Fin.last (n + 1))).comp continuous_subtype_val) continuous_const

lemma northOpen_union_southOpen (n : ℕ) : northOpen n ∪ southOpen n = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true, northOpen, southOpen, Set.mem_ofPred_eq]
  by_cases h : x.1 (Fin.last (n + 1)) = 1
  · right; rw [h]; norm_num
  · left; exact h

noncomputable def stereoNorth (n : ℕ) : ↥(northOpen n) ≃ₜ (Fin (n + 1) → ℝ) where
  toFun x i := x.1.1 i.castSucc / (1 - x.1.1 (Fin.last (n + 1)))
  invFun y :=
    ⟨⟨Fin.snoc (fun i => 2 * y i / (∑ j, (y j) ^ 2 + 1))
        ((∑ j, (y j) ^ 2 - 1) / (∑ j, (y j) ^ 2 + 1)),
      by
        set S := ∑ j : Fin (n + 1), (y j) ^ 2
        have hSpos : (0 : ℝ) < S + 1 := by
          have : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
          linarith
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hsum : ∑ i : Fin (n + 1), (2 * y i / (S + 1)) ^ 2 = 4 * S / (S + 1) ^ 2 := by
          simp_rw [div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum]
          norm_num [S]
        rw [hsum, div_pow]
        field_simp [ne_of_gt hSpos]
        ring⟩,
     by
      show Fin.snoc (α := fun _ => ℝ) (fun i => 2 * y i / (∑ j, (y j) ^ 2 + 1))
        ((∑ j, (y j) ^ 2 - 1) / (∑ j, (y j) ^ 2 + 1)) (Fin.last (n + 1)) ≠ 1
      rw [Fin.snoc_last]
      set S := ∑ j : Fin (n + 1), (y j) ^ 2
      have hSpos : (0 : ℝ) < S + 1 := by
        have : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
        linarith
      intro h
      rw [div_eq_iff (ne_of_gt hSpos)] at h
      linarith⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; funext i
    have hne : 1 - x.1.1 (Fin.last (n + 1)) ≠ 0 := sub_ne_zero.mpr (Ne.symm x.2)
    have hsum_x : ∑ j : Fin (n + 1), (x.1.1 j.castSucc) ^ 2 =
        1 - (x.1.1 (Fin.last (n + 1))) ^ 2 := by
      have hx := x.1.2
      rw [Fin.sum_univ_castSucc] at hx
      linarith
    have hS : ∑ j : Fin (n + 1), (x.1.1 j.castSucc / (1 - x.1.1 (Fin.last (n + 1)))) ^ 2 =
        (1 + x.1.1 (Fin.last (n + 1))) / (1 - x.1.1 (Fin.last (n + 1))) := by
      simp_rw [div_pow, ← Finset.sum_div, hsum_x]
      field_simp [hne]
      ring
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, hS]
      field_simp [hne]; ring
    · simp only [Fin.snoc_castSucc, hS]
      field_simp [hne]; ring
  right_inv y := by
    funext i
    set S := ∑ j : Fin (n + 1), (y j) ^ 2
    have hSpos : (0 : ℝ) < S + 1 := by
      have : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    field_simp [ne_of_gt hSpos]; ring
  continuous_toFun := continuous_pi fun i =>
    (((continuous_apply i.castSucc).comp continuous_subtype_val).comp continuous_subtype_val).div
      (continuous_const.sub
        (((continuous_apply (Fin.last (n + 1))).comp continuous_subtype_val).comp
        continuous_subtype_val))
      (fun x => sub_ne_zero.mpr (Ne.symm x.2))
  continuous_invFun := by
    have hS : Continuous (fun y : Fin (n + 1) → ℝ => ∑ j, (y j) ^ 2 + 1) :=
      (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).add continuous_const
    have hSne : ∀ y : Fin (n + 1) → ℝ, ∑ j, (y j) ^ 2 + 1 ≠ 0 := fun y =>
      ne_of_gt (by have : 0 ≤ ∑ j, (y j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _; linarith)
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact ((continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).sub
        continuous_const).div hS hSne
    · simp only [Fin.snoc_castSucc]
      exact (continuous_const.mul (continuous_apply j)).div hS hSne

noncomputable def southToNorth (n : ℕ) : ↥(southOpen n) ≃ₜ ↥(northOpen n) where
  toFun x :=
    ⟨⟨fun i => if i = Fin.last (n + 1) then -x.1.1 i else x.1.1 i, by
        have hx := x.1.2
        rw [Fin.sum_univ_castSucc] at hx ⊢
        simp only [Fin.castSucc_ne_last, ↓reduceIte, neg_sq]
        exact hx⟩,
     by
      change (if Fin.last (n + 1) = Fin.last (n + 1) then -x.1.1 (Fin.last (n + 1)) else _) ≠ 1
      simp only [↓reduceIte]
      intro h; exact x.2 (by linarith)⟩
  invFun x :=
    ⟨⟨fun i => if i = Fin.last (n + 1) then -x.1.1 i else x.1.1 i, by
        have hx := x.1.2
        rw [Fin.sum_univ_castSucc] at hx ⊢
        simp only [Fin.castSucc_ne_last, ↓reduceIte, neg_sq]
        exact hx⟩,
     by
      change (if Fin.last (n + 1) = Fin.last (n + 1) then -x.1.1 (Fin.last (n + 1)) else _) ≠ -1
      simp only [↓reduceIte]
      intro h; exact x.2 (by linarith)⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; funext i
    by_cases h : i = Fin.last (n + 1) <;> simp [h]
  right_inv x := by
    apply Subtype.ext; apply Subtype.ext; funext i
    by_cases h : i = Fin.last (n + 1) <;> simp [h]
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => by
    split_ifs
    · exact (((continuous_apply i).comp continuous_subtype_val).comp continuous_subtype_val).neg
    · exact ((continuous_apply i).comp continuous_subtype_val).comp continuous_subtype_val) _) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => by
    split_ifs
    · exact (((continuous_apply i).comp continuous_subtype_val).comp continuous_subtype_val).neg
    · exact ((continuous_apply i).comp continuous_subtype_val).comp continuous_subtype_val) _) _

lemma northOpen_contractible (n : ℕ) : ContractibleSpace ↥(northOpen n) :=
  (stereoNorth n).contractibleSpace

lemma southOpen_contractible (n : ℕ) : ContractibleSpace ↥(southOpen n) := by
  have := northOpen_contractible n
  exact (southToNorth n).contractibleSpace

noncomputable def equatorHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv ↥(northOpen n ∩ southOpen n) (Sphere n) := by
  have hsum_pos : ∀ x : ↥(northOpen n ∩ southOpen n),
      0 < ∑ i : Fin (n + 1), (x.1.1 i.castSucc) ^ 2 := by
    intro x
    have hx := x.1.2
    rw [Fin.sum_univ_castSucc] at hx
    have h1 : x.1.1 (Fin.last (n + 1)) ≠ 1 := x.2.1
    have h2 : x.1.1 (Fin.last (n + 1)) ≠ -1 := x.2.2
    have hlt : (x.1.1 (Fin.last (n + 1))) ^ 2 < 1 := by
      have hle : (x.1.1 (Fin.last (n + 1))) ^ 2 ≤ 1 := by
        have : 0 ≤ ∑ i : Fin (n + 1), (x.1.1 i.castSucc) ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        linarith
      exact lt_of_le_of_ne hle fun heq => by
        rcases sq_eq_one_iff.mp heq with h | h
        · exact h1 h
        · exact h2 h
    linarith
  have hr_mem : ∀ x : ↥(northOpen n ∩ southOpen n),
      ∑ i : Fin (n + 1),
        (x.1.1 i.castSucc / Real.sqrt (∑ j : Fin (n + 1), (x.1.1 j.castSucc) ^ 2)) ^ 2 = 1 := by
    intro x
    have hp := hsum_pos x
    simp_rw [div_pow, ← Finset.sum_div, Real.sq_sqrt (le_of_lt hp)]
    exact div_self (ne_of_gt hp)
  let r : C(↥(northOpen n ∩ southOpen n), Sphere n) :=
    ⟨fun x =>
      ⟨fun i => x.1.1 i.castSucc / Real.sqrt (∑ j : Fin (n + 1), (x.1.1 j.castSucc) ^ 2), hr_mem x⟩,
     Continuous.subtype_mk (continuous_pi fun i : Fin (n + 1) =>
       (((continuous_apply i.castSucc).comp continuous_subtype_val).comp continuous_subtype_val).div
         (Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
           (((continuous_apply j.castSucc).comp continuous_subtype_val).comp
             continuous_subtype_val).pow 2))
         (fun x => ne_of_gt (Real.sqrt_pos.mpr (hsum_pos x)))) hr_mem⟩
  have hincl_sphere : ∀ y : Sphere n,
      ∑ i : Fin (n + 2), (Fin.snoc (α := fun _ => ℝ) y.1 0 i) ^ 2 = 1 := by
    intro y; rw [Fin.sum_univ_castSucc]; simp [y.2]
  have hincl_mem : ∀ y : Sphere n,
      (⟨Fin.snoc (α := fun _ => ℝ) y.1 0, hincl_sphere y⟩ : Sphere (n + 1)) ∈
        northOpen n ∩ southOpen n := fun y =>
    ⟨by show Fin.snoc (α := fun _ => ℝ) y.1 0 (Fin.last (n + 1)) ≠ 1; simp,
     by show Fin.snoc (α := fun _ => ℝ) y.1 0 (Fin.last (n + 1)) ≠ -1; simp⟩
  let incl : C(Sphere n, ↥(northOpen n ∩ southOpen n)) :=
    ⟨fun y => ⟨⟨Fin.snoc (α := fun _ => ℝ) y.1 0, hincl_sphere y⟩, hincl_mem y⟩,
     Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => by
       refine Fin.lastCases ?_ (fun j => ?_) i
       · simp only [Fin.snoc_last]; exact continuous_const
       · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_subtype_val)
       hincl_sphere) hincl_mem⟩
  have hright : r.comp incl = ContinuousMap.id _ := by
    ext y i
    change Fin.snoc (α := fun _ => ℝ) y.1 0 i.castSucc /
        Real.sqrt (∑ j : Fin (n + 1), (Fin.snoc (α := fun _ => ℝ) y.1 0 j.castSucc) ^ 2) = y.1 i
    simp [y.2]
  let H : ContinuousMap.Homotopy (incl.comp r) (ContinuousMap.id ↥(northOpen n ∩ southOpen n)) :=
    { toFun := fun p =>
        let t := p.1.1
        let x := p.2
        let denom := Real.sqrt ((∑ j : Fin (n + 1), (x.1.1 j.castSucc) ^ 2) +
          (t * x.1.1 (Fin.last (n + 1))) ^ 2)
        have hpos : 0 < (∑ j : Fin (n + 1), (x.1.1 j.castSucc) ^ 2) +
            (t * x.1.1 (Fin.last (n + 1))) ^ 2 :=
          add_pos_of_pos_of_nonneg (hsum_pos x) (sq_nonneg _)
        ⟨⟨Fin.snoc (α := fun _ => ℝ) (fun i : Fin (n + 1) => x.1.1 i.castSucc / denom)
            (t * x.1.1 (Fin.last (n + 1)) / denom),
          by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, div_pow, ← Finset.sum_div, ← add_div]
            rw [Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]⟩,
         ⟨by
            show Fin.snoc (α := fun _ => ℝ) (fun i => x.1.1 i.castSucc / denom)
              (t * x.1.1 (Fin.last (n + 1)) / denom) (Fin.last (n + 1)) ≠ 1
            rw [Fin.snoc_last]
            intro heq
            have hsq : (t * x.1.1 (Fin.last (n + 1))) ^ 2 =
                (∑ j : Fin (n + 1), (x.1.1 j.castSucc) ^ 2) +
                  (t * x.1.1 (Fin.last (n + 1))) ^ 2 := by
              have hd : denom ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
              have h1 := (div_eq_iff hd).mp heq
              have := congrArg (fun a => a ^ 2) h1
              simpa [denom, Real.sq_sqrt (le_of_lt hpos)] using this
            linarith [hsum_pos x],
          by
            show Fin.snoc (α := fun _ => ℝ) (fun i => x.1.1 i.castSucc / denom)
              (t * x.1.1 (Fin.last (n + 1)) / denom) (Fin.last (n + 1)) ≠ -1
            rw [Fin.snoc_last]
            intro heq
            have hsq : (t * x.1.1 (Fin.last (n + 1))) ^ 2 =
                (∑ j : Fin (n + 1), (x.1.1 j.castSucc) ^ 2) +
                  (t * x.1.1 (Fin.last (n + 1))) ^ 2 := by
              have hd : denom ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
              have h1 := (div_eq_iff hd).mp heq
              have := congrArg (fun a => a ^ 2) h1
              simpa [denom, Real.sq_sqrt (le_of_lt hpos)] using this
            linarith [hsum_pos x]⟩⟩
      continuous_toFun := by
        have h1 : Continuous (fun p : unitInterval × ↥(northOpen n ∩ southOpen n) =>
            ∑ j : Fin (n + 1), (p.2.1.1 j.castSucc) ^ 2) :=
          continuous_finsetSum _ fun j _ =>
            ((((continuous_apply j.castSucc).comp continuous_subtype_val).comp
              continuous_subtype_val).comp continuous_snd).pow 2
        have h2a : Continuous (fun p : unitInterval × ↥(northOpen n ∩ southOpen n) =>
            p.1.1 * p.2.1.1 (Fin.last (n + 1))) :=
          (continuous_subtype_val.comp continuous_fst).mul
            ((((continuous_apply (Fin.last (n + 1))).comp continuous_subtype_val).comp
              continuous_subtype_val).comp continuous_snd)
        have h2 : Continuous (fun p : unitInterval × ↥(northOpen n ∩ southOpen n) =>
            (p.1.1 * p.2.1.1 (Fin.last (n + 1))) ^ 2) :=
          h2a.pow 2
        have hdenom : Continuous (fun p : unitInterval × ↥(northOpen n ∩ southOpen n) =>
            Real.sqrt ((∑ j : Fin (n + 1), (p.2.1.1 j.castSucc) ^ 2) +
              (p.1.1 * p.2.1.1 (Fin.last (n + 1))) ^ 2)) :=
          Real.continuous_sqrt.comp (h1.add h2)
        have hne : ∀ p : unitInterval × ↥(northOpen n ∩ southOpen n),
            Real.sqrt ((∑ j : Fin (n + 1), (p.2.1.1 j.castSucc) ^ 2) +
              (p.1.1 * p.2.1.1 (Fin.last (n + 1))) ^ 2) ≠ 0 := fun p =>
          ne_of_gt (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (hsum_pos p.2) (sq_nonneg _)))
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          exact h2a.div hdenom hne
        · simp only [Fin.snoc_castSucc]
          exact ((((continuous_apply j.castSucc).comp continuous_subtype_val).comp
            continuous_subtype_val).comp continuous_snd).div hdenom hne
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [incl, r]
        · simp [incl, r]
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext i
        have h1 : (∑ j : Fin (n + 1), (x.1.1 j.castSucc) ^ 2) +
            (x.1.1 (Fin.last (n + 1))) ^ 2 = 1 := by
          simpa [Fin.sum_univ_castSucc] using x.1.2
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Set.Icc.coe_one, one_mul, Fin.snoc_last, h1, Real.sqrt_one, div_one]; rfl
        · simp only [Set.Icc.coe_one, one_mul, Fin.snoc_castSucc, h1, Real.sqrt_one, div_one]; rfl }
  exact
    { toFun := r
      invFun := incl
      left_inv := ⟨H⟩
      right_inv := by rw [hright] }

noncomputable def homotopyEquivProdRight (A : Type) [TopologicalSpace A]
    {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    (e : ContinuousMap.HomotopyEquiv B₁ B₂) :
    ContinuousMap.HomotopyEquiv (A × B₁) (A × B₂) where
  toFun := ContinuousMap.prodMap (ContinuousMap.id A) e.toFun
  invFun := ContinuousMap.prodMap (ContinuousMap.id A) e.invFun
  left_inv := ⟨{
    toFun := fun p => (p.2.1, e.left_inv.some (p.1, p.2.2))
    continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
      (e.left_inv.some.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    map_zero_left := fun ⟨_, b⟩ => Prod.ext rfl (e.left_inv.some.map_zero_left b)
    map_one_left := fun ⟨_, b⟩ => Prod.ext rfl (e.left_inv.some.map_one_left b) }⟩
  right_inv := ⟨{
    toFun := fun p => (p.2.1, e.right_inv.some (p.1, p.2.2))
    continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
      (e.right_inv.some.continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    map_zero_left := fun ⟨_, b⟩ => Prod.ext rfl (e.right_inv.some.map_zero_left b)
    map_one_left := fun ⟨_, b⟩ => Prod.ext rfl (e.right_inv.some.map_one_left b) }⟩

noncomputable def homotopyEquivProdContractible (A C : Type) [TopologicalSpace A]
    [TopologicalSpace C] [ContractibleSpace C] (c₀ : C) :
    ContinuousMap.HomotopyEquiv (A × C) A := by
  have he : ContinuousMap.HomotopyEquiv C PUnit := homotopyEquivPUnitOfContractible
  let hL : ContinuousMap.Homotopy (he.invFun.comp he.toFun) (ContinuousMap.id C) :=
    Classical.choice he.left_inv
  let H0 : ContinuousMap.Homotopy (he.invFun.comp he.toFun) (ContinuousMap.const C c₀) :=
    { toFun := fun p => hL (p.1, c₀)
      continuous_toFun := hL.continuous.comp (continuous_fst.prodMk continuous_const)
      map_zero_left := fun c => by
        change hL (0, c₀) = he.invFun (he.toFun c)
        have h0 := hL.map_zero_left c₀
        change hL (0, c₀) = he.invFun (he.toFun c₀) at h0
        rw [h0]
      map_one_left := fun _ => hL.map_one_left c₀ }
  let Hc : ContinuousMap.Homotopy (ContinuousMap.const C c₀) (ContinuousMap.id C) :=
    H0.symm.trans hL
  exact {
    toFun := ContinuousMap.fst
    invFun := ⟨fun a => (a, c₀), continuous_id.prodMk continuous_const⟩
    left_inv := ⟨{
      toFun := fun p => (p.2.1, Hc (p.1, p.2.2))
      continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
        (Hc.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      map_zero_left := fun ⟨_, c⟩ => Prod.ext rfl (Hc.map_zero_left c)
      map_one_left := fun ⟨_, c⟩ => Prod.ext rfl (Hc.map_one_left c) }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }

lemma ker_prod_sphere_succ_zero (A : Type) [TopologicalSpace A] (n : ℕ) :
    LinearMap.ker (singHomMap (Prod.fst : A × Sphere (n + 1) → A) continuous_fst 0) = ⊥ := by
  let U : Set (A × Sphere (n + 1)) := Set.univ ×ˢ northOpen n
  let V : Set (A × Sphere (n + 1)) := Set.univ ×ˢ southOpen n
  have hU : IsOpen U := isOpen_univ.prod (isOpen_northOpen n)
  have hV : IsOpen V := isOpen_univ.prod (isOpen_southOpen n)
  have hUV : U ∪ V = Set.univ := by
    ext ⟨a, x⟩
    have hx : x ∈ northOpen n ∪ southOpen n := by rw [northOpen_union_southOpen]; trivial
    rcases hx with h | h <;> simp [U, V, h]
  have : ContractibleSpace ↥(northOpen n) := northOpen_contractible n
  have : ContractibleSpace ↥(southOpen n) := southOpen_contractible n
  let spU : ↥(northOpen n) := ⟨southPole n, by
    change (if Fin.last (n + 1) = Fin.last (n + 1) then (-1 : ℝ) else 0) ≠ 1; norm_num⟩
  let npV : ↥(southOpen n) := ⟨northPole n, by
    change (if Fin.last (n + 1) = Fin.last (n + 1) then (1 : ℝ) else 0) ≠ -1; norm_num⟩
  let eU : ↥U ≃ₜ A × ↥(northOpen n) :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
      invFun := fun p => ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)
      continuous_invFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  let eV : ↥V ≃ₜ A × ↥(southOpen n) :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
      invFun := fun p => ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)
      continuous_invFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  let hUeq := homotopyEquivProdContractible A ↥(northOpen n) spU
  let hVeq := homotopyEquivProdContractible A ↥(southOpen n) npV
  let sN : A → A × Sphere (n + 1) := fun a => (a, northPole n)
  let sS : A → A × Sphere (n + 1) := fun a => (a, southPole n)
  have hsN : Continuous sN := continuous_id.prodMk continuous_const
  have hsS : Continuous sS := continuous_id.prodMk continuous_const
  have hNS : singHomMap sN hsN 0 = singHomMap sS hsS 0 :=
    singHomMap_eq_of_homotopy hsN hsS (homotopyNorthToSouth A n) 0

  have hsurj : ∀ z : SingHom (A × Sphere (n + 1)) 0,
      ∃ a : SingHom A 0, singHomMap sS hsS 0 a = z := by
    intro z
    obtain ⟨⟨xu, xv⟩, rfl⟩ := mvSum_zero_surjective hU hV hUV z

    let euHom := (singHomEquivOfHomeomorph eU 0).trans (singHomEquivOfHomotopyEquiv hUeq 0)
    let evHom := (singHomEquivOfHomeomorph eV 0).trans (singHomEquivOfHomotopyEquiv hVeq 0)
    refine ⟨euHom xu + evHom xv, ?_⟩
    calc singHomMap sS hsS 0 (euHom xu + evHom xv)
        = singHomMap sS hsS 0 (euHom xu) + singHomMap sS hsS 0 (evHom xv) := map_add _ _ _
      _ = singHomMap sS hsS 0 (euHom xu) + singHomMap sN hsN 0 (evHom xv) := by rw [hNS]
      _ = singHomMap Subtype.val continuous_subtype_val 0 xu +
            singHomMap Subtype.val continuous_subtype_val 0 xv := by
        congr 1
        · conv_rhs => rw [← euHom.symm_apply_apply xu]
          dsimp only [euHom, LinearEquiv.symm_trans_apply]
          rw [singHomEquivOfHomeomorph_symm_apply, singHomEquivOfHomotopyEquiv_symm_apply,
            ← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp]
          rfl
        · conv_rhs => rw [← evHom.symm_apply_apply xv]
          dsimp only [evHom, LinearEquiv.symm_trans_apply]
          rw [singHomEquivOfHomeomorph_symm_apply, singHomEquivOfHomotopyEquiv_symm_apply,
            ← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp]
          rfl
  rw [Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨a, rfl⟩ := hsurj z
  have ha : a = 0 := by
    have hcomp : (singHomMap (Prod.fst : A × Sphere (n + 1) → A) continuous_fst 0).comp
        (singHomMap sS hsS 0) = LinearMap.id := by
      rw [← singHomMap_comp]; exact singHomMap_id A 0
    have := congrFun (congrArg DFunLike.coe hcomp) a
    exact this.symm.trans hz
  rw [ha, map_zero]

def prodUnivSetHomeo (A : Type) [TopologicalSpace A] {B : Type} [TopologicalSpace B]
    (S : Set B) : ↥((Set.univ : Set A) ×ˢ S) ≃ₜ A × ↥S where
  toFun p := (p.1.1, ⟨p.1.2, p.2.2⟩)
  invFun p := ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)
  continuous_invFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def prodUnivInterHomeo (A : Type) [TopologicalSpace A] {B : Type} [TopologicalSpace B]
    (S₁ S₂ : Set B) :
    ↥(((Set.univ : Set A) ×ˢ S₁) ∩ ((Set.univ : Set A) ×ˢ S₂)) ≃ₜ A × ↥(S₁ ∩ S₂) where
  toFun p := (p.1.1, ⟨p.1.2, ⟨p.2.1.2, p.2.2.2⟩⟩)
  invFun p := ⟨(p.1, p.2.1), ⟨⟨trivial, p.2.2.1⟩, ⟨trivial, p.2.2.2⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => ⟨p.2.1.2, p.2.2.2⟩)
  continuous_invFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

lemma singHomMap_congr {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {f g : Z₁ → Z₂} (hf : Continuous f) (hg : Continuous g) (h : f = g) (k : ℕ) :
    singHomMap f hf k = singHomMap g hg k := by
  subst h; rfl

abbrev prodNorthSet (A : Type) (n : ℕ) : Set (A × Sphere (n + 1)) := Set.univ ×ˢ northOpen n
abbrev prodSouthSet (A : Type) (n : ℕ) : Set (A × Sphere (n + 1)) := Set.univ ×ˢ southOpen n

lemma isOpen_prodNorthSet (A : Type) [TopologicalSpace A] (n : ℕ) : IsOpen (prodNorthSet A n) :=
  isOpen_univ.prod (isOpen_northOpen n)

lemma isOpen_prodSouthSet (A : Type) [TopologicalSpace A] (n : ℕ) : IsOpen (prodSouthSet A n) :=
  isOpen_univ.prod (isOpen_southOpen n)

lemma prodNorthSet_union_southSet (A : Type) (n : ℕ) :
    prodNorthSet A n ∪ prodSouthSet A n = Set.univ := by
  ext ⟨a, x⟩
  have hx : x ∈ northOpen n ∪ southOpen n := by rw [northOpen_union_southOpen]; trivial
  rcases hx with h | h <;> simp [prodNorthSet, prodSouthSet, h]

def southPoleInNorth (n : ℕ) : ↥(northOpen n) :=
  ⟨southPole n, by
    change (if Fin.last (n + 1) = Fin.last (n + 1) then (-1 : ℝ) else 0) ≠ 1; norm_num⟩

def northPoleInSouth (n : ℕ) : ↥(southOpen n) :=
  ⟨northPole n, by
    change (if Fin.last (n + 1) = Fin.last (n + 1) then (1 : ℝ) else 0) ≠ -1; norm_num⟩

noncomputable def prodNorthHomEquiv (A : Type) [TopologicalSpace A] (n m : ℕ) :
    SingHom ↥(prodNorthSet A n) m ≃ₗ[ℚ] SingHom A m := by
  haveI : ContractibleSpace ↥(northOpen n) := northOpen_contractible n
  exact (singHomEquivOfHomeomorph (prodUnivSetHomeo A (northOpen n)) m).trans
    (singHomEquivOfHomotopyEquiv
      (homotopyEquivProdContractible A ↥(northOpen n) (southPoleInNorth n)) m)

noncomputable def prodSouthHomEquiv (A : Type) [TopologicalSpace A] (n m : ℕ) :
    SingHom ↥(prodSouthSet A n) m ≃ₗ[ℚ] SingHom A m := by
  haveI : ContractibleSpace ↥(southOpen n) := southOpen_contractible n
  exact (singHomEquivOfHomeomorph (prodUnivSetHomeo A (southOpen n)) m).trans
    (singHomEquivOfHomotopyEquiv
      (homotopyEquivProdContractible A ↥(southOpen n) (northPoleInSouth n)) m)

noncomputable def prodInterHomEquiv (A : Type) [TopologicalSpace A] (n k : ℕ) :
    SingHom ↥(prodNorthSet A n ∩ prodSouthSet A n) k ≃ₗ[ℚ] SingHom (A × Sphere n) k :=
  (singHomEquivOfHomeomorph (prodUnivInterHomeo A (northOpen n) (southOpen n)) k).trans
    (singHomEquivOfHomotopyEquiv (homotopyEquivProdRight A (equatorHomotopyEquiv n)) k)

lemma prodInterHomEquiv_fst_north (A : Type) [TopologicalSpace A] (n k : ℕ)
    (w : SingHom ↥(prodNorthSet A n ∩ prodSouthSet A n) k) :
    singHomMap (Prod.fst : A × Sphere n → A) continuous_fst k (prodInterHomEquiv A n k w) =
      prodNorthHomEquiv A n k
        (singHomMap (fun x : ↥(prodNorthSet A n ∩ prodSouthSet A n) =>
            (⟨x.1, x.2.1⟩ : ↥(prodNorthSet A n)))
          (continuous_subtype_val.subtype_mk fun x => x.2.1) k w) := by
  dsimp only [prodInterHomEquiv, prodNorthHomEquiv, LinearEquiv.trans_apply]
  rw [singHomEquivOfHomotopyEquiv_apply, singHomEquivOfHomeomorph_apply,
    singHomEquivOfHomotopyEquiv_apply, singHomEquivOfHomeomorph_apply]
  conv_lhs =>
    rw [← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp]
  conv_rhs =>
    rw [← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp]
  exact congrFun (congrArg DFunLike.coe (singHomMap_congr _ _ (funext fun _ => rfl) k)) w

lemma prodInterHomEquiv_fst_south (A : Type) [TopologicalSpace A] (n k : ℕ)
    (w : SingHom ↥(prodNorthSet A n ∩ prodSouthSet A n) k) :
    singHomMap (Prod.fst : A × Sphere n → A) continuous_fst k (prodInterHomEquiv A n k w) =
      prodSouthHomEquiv A n k
        (singHomMap (fun x : ↥(prodNorthSet A n ∩ prodSouthSet A n) =>
            (⟨x.1, x.2.2⟩ : ↥(prodSouthSet A n)))
          (continuous_subtype_val.subtype_mk fun x => x.2.2) k w) := by
  dsimp only [prodInterHomEquiv, prodSouthHomEquiv, LinearEquiv.trans_apply]
  rw [singHomEquivOfHomotopyEquiv_apply, singHomEquivOfHomeomorph_apply,
    singHomEquivOfHomotopyEquiv_apply, singHomEquivOfHomeomorph_apply]
  conv_lhs =>
    rw [← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp]
  conv_rhs =>
    rw [← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp]
  exact congrFun (congrArg DFunLike.coe (singHomMap_congr _ _ (funext fun _ => rfl) k)) w

lemma prodMvSum_eq (A : Type) [TopologicalSpace A] (n m : ℕ)
    (xu : SingHom ↥(prodNorthSet A n) m) (xv : SingHom ↥(prodSouthSet A n) m) :
    mvSum (prodNorthSet A n) (prodSouthSet A n) m (xu, xv) =
      singHomMap (fun a : A => (a, southPole n)) (continuous_id.prodMk continuous_const) m
        (prodNorthHomEquiv A n m xu + prodSouthHomEquiv A n m xv) := by
  let sN : A → A × Sphere (n + 1) := fun a => (a, northPole n)
  let sS : A → A × Sphere (n + 1) := fun a => (a, southPole n)
  have hsN : Continuous sN := continuous_id.prodMk continuous_const
  have hsS : Continuous sS := continuous_id.prodMk continuous_const
  have hNS : singHomMap sN hsN m = singHomMap sS hsS m :=
    singHomMap_eq_of_homotopy hsN hsS (homotopyNorthToSouth A n) m
  calc mvSum (prodNorthSet A n) (prodSouthSet A n) m (xu, xv)
      = singHomMap Subtype.val continuous_subtype_val m xu +
          singHomMap Subtype.val continuous_subtype_val m xv := rfl
    _ = singHomMap sS hsS m (prodNorthHomEquiv A n m xu) +
          singHomMap sN hsN m (prodSouthHomEquiv A n m xv) := by
      congr 1
      · conv_lhs => rw [← (prodNorthHomEquiv A n m).symm_apply_apply xu]
        dsimp only [prodNorthHomEquiv, LinearEquiv.symm_trans_apply]
        rw [singHomEquivOfHomeomorph_symm_apply, singHomEquivOfHomotopyEquiv_symm_apply,
          ← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp]
        exact congrFun (congrArg DFunLike.coe (singHomMap_congr _ _ (funext fun _ => rfl) m)) _
      · conv_lhs => rw [← (prodSouthHomEquiv A n m).symm_apply_apply xv]
        dsimp only [prodSouthHomEquiv, LinearEquiv.symm_trans_apply]
        rw [singHomEquivOfHomeomorph_symm_apply, singHomEquivOfHomotopyEquiv_symm_apply,
          ← LinearMap.comp_apply, ← singHomMap_comp, ← LinearMap.comp_apply, ← singHomMap_comp]
        exact congrFun (congrArg DFunLike.coe (singHomMap_congr _ _ (funext fun _ => rfl) m)) _
    _ = singHomMap sS hsS m (prodNorthHomEquiv A n m xu) +
          singHomMap sS hsS m (prodSouthHomEquiv A n m xv) := by rw [hNS]
    _ = singHomMap sS hsS m (prodNorthHomEquiv A n m xu + prodSouthHomEquiv A n m xv) :=
        (map_add _ _ _).symm

noncomputable def kerProdSphereMap (A : Type) [TopologicalSpace A] (n k : ℕ) :
    LinearMap.ker (singHomMap (Prod.fst : A × Sphere (n + 1) → A) continuous_fst (k + 1)) →ₗ[ℚ]
      LinearMap.ker (singHomMap (Prod.fst : A × Sphere n → A) continuous_fst k) :=
  LinearMap.codRestrict _
    ((prodInterHomEquiv A n k).toLinearMap.comp
      ((mvBoundary (isOpen_prodNorthSet A n) (isOpen_prodSouthSet A n)
          (prodNorthSet_union_southSet A n) k).comp (LinearMap.ker _).subtype))
    fun z => by
      change singHomMap Prod.fst continuous_fst k (prodInterHomEquiv A n k
        (mvBoundary (isOpen_prodNorthSet A n) (isOpen_prodSouthSet A n)
          (prodNorthSet_union_southSet A n) k z.1)) = 0
      rw [prodInterHomEquiv_fst_north]
      have hmem : mvBoundary (isOpen_prodNorthSet A n) (isOpen_prodSouthSet A n)
          (prodNorthSet_union_southSet A n) k z.1 ∈
          LinearMap.ker (mvInc (prodNorthSet A n) (prodSouthSet A n) k) := by
        rw [← mv_exact_at_UV (isOpen_prodNorthSet A n) (isOpen_prodSouthSet A n)
          (prodNorthSet_union_southSet A n) k]
        exact ⟨z.1, rfl⟩
      have h1 : (mvInc (prodNorthSet A n) (prodSouthSet A n) k
          (mvBoundary (isOpen_prodNorthSet A n) (isOpen_prodSouthSet A n)
            (prodNorthSet_union_southSet A n) k z.1)).1 = 0 := congrArg Prod.fst hmem
      change prodNorthHomEquiv A n k
        (mvInc (prodNorthSet A n) (prodSouthSet A n) k _).1 = 0
      rw [h1, map_zero]

lemma kerProdSphereMap_val (A : Type) [TopologicalSpace A] (n k : ℕ)
    (z : LinearMap.ker (singHomMap (Prod.fst : A × Sphere (n + 1) → A) continuous_fst (k + 1))) :
    (kerProdSphereMap A n k z).1 =
      prodInterHomEquiv A n k
        (mvBoundary (isOpen_prodNorthSet A n) (isOpen_prodSouthSet A n)
          (prodNorthSet_union_southSet A n) k z.1) := rfl

lemma kerProdSphereMap_bijective (A : Type) [TopologicalSpace A] (n k : ℕ) :
    Function.Bijective (kerProdSphereMap A n k) := by
  have hU := isOpen_prodNorthSet A n
  have hV := isOpen_prodSouthSet A n
  have hUV := prodNorthSet_union_southSet A n
  let sS : A → A × Sphere (n + 1) := fun a => (a, southPole n)
  have hsS : Continuous sS := continuous_id.prodMk continuous_const
  have hcomp_sS : ∀ a : SingHom A (k + 1),
      singHomMap (Prod.fst : A × Sphere (n + 1) → A) continuous_fst (k + 1)
        (singHomMap sS hsS (k + 1) a) = a := by
    intro a
    have hid : singHomMap (Prod.fst ∘ sS) (continuous_fst.comp hsS) (k + 1) = LinearMap.id :=
      (singHomMap_congr _ continuous_id (funext fun _ => rfl) (k + 1)).trans
        (singHomMap_id A (k + 1))
    rw [← LinearMap.comp_apply, ← singHomMap_comp, hid, LinearMap.id_apply]
  constructor
  · -- Injective
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨z, hz⟩ hΦ
    apply Subtype.ext
    change z = 0
    have hbd : mvBoundary hU hV hUV k z = 0 := by
      apply (prodInterHomEquiv A n k).injective
      rw [map_zero, ← kerProdSphereMap_val A n k ⟨z, hz⟩]
      exact congrArg Subtype.val hΦ
    have hmem : z ∈ LinearMap.range (mvSum (prodNorthSet A n) (prodSouthSet A n) (k + 1)) := by
      rw [mv_exact_at_Z hU hV hUV k]; exact hbd
    rcases hmem with ⟨⟨xu, xv⟩, rfl⟩
    rw [prodMvSum_eq] at hz ⊢
    have ha : prodNorthHomEquiv A n (k + 1) xu + prodSouthHomEquiv A n (k + 1) xv = 0 :=
      (hcomp_sS _).symm.trans hz
    rw [ha, map_zero]
  · -- Surjective
    rintro ⟨y, hy⟩
    let w := (prodInterHomEquiv A n k).symm y
    have hw : w ∈ LinearMap.ker (mvInc (prodNorthSet A n) (prodSouthSet A n) k) := by
      change mvInc (prodNorthSet A n) (prodSouthSet A n) k w = 0
      ext
      · apply (prodNorthHomEquiv A n k).injective
        change prodNorthHomEquiv A n k
          (singHomMap (fun x : ↥(prodNorthSet A n ∩ prodSouthSet A n) =>
              (⟨x.1, x.2.1⟩ : ↥(prodNorthSet A n)))
            (continuous_subtype_val.subtype_mk fun x => x.2.1) k w) =
          prodNorthHomEquiv A n k 0
        rw [map_zero, ← prodInterHomEquiv_fst_north, (prodInterHomEquiv A n k).apply_symm_apply]
        exact hy
      · change - _ = (0 : SingHom ↥(prodSouthSet A n) k)
        rw [neg_eq_zero]
        apply (prodSouthHomEquiv A n k).injective
        rw [map_zero, ← prodInterHomEquiv_fst_south, (prodInterHomEquiv A n k).apply_symm_apply]
        exact hy
    rw [← mv_exact_at_UV hU hV hUV k] at hw
    rcases hw with ⟨x, hx⟩
    let x' := x - singHomMap sS hsS (k + 1)
      (singHomMap (Prod.fst : A × Sphere (n + 1) → A) continuous_fst (k + 1) x)
    have hx' : x' ∈ LinearMap.ker
        (singHomMap (Prod.fst : A × Sphere (n + 1) → A) continuous_fst (k + 1)) := by
      change singHomMap Prod.fst continuous_fst (k + 1) (x - _) = 0
      rw [map_sub, hcomp_sS, sub_self]
    refine ⟨⟨x', hx'⟩, Subtype.ext ?_⟩
    rw [kerProdSphereMap_val]
    have hbd_sS : mvBoundary hU hV hUV k
        (singHomMap sS hsS (k + 1)
          (singHomMap (Prod.fst : A × Sphere (n + 1) → A) continuous_fst (k + 1) x)) = 0 := by
      have hmem : singHomMap sS hsS (k + 1)
          (singHomMap (Prod.fst : A × Sphere (n + 1) → A) continuous_fst (k + 1) x) ∈
          LinearMap.range (mvSum (prodNorthSet A n) (prodSouthSet A n) (k + 1)) := by
        refine ⟨((prodNorthHomEquiv A n (k + 1)).symm
          (singHomMap Prod.fst continuous_fst (k + 1) x), 0), ?_⟩
        rw [prodMvSum_eq, (prodNorthHomEquiv A n (k + 1)).apply_symm_apply, map_zero, add_zero]
      rw [mv_exact_at_Z hU hV hUV k] at hmem
      exact hmem
    rw [map_sub, hbd_sS, sub_zero, hx, (prodInterHomEquiv A n k).apply_symm_apply]

noncomputable def kerProdSphereSucc (A : Type) [TopologicalSpace A] (n k : ℕ) :
    LinearMap.ker (singHomMap (Prod.fst : A × Sphere (n + 1) → A) continuous_fst (k + 1)) ≃ₗ[ℚ]
      LinearMap.ker (singHomMap (Prod.fst : A × Sphere n → A) continuous_fst k) :=
  LinearEquiv.ofBijective (kerProdSphereMap A n k) (kerProdSphereMap_bijective A n k)

lemma kerProdSphere_subsingleton (A : Type) [TopologicalSpace A] :
    ∀ (n k : ℕ), k < n →
      Subsingleton (LinearMap.ker (singHomMap (Prod.fst : A × Sphere n → A) continuous_fst k))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by
    rw [ker_prod_sphere_succ_zero]
    infer_instance
  | n + 1, k + 1, h => by
    have := kerProdSphere_subsingleton A n k (Nat.lt_of_succ_lt_succ h)
    exact (kerProdSphereSucc A n k).toEquiv.subsingleton

noncomputable def kerProdSphere_ge (A : Type) [TopologicalSpace A] :
    ∀ (n k : ℕ), n ≤ k →
      LinearMap.ker (singHomMap (Prod.fst : A × Sphere n → A) continuous_fst k) ≃ₗ[ℚ]
        SingHom A (k - n)
  | 0, k, _ => kerProdSphereZero A k
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, k + 1, h => by
    have e := (kerProdSphereSucc A n k).trans (kerProdSphere_ge A n k (Nat.le_of_succ_le_succ h))
    rw [← Nat.succ_sub_succ k n] at e
    exact e

noncomputable def singHomProdSphereLt (A : Type) [TopologicalSpace A] {n k : ℕ} (h : k < n) :
    SingHom (A × Sphere n) k ≃ₗ[ℚ] SingHom A k := by
  haveI := kerProdSphere_subsingleton A n k h
  let K := LinearMap.ker (singHomMap (Prod.fst : A × Sphere n → A) continuous_fst k)
  let dropK : (SingHom A k × ↥K) ≃ₗ[ℚ] SingHom A k :=
    LinearEquiv.ofLinearMap
      (LinearMap.fst ℚ (SingHom A k) ↥K)
      (LinearMap.prod (LinearMap.id : SingHom A k →ₗ[ℚ] SingHom A k) (0 : SingHom A k →ₗ[ℚ] ↥K))
      (LinearMap.ext fun _ => rfl)
      (LinearMap.ext fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _))
  exact (singHomProdSplit (baseSphere n) k).trans dropK

noncomputable def singHomProdSphereGe (A : Type) [TopologicalSpace A] {n k : ℕ} (h : n ≤ k) :
    SingHom (A × Sphere n) k ≃ₗ[ℚ] SingHom A k × SingHom A (k - n) :=
  (singHomProdSplit (baseSphere n) k).trans
    ((LinearEquiv.refl ℚ _).prodCongr (kerProdSphere_ge A n k h))

noncomputable def sphereHomeoPUnitProd (n : ℕ) : Sphere n ≃ₜ PUnit × Sphere n :=
  (Homeomorph.punitProd (Sphere n)).symm

noncomputable def singHomSphereZero {n : ℕ} (hn : 1 ≤ n) : SingHom (Sphere n) 0 ≃ₗ[ℚ] ℚ :=
  (singHomEquivOfHomeomorph (sphereHomeoPUnitProd n) 0).trans
    ((singHomProdSphereLt PUnit hn).trans singHom_punit_zero)

noncomputable def singHomSphereTop {n : ℕ} (hn : 1 ≤ n) : SingHom (Sphere n) n ≃ₗ[ℚ] ℚ := by
  have h1 : SingHom (Sphere n) n ≃ₗ[ℚ] SingHom PUnit n × SingHom PUnit 0 := by
    have e := (singHomEquivOfHomeomorph (sphereHomeoPUnitProd n) n).trans
      (singHomProdSphereGe PUnit (le_refl n))
    rw [Nat.sub_self] at e
    exact e
  haveI : Subsingleton (SingHom PUnit n) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    exact singHom_punit_succ m
  let dropFst : (SingHom PUnit n × SingHom PUnit 0) ≃ₗ[ℚ] SingHom PUnit 0 :=
    LinearEquiv.ofLinearMap
      (LinearMap.snd ℚ (SingHom PUnit n) (SingHom PUnit 0))
      (LinearMap.prod (0 : SingHom PUnit 0 →ₗ[ℚ] SingHom PUnit n)
        (LinearMap.id : SingHom PUnit 0 →ₗ[ℚ] SingHom PUnit 0))
      (LinearMap.ext fun _ => rfl)
      (LinearMap.ext fun ⟨_, _⟩ => Prod.ext (Subsingleton.elim _ _) rfl)
  exact h1.trans (dropFst.trans singHom_punit_zero)

lemma singHomSphereSubsingleton {n k : ℕ} (_hn : 1 ≤ n) (hk0 : k ≠ 0) (hkn : k ≠ n) :
    Subsingleton (SingHom (Sphere n) k) := by
  have hpk : Subsingleton (SingHom PUnit k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact singHom_punit_succ m
  by_cases hlt : k < n
  · exact ((singHomEquivOfHomeomorph (sphereHomeoPUnitProd n) k).trans
      (singHomProdSphereLt PUnit hlt)).toEquiv.subsingleton
  · have hle : n ≤ k := not_lt.mp hlt
    have hsub0 : k - n ≠ 0 := by omega
    have hpsub : Subsingleton (SingHom PUnit (k - n)) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hsub0
      rw [hm]; exact singHom_punit_succ m
    exact ((singHomEquivOfHomeomorph (sphereHomeoPUnitProd n) k).trans
      (singHomProdSphereGe PUnit hle)).toEquiv.subsingleton

noncomputable def projMk (N : ℕ) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) : ComplexProj N :=
  Quotient.mk (projectivizationSetoid ℂ (Fin (N + 1) → ℂ)) ⟨v, hv⟩

lemma projMk_eq_iff {N : ℕ} {v w : Fin (N + 1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    projMk N v hv = projMk N w hw ↔ ∃ a : ℂˣ, a • w = v := by
  change Quotient.mk (projectivizationSetoid ℂ (Fin (N + 1) → ℂ)) ⟨v, hv⟩ =
    Quotient.mk (projectivizationSetoid ℂ (Fin (N + 1) → ℂ)) ⟨w, hw⟩ ↔ _
  rw [Quotient.eq]
  rfl

lemma continuous_projMk (N : ℕ) :
    Continuous (fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => projMk N v.1 v.2) :=
  continuous_quot_mk

lemma isQuotientMap_projMk (N : ℕ) :
    Topology.IsQuotientMap (fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => projMk N v.1 v.2) :=
  isQuotientMap_quot_mk

lemma isOpenMap_projMk (N : ℕ) :
    IsOpenMap (fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => projMk N v.1 v.2) := by
  intro U hU
  rw [← (isQuotientMap_projMk N).isOpen_preimage]
  have hpre : (fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => projMk N v.1 v.2) ⁻¹'
      ((fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => projMk N v.1 v.2) '' U) =
      ⋃ a : ℂˣ, (fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} =>
        (⟨a • v.1, smul_ne_zero a.ne_zero v.2⟩ : {v : Fin (N + 1) → ℂ // v ≠ 0})) ⁻¹' U := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, projMk_eq_iff]
    constructor
    · rintro ⟨w, hw, a, ha⟩
      refine ⟨a, ?_⟩
      have : (⟨a • v.1, smul_ne_zero a.ne_zero v.2⟩ : {v : Fin (N + 1) → ℂ // v ≠ 0}) = w :=
        Subtype.ext ha
      rwa [this]
    · rintro ⟨a, ha⟩
      exact ⟨⟨a • v.1, smul_ne_zero a.ne_zero v.2⟩, ha, a, rfl⟩
  rw [hpre]
  refine isOpen_iUnion fun a => hU.preimage ?_
  exact Continuous.subtype_mk (continuous_const.smul continuous_subtype_val) _

lemma isQuotientMap_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hcont : Continuous f) (hopen : IsOpenMap f) (hsurj : Function.Surjective f) :
    Topology.IsQuotientMap f :=
  ⟨Topology.IsCoinducing.of_isOpen_preimage_iff_isOpen fun s =>
    ⟨fun hs => by rw [← Set.image_preimage_eq s hsurj]; exact hopen _ hs,
     fun hs => hs.preimage hcont⟩, hsurj⟩

def affineOpen (N : ℕ) (j : Fin (N + 1)) : Set (ComplexProj N) :=
  {p | ∀ v : {v : Fin (N + 1) → ℂ // v ≠ 0}, projMk N v.1 v.2 = p → v.1 j ≠ 0}

lemma mem_affineOpen_projMk {N : ℕ} {j : Fin (N + 1)} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    projMk N v hv ∈ affineOpen N j ↔ v j ≠ 0 := by
  constructor
  · intro h; exact h ⟨v, hv⟩ rfl
  · intro hvj w hw
    obtain ⟨a, ha⟩ := (projMk_eq_iff w.2 hv).mp hw
    intro hwj
    have := congrFun ha j
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hwj] at this
    exact hvj ((mul_eq_zero.mp this).resolve_left a.ne_zero)

lemma isOpen_affineOpen (N : ℕ) (j : Fin (N + 1)) : IsOpen (affineOpen N j) := by
  rw [(isQuotientMap_projMk N).isOpen_preimage.symm]
  have hpre : (fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => projMk N v.1 v.2) ⁻¹' affineOpen N j =
      {v | v.1 j ≠ 0} := by
    ext v; exact mem_affineOpen_projMk v.2
  rw [hpre]
  exact isOpen_ne_fun ((continuous_apply j).comp continuous_subtype_val) continuous_const

noncomputable def affineHomeo (N : ℕ) (j : Fin (N + 1)) : ↥(affineOpen N j) ≃ₜ (Fin N → ℂ) := by
  let toFun : ↥(affineOpen N j) → (Fin N → ℂ) := fun p =>
    Quotient.liftOn p.1
      (fun v => fun k : Fin N => v.1 (j.succAbove k) / v.1 j)
      (fun v w ⟨a, ha⟩ => by
        funext k
        have h1 : v.1 (j.succAbove k) = (a : ℂ) * w.1 (j.succAbove k) := by
          have := congrFun ha (j.succAbove k)
          simpa [Units.smul_def, smul_eq_mul] using this.symm
        have h2 : v.1 j = (a : ℂ) * w.1 j := by
          have := congrFun ha j
          simpa [Units.smul_def, smul_eq_mul] using this.symm
        rw [h1, h2, mul_div_mul_left _ _ a.ne_zero])
  let invFun : (Fin N → ℂ) → ↥(affineOpen N j) := fun w =>
    ⟨affineEmbed N j w, (mem_affineOpen_projMk _).mpr (by
      change j.insertNth (α := fun _ => ℂ) (1 : ℂ) w j ≠ 0
      rw [Fin.insertNth_apply_same]; exact one_ne_zero)⟩
  have hleft : ∀ p, invFun (toFun p) = p := by
    rintro ⟨p, hp⟩
    refine Quotient.inductionOn p (fun v hv => ?_) hp
    apply Subtype.ext
    dsimp only [toFun, invFun, affineEmbed]
    change projMk N _ _ = projMk N v.1 v.2
    rw [projMk_eq_iff]
    have hvj : v.1 j ≠ 0 := (mem_affineOpen_projMk v.2).mp hv
    refine ⟨Units.mk0 (v.1 j)⁻¹ (inv_ne_zero hvj), ?_⟩
    funext i
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
    refine Fin.succAboveCases j ?_ (fun k => ?_) i
    · change (v.1 j)⁻¹ * v.1 j = j.insertNth (α := fun _ => ℂ) (1 : ℂ) _ j
      rw [Fin.insertNth_apply_same, inv_mul_cancel₀ hvj]
    · change (v.1 j)⁻¹ * v.1 (j.succAbove k) =
        j.insertNth (α := fun _ => ℂ) (1 : ℂ) _ (j.succAbove k)
      rw [Fin.insertNth_apply_succAbove]
      change (v.1 j)⁻¹ * v.1 (j.succAbove k) = v.1 (j.succAbove k) / v.1 j
      rw [div_eq_inv_mul]
  have hright : ∀ w, toFun (invFun w) = w := by
    intro w; funext k
    change (j.insertNth (α := fun _ => ℂ) (1 : ℂ) w (j.succAbove k)) /
        (j.insertNth (α := fun _ => ℂ) (1 : ℂ) w j) = w k
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, div_one]
  have hcont_inv : Continuous invFun := by
    have hvec : Continuous (fun w : Fin N → ℂ =>
        (⟨j.insertNth (α := fun _ => ℂ) (1 : ℂ) w,
          fun h => one_ne_zero
            ((Fin.insertNth_apply_same (α := fun _ => ℂ) j (1 : ℂ) w).symm.trans
              (congrFun h j))⟩ : {v : Fin (N + 1) → ℂ // v ≠ 0})) := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      refine Fin.succAboveCases j ?_ (fun k => ?_) i
      · simp only [Fin.insertNth_apply_same]; exact continuous_const
      · simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply k
    exact ((continuous_projMk N).comp hvec).subtype_mk _
  have hcont_to : Continuous toFun := by

    let qU : {v : {v : Fin (N + 1) → ℂ // v ≠ 0} // projMk N v.1 v.2 ∈ affineOpen N j} →
        ↥(affineOpen N j) := fun v => ⟨projMk N v.1.1 v.1.2, v.2⟩
    have hqU : Topology.IsQuotientMap qU :=
      (isQuotientMap_projMk N).restrictPreimage_isOpen (isOpen_affineOpen N j)
    rw [hqU.continuous_iff]
    refine continuous_pi fun k => ?_
    exact (((continuous_apply (j.succAbove k)).comp continuous_subtype_val).comp
      continuous_subtype_val).div
      (((continuous_apply j).comp continuous_subtype_val).comp continuous_subtype_val)
      (fun v => (mem_affineOpen_projMk v.1.2).mp v.2)
  exact {
    toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
    continuous_toFun := hcont_to, continuous_invFun := hcont_inv }

lemma continuous_affineEmbed (N : ℕ) (j : Fin (N + 1)) : Continuous (affineEmbed N j) :=
  continuous_subtype_val.comp (affineHomeo N j).symm.continuous

noncomputable def complexProj1HomeoSphere2 : ComplexProj 1 ≃ₜ Sphere 2 := by
  let hopf : {v : Fin 2 → ℂ // v ≠ 0} → Sphere 2 := fun v =>
    let z0 := v.1 0
    let z1 := v.1 1
    let r := Complex.normSq z0 + Complex.normSq z1
    have hr : 0 < r := by
      have h0 : 0 ≤ Complex.normSq z0 := Complex.normSq_nonneg z0
      have h1 : 0 ≤ Complex.normSq z1 := Complex.normSq_nonneg z1
      by_contra hle
      have hsum0 : Complex.normSq z0 + Complex.normSq z1 = 0 :=
        le_antisymm (not_lt.mp hle) (by linarith)
      have hz0 : z0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have hz1 : z1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      exact v.2 (by funext i; fin_cases i <;> [exact hz0; exact hz1])
    ⟨![(Complex.normSq z0 - Complex.normSq z1) / r,
       2 * (z0 * starRingEnd ℂ z1).re / r,
       2 * (z0 * starRingEnd ℂ z1).im / r],
     by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      have hre : (z0 * starRingEnd ℂ z1).re ^ 2 + (z0 * starRingEnd ℂ z1).im ^ 2 =
          Complex.normSq z0 * Complex.normSq z1 := by
        simp only [sq, ← Complex.normSq_apply, map_mul, Complex.normSq_conj]
      field_simp [ne_of_gt hr]
      nlinarith [hre]⟩
  let toFun : ComplexProj 1 → Sphere 2 :=
    Quotient.lift hopf fun v w ⟨a, ha⟩ => by
      apply Subtype.ext; funext i
      have h0 : v.1 0 = (a : ℂ) * w.1 0 := by
        simpa [Units.smul_def, smul_eq_mul] using (congrFun ha 0).symm
      have h1 : v.1 1 = (a : ℂ) * w.1 1 := by
        simpa [Units.smul_def, smul_eq_mul] using (congrFun ha 1).symm
      have ha_pos : Complex.normSq (a : ℂ) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr a.ne_zero)
      have hprod : v.1 0 * starRingEnd ℂ (v.1 1) =
          ((Complex.normSq (a : ℂ) : ℝ) : ℂ) * (w.1 0 * starRingEnd ℂ (w.1 1)) := by
        rw [h0, h1, map_mul]
        have hmul : (a : ℂ) * starRingEnd ℂ (a : ℂ) = ((Complex.normSq (a : ℂ) : ℝ) : ℂ) := by
          rw [Complex.mul_conj]
        calc (a : ℂ) * w.1 0 * (starRingEnd ℂ (a : ℂ) * starRingEnd ℂ (w.1 1))
            = ((a : ℂ) * starRingEnd ℂ (a : ℂ)) * (w.1 0 * starRingEnd ℂ (w.1 1)) := by ring
          _ = _ := by rw [hmul]
      fin_cases i
      · change (Complex.normSq (v.1 0) - Complex.normSq (v.1 1)) /
            (Complex.normSq (v.1 0) + Complex.normSq (v.1 1)) =
          (Complex.normSq (w.1 0) - Complex.normSq (w.1 1)) /
            (Complex.normSq (w.1 0) + Complex.normSq (w.1 1))
        rw [h0, h1, map_mul, map_mul, ← mul_sub, ← mul_add, mul_div_mul_left _ _ ha_pos]
      · change 2 * (v.1 0 * starRingEnd ℂ (v.1 1)).re /
            (Complex.normSq (v.1 0) + Complex.normSq (v.1 1)) =
          2 * (w.1 0 * starRingEnd ℂ (w.1 1)).re /
            (Complex.normSq (w.1 0) + Complex.normSq (w.1 1))
        rw [hprod, Complex.re_ofReal_mul, h0, h1, map_mul, map_mul, ← mul_add, mul_left_comm,
          mul_div_mul_left _ _ ha_pos]
      · change 2 * (v.1 0 * starRingEnd ℂ (v.1 1)).im /
            (Complex.normSq (v.1 0) + Complex.normSq (v.1 1)) =
          2 * (w.1 0 * starRingEnd ℂ (w.1 1)).im /
            (Complex.normSq (w.1 0) + Complex.normSq (w.1 1))
        rw [hprod, Complex.im_ofReal_mul, h0, h1, map_mul, map_mul, ← mul_add, mul_left_comm,
          mul_div_mul_left _ _ ha_pos]
  let invFun : Sphere 2 → ComplexProj 1 := fun x =>
    if h : x.1 0 ≠ -1 then
      projMk 1 ![(1 + x.1 0 : ℝ), (x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I] (by
        intro hv
        have : ((1 + x.1 0 : ℝ) : ℂ) = 0 := congrFun hv 0
        exact h (by have := Complex.ofReal_eq_zero.mp this; linarith))
    else
      projMk 1 ![(x.1 1 : ℂ) + (x.1 2 : ℂ) * Complex.I, (1 - x.1 0 : ℝ)] (by
        intro hv
        have : ((1 - x.1 0 : ℝ) : ℂ) = 0 := congrFun hv 1
        have hx0 : x.1 0 = -1 := not_ne_iff.mp h
        have := Complex.ofReal_eq_zero.mp this
        linarith)
  have hinv_eq_on_ne1 : ∀ (x : Sphere 2) (hx1 : x.1 0 ≠ 1),
      invFun x = projMk 1 ![(x.1 1 : ℂ) + (x.1 2 : ℂ) * Complex.I, (1 - x.1 0 : ℝ)] (by
        intro hv
        have : ((1 - x.1 0 : ℝ) : ℂ) = 0 := congrFun hv 1
        exact hx1 (by have := Complex.ofReal_eq_zero.mp this; linarith)) := by
    intro x hx1
    by_cases h : x.1 0 ≠ -1
    · dsimp only [invFun]; rw [dif_pos h, projMk_eq_iff]
      have h1m : ((1 - x.1 0 : ℝ) : ℂ) ≠ 0 := by
        intro hc; exact hx1 (by have := Complex.ofReal_eq_zero.mp hc; linarith)
      have h1p : ((1 + x.1 0 : ℝ) : ℂ) ≠ 0 := by
        intro hc; exact h (by have := Complex.ofReal_eq_zero.mp hc; linarith)
      have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
        simpa [Fin.sum_univ_three] using x.2
      have hprod : ((x.1 1 : ℂ) + (x.1 2 : ℂ) * Complex.I) *
          ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I) =
          ((1 + x.1 0 : ℝ) : ℂ) * ((1 - x.1 0 : ℝ) : ℂ) := by
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        push_cast
        have hsqC : (x.1 0 : ℂ) ^ 2 + (x.1 1 : ℂ) ^ 2 + (x.1 2 : ℂ) ^ 2 = 1 := by
          exact_mod_cast hsq
        linear_combination hsqC - (x.1 2 : ℂ) ^ 2 * hI
      refine ⟨Units.mk0 (((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I) / ((1 - x.1 0 : ℝ) : ℂ)) (by
        refine div_ne_zero ?_ h1m
        intro h0
        rw [h0, mul_zero] at hprod
        rcases mul_eq_zero.mp hprod.symm with ha | hb
        · exact h1p ha
        · exact h1m hb), ?_⟩
      funext i; fin_cases i
      · change (((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I) / ((1 - x.1 0 : ℝ) : ℂ)) *
            ((x.1 1 : ℂ) + (x.1 2 : ℂ) * Complex.I) = ((1 + x.1 0 : ℝ) : ℂ)
        rw [div_mul_eq_mul_div, mul_comm, hprod, mul_div_cancel_right₀ _ h1m]
      · change (((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I) / ((1 - x.1 0 : ℝ) : ℂ)) *
            ((1 - x.1 0 : ℝ) : ℂ) = (x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I
        rw [div_mul_cancel₀ _ h1m]
    · dsimp only [invFun]; rw [dif_neg h]
  have hleft : ∀ p, invFun (toFun p) = p := by
    intro p
    refine Quotient.inductionOn p fun v => ?_
    change invFun (hopf v) = projMk 1 v.1 v.2
    have h0 : 0 ≤ Complex.normSq (v.1 0) := Complex.normSq_nonneg _
    have h1 : 0 ≤ Complex.normSq (v.1 1) := Complex.normSq_nonneg _
    have hr : 0 < Complex.normSq (v.1 0) + Complex.normSq (v.1 1) := by
      by_contra hle
      have hs0 : Complex.normSq (v.1 0) + Complex.normSq (v.1 1) = 0 :=
        le_antisymm (not_lt.mp hle) (by linarith)
      have hz0 : v.1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have hz1 : v.1 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      exact v.2 (by funext i; fin_cases i <;> [exact hz0; exact hz1])
    by_cases hv0 : v.1 0 = 0
    · have hv1 : v.1 1 ≠ 0 := fun hc => v.2 (by funext i; fin_cases i <;> [exact hv0; exact hc])
      have hns1_ne : Complex.normSq (v.1 1) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hv1)
      have hx0 : (hopf v).1 0 = -1 := by
        change (Complex.normSq (v.1 0) - Complex.normSq (v.1 1)) /
          (Complex.normSq (v.1 0) + Complex.normSq (v.1 1)) = -1
        rw [hv0, map_zero, zero_sub, zero_add, neg_div, div_self hns1_ne]
      dsimp only [invFun]; rw [dif_neg (not_not.mpr hx0), projMk_eq_iff]
      refine ⟨Units.mk0 ((2 : ℂ) / v.1 1) (div_ne_zero (by norm_num) hv1), ?_⟩
      funext i; fin_cases i
      · change (2 / v.1 1) * v.1 0 = ((hopf v).1 1 : ℂ) + ((hopf v).1 2 : ℂ) * Complex.I
        simp [hopf, hv0]
      · change (2 / v.1 1) * v.1 1 = ((1 - (hopf v).1 0 : ℝ) : ℂ)
        rw [div_mul_cancel₀ _ hv1, hx0]; norm_num
    · have hne : (hopf v).1 0 ≠ -1 := by
        change (Complex.normSq (v.1 0) - Complex.normSq (v.1 1)) /
          (Complex.normSq (v.1 0) + Complex.normSq (v.1 1)) ≠ -1
        intro hc
        rw [div_eq_iff (ne_of_gt hr)] at hc
        have : Complex.normSq (v.1 0) = 0 := by linarith
        exact hv0 (Complex.normSq_eq_zero.mp this)
      dsimp only [invFun]; rw [dif_pos hne, projMk_eq_iff]
      have hconj : starRingEnd ℂ (v.1 0) ≠ 0 := by
        intro hc; exact hv0 ((map_eq_zero (starRingEnd ℂ)).mp hc)
      refine ⟨Units.mk0 (2 * starRingEnd ℂ (v.1 0) /
          ((Complex.normSq (v.1 0) + Complex.normSq (v.1 1) : ℝ) : ℂ))
        (div_ne_zero (mul_ne_zero (by norm_num) hconj) (by exact_mod_cast ne_of_gt hr)), ?_⟩
      have hrC : ((Complex.normSq (v.1 0) + Complex.normSq (v.1 1) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt hr
      funext i; fin_cases i
      · change (2 * starRingEnd ℂ (v.1 0) /
            ((Complex.normSq (v.1 0) + Complex.normSq (v.1 1) : ℝ) : ℂ)) * v.1 0 =
          ((1 + (Complex.normSq (v.1 0) - Complex.normSq (v.1 1)) /
            (Complex.normSq (v.1 0) + Complex.normSq (v.1 1)) : ℝ) : ℂ)
        have hmc : starRingEnd ℂ (v.1 0) * v.1 0 = ((Complex.normSq (v.1 0) : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        push_cast at hrC ⊢
        field_simp [hrC]
        linear_combination 2 * hmc
      · change (2 * starRingEnd ℂ (v.1 0) /
            ((Complex.normSq (v.1 0) + Complex.normSq (v.1 1) : ℝ) : ℂ)) * v.1 1 =
          ((2 * (v.1 0 * starRingEnd ℂ (v.1 1)).re /
            (Complex.normSq (v.1 0) + Complex.normSq (v.1 1)) : ℝ) : ℂ) -
          ((2 * (v.1 0 * starRingEnd ℂ (v.1 1)).im /
            (Complex.normSq (v.1 0) + Complex.normSq (v.1 1)) : ℝ) : ℂ) * Complex.I
        have hreim : ((v.1 0 * starRingEnd ℂ (v.1 1)).re : ℂ) -
            ((v.1 0 * starRingEnd ℂ (v.1 1)).im : ℂ) * Complex.I =
            starRingEnd ℂ (v.1 0) * v.1 1 := by
          apply Complex.ext
          · simp [Complex.mul_re]
          · simp [Complex.mul_im]; ring
        push_cast at hrC ⊢
        field_simp [hrC]
        rw [← hreim]
  have hright : ∀ x, toFun (invFun x) = x := by
    intro x
    have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by simpa [Fin.sum_univ_three] using x.2
    by_cases h : x.1 0 ≠ -1
    · dsimp only [invFun]; rw [dif_pos h]
      change hopf _ = x
      apply Subtype.ext; funext i
      have h1p : 1 + x.1 0 ≠ 0 := by intro hc; exact h (by linarith)
      have hns0 : Complex.normSq ((1 + x.1 0 : ℝ) : ℂ) = (1 + x.1 0) ^ 2 := by
        rw [Complex.normSq_ofReal, sq]
      have hns1 : Complex.normSq ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I) =
          x.1 1 ^ 2 + x.1 2 ^ 2 := by
        rw [Complex.normSq_apply]; simp [sq]
      have hprod_re : (((1 + x.1 0 : ℝ) : ℂ) *
          starRingEnd ℂ ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I)).re = (1 + x.1 0) * x.1 1 := by
        simp [map_sub, map_mul]
      have hprod_im : (((1 + x.1 0 : ℝ) : ℂ) *
          starRingEnd ℂ ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I)).im = (1 + x.1 0) * x.1 2 := by
        simp [map_sub, map_mul]
      have hr : (1 + x.1 0) ^ 2 + (x.1 1 ^ 2 + x.1 2 ^ 2) = 2 * (1 + x.1 0) := by nlinarith
      fin_cases i
      · change (Complex.normSq ((1 + x.1 0 : ℝ) : ℂ) -
            Complex.normSq ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I)) /
          (Complex.normSq ((1 + x.1 0 : ℝ) : ℂ) +
            Complex.normSq ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I)) = x.1 0
        rw [hns0, hns1, hr]
        field_simp [h1p]; nlinarith
      · change 2 * (((1 + x.1 0 : ℝ) : ℂ) *
            starRingEnd ℂ ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I)).re /
          (Complex.normSq ((1 + x.1 0 : ℝ) : ℂ) +
            Complex.normSq ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I)) = x.1 1
        rw [hns0, hns1, hprod_re, hr]
        field_simp [h1p]
      · change 2 * (((1 + x.1 0 : ℝ) : ℂ) *
            starRingEnd ℂ ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I)).im /
          (Complex.normSq ((1 + x.1 0 : ℝ) : ℂ) +
            Complex.normSq ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I)) = x.1 2
        rw [hns0, hns1, hprod_im, hr]
        field_simp [h1p]
    · have hx0 : x.1 0 = -1 := not_ne_iff.mp h
      have hx12 : x.1 1 = 0 ∧ x.1 2 = 0 := by
        have h0 : x.1 1 ^ 2 + x.1 2 ^ 2 = 0 := by nlinarith [hx0]
        exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2)]),
               sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2)])⟩
      dsimp only [invFun]; rw [dif_neg h]
      change hopf _ = x
      apply Subtype.ext; funext i
      fin_cases i <;> simp [hopf, hx0, hx12.1, hx12.2]
  have hcont_to : Continuous toFun := by
    rw [(isQuotientMap_projMk 1).continuous_iff]
    have hr : Continuous (fun v : {v : Fin 2 → ℂ // v ≠ 0} =>
        Complex.normSq (v.1 0) + Complex.normSq (v.1 1)) :=
      (Complex.continuous_normSq.comp ((continuous_apply 0).comp continuous_subtype_val)).add
        (Complex.continuous_normSq.comp ((continuous_apply 1).comp continuous_subtype_val))
    have hrne : ∀ v : {v : Fin 2 → ℂ // v ≠ 0},
        Complex.normSq (v.1 0) + Complex.normSq (v.1 1) ≠ 0 := fun v h0 => by
      have ha : 0 ≤ Complex.normSq (v.1 0) := Complex.normSq_nonneg _
      have hb : 0 ≤ Complex.normSq (v.1 1) := Complex.normSq_nonneg _
      have hz0 : v.1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have hz1 : v.1 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      exact v.2 (by funext i; fin_cases i <;> [exact hz0; exact hz1])
    have hprod : Continuous (fun v : {v : Fin 2 → ℂ // v ≠ 0} =>
        v.1 0 * starRingEnd ℂ (v.1 1)) :=
      ((continuous_apply 0).comp continuous_subtype_val).mul
        (Complex.continuous_conj.comp ((continuous_apply 1).comp continuous_subtype_val))
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact ((Complex.continuous_normSq.comp ((continuous_apply 0).comp continuous_subtype_val)).sub
        (Complex.continuous_normSq.comp
          ((continuous_apply 1).comp continuous_subtype_val))).div hr hrne
    · exact (continuous_const.mul (Complex.continuous_re.comp hprod)).div hr hrne
    · exact (continuous_const.mul (Complex.continuous_im.comp hprod)).div hr hrne
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x.1 0 ≠ -1
    · have hopen : IsOpen {y : Sphere 2 | y.1 0 ≠ -1} :=
        isOpen_ne_fun ((continuous_apply 0).comp continuous_subtype_val) continuous_const

      have hcont_loc : ContinuousOn (fun y : Sphere 2 =>
          affineEmbed 1 0 (fun _ => ((y.1 1 : ℂ) - (y.1 2 : ℂ) * Complex.I) / (1 + y.1 0 : ℝ)))
          {y : Sphere 2 | y.1 0 ≠ -1} := by
        refine (continuous_affineEmbed 1 0).comp_continuousOn (continuousOn_pi.mpr fun _ => ?_)
        refine ContinuousOn.div ?_ ?_ (fun y hy => by
          intro hc; exact hy (by have := Complex.ofReal_eq_zero.mp hc; linarith))
        · exact ((Complex.continuous_ofReal.comp
            ((continuous_apply 1).comp continuous_subtype_val)).sub
            ((Complex.continuous_ofReal.comp ((continuous_apply 2).comp continuous_subtype_val)).mul
              continuous_const)).continuousOn
        · exact (Complex.continuous_ofReal.comp
            (continuous_const.add ((continuous_apply 0).comp continuous_subtype_val))).continuousOn
      refine (hcont_loc.continuousAt (hopen.mem_nhds h)).congr ?_
      filter_upwards [hopen.mem_nhds h] with y hy
      dsimp only [invFun]; rw [dif_pos hy, affineEmbed]
      change projMk 1 _ _ = projMk 1 _ _
      rw [projMk_eq_iff]
      have h1p : ((1 + y.1 0 : ℝ) : ℂ) ≠ 0 := by
        intro hc; exact hy (by have := Complex.ofReal_eq_zero.mp hc; linarith)
      refine ⟨Units.mk0 ((1 + y.1 0 : ℝ) : ℂ)⁻¹ (inv_ne_zero h1p), ?_⟩
      funext i; fin_cases i
      · change ((1 + y.1 0 : ℝ) : ℂ)⁻¹ * ((1 + y.1 0 : ℝ) : ℂ) = 1
        exact inv_mul_cancel₀ h1p
      · change ((1 + y.1 0 : ℝ) : ℂ)⁻¹ * ((y.1 1 : ℂ) - (y.1 2 : ℂ) * Complex.I) =
          ((y.1 1 : ℂ) - (y.1 2 : ℂ) * Complex.I) / ((1 + y.1 0 : ℝ) : ℂ)
        rw [div_eq_inv_mul]
    · have hx1 : x.1 0 ≠ 1 := by have : x.1 0 = -1 := not_ne_iff.mp h; linarith
      have hopen : IsOpen {y : Sphere 2 | y.1 0 ≠ 1} :=
        isOpen_ne_fun ((continuous_apply 0).comp continuous_subtype_val) continuous_const
      have hcont_loc : ContinuousOn (fun y : Sphere 2 =>
          affineEmbed 1 1 (fun _ => ((y.1 1 : ℂ) + (y.1 2 : ℂ) * Complex.I) / (1 - y.1 0 : ℝ)))
          {y : Sphere 2 | y.1 0 ≠ 1} := by
        refine (continuous_affineEmbed 1 1).comp_continuousOn (continuousOn_pi.mpr fun _ => ?_)
        refine ContinuousOn.div ?_ ?_ (fun y hy => by
          intro hc; exact hy (by have := Complex.ofReal_eq_zero.mp hc; linarith))
        · exact ((Complex.continuous_ofReal.comp
            ((continuous_apply 1).comp continuous_subtype_val)).add
            ((Complex.continuous_ofReal.comp ((continuous_apply 2).comp continuous_subtype_val)).mul
              continuous_const)).continuousOn
        · exact (Complex.continuous_ofReal.comp
            (continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val))).continuousOn
      refine (hcont_loc.continuousAt (hopen.mem_nhds hx1)).congr ?_
      filter_upwards [hopen.mem_nhds hx1] with y hy
      rw [hinv_eq_on_ne1 y hy, affineEmbed]
      change projMk 1 _ _ = projMk 1 _ _
      rw [projMk_eq_iff]
      have h1m : ((1 - y.1 0 : ℝ) : ℂ) ≠ 0 := by
        intro hc; exact hy (by have := Complex.ofReal_eq_zero.mp hc; linarith)
      refine ⟨Units.mk0 ((1 - y.1 0 : ℝ) : ℂ)⁻¹ (inv_ne_zero h1m), ?_⟩
      funext i; fin_cases i
      · change ((1 - y.1 0 : ℝ) : ℂ)⁻¹ * ((y.1 1 : ℂ) + (y.1 2 : ℂ) * Complex.I) =
          ((y.1 1 : ℂ) + (y.1 2 : ℂ) * Complex.I) / ((1 - y.1 0 : ℝ) : ℂ)
        rw [div_eq_inv_mul]
      · change ((1 - y.1 0 : ℝ) : ℂ)⁻¹ * ((1 - y.1 0 : ℝ) : ℂ) = 1
        exact inv_mul_cancel₀ h1m
  exact {
    toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
    continuous_toFun := hcont_to, continuous_invFun := hcont_inv }

lemma fin2_eq_zero {v : Fin 2 → ℂ} (h0 : v 0 = 0) (h1 : v 1 = 0) : v = 0 :=
  funext fun i => by
    fin_cases i
    · exact h0
    · exact h1

lemma normSq_pair_pos {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    0 < Complex.normSq (w 0) + Complex.normSq (w 1) := by
  have h0 := Complex.normSq_nonneg (w 0)
  have h1 := Complex.normSq_nonneg (w 1)
  by_contra hle
  have hs : Complex.normSq (w 0) + Complex.normSq (w 1) = 0 :=
    le_antisymm (not_lt.mp hle) (by linarith)
  exact hw (fin2_eq_zero (Complex.normSq_eq_zero.mp (by linarith))
    (Complex.normSq_eq_zero.mp (by linarith)))

def s3ToC2 (a : Sphere 3) : {w : Fin 2 → ℂ // w ≠ 0} :=
  ⟨![(a.1 0 : ℂ) + (a.1 1 : ℂ) * Complex.I, (a.1 2 : ℂ) + (a.1 3 : ℂ) * Complex.I], by
    intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    have hr0 : a.1 0 = 0 := by simpa using congrArg Complex.re h0
    have hi0 : a.1 1 = 0 := by simpa using congrArg Complex.im h0
    have hr1 : a.1 2 = 0 := by simpa using congrArg Complex.re h1
    have hi1 : a.1 3 = 0 := by simpa using congrArg Complex.im h1
    have ha := a.2; rw [Fin.sum_univ_four, hr0, hi0, hr1, hi1] at ha; norm_num at ha⟩

lemma continuous_s3ToC2 : Continuous s3ToC2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · dsimp
    exact (Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_subtype_val)).mul
        continuous_const)
  · dsimp
    exact (Complex.continuous_ofReal.comp ((continuous_apply 2).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 3).comp continuous_subtype_val)).mul
        continuous_const)

lemma s3ToC2_normSq (a : Sphere 3) :
    Complex.normSq ((s3ToC2 a).1 0) + Complex.normSq ((s3ToC2 a).1 1) = 1 := by
  have ha := a.2; rw [Fin.sum_univ_four] at ha
  simp only [s3ToC2, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  linarith [sq (a.1 0), sq (a.1 1), sq (a.1 2), sq (a.1 3)]

lemma s3ToC2_baseSphere : (s3ToC2 (baseSphere 3)).1 0 = 1 ∧ (s3ToC2 (baseSphere 3)).1 1 = 0 := by
  simp [s3ToC2, baseSphere]

noncomputable def c2ToS3 (w : {w : Fin 2 → ℂ // w ≠ 0}) : Sphere 3 :=
  let r := Real.sqrt (Complex.normSq (w.1 0) + Complex.normSq (w.1 1))
  have hpos := normSq_pair_pos w.2
  ⟨![(w.1 0).re / r, (w.1 0).im / r, (w.1 1).re / r, (w.1 1).im / r], by
    rw [Fin.sum_univ_four]
    have hr2 : r ^ 2 = Complex.normSq (w.1 0) + Complex.normSq (w.1 1) :=
      Real.sq_sqrt (le_of_lt hpos)
    have hrne : r ^ 2 ≠ 0 := by rw [hr2]; exact ne_of_gt hpos
    dsimp; simp only [div_pow]
    rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hrne, hr2, Complex.normSq_apply,
      Complex.normSq_apply]
    ring⟩

lemma continuous_c2ToS3 : Continuous c2ToS3 := by
  have hnorm : Continuous (fun w : {w : Fin 2 → ℂ // w ≠ 0} =>
      Real.sqrt (Complex.normSq (w.1 0) + Complex.normSq (w.1 1))) :=
    Real.continuous_sqrt.comp
      ((Complex.continuous_normSq.comp ((continuous_apply 0).comp continuous_subtype_val)).add
        (Complex.continuous_normSq.comp ((continuous_apply 1).comp continuous_subtype_val)))
  have hne : ∀ w : {w : Fin 2 → ℂ // w ≠ 0},
      Real.sqrt (Complex.normSq (w.1 0) + Complex.normSq (w.1 1)) ≠ 0 :=
    fun w => ne_of_gt (Real.sqrt_pos.mpr (normSq_pair_pos w.2))
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · dsimp
    exact (Complex.continuous_re.comp ((continuous_apply 0).comp continuous_subtype_val)).div
      hnorm hne
  · dsimp
    exact (Complex.continuous_im.comp ((continuous_apply 0).comp continuous_subtype_val)).div
      hnorm hne
  · dsimp
    exact (Complex.continuous_re.comp ((continuous_apply 1).comp continuous_subtype_val)).div
      hnorm hne
  · dsimp
    exact (Complex.continuous_im.comp ((continuous_apply 1).comp continuous_subtype_val)).div
      hnorm hne

lemma c2ToS3_s3ToC2 (a : Sphere 3) : c2ToS3 (s3ToC2 a) = a := by
  apply Subtype.ext; funext i; dsimp only [c2ToS3]
  rw [s3ToC2_normSq a, Real.sqrt_one]; fin_cases i <;> simp [s3ToC2]

noncomputable def c2HomEquivS3 :
    ContinuousMap.HomotopyEquiv {w : Fin 2 → ℂ // w ≠ 0} (Sphere 3) where
  toFun := ⟨c2ToS3, continuous_c2ToS3⟩
  invFun := ⟨s3ToC2, continuous_s3ToC2⟩
  left_inv := by
    have hsc_pos : ∀ p : unitInterval × {w : Fin 2 → ℂ // w ≠ 0},
        0 < (1 - p.1.1) / Real.sqrt (Complex.normSq (p.2.1 0) + Complex.normSq (p.2.1 1)) +
          p.1.1 := fun p => by
      have hr := Real.sqrt_pos.mpr (normSq_pair_pos p.2.2)
      by_cases ht : p.1.1 = 0
      · simp [ht, hr]
      · have ht0 : 0 < p.1.1 := lt_of_le_of_ne p.1.2.1 (Ne.symm ht)
        have hdiv : 0 ≤ (1 - p.1.1) /
            Real.sqrt (Complex.normSq (p.2.1 0) + Complex.normSq (p.2.1 1)) :=
          div_nonneg (by linarith [p.1.2.2]) (le_of_lt hr)
        linarith
    refine ⟨{
      toFun := fun p =>
        let sc : ℝ :=
          (1 - p.1.1) / Real.sqrt (Complex.normSq (p.2.1 0) + Complex.normSq (p.2.1 1)) + p.1.1
        ⟨fun i => (sc : ℂ) * p.2.1 i, fun h => p.2.2 (funext fun i => by
          have hi := congrFun h i
          simp only [Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hi
          exact hi.resolve_left (ne_of_gt (hsc_pos p)))⟩
      continuous_toFun := by
        have hr_cont : Continuous (fun p : unitInterval × {w : Fin 2 → ℂ // w ≠ 0} =>
            Real.sqrt (Complex.normSq (p.2.1 0) + Complex.normSq (p.2.1 1))) :=
          Real.continuous_sqrt.comp
            ((Complex.continuous_normSq.comp
                ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))).add
              (Complex.continuous_normSq.comp
                ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd))))
        have hsc_cont : Continuous (fun p : unitInterval × {w : Fin 2 → ℂ // w ≠ 0} =>
            (1 - p.1.1) / Real.sqrt (Complex.normSq (p.2.1 0) + Complex.normSq (p.2.1 1)) +
              p.1.1) :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div hr_cont
            (fun p => ne_of_gt (Real.sqrt_pos.mpr (normSq_pair_pos p.2.2)))).add
            (continuous_subtype_val.comp continuous_fst)
        exact Continuous.subtype_mk (continuous_pi fun i =>
          (Complex.continuous_ofReal.comp hsc_cont).mul
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun w => by
        apply Subtype.ext; funext i
        have hr : (1 - (0 : ℝ)) /
            Real.sqrt (Complex.normSq (w.1 0) + Complex.normSq (w.1 1)) + 0 =
            (Real.sqrt (Complex.normSq (w.1 0) + Complex.normSq (w.1 1)))⁻¹ := by simp [one_div]
        change ((((1 - (0 : ℝ)) /
            Real.sqrt (Complex.normSq (w.1 0) + Complex.normSq (w.1 1)) + 0) : ℝ) : ℂ) * w.1 i =
          (s3ToC2 (c2ToS3 w)).1 i
        rw [hr]
        fin_cases i
        · apply Complex.ext <;> simp [s3ToC2, c2ToS3, div_eq_inv_mul]
        · apply Complex.ext <;> simp [s3ToC2, c2ToS3, div_eq_inv_mul]
      map_one_left := fun w => by
        apply Subtype.ext; funext i
        change ((((1 - (1 : ℝ)) /
            Real.sqrt (Complex.normSq (w.1 0) + Complex.normSq (w.1 1)) + 1) : ℝ) : ℂ) * w.1 i =
          w.1 i
        simp
    }⟩
  right_inv := by
    have h : (⟨c2ToS3, continuous_c2ToS3⟩ : C(_, _)).comp ⟨s3ToC2, continuous_s3ToC2⟩ =
        ContinuousMap.id _ := by
      ext a i; exact congrFun (congrArg Subtype.val (c2ToS3_s3ToC2 a)) i
    rw [h]

noncomputable def singHomComplexProj2Four : SingHom (ComplexProj 2) 4 ≃ₗ[ℚ] ℚ := by
  let U : Set (ComplexProj 2) := affineOpen 2 0
  let V : Set (ComplexProj 2) := affineOpen 2 1 ∪ affineOpen 2 2
  have hU : IsOpen U := isOpen_affineOpen 2 0
  have hV : IsOpen V := (isOpen_affineOpen 2 1).union (isOpen_affineOpen 2 2)
  have hUV : U ∪ V = Set.univ := by
    ext p
    refine Quotient.inductionOn p fun v => ?_
    change projMk 2 v.1 v.2 ∈ U ∪ V ↔ True
    simp only [Set.mem_union, iff_true, U, V, mem_affineOpen_projMk]
    by_contra h
    push Not at h
    exact v.2 (by
      funext i; fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2)

  haveI hUcontr : ContractibleSpace ↥U := (affineHomeo 2 0).contractibleSpace

  let rV : C(↥V, ComplexProj 1) :=
    ⟨fun p : ↥V => Quotient.liftOn p.1
      (fun v => if h : (fun i : Fin 2 => v.1 i.succ) ≠ 0 then
        projMk 1 (fun i : Fin 2 => v.1 i.succ) h
      else projMk 1 ![1, 0] (by intro hc; exact one_ne_zero (congrFun hc 0)))
      (fun v w ⟨a, ha⟩ => by
        have hrel : (fun i : Fin 2 => v.1 i.succ) = a • (fun i : Fin 2 => w.1 i.succ) := by
          funext i; exact (congrFun ha i.succ).symm
        by_cases hw : (fun i : Fin 2 => w.1 i.succ) ≠ 0
        · have hv : (fun i : Fin 2 => v.1 i.succ) ≠ 0 := by
            rw [hrel]; exact smul_ne_zero a.ne_zero hw
          rw [dif_pos hv, dif_pos hw, projMk_eq_iff]
          exact ⟨a, hrel.symm⟩
        · have hv : ¬ (fun i : Fin 2 => v.1 i.succ) ≠ 0 := by
            rw [not_not] at hw ⊢; rw [hrel, hw, smul_zero]
          rw [dif_neg hv, dif_neg hw]),
     by
      let qV : {v : {v : Fin 3 → ℂ // v ≠ 0} // projMk 2 v.1 v.2 ∈ V} → ↥V :=
        fun v => ⟨projMk 2 v.1.1 v.1.2, v.2⟩
      have hqV : Topology.IsQuotientMap qV := (isQuotientMap_projMk 2).restrictPreimage_isOpen hV
      rw [hqV.continuous_iff]
      have hv_ne : ∀ v : {v : {v : Fin 3 → ℂ // v ≠ 0} // projMk 2 v.1 v.2 ∈ V},
          (fun i : Fin 2 => v.1.1 i.succ) ≠ 0 := by
        intro v h0
        rcases v.2 with h1 | h2
        · exact (mem_affineOpen_projMk v.1.2).mp h1 (congrFun h0 0)
        · exact (mem_affineOpen_projMk v.1.2).mp h2 (congrFun h0 1)
      have hcont0 : Continuous (fun v : {v : {v : Fin 3 → ℂ // v ≠ 0} // projMk 2 v.1 v.2 ∈ V} =>
          projMk 1 (fun i : Fin 2 => v.1.1 i.succ) (hv_ne v)) :=
        (continuous_projMk 1).comp (Continuous.subtype_mk
          (continuous_pi fun i => ((continuous_apply i.succ).comp continuous_subtype_val).comp
            continuous_subtype_val) hv_ne)
      refine hcont0.congr fun v => ?_
      change projMk 1 (fun i : Fin 2 => v.1.1 i.succ) (hv_ne v) =
        if h : (fun i : Fin 2 => v.1.1 i.succ) ≠ 0 then
          projMk 1 (fun i : Fin 2 => v.1.1 i.succ) h
        else projMk 1 ![1, 0] _
      rw [dif_pos (hv_ne v)]⟩
  have hiV_ne : ∀ v : {v : Fin 2 → ℂ // v ≠ 0}, (![(0 : ℂ), v.1 0, v.1 1] : Fin 3 → ℂ) ≠ 0 := by
    intro v h; exact v.2 (by
      funext i; fin_cases i
      · exact congrFun h 1
      · exact congrFun h 2)
  have hiV_mem : ∀ v : {v : Fin 2 → ℂ // v ≠ 0}, projMk 2 ![0, v.1 0, v.1 1] (hiV_ne v) ∈ V := by
    intro v
    by_cases h0 : v.1 0 ≠ 0
    · left; exact (mem_affineOpen_projMk _).mpr h0
    · right; exact (mem_affineOpen_projMk _).mpr fun h1 =>
        v.2 (by
          funext i; fin_cases i
          · exact not_ne_iff.mp h0
          · exact h1)
  let iV : C(ComplexProj 1, ↥V) :=
    ⟨Quotient.lift
      (fun v : {v : Fin 2 → ℂ // v ≠ 0} => ⟨projMk 2 ![0, v.1 0, v.1 1] (hiV_ne v), hiV_mem v⟩)
      (fun v w ⟨a, ha⟩ => by
        apply Subtype.ext; rw [projMk_eq_iff]
        refine ⟨a, ?_⟩
        funext i; fin_cases i
        · change (a : ℂ) * 0 = 0; ring
        · change (a : ℂ) * w.1 0 = v.1 0; simpa [Units.smul_def, smul_eq_mul] using congrFun ha 0
        · change (a : ℂ) * w.1 1 = v.1 1; simpa [Units.smul_def, smul_eq_mul] using congrFun ha 1),
     by
      rw [(isQuotientMap_projMk 1).continuous_iff]
      have hvec : Continuous (fun v : {v : Fin 2 → ℂ // v ≠ 0} =>
          (⟨![(0 : ℂ), v.1 0, v.1 1], hiV_ne v⟩ : {u : Fin 3 → ℂ // u ≠ 0})) := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) hiV_ne
        fin_cases i
        · exact continuous_const
        · exact (continuous_apply 0).comp continuous_subtype_val
        · exact (continuous_apply 1).comp continuous_subtype_val
      exact ((continuous_projMk 2).comp hvec).subtype_mk hiV_mem⟩
  have hrV_iV : rV.comp iV = ContinuousMap.id _ := by
    ext p
    refine Quotient.inductionOn p fun v => ?_
    change (if h : _ then projMk 1 _ h else _) = projMk 1 v.1 v.2
    have hv : (fun i : Fin 2 => (![(0 : ℂ), v.1 0, v.1 1] : Fin 3 → ℂ) i.succ) ≠ 0 := by
      intro h; exact v.2 (by
        funext i; fin_cases i
        · exact congrFun h 0
        · exact congrFun h 1)
    rw [dif_pos hv]
    congr 1; funext i; fin_cases i <;> rfl
  have hHV_ne : ∀ (t : unitInterval) (v : Fin 3 → ℂ), (fun i : Fin 2 => v i.succ) ≠ 0 →
      (![(t.1 : ℂ) * v 0, v 1, v 2] : Fin 3 → ℂ) ≠ 0 := by
    intro t v h hc
    exact h (by
      funext i; fin_cases i
      · exact congrFun hc 1
      · exact congrFun hc 2)
  have hHV_mem : ∀ (t : unitInterval) (v : Fin 3 → ℂ) (h : (fun i : Fin 2 => v i.succ) ≠ 0),
      projMk 2 ![(t.1 : ℂ) * v 0, v 1, v 2] (hHV_ne t v h) ∈ V := by
    intro t v h
    by_cases h1 : v 1 ≠ 0
    · left; exact (mem_affineOpen_projMk _).mpr h1
    · right; exact (mem_affineOpen_projMk _).mpr fun h2 =>
        h (by
          funext i; fin_cases i
          · exact not_ne_iff.mp h1
          · exact h2)
  let HV : ContinuousMap.Homotopy (iV.comp rV) (ContinuousMap.id ↥V) :=
    { toFun := fun p =>
        Quotient.liftOn p.2.1
          (fun v =>
            if h : (fun i : Fin 2 => v.1 i.succ) ≠ 0 then
              ⟨projMk 2 ![(p.1.1 : ℂ) * v.1 0, v.1 1, v.1 2] (hHV_ne p.1 v.1 h),
               hHV_mem p.1 v.1 h⟩
            else p.2)
          (fun v w ⟨a, ha⟩ => by
            have hrel : (fun i : Fin 2 => v.1 i.succ) = a • (fun i : Fin 2 => w.1 i.succ) := by
              funext i; exact (congrFun ha i.succ).symm
            split_ifs with hv hw hw'
            · apply Subtype.ext
              change projMk 2 _ _ = projMk 2 _ _
              rw [projMk_eq_iff]
              refine ⟨a, ?_⟩
              funext i; fin_cases i
              · change (a : ℂ) * ((p.1.1 : ℂ) * w.1 0) = (p.1.1 : ℂ) * v.1 0
                have h0 : (a : ℂ) * w.1 0 = v.1 0 := by
                  simpa [Units.smul_def, smul_eq_mul] using congrFun ha 0
                rw [← h0]; ring
              · change (a : ℂ) * w.1 1 = v.1 1
                simpa [Units.smul_def, smul_eq_mul] using congrFun ha 1
              · change (a : ℂ) * w.1 2 = v.1 2
                simpa [Units.smul_def, smul_eq_mul] using congrFun ha 2
            · exact absurd (by rw [hrel, not_not.mp hw, smul_zero]) hv
            · exact absurd (by rw [hrel]; exact smul_ne_zero a.ne_zero hw') hv
            · rfl)
      continuous_toFun := by
        let qV : {v : {v : Fin 3 → ℂ // v ≠ 0} // projMk 2 v.1 v.2 ∈ V} → ↥V :=
          fun v => ⟨projMk 2 v.1.1 v.1.2, v.2⟩
        have hqV_open : IsOpenMap qV := (isOpenMap_projMk 2).restrictPreimage V
        have hqV_surj : Function.Surjective qV := fun ⟨p, hp⟩ => by
          obtain ⟨v, rfl⟩ := Quotient.exists_rep p
          exact ⟨⟨v, hp⟩, rfl⟩
        have hqV_cont : Continuous qV :=
          ((continuous_projMk 2).comp continuous_subtype_val).subtype_mk _
        have hqIV : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) qV) :=
          isQuotientMap_of_isOpenMap (continuous_id.prodMap hqV_cont)
            (IsOpenMap.id.prodMap hqV_open) (Function.surjective_id.prodMap hqV_surj)
        rw [hqIV.continuous_iff]
        have hv_ne : ∀ v : {v : {v : Fin 3 → ℂ // v ≠ 0} // projMk 2 v.1 v.2 ∈ V},
            (fun i : Fin 2 => v.1.1 i.succ) ≠ 0 := by
          intro v h0
          rcases v.2 with h1 | h2
          · exact (mem_affineOpen_projMk v.1.2).mp h1 (congrFun h0 0)
          · exact (mem_affineOpen_projMk v.1.2).mp h2 (congrFun h0 1)
        have hcont0 : Continuous (fun p : unitInterval ×
            {v : {v : Fin 3 → ℂ // v ≠ 0} // projMk 2 v.1 v.2 ∈ V} =>
            (⟨projMk 2 ![(p.1.1 : ℂ) * p.2.1.1 0, p.2.1.1 1, p.2.1.1 2]
                (hHV_ne p.1 p.2.1.1 (hv_ne p.2)),
              hHV_mem p.1 p.2.1.1 (hv_ne p.2)⟩ : ↥V)) := by
          have hvec : Continuous (fun p : unitInterval ×
              {v : {v : Fin 3 → ℂ // v ≠ 0} // projMk 2 v.1 v.2 ∈ V} =>
              (⟨![(p.1.1 : ℂ) * p.2.1.1 0, p.2.1.1 1, p.2.1.1 2],
                hHV_ne p.1 p.2.1.1 (hv_ne p.2)⟩ : {u : Fin 3 → ℂ // u ≠ 0})) := by
            refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
            fin_cases i
            · exact (Complex.continuous_ofReal.comp
                (continuous_subtype_val.comp continuous_fst)).mul
                (((continuous_apply 0).comp continuous_subtype_val).comp
                  (continuous_subtype_val.comp continuous_snd))
            · exact ((continuous_apply 1).comp continuous_subtype_val).comp
                (continuous_subtype_val.comp continuous_snd)
            · exact ((continuous_apply 2).comp continuous_subtype_val).comp
                (continuous_subtype_val.comp continuous_snd)
          exact ((continuous_projMk 2).comp hvec).subtype_mk _
        refine hcont0.congr fun p => ?_
        change (⟨projMk 2 ![(p.1.1 : ℂ) * p.2.1.1 0, p.2.1.1 1, p.2.1.1 2]
            (hHV_ne p.1 p.2.1.1 (hv_ne p.2)), hHV_mem p.1 p.2.1.1 (hv_ne p.2)⟩ : ↥V) =
          if h : (fun i : Fin 2 => p.2.1.1 i.succ) ≠ 0 then
            ⟨projMk 2 ![(p.1.1 : ℂ) * p.2.1.1 0, p.2.1.1 1, p.2.1.1 2] (hHV_ne p.1 p.2.1.1 h),
             hHV_mem p.1 p.2.1.1 h⟩
          else qV p.2
        rw [dif_pos (hv_ne p.2)]
      map_zero_left := fun ⟨p, hp⟩ => by
        refine Quotient.inductionOn p (fun v hv => ?_) hp
        have hne : (fun i : Fin 2 => v.1 i.succ) ≠ 0 := by
          intro h0; rcases hv with h1 | h2
          · exact (mem_affineOpen_projMk v.2).mp h1 (congrFun h0 0)
          · exact (mem_affineOpen_projMk v.2).mp h2 (congrFun h0 1)
        change (if h : (fun i : Fin 2 => v.1 i.succ) ≠ 0 then
            (⟨projMk 2 ![((0 : unitInterval).1 : ℂ) * v.1 0, v.1 1, v.1 2] (hHV_ne 0 v.1 h),
              hHV_mem 0 v.1 h⟩ : ↥V) else _) =
          iV (if h : (fun i : Fin 2 => v.1 i.succ) ≠ 0 then
            projMk 1 (fun i : Fin 2 => v.1 i.succ) h else _)
        rw [dif_pos hne, dif_pos hne]
        apply Subtype.ext
        change projMk 2 _ _ = projMk 2 _ _
        congr 1; funext i; fin_cases i <;> simp
      map_one_left := fun ⟨p, hp⟩ => by
        refine Quotient.inductionOn p (fun v hv => ?_) hp
        have hne : (fun i : Fin 2 => v.1 i.succ) ≠ 0 := by
          intro h0; rcases hv with h1 | h2
          · exact (mem_affineOpen_projMk v.2).mp h1 (congrFun h0 0)
          · exact (mem_affineOpen_projMk v.2).mp h2 (congrFun h0 1)
        change (if h : _ then _ else _) = (⟨projMk 2 v.1 v.2, hv⟩ : ↥V)
        rw [dif_pos hne]
        apply Subtype.ext
        dsimp only [projMk]
        congr 1; apply Subtype.ext; funext i; fin_cases i <;> simp }
  let eV_CP1 : ContinuousMap.HomotopyEquiv ↥V (ComplexProj 1) :=
    { toFun := rV
      invFun := iV
      left_inv := ⟨HV⟩
      right_inv := by rw [hrV_iV] }
  let eV_S2 : ContinuousMap.HomotopyEquiv ↥V (Sphere 2) :=
    ContinuousMap.HomotopyEquiv.trans eV_CP1 complexProj1HomeoSphere2.toHomotopyEquiv

  let eUV_c2 : ↥(U ∩ V) ≃ₜ {w : Fin 2 → ℂ // w ≠ 0} :=
    { toFun := fun p => ⟨affineHomeo 2 0 ⟨p.1, p.2.1⟩, fun hw => by
        have hp : p.1 = ((affineHomeo 2 0).symm (affineHomeo 2 0 ⟨p.1, p.2.1⟩)).1 :=
          (congrArg Subtype.val ((affineHomeo 2 0).symm_apply_apply ⟨p.1, p.2.1⟩)).symm
        rw [hw] at hp
        have hsymm : ((affineHomeo 2 0).symm 0).1 = affineEmbed 2 0 0 := rfl
        rw [hsymm] at hp
        rcases p.2.2 with h1 | h2
        · rw [hp] at h1; exact (mem_affineOpen_projMk _).mp h1 rfl
        · rw [hp] at h2; exact (mem_affineOpen_projMk _).mp h2 rfl⟩
      invFun := fun w => ⟨((affineHomeo 2 0).symm w.1).1,
        ⟨((affineHomeo 2 0).symm w.1).2,
         by
          change affineEmbed 2 0 w.1 ∈ V
          by_cases h0 : w.1 0 ≠ 0
          · left; exact (mem_affineOpen_projMk _).mpr h0
          · right; exact (mem_affineOpen_projMk _).mpr fun h1 =>
              w.2 (by
                funext i; fin_cases i
                · exact not_ne_iff.mp h0
                · exact h1)⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        exact congrArg (Subtype.val : ↥U → ComplexProj 2)
          ((affineHomeo 2 0).symm_apply_apply ⟨p.1, p.2.1⟩)
      right_inv := fun w => Subtype.ext ((affineHomeo 2 0).apply_symm_apply w.1)
      continuous_toFun := Continuous.subtype_mk
        ((affineHomeo 2 0).continuous.comp (continuous_subtype_val.subtype_mk fun p => p.2.1)) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp
          ((affineHomeo 2 0).symm.continuous.comp continuous_subtype_val)) _ }

  haveI : Subsingleton (SingHom ↥U 4) := singHom_contractible_succ 3
  haveI : Subsingleton (SingHom ↥U 3) := singHom_contractible_succ 2
  haveI : Subsingleton (SingHom ↥V 4) := by
    have := singHomSphereSubsingleton (n := 2) (k := 4) (by omega) (by omega) (by omega)
    exact (singHomEquivOfHomotopyEquiv eV_S2 4).toEquiv.subsingleton
  haveI : Subsingleton (SingHom ↥V 3) := by
    have := singHomSphereSubsingleton (n := 2) (k := 3) (by omega) (by omega) (by omega)
    exact (singHomEquivOfHomotopyEquiv eV_S2 3).toEquiv.subsingleton
  have hker : LinearMap.ker (mvBoundary hU hV hUV 3) = ⊥ := by
    rw [← mv_exact_at_Z hU hV hUV 3, linearMap_eq_zero_of_subsingleton_dom (mvSum U V 4),
      LinearMap.range_zero]
  have hrange : LinearMap.range (mvBoundary hU hV hUV 3) = ⊤ := by
    rw [mv_exact_at_UV hU hV hUV 3, LinearMap.ker_eq_top]
    ext x <;> exact Subsingleton.elim _ _
  exact (linearEquivOfKerRange (mvBoundary hU hV hUV 3) hker hrange).trans
    ((singHomEquivOfHomeomorph eUV_c2 3).trans
      ((singHomEquivOfHomotopyEquiv c2HomEquivS3 3).trans
        (singHomSphereTop (n := 3) (by omega))))

lemma eval_smul_of_isHomogeneous {N deg : ℕ} {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous deg) (a : ℂ) (v : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (fun i => a * v i) F = a ^ deg * MvPolynomial.eval v F := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin (N + 1), m i = deg := by
    have h1 := hF (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using h1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma mem_projZeroLocus_projMk {N : ℕ} {P : Finset (MvPolynomial (Fin (N + 1)) ℂ)}
    (hP : ∀ F ∈ P, ∃ deg : ℕ, F.IsHomogeneous deg)
    {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    projMk N v hv ∈ projZeroLocus P ↔ ∀ F ∈ P, MvPolynomial.eval v F = 0 := by
  constructor
  · intro h F hF
    exact h F hF ⟨v, hv⟩ rfl
  · intro h F hF w hw
    obtain ⟨deg, hdeg⟩ := hP F hF
    obtain ⟨a, ha⟩ := (projMk_eq_iff w.2 hv).mp hw
    have hfun : w.1 = fun i => (a : ℂ) * v i := by
      funext i; simpa [Units.smul_def, smul_eq_mul] using (congrFun ha i).symm
    rw [hfun, eval_smul_of_isHomogeneous hdeg, h F hF, mul_zero]

lemma exists_projMk {N : ℕ} (p : ComplexProj N) :
    ∃ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0), projMk N v hv = p := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep p
  exact ⟨v, hv, rfl⟩

lemma affineEmbed_eq_projMk (N : ℕ) (j : Fin (N + 1)) (w : Fin N → ℂ) :
    affineEmbed N j w =
      projMk N (j.insertNth (α := fun _ => ℂ) (1 : ℂ) w)
        (fun h => one_ne_zero
          ((Fin.insertNth_apply_same (α := fun _ => ℂ) j (1 : ℂ) w).symm.trans (congrFun h j))) :=
  rfl

lemma isClosed_projZeroLocus {N : ℕ} {P : Finset (MvPolynomial (Fin (N + 1)) ℂ)}
    (hP : ∀ F ∈ P, ∃ deg : ℕ, F.IsHomogeneous deg) :
    IsClosed (projZeroLocus P) := by
  rw [← (isQuotientMap_projMk N).isClosed_preimage]
  have hpre : (fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => projMk N v.1 v.2) ⁻¹' projZeroLocus P =
      ⋂ F ∈ P, {v : {v : Fin (N + 1) → ℂ // v ≠ 0} | MvPolynomial.eval v.1 F = 0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_projZeroLocus_projMk hP v.2
  rw [hpre]
  refine isClosed_biInter fun F _ =>
    isClosed_eq ((MvPolynomial.continuous_eval (p := F)).comp continuous_subtype_val)
      continuous_const

lemma insertNth_eq_succAbove {N : ℕ} (j : Fin (N + 1)) (i : Fin N) (k : Fin (N + 1))
    (h : j.succAbove i = k) (w : Fin N → ℂ) :
    j.insertNth (α := fun _ => ℂ) (1 : ℂ) w k = w i := by
  rw [← h, Fin.insertNth_apply_succAbove]

lemma isComplexSubmanifoldAt_of_globalGraph {N d : ℕ} (hd : d ≤ N)
    {S : Set (ComplexProj N)} {p : ComplexProj N} (hp : p ∈ S)
    (j : Fin (N + 1)) (w₀ : Fin N → ℂ) (hw₀ : affineEmbed N j w₀ = p)
    (fwd bwd : Fin N → Fin N)
    (hfb : ∀ k, fwd (bwd k) = k) (hbf : ∀ k, bwd (fwd k) = k)
    (G : (Fin d → ℂ) → (Fin N → ℂ)) (hG : Differentiable ℂ G)
    (hG_lt : ∀ z (k : Fin N), k.1 < d → G z k = 0)
    (hS : ∀ w : Fin N → ℂ,
      affineEmbed N j w ∈ S ↔
        ∀ k : Fin N, d ≤ k.1 → w (fwd k) = G (fun m : Fin d => w (fwd ⟨m.1, by omega⟩)) k) :
    IsComplexSubmanifoldAt N d S p := by
  let projD : (Fin N → ℂ) → (Fin d → ℂ) := fun w m => w (fwd ⟨m.1, by omega⟩)
  let φ : (Fin N → ℂ) → (Fin N → ℂ) := fun w k => w (fwd k) - G (projD w) k
  let ψ : (Fin N → ℂ) → (Fin N → ℂ) := fun u i =>
    u (bwd i) + G (fun m : Fin d => u ⟨m.1, by omega⟩) (bwd i)
  have hprojD : Differentiable ℂ projD :=
    differentiable_pi.mpr fun m => differentiable_apply (fwd ⟨m.1, by omega⟩)
  have hφ : Differentiable ℂ φ :=
    differentiable_pi.mpr fun k =>
      (differentiable_apply (fwd k)).sub
        ((differentiable_pi.mp (hG.comp hprojD)) k)
  have hprojU : Differentiable ℂ (fun u : Fin N → ℂ => fun m : Fin d => u ⟨m.1, by omega⟩) :=
    differentiable_pi.mpr fun m => differentiable_apply (⟨m.1, by omega⟩ : Fin N)
  have hψ : Differentiable ℂ ψ :=
    differentiable_pi.mpr fun i =>
      (differentiable_apply (bwd i)).add
        ((differentiable_pi.mp (hG.comp hprojU)) (bwd i))
  refine ⟨hp, j, w₀, Set.univ, Set.univ, φ, ψ, hw₀, isOpen_univ, isOpen_univ, trivial,
    hφ.differentiableOn, hψ.differentiableOn, ?_, ?_, ?_⟩
  · intro w _
    refine ⟨trivial, funext fun i => ?_⟩
    have hfirst : (fun m : Fin d => φ w ⟨m.1, by omega⟩) = projD w := by
      funext m
      change w (fwd ⟨m.1, by omega⟩) - G (projD w) ⟨m.1, by omega⟩ = w (fwd ⟨m.1, by omega⟩)
      rw [hG_lt _ _ m.2, sub_zero]
    change φ w (bwd i) + G (fun m : Fin d => φ w ⟨m.1, by omega⟩) (bwd i) = w i
    rw [hfirst]
    change (w (fwd (bwd i)) - G (projD w) (bwd i)) + G (projD w) (bwd i) = w i
    rw [hfb i, sub_add_cancel]
  · intro u _
    refine ⟨trivial, funext fun k => ?_⟩
    have hfirst : projD (ψ u) = fun m : Fin d => u ⟨m.1, by omega⟩ := by
      funext m
      change u (bwd (fwd ⟨m.1, by omega⟩)) +
          G (fun r : Fin d => u ⟨r.1, by omega⟩) (bwd (fwd ⟨m.1, by omega⟩)) = u ⟨m.1, by omega⟩
      rw [hbf ⟨m.1, by omega⟩, hG_lt _ _ m.2, add_zero]
    change ψ u (fwd k) - G (projD (ψ u)) k = u k
    rw [hfirst]
    change (u (bwd (fwd k)) + G (fun m : Fin d => u ⟨m.1, by omega⟩) (bwd (fwd k))) -
      G (fun m : Fin d => u ⟨m.1, by omega⟩) k = u k
    rw [hbf k, add_sub_cancel_right]
  · intro w _
    rw [hS w]
    refine forall₂_congr fun k _ => ?_
    change (w (fwd k) = G (projD w) k) ↔ (w (fwd k) - G (projD w) k = 0)
    exact sub_eq_zero.symm

lemma affineEmbed_affineHomeo {N : ℕ} (j : Fin (N + 1)) {p : ComplexProj N}
    (hp : p ∈ affineOpen N j) :
    affineEmbed N j (affineHomeo N j ⟨p, hp⟩) = p :=
  congrArg Subtype.val ((affineHomeo N j).symm_apply_apply ⟨p, hp⟩)

lemma tendsto_inv_nat_complex :
    Filter.Tendsto (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  simpa [Function.comp_def] using hcomp

lemma eventually_add_inv_nat_ne_zero (c : ℂ) :
    ∀ᶠ n : ℕ in Filter.atTop, c + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
  by_cases hc : c = 0
  · refine Filter.Eventually.of_forall fun n => ?_
    rw [hc, zero_add]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  · have hlim : Filter.Tendsto (fun n : ℕ => c + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))
        Filter.atTop (nhds c) := by
      simpa using tendsto_const_nhds.add tendsto_inv_nat_complex
    exact hlim.eventually (isOpen_ne.mem_nhds hc)

noncomputable def polyQ4 : MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3 +
    MvPolynomial.X 4 * MvPolynomial.X 5

lemma isHomogeneous_polyQ4 : polyQ4.IsHomogeneous 2 :=
  (((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1)).add
    ((MvPolynomial.isHomogeneous_X ℂ 2).mul (MvPolynomial.isHomogeneous_X ℂ 3))).add
    ((MvPolynomial.isHomogeneous_X ℂ 4).mul (MvPolynomial.isHomogeneous_X ℂ 5))

noncomputable def Q4 : Set (ComplexProj 5) := projZeroLocus {polyQ4}

lemma mem_Q4_projMk {v : Fin 6 → ℂ} (hv : v ≠ 0) :
    projMk 5 v hv ∈ Q4 ↔ v 0 * v 1 + v 2 * v 3 + v 4 * v 5 = 0 := by
  rw [Q4, mem_projZeroLocus_projMk
    (by intro F hF; simp at hF; subst hF; exact ⟨2, isHomogeneous_polyQ4⟩)]
  simp [polyQ4]

lemma mem_Q4_affineEmbed (j : Fin 6) (w : Fin 5 → ℂ) :
    affineEmbed 5 j w ∈ Q4 ↔
      let v := j.insertNth (α := fun _ => ℂ) (1 : ℂ) w
      v 0 * v 1 + v 2 * v 3 + v 4 * v 5 = 0 :=
  mem_Q4_projMk _

lemma isProjectiveAlgebraic_Q4 : IsProjectiveAlgebraic 5 Q4 :=
  ⟨{polyQ4}, fun F hF => by simp at hF; subst hF; exact ⟨2, isHomogeneous_polyQ4⟩, rfl⟩

lemma isClosed_Q4 : IsClosed Q4 :=
  isClosed_projZeroLocus fun F hF => by simp at hF; subst hF; exact ⟨2, isHomogeneous_polyQ4⟩

lemma isComplexSubmanifoldAt_Q4_chart {p : ComplexProj 5} (hp : p ∈ Q4)
    (j : Fin 6) (hj : p ∈ affineOpen 5 j)
    (fwd bwd : Fin 5 → Fin 5) (hfb : ∀ k, fwd (bwd k) = k) (hbf : ∀ k, bwd (fwd k) = k)
    (heq : ∀ w : Fin 5 → ℂ,
      affineEmbed 5 j w ∈ Q4 ↔
        w (fwd 4) = -(w (fwd 0) * w (fwd 1) + w (fwd 2) * w (fwd 3))) :
    IsComplexSubmanifoldAt 5 4 Q4 p := by
  let G : (Fin 4 → ℂ) → (Fin 5 → ℂ) := fun z k =>
    if k = 4 then -(z 0 * z 1 + z 2 * z 3) else 0
  have hG : Differentiable ℂ G := by
    refine differentiable_pi.mpr fun k => ?_
    by_cases hk : k = 4
    · simp only [G, hk, ↓reduceIte]
      exact (((differentiable_apply 0).mul (differentiable_apply 1)).add
        ((differentiable_apply 2).mul (differentiable_apply 3))).neg
    · simp only [G, hk, ↓reduceIte]; exact differentiable_const 0
  refine isComplexSubmanifoldAt_of_globalGraph (by omega) hp j (affineHomeo 5 j ⟨p, hj⟩)
    (affineEmbed_affineHomeo j hj) fwd bwd hfb hbf G hG ?_ ?_
  · intro z k hk
    have hne : k ≠ 4 := fun hc => by subst hc; exact lt_irrefl 4 hk
    simp [G, hne]
  · intro w
    rw [heq w]
    constructor
    · intro h k hk
      have hk4 : k = 4 := by ext; omega
      subst hk4; simpa [G] using h
    · intro h
      simpa [G] using h 4 (le_refl 4)

lemma isComplexSubmanifoldAt_Q4 (p : ComplexProj 5) (hp : p ∈ Q4) :
    IsComplexSubmanifoldAt 5 4 Q4 p := by
  obtain ⟨v, rfl⟩ := Quotient.exists_rep p
  have hv : ∃ j : Fin 6, v.1 j ≠ 0 := by
    by_contra h; push Not at h; exact v.2 (funext h)
  obtain ⟨j, hvj⟩ := hv
  have hj : projMk 5 v.1 v.2 ∈ affineOpen 5 j := (mem_affineOpen_projMk v.2).mpr hvj
  fin_cases j
  · refine isComplexSubmanifoldAt_Q4_chart hp 0 hj ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3]
      (by decide) (by decide) fun w => ?_
    rw [mem_Q4_affineEmbed]
    dsimp only
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 0 0 1 (by decide), insertNth_eq_succAbove 0 1 2 (by decide),
      insertNth_eq_succAbove 0 2 3 (by decide), insertNth_eq_succAbove 0 3 4 (by decide),
      insertNth_eq_succAbove 0 4 5 (by decide)]
    change (1 * w 0 + w 1 * w 2 + w 3 * w 4 = 0) ↔ (w 0 = -(w 1 * w 2 + w 3 * w 4))
    constructor <;> intro h <;> linear_combination h
  · refine isComplexSubmanifoldAt_Q4_chart hp 1 hj ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3]
      (by decide) (by decide) fun w => ?_
    rw [mem_Q4_affineEmbed]
    dsimp only
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 1 0 0 (by decide), insertNth_eq_succAbove 1 1 2 (by decide),
      insertNth_eq_succAbove 1 2 3 (by decide), insertNth_eq_succAbove 1 3 4 (by decide),
      insertNth_eq_succAbove 1 4 5 (by decide)]
    change (w 0 * 1 + w 1 * w 2 + w 3 * w 4 = 0) ↔ (w 0 = -(w 1 * w 2 + w 3 * w 4))
    constructor <;> intro h <;> linear_combination h
  · refine isComplexSubmanifoldAt_Q4_chart hp 2 hj ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3]
      (by decide) (by decide) fun w => ?_
    rw [mem_Q4_affineEmbed]
    dsimp only
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 2 0 0 (by decide), insertNth_eq_succAbove 2 1 1 (by decide),
      insertNth_eq_succAbove 2 2 3 (by decide), insertNth_eq_succAbove 2 3 4 (by decide),
      insertNth_eq_succAbove 2 4 5 (by decide)]
    change (w 0 * w 1 + 1 * w 2 + w 3 * w 4 = 0) ↔ (w 2 = -(w 0 * w 1 + w 3 * w 4))
    constructor <;> intro h <;> linear_combination h
  · refine isComplexSubmanifoldAt_Q4_chart hp 3 hj ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3]
      (by decide) (by decide) fun w => ?_
    rw [mem_Q4_affineEmbed]
    dsimp only
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 3 0 0 (by decide), insertNth_eq_succAbove 3 1 1 (by decide),
      insertNth_eq_succAbove 3 2 2 (by decide), insertNth_eq_succAbove 3 3 4 (by decide),
      insertNth_eq_succAbove 3 4 5 (by decide)]
    change (w 0 * w 1 + w 2 * 1 + w 3 * w 4 = 0) ↔ (w 2 = -(w 0 * w 1 + w 3 * w 4))
    constructor <;> intro h <;> linear_combination h
  · refine isComplexSubmanifoldAt_Q4_chart hp 4 hj ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4]
      (by decide) (by decide) fun w => ?_
    rw [mem_Q4_affineEmbed]
    dsimp only
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 4 0 0 (by decide), insertNth_eq_succAbove 4 1 1 (by decide),
      insertNth_eq_succAbove 4 2 2 (by decide), insertNth_eq_succAbove 4 3 3 (by decide),
      insertNth_eq_succAbove 4 4 5 (by decide)]
    change (w 0 * w 1 + w 2 * w 3 + 1 * w 4 = 0) ↔ (w 4 = -(w 0 * w 1 + w 2 * w 3))
    constructor <;> intro h <;> linear_combination h
  · refine isComplexSubmanifoldAt_Q4_chart hp 5 hj ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4]
      (by decide) (by decide) fun w => ?_
    rw [mem_Q4_affineEmbed]
    dsimp only
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 5 0 0 (by decide), insertNth_eq_succAbove 5 1 1 (by decide),
      insertNth_eq_succAbove 5 2 2 (by decide), insertNth_eq_succAbove 5 3 3 (by decide),
      insertNth_eq_succAbove 5 4 4 (by decide)]
    change (w 0 * w 1 + w 2 * w 3 + w 4 * 1 = 0) ↔ (w 4 = -(w 0 * w 1 + w 2 * w 3))
    constructor <;> intro h <;> linear_combination h

lemma Q4_subset_closure_affine5 : Q4 ⊆ closure (Q4 ∩ affineOpen 5 5) := by
  intro p hp
  obtain ⟨v, rfl⟩ := Quotient.exists_rep p
  have hQ : v.1 0 * v.1 1 + v.1 2 * v.1 3 + v.1 4 * v.1 5 = 0 := (mem_Q4_projMk v.2).mp hp
  by_cases hv5 : v.1 5 ≠ 0
  · exact subset_closure ⟨hp, (mem_affineOpen_projMk v.2).mpr hv5⟩
  · push Not at hv5
    rw [hv5, mul_zero, add_zero] at hQ
    let t : ℕ → ℂ := fun n => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)
    have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) := tendsto_inv_nat_complex
    have ht_ne : ∀ n, t n ≠ 0 := fun n =>
      Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))

    by_cases hv4 : v.1 4 ≠ 0
    · let seq : ℕ → Fin 6 → ℂ := fun n =>
        ![v.1 0 + t n, v.1 1 + t n, v.1 2, v.1 3, v.1 4,
          -(t n * (v.1 0 + v.1 1 + t n)) / v.1 4]
      have hseq_ne : ∀ n, seq n ≠ 0 := fun n h => hv4 (congrFun h 4)
      have hseq_lim : Filter.Tendsto (fun n => (⟨seq n, hseq_ne n⟩ : {u : Fin 6 → ℂ // u ≠ 0}))
          Filter.atTop (nhds v) := by
        rw [tendsto_subtype_rng, tendsto_pi_nhds]
        intro i; fin_cases i
        · simpa [seq] using tendsto_const_nhds.add ht_lim
        · simpa [seq] using tendsto_const_nhds.add ht_lim
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · have h5 : Filter.Tendsto
              (fun n => -(t n * (v.1 0 + v.1 1 + t n)) / v.1 4) Filter.atTop (nhds 0) := by
            have := ((ht_lim.mul
              ((tendsto_const_nhds (x := v.1 0 + v.1 1)).add ht_lim)).neg).div_const (v.1 4)
            simpa using this
          simpa [seq, hv5] using h5
      refine mem_closure_of_tendsto ((continuous_projMk 5).continuousAt.tendsto.comp hseq_lim) ?_
      filter_upwards [eventually_add_inv_nat_ne_zero (v.1 0 + v.1 1)] with n hn
      refine ⟨(mem_Q4_projMk _).mpr ?_, (mem_affineOpen_projMk _).mpr ?_⟩
      · change (v.1 0 + t n) * (v.1 1 + t n) + v.1 2 * v.1 3 +
          v.1 4 * (-(t n * (v.1 0 + v.1 1 + t n)) / v.1 4) = 0
        rw [mul_div_cancel₀ _ hv4]; linear_combination hQ
      · change -(t n * (v.1 0 + v.1 1 + t n)) / v.1 4 ≠ 0
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (ht_ne n) hn)) hv4
    · push Not at hv4
      have h0123 : v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 ∨ v.1 2 ≠ 0 ∨ v.1 3 ≠ 0 := by
        by_contra h; push Not at h
        exact v.2 (by
          funext i; fin_cases i
          · exact h.1
          · exact h.2.1
          · exact h.2.2.1
          · exact h.2.2.2
          · exact hv4
          · exact hv5)
      have hsub : ∀ (seq : ℕ → Fin 6 → ℂ) (hseq_ne : ∀ n, seq n ≠ 0),
          (∀ n, seq n 0 * seq n 1 + seq n 2 * seq n 3 + seq n 4 * seq n 5 = 0) →
          (∀ n, seq n 5 ≠ 0) →
          Filter.Tendsto seq Filter.atTop (nhds v.1) →
          projMk 5 v.1 v.2 ∈ closure (Q4 ∩ affineOpen 5 5) := by
        intro seq hseq_ne hq h5 hlim
        have hlim' : Filter.Tendsto (fun n => (⟨seq n, hseq_ne n⟩ : {u : Fin 6 → ℂ // u ≠ 0}))
            Filter.atTop (nhds v) := tendsto_subtype_rng.mpr hlim
        refine mem_closure_of_tendsto ((continuous_projMk 5).continuousAt.tendsto.comp hlim')
          (Filter.Eventually.of_forall fun n =>
            ⟨(mem_Q4_projMk _).mpr (hq n), (mem_affineOpen_projMk _).mpr (h5 n)⟩)
      have ht2_lim : Filter.Tendsto (fun n => t n ^ 2) Filter.atTop (nhds 0) := by
        simpa using ht_lim.pow 2
      rcases h0123 with h0 | h1 | h2 | h3
      · refine hsub (fun n => ![v.1 0, v.1 1 - t n ^ 2 / v.1 0, v.1 2, v.1 3, t n, t n])
          (fun n hc => h0 (congrFun hc 0))
          (fun n => by
            change v.1 0 * (v.1 1 - t n ^ 2 / v.1 0) + v.1 2 * v.1 3 + t n * t n = 0
            rw [mul_sub, mul_div_cancel₀ _ h0]; linear_combination hQ)
          ht_ne (tendsto_pi_nhds.mpr fun i => by
            fin_cases i
            · exact tendsto_const_nhds
            · simpa using tendsto_const_nhds.sub (ht2_lim.div_const (v.1 0))
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · simpa [hv4] using ht_lim
            · simpa [hv5] using ht_lim)
      · refine hsub (fun n => ![v.1 0 - t n ^ 2 / v.1 1, v.1 1, v.1 2, v.1 3, t n, t n])
          (fun n hc => h1 (congrFun hc 1))
          (fun n => by
            change (v.1 0 - t n ^ 2 / v.1 1) * v.1 1 + v.1 2 * v.1 3 + t n * t n = 0
            rw [sub_mul, div_mul_cancel₀ _ h1]; linear_combination hQ)
          ht_ne (tendsto_pi_nhds.mpr fun i => by
            fin_cases i
            · simpa using tendsto_const_nhds.sub (ht2_lim.div_const (v.1 1))
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · simpa [hv4] using ht_lim
            · simpa [hv5] using ht_lim)
      · refine hsub (fun n => ![v.1 0, v.1 1, v.1 2, v.1 3 - t n ^ 2 / v.1 2, t n, t n])
          (fun n hc => h2 (congrFun hc 2))
          (fun n => by
            change v.1 0 * v.1 1 + v.1 2 * (v.1 3 - t n ^ 2 / v.1 2) + t n * t n = 0
            rw [mul_sub, mul_div_cancel₀ _ h2]; linear_combination hQ)
          ht_ne (tendsto_pi_nhds.mpr fun i => by
            fin_cases i
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · simpa using tendsto_const_nhds.sub (ht2_lim.div_const (v.1 2))
            · simpa [hv4] using ht_lim
            · simpa [hv5] using ht_lim)
      · refine hsub (fun n => ![v.1 0, v.1 1, v.1 2 - t n ^ 2 / v.1 3, v.1 3, t n, t n])
          (fun n hc => h3 (congrFun hc 3))
          (fun n => by
            change v.1 0 * v.1 1 + (v.1 2 - t n ^ 2 / v.1 3) * v.1 3 + t n * t n = 0
            rw [sub_mul, div_mul_cancel₀ _ h3]; linear_combination hQ)
          ht_ne (tendsto_pi_nhds.mpr fun i => by
            fin_cases i
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · simpa using tendsto_const_nhds.sub (ht2_lim.div_const (v.1 3))
            · exact tendsto_const_nhds
            · simpa [hv4] using ht_lim
            · simpa [hv5] using ht_lim)

lemma isProjectiveComplexManifold_Q4 : IsProjectiveComplexManifold 5 4 Q4 := by
  let param : (Fin 4 → ℂ) → ComplexProj 5 := fun u =>
    affineEmbed 5 5 ![u 0, u 1, u 2, u 3, -(u 0 * u 1 + u 2 * u 3)]
  have hparam_cont : Continuous param := by
    refine (continuous_affineEmbed 5 5).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
    · exact continuous_apply 3
    · exact (((continuous_apply 0).mul (continuous_apply 1)).add
        ((continuous_apply 2).mul (continuous_apply 3))).neg
  have hrange : Set.range param = Q4 ∩ affineOpen 5 5 := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(mem_Q4_affineEmbed 5 _).mpr ?_, (mem_affineOpen_projMk _).mpr (by
        change (5 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) _ 5 ≠ 0
        rw [Fin.insertNth_apply_same]; exact one_ne_zero)⟩
      dsimp only
      rw [Fin.insertNth_apply_same,
        insertNth_eq_succAbove 5 0 0 (by decide), insertNth_eq_succAbove 5 1 1 (by decide),
        insertNth_eq_succAbove 5 2 2 (by decide), insertNth_eq_succAbove 5 3 3 (by decide),
        insertNth_eq_succAbove 5 4 4 (by decide)]
      change u 0 * u 1 + u 2 * u 3 + -(u 0 * u 1 + u 2 * u 3) * 1 = 0
      ring
    · rintro ⟨hpQ, hp5⟩
      let w := affineHomeo 5 5 ⟨p, hp5⟩
      refine ⟨fun i : Fin 4 => w i.castSucc, ?_⟩
      have hwQ : w 0 * w 1 + w 2 * w 3 + w 4 * 1 = 0 := by
        have h := (mem_Q4_affineEmbed 5 w).mp (by rwa [affineEmbed_affineHomeo 5 hp5])
        dsimp only at h
        rw [Fin.insertNth_apply_same,
          insertNth_eq_succAbove 5 0 0 (by decide), insertNth_eq_succAbove 5 1 1 (by decide),
          insertNth_eq_succAbove 5 2 2 (by decide), insertNth_eq_succAbove 5 3 3 (by decide),
          insertNth_eq_succAbove 5 4 4 (by decide)] at h
        exact h
      have hweq : ![w 0, w 1, w 2, w 3, -(w 0 * w 1 + w 2 * w 3)] = w := by
        funext i; fin_cases i
        · rfl
        · rfl
        · rfl
        · rfl
        · change -(w 0 * w 1 + w 2 * w 3) = w 4; linear_combination -hwQ
      change affineEmbed 5 5 ![w 0, w 1, w 2, w 3, -(w 0 * w 1 + w 2 * w 3)] = p
      rw [hweq, affineEmbed_affineHomeo 5 hp5]
  have hconn_patch : IsConnected (Q4 ∩ affineOpen 5 5) := by
    rw [← hrange, ← Set.image_univ]
    exact isConnected_univ.image param hparam_cont.continuousOn
  exact ⟨isClosed_Q4, hconn_patch.nonempty.mono Set.inter_subset_left,
    hconn_patch.subset_closure Set.inter_subset_left Q4_subset_closure_affine5,
    isProjectiveAlgebraic_Q4, isComplexSubmanifoldAt_Q4⟩

noncomputable def Y4 : Set (ComplexProj 5) := projZeroLocus {polyQ4, MvPolynomial.X 5}

lemma isHomogeneous_Y4_polys :
    ∀ F ∈ ({polyQ4, MvPolynomial.X 5} : Finset (MvPolynomial (Fin 6) ℂ)),
      ∃ deg : ℕ, F.IsHomogeneous deg := by
  intro F hF
  simp only [Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl | rfl
  · exact ⟨2, isHomogeneous_polyQ4⟩
  · exact ⟨1, MvPolynomial.isHomogeneous_X ℂ 5⟩

lemma mem_Y4_projMk {v : Fin 6 → ℂ} (hv : v ≠ 0) :
    projMk 5 v hv ∈ Y4 ↔ v 0 * v 1 + v 2 * v 3 = 0 ∧ v 5 = 0 := by
  rw [Y4, mem_projZeroLocus_projMk isHomogeneous_Y4_polys]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, polyQ4,
    map_add, map_mul, MvPolynomial.eval_X]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h2, mul_zero, add_zero] at h1; exact h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h2, mul_zero, add_zero]; exact h1, h2⟩

lemma mem_Y4_affineEmbed (j : Fin 6) (w : Fin 5 → ℂ) :
    affineEmbed 5 j w ∈ Y4 ↔
      let v := j.insertNth (α := fun _ => ℂ) (1 : ℂ) w
      v 0 * v 1 + v 2 * v 3 = 0 ∧ v 5 = 0 :=
  mem_Y4_projMk _

lemma Y4_eq_Q4_diff_affine5 : Y4 = Q4 \ affineOpen 5 5 := by
  ext p
  obtain ⟨v, rfl⟩ := Quotient.exists_rep p
  change projMk 5 v.1 v.2 ∈ Y4 ↔ projMk 5 v.1 v.2 ∈ Q4 ∧ projMk 5 v.1 v.2 ∉ affineOpen 5 5
  rw [mem_Y4_projMk, mem_Q4_projMk, mem_affineOpen_projMk, not_not]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h2, mul_zero, add_zero]; exact h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h2, mul_zero, add_zero] at h1; exact h1, h2⟩

lemma Q4_diff_Y4_eq : Q4 \ Y4 = Q4 ∩ affineOpen 5 5 := by
  rw [Y4_eq_Q4_diff_affine5]
  ext p; simp

lemma isComplexSubmanifoldAt_Y4_chart {p : ComplexProj 5} (hp : p ∈ Y4)
    (j : Fin 6) (hj : p ∈ affineOpen 5 j)
    (fwd bwd : Fin 5 → Fin 5) (hfb : ∀ k, fwd (bwd k) = k) (hbf : ∀ k, bwd (fwd k) = k)
    (heq : ∀ w : Fin 5 → ℂ,
      affineEmbed 5 j w ∈ Y4 ↔
        w (fwd 3) = -(w (fwd 0) * w (fwd 1)) ∧ w (fwd 4) = 0) :
    IsComplexSubmanifoldAt 5 3 Y4 p := by
  let G : (Fin 3 → ℂ) → (Fin 5 → ℂ) := fun z k =>
    if k = 3 then -(z 0 * z 1) else 0
  have hG : Differentiable ℂ G := by
    refine differentiable_pi.mpr fun k => ?_
    by_cases hk : k = 3
    · simp only [G, hk, ↓reduceIte]
      exact ((differentiable_apply 0).mul (differentiable_apply 1)).neg
    · simp only [G, hk, ↓reduceIte]; exact differentiable_const 0
  refine isComplexSubmanifoldAt_of_globalGraph (by omega) hp j (affineHomeo 5 j ⟨p, hj⟩)
    (affineEmbed_affineHomeo j hj) fwd bwd hfb hbf G hG ?_ ?_
  · intro z k hk
    have hne : k ≠ 3 := fun hc => by subst hc; exact lt_irrefl 3 hk
    simp [G, hne]
  · intro w
    rw [heq w]
    constructor
    · rintro ⟨h3, h4⟩ k hk
      have hk34 : k = 3 ∨ k = 4 := by
        have := k.2; rcases (show k.1 = 3 ∨ k.1 = 4 by omega) with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      rcases hk34 with rfl | rfl
      · simpa [G] using h3
      · simpa [G] using h4
    · intro h
      exact ⟨by simpa [G] using h 3 (by decide), by simpa [G] using h 4 (by decide)⟩

def U_reg : Set (ComplexProj 5) :=
  affineOpen 5 0 ∪ affineOpen 5 1 ∪ affineOpen 5 2 ∪ affineOpen 5 3

lemma isOpen_U_reg : IsOpen U_reg :=
  (((isOpen_affineOpen 5 0).union (isOpen_affineOpen 5 1)).union
    (isOpen_affineOpen 5 2)).union (isOpen_affineOpen 5 3)

lemma Y4_inter_U_reg_subset_smoothLocus : Y4 ∩ U_reg ⊆ smoothLocus 5 3 Y4 := by
  rintro p ⟨hp, hU⟩
  refine ⟨hp, ?_⟩
  rcases hU with ((h0 | h1) | h2) | h3
  · refine isComplexSubmanifoldAt_Y4_chart hp 0 h0 ![1, 2, 3, 0, 4] ![3, 0, 1, 2, 4]
      (by decide) (by decide) fun w => ?_
    rw [mem_Y4_affineEmbed]; dsimp only
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 0 0 1 (by decide), insertNth_eq_succAbove 0 1 2 (by decide),
      insertNth_eq_succAbove 0 2 3 (by decide), insertNth_eq_succAbove 0 4 5 (by decide)]
    change (1 * w 0 + w 1 * w 2 = 0 ∧ w 4 = 0) ↔ (w 0 = -(w 1 * w 2) ∧ w 4 = 0)
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linear_combination ha, hb⟩
  · refine isComplexSubmanifoldAt_Y4_chart hp 1 h1 ![1, 2, 3, 0, 4] ![3, 0, 1, 2, 4]
      (by decide) (by decide) fun w => ?_
    rw [mem_Y4_affineEmbed]; dsimp only
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 1 0 0 (by decide), insertNth_eq_succAbove 1 1 2 (by decide),
      insertNth_eq_succAbove 1 2 3 (by decide), insertNth_eq_succAbove 1 4 5 (by decide)]
    change (w 0 * 1 + w 1 * w 2 = 0 ∧ w 4 = 0) ↔ (w 0 = -(w 1 * w 2) ∧ w 4 = 0)
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linear_combination ha, hb⟩
  · refine isComplexSubmanifoldAt_Y4_chart hp 2 h2 ![0, 1, 3, 2, 4] ![0, 1, 3, 2, 4]
      (by decide) (by decide) fun w => ?_
    rw [mem_Y4_affineEmbed]; dsimp only
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 2 0 0 (by decide), insertNth_eq_succAbove 2 1 1 (by decide),
      insertNth_eq_succAbove 2 2 3 (by decide), insertNth_eq_succAbove 2 4 5 (by decide)]
    change (w 0 * w 1 + 1 * w 2 = 0 ∧ w 4 = 0) ↔ (w 2 = -(w 0 * w 1) ∧ w 4 = 0)
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linear_combination ha, hb⟩
  · refine isComplexSubmanifoldAt_Y4_chart hp 3 h3 ![0, 1, 3, 2, 4] ![0, 1, 3, 2, 4]
      (by decide) (by decide) fun w => ?_
    rw [mem_Y4_affineEmbed]; dsimp only
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 3 0 0 (by decide), insertNth_eq_succAbove 3 1 1 (by decide),
      insertNth_eq_succAbove 3 2 2 (by decide), insertNth_eq_succAbove 3 4 5 (by decide)]
    change (w 0 * w 1 + w 2 * 1 = 0 ∧ w 4 = 0) ↔ (w 2 = -(w 0 * w 1) ∧ w 4 = 0)
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linear_combination ha, hb⟩

lemma Y4_subset_closure_affine1 : Y4 ⊆ closure (Y4 ∩ affineOpen 5 1) := by
  intro p hp
  obtain ⟨v, rfl⟩ := Quotient.exists_rep p
  obtain ⟨hQ, hv5⟩ := (mem_Y4_projMk v.2).mp hp
  by_cases hv1 : v.1 1 ≠ 0
  · exact subset_closure ⟨hp, (mem_affineOpen_projMk v.2).mpr hv1⟩
  · push Not at hv1
    let t : ℕ → ℂ := fun n => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)
    have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) := tendsto_inv_nat_complex
    have ht_ne : ∀ n, t n ≠ 0 := fun n =>
      Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    have ht2_lim : Filter.Tendsto (fun n => t n ^ 2) Filter.atTop (nhds 0) := by
      simpa using ht_lim.pow 2
    have hsub : ∀ (seq : ℕ → Fin 6 → ℂ) (hseq_ne : ∀ n, seq n ≠ 0),
        (∀ n, seq n 0 * seq n 1 + seq n 2 * seq n 3 = 0 ∧ seq n 5 = 0) →
        (∀ n, seq n 1 ≠ 0) →
        Filter.Tendsto seq Filter.atTop (nhds v.1) →
        projMk 5 v.1 v.2 ∈ closure (Y4 ∩ affineOpen 5 1) := by
      intro seq hseq_ne hq h1 hlim
      have hlim' : Filter.Tendsto (fun n => (⟨seq n, hseq_ne n⟩ : {u : Fin 6 → ℂ // u ≠ 0}))
          Filter.atTop (nhds v) := tendsto_subtype_rng.mpr hlim
      refine mem_closure_of_tendsto ((continuous_projMk 5).continuousAt.tendsto.comp hlim')
        (Filter.Eventually.of_forall fun n =>
          ⟨(mem_Y4_projMk _).mpr (hq n), (mem_affineOpen_projMk _).mpr (h1 n)⟩)
    by_cases hv2 : v.1 2 ≠ 0
    · refine hsub (fun n => ![v.1 0, t n, v.1 2, v.1 3 - t n * v.1 0 / v.1 2, v.1 4, 0])
        (fun n hc => ht_ne n (congrFun hc 1))
        (fun n => ⟨by
          change v.1 0 * t n + v.1 2 * (v.1 3 - t n * v.1 0 / v.1 2) = 0
          rw [mul_sub, mul_div_cancel₀ _ hv2]; rw [hv1, mul_zero, zero_add] at hQ
          linear_combination hQ, rfl⟩)
        ht_ne (tendsto_pi_nhds.mpr fun i => by
          fin_cases i
          · exact tendsto_const_nhds
          · simpa [hv1] using ht_lim
          · exact tendsto_const_nhds
          · simpa using tendsto_const_nhds.sub ((ht_lim.mul_const (v.1 0)).div_const (v.1 2))
          · exact tendsto_const_nhds
          · simp [hv5])
    · push Not at hv2
      by_cases hv3 : v.1 3 ≠ 0
      · refine hsub (fun n => ![v.1 0, t n, v.1 2 - t n * v.1 0 / v.1 3, v.1 3, v.1 4, 0])
          (fun n hc => ht_ne n (congrFun hc 1))
          (fun n => ⟨by
            change v.1 0 * t n + (v.1 2 - t n * v.1 0 / v.1 3) * v.1 3 = 0
            rw [sub_mul, div_mul_cancel₀ _ hv3]; rw [hv1, mul_zero, zero_add] at hQ
            linear_combination hQ, rfl⟩)
          ht_ne (tendsto_pi_nhds.mpr fun i => by
            fin_cases i
            · exact tendsto_const_nhds
            · simpa [hv1] using ht_lim
            · simpa using tendsto_const_nhds.sub ((ht_lim.mul_const (v.1 0)).div_const (v.1 3))
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · simp [hv5])
      · push Not at hv3
        refine hsub (fun n => ![v.1 0, t n ^ 2, t n, -(t n * v.1 0), v.1 4, 0])
          (fun n hc => ht_ne n (congrFun hc 2))
          (fun n => ⟨by
            change v.1 0 * t n ^ 2 + t n * -(t n * v.1 0) = 0; ring, rfl⟩)
          (fun n => pow_ne_zero 2 (ht_ne n))
          (tendsto_pi_nhds.mpr fun i => by
            fin_cases i
            · exact tendsto_const_nhds
            · simpa [hv1] using ht2_lim
            · simpa [hv2] using ht_lim
            · simpa [hv3] using (ht_lim.mul_const (v.1 0)).neg
            · exact tendsto_const_nhds
            · simp [hv5])

lemma isIrreducibleHypersurface_Y4 : IsIrreducibleHypersurface 5 4 Q4 Y4 := by
  have hYsubQ : Y4 ⊆ Q4 := by rw [Y4_eq_Q4_diff_affine5]; exact Set.sdiff_subset
  have hYneQ : Y4 ≠ Q4 := by
    intro heq
    let p : ComplexProj 5 := projMk 5 ![0, 0, 0, 0, 0, 1] (fun h => one_ne_zero (congrFun h 5))
    have hpQ : p ∈ Q4 := (mem_Q4_projMk _).mpr (by simp)
    have hpY : p ∈ Y4 := heq ▸ hpQ
    exact one_ne_zero ((mem_Y4_projMk _).mp hpY).2
  have hYclosed : IsClosed Y4 := isClosed_projZeroLocus isHomogeneous_Y4_polys
  have hYalg : IsProjectiveAlgebraic 5 Y4 :=
    ⟨{polyQ4, MvPolynomial.X 5}, isHomogeneous_Y4_polys, rfl⟩
  have hpt : projMk 5 ![0, 1, 0, 0, 0, 0] (fun h => one_ne_zero (congrFun h 1)) ∈
      Y4 ∩ affineOpen 5 1 :=
    ⟨(mem_Y4_projMk _).mpr (by simp), (mem_affineOpen_projMk _).mpr one_ne_zero⟩
  have hpatch_sub_reg : Y4 ∩ affineOpen 5 1 ⊆ Y4 ∩ U_reg :=
    fun _ hx => ⟨hx.1, Or.inl (Or.inl (Or.inr hx.2))⟩
  have hsmooth_ne : (smoothLocus 5 3 Y4).Nonempty :=
    ⟨_, Y4_inter_U_reg_subset_smoothLocus (hpatch_sub_reg hpt)⟩
  have hsmooth_dense : Y4 ⊆ closure (smoothLocus 5 3 Y4) :=
    Y4_subset_closure_affine1.trans
      (closure_mono (hpatch_sub_reg.trans Y4_inter_U_reg_subset_smoothLocus))
  refine ⟨by omega, hYsubQ, hYneQ, hYclosed, ⟨_, hpt.1⟩, hYalg, ?_, hsmooth_ne, hsmooth_dense⟩

  rintro Y₁ Y₂ ⟨P₁, hP₁, rfl⟩ ⟨P₂, hP₂, rfl⟩ hcover
  by_contra hnot
  push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  have hpatch1 : ¬ (Y4 ∩ affineOpen 5 1 ⊆ projZeroLocus P₁) := fun hs =>
    h1 (Y4_subset_closure_affine1.trans (closure_minimal hs (isClosed_projZeroLocus hP₁)))
  have hpatch2 : ¬ (Y4 ∩ affineOpen 5 1 ⊆ projZeroLocus P₂) := fun hs =>
    h2 (Y4_subset_closure_affine1.trans (closure_minimal hs (isClosed_projZeroLocus hP₂)))
  let polyParam : Fin 6 → MvPolynomial (Fin 3) ℂ :=
    ![-(MvPolynomial.X 0 * MvPolynomial.X 1), 1, MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.X 2, 0]
  let valParam : (Fin 3 → ℂ) → Fin 6 → ℂ :=
    fun u => ![-(u 0 * u 1), 1, u 0, u 1, u 2, 0]
  have hval_ne : ∀ u, valParam u ≠ 0 := fun u hc => one_ne_zero (congrFun hc 1)
  have hval_mem : ∀ u, projMk 5 (valParam u) (hval_ne u) ∈ Y4 ∩ affineOpen 5 1 := fun u =>
    ⟨(mem_Y4_projMk _).mpr ⟨by change -(u 0 * u 1) * 1 + u 0 * u 1 = 0; ring, rfl⟩,
     (mem_affineOpen_projMk _).mpr one_ne_zero⟩
  have hval_surj : ∀ p ∈ Y4 ∩ affineOpen 5 1, ∃ u : Fin 3 → ℂ,
      projMk 5 (valParam u) (hval_ne u) = p := by
    rintro p ⟨hpY, hp1⟩
    let w := affineHomeo 5 1 ⟨p, hp1⟩
    have hw := (mem_Y4_affineEmbed 1 w).mp (by rwa [affineEmbed_affineHomeo 1 hp1])
    dsimp only at hw
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 1 0 0 (by decide), insertNth_eq_succAbove 1 1 2 (by decide),
      insertNth_eq_succAbove 1 2 3 (by decide), insertNth_eq_succAbove 1 4 5 (by decide)] at hw
    refine ⟨![w 1, w 2, w 3], ?_⟩
    rw [← affineEmbed_affineHomeo 1 hp1, affineEmbed_eq_projMk]
    congr 1
    funext i; fin_cases i
    · change -(w 1 * w 2) = (1 : Fin 6).insertNth (α := fun _ => ℂ) 1 w 0
      rw [insertNth_eq_succAbove 1 0 0 (by decide)]; linear_combination -hw.1
    · change (1 : ℂ) = (1 : Fin 6).insertNth (α := fun _ => ℂ) 1 w 1
      rw [Fin.insertNth_apply_same]
    · change w 1 = (1 : Fin 6).insertNth (α := fun _ => ℂ) 1 w 2
      rw [insertNth_eq_succAbove 1 1 2 (by decide)]
    · change w 2 = (1 : Fin 6).insertNth (α := fun _ => ℂ) 1 w 3
      rw [insertNth_eq_succAbove 1 2 3 (by decide)]
    · change w 3 = (1 : Fin 6).insertNth (α := fun _ => ℂ) 1 w 4
      rw [insertNth_eq_succAbove 1 3 4 (by decide)]
    · change 0 = (1 : Fin 6).insertNth (α := fun _ => ℂ) 1 w 5
      rw [insertNth_eq_succAbove 1 4 5 (by decide)]; exact hw.2.symm
  have heval_pull : ∀ (F : MvPolynomial (Fin 6) ℂ) (u : Fin 3 → ℂ),
      MvPolynomial.eval u (MvPolynomial.aeval polyParam F) = MvPolynomial.eval (valParam u) F := by
    intro F u
    let L1 : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] ℂ :=
      (MvPolynomial.aeval u).comp (MvPolynomial.aeval polyParam)
    let L2 : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (valParam u)
    have hL : L1 = L2 := MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [L1, L2, polyParam, valParam]
    exact congrFun (congrArg DFunLike.coe hL) F
  have hexF : ∃ F ∈ P₁, MvPolynomial.aeval polyParam F ≠ 0 := by
    by_contra hall; push Not at hall
    apply hpatch1
    intro p hp
    obtain ⟨u, rfl⟩ := hval_surj p hp
    rw [mem_projZeroLocus_projMk hP₁]
    intro F hF
    rw [← heval_pull F u, hall F hF, map_zero]
  have hexG : ∃ G ∈ P₂, MvPolynomial.aeval polyParam G ≠ 0 := by
    by_contra hall; push Not at hall
    apply hpatch2
    intro p hp
    obtain ⟨u, rfl⟩ := hval_surj p hp
    rw [mem_projZeroLocus_projMk hP₂]
    intro G hG
    rw [← heval_pull G u, hall G hG, map_zero]
  obtain ⟨F, hFP₁, hFne⟩ := hexF
  obtain ⟨G, hGP₂, hGne⟩ := hexG
  have hprod_ne : MvPolynomial.aeval polyParam F * MvPolynomial.aeval polyParam G ≠ 0 :=
    mul_ne_zero hFne hGne
  have hex_u : ∃ u : Fin 3 → ℂ,
      MvPolynomial.eval u
        (MvPolynomial.aeval polyParam F * MvPolynomial.aeval polyParam G) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprod_ne (MvPolynomial.funext fun u => by rw [hall u, map_zero])
  obtain ⟨u, hu⟩ := hex_u
  rw [map_mul, heval_pull, heval_pull] at hu
  have hnot1 : projMk 5 (valParam u) (hval_ne u) ∉ projZeroLocus P₁ := fun hm =>
    hu (by rw [(mem_projZeroLocus_projMk hP₁ _).mp hm F hFP₁, zero_mul])
  have hnot2 : projMk 5 (valParam u) (hval_ne u) ∉ projZeroLocus P₂ := fun hm =>
    hu (by rw [(mem_projZeroLocus_projMk hP₂ _).mp hm G hGP₂, mul_zero])
  rcases hcover (hval_mem u).1 with hm | hm
  · exact hnot1 hm
  · exact hnot2 hm

def segIdx (a : Fin 2) (j : Fin 6) : Fin 12 := ⟨6 * a.1 + j.1, by omega⟩

noncomputable def P_Ytilde1 : Finset (MvPolynomial (Fin 12) ℂ) :=
  {MvPolynomial.X (segIdx 0 5),
   MvPolynomial.X (segIdx 1 5),
   MvPolynomial.X (segIdx 0 0) + MvPolynomial.X (segIdx 1 2),
   MvPolynomial.X (segIdx 0 3) - MvPolynomial.X (segIdx 1 1)} ∪
  (Finset.univ.product Finset.univ).image fun jk : Fin 6 × Fin 6 =>
    MvPolynomial.X (segIdx 0 jk.1) * MvPolynomial.X (segIdx 1 jk.2) -
      MvPolynomial.X (segIdx 0 jk.2) * MvPolynomial.X (segIdx 1 jk.1)

lemma isHomogeneous_P_Ytilde1 :
    ∀ F ∈ P_Ytilde1, ∃ deg : ℕ, F.IsHomogeneous deg := by
  intro F hF
  simp only [P_Ytilde1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image] at hF
  rcases hF with (rfl | rfl | rfl | rfl) | ⟨⟨j, k⟩, _, rfl⟩
  · exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
  · exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
  · exact ⟨1, (MvPolynomial.isHomogeneous_X ℂ _).add (MvPolynomial.isHomogeneous_X ℂ _)⟩
  · exact ⟨1, (MvPolynomial.isHomogeneous_X ℂ _).sub (MvPolynomial.isHomogeneous_X ℂ _)⟩
  · exact ⟨2, ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
      ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))⟩

noncomputable def Ytilde1 : Set (ComplexProj 11) := projZeroLocus P_Ytilde1

lemma mem_Ytilde1_projMk {z : Fin 12 → ℂ} (hz : z ≠ 0) :
    projMk 11 z hz ∈ Ytilde1 ↔
      z (segIdx 0 5) = 0 ∧ z (segIdx 1 5) = 0 ∧
      z (segIdx 0 0) + z (segIdx 1 2) = 0 ∧ z (segIdx 0 3) - z (segIdx 1 1) = 0 ∧
      ∀ j k : Fin 6, z (segIdx 0 j) * z (segIdx 1 k) = z (segIdx 0 k) * z (segIdx 1 j) := by
  rw [Ytilde1, mem_projZeroLocus_projMk isHomogeneous_P_Ytilde1]
  simp only [P_Ytilde1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, fun j k => ?_⟩
    · simpa using h _ (Or.inl (Or.inl rfl))
    · simpa using h _ (Or.inl (Or.inr (Or.inl rfl)))
    · simpa using h _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · simpa using h _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
    · have := h _ (Or.inr ⟨(j, k),
        Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ k⟩, rfl⟩)
      simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero] at this
      exact this
  · rintro ⟨h1, h2, h3, h4, h5⟩ F hF
    rcases hF with (rfl | rfl | rfl | rfl) | ⟨⟨j, k⟩, _, rfl⟩
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
    · simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero]; exact h5 j k

lemma mem_Ytilde1_of_row0 {z : Fin 12 → ℂ} (hz : z ≠ 0) (j₀ : Fin 6) (i₀ i₁ : Fin 12)
    (hi₀ : i₀ = segIdx 0 j₀) (hi₁ : i₁ = segIdx 1 j₀) (hj₀ : z i₀ = 1) :
    projMk 11 z hz ∈ Ytilde1 ↔
      z 5 = 0 ∧ z 0 + z 8 = 0 ∧ z 3 = z 7 ∧
      z 6 = z i₁ * z 0 ∧ z 7 = z i₁ * z 1 ∧ z 8 = z i₁ * z 2 ∧
      z 9 = z i₁ * z 3 ∧ z 10 = z i₁ * z 4 ∧ z 11 = z i₁ * z 5 := by
  rw [mem_Ytilde1_projMk]
  subst hi₀; subst hi₁
  constructor
  · rintro ⟨h1, _, h3, h4, h5⟩
    have hrow : ∀ k : Fin 6, z (segIdx 1 k) = z (segIdx 1 j₀) * z (segIdx 0 k) := fun k => by
      have := h5 j₀ k; rw [hj₀, one_mul, mul_comm] at this; exact this
    exact ⟨h1, h3, sub_eq_zero.mp h4,
      hrow 0, hrow 1, hrow 2, hrow 3, hrow 4, hrow 5⟩
  · rintro ⟨h1, h3, h4, r0, r1, r2, r3, r4, r5⟩
    have hrow : ∀ k : Fin 6, z (segIdx 1 k) = z (segIdx 1 j₀) * z (segIdx 0 k) := fun k => by
      fin_cases k
      · exact r0
      · exact r1
      · exact r2
      · exact r3
      · exact r4
      · exact r5
    refine ⟨h1, by rw [hrow 5]; change z (segIdx 1 j₀) * z 5 = 0; rw [h1, mul_zero],
      h3, sub_eq_zero.mpr h4, fun j k => ?_⟩
    rw [hrow k, hrow j]; ring

lemma mem_Ytilde1_of_row1 {z : Fin 12 → ℂ} (hz : z ≠ 0) (j₀ : Fin 6) (i₀ i₁ : Fin 12)
    (hi₀ : i₀ = segIdx 0 j₀) (hi₁ : i₁ = segIdx 1 j₀) (hj₀ : z i₁ = 1) :
    projMk 11 z hz ∈ Ytilde1 ↔
      z 11 = 0 ∧ z 0 + z 8 = 0 ∧ z 3 = z 7 ∧
      z 0 = z i₀ * z 6 ∧ z 1 = z i₀ * z 7 ∧ z 2 = z i₀ * z 8 ∧
      z 3 = z i₀ * z 9 ∧ z 4 = z i₀ * z 10 ∧ z 5 = z i₀ * z 11 := by
  rw [mem_Ytilde1_projMk]
  subst hi₀; subst hi₁
  constructor
  · rintro ⟨_, h2, h3, h4, h5⟩
    have hrow : ∀ k : Fin 6, z (segIdx 0 k) = z (segIdx 0 j₀) * z (segIdx 1 k) := fun k => by
      have := h5 k j₀; rw [hj₀, mul_one] at this; exact this
    exact ⟨h2, h3, sub_eq_zero.mp h4,
      hrow 0, hrow 1, hrow 2, hrow 3, hrow 4, hrow 5⟩
  · rintro ⟨h2, h3, h4, r0, r1, r2, r3, r4, r5⟩
    have hrow : ∀ k : Fin 6, z (segIdx 0 k) = z (segIdx 0 j₀) * z (segIdx 1 k) := fun k => by
      fin_cases k
      · exact r0
      · exact r1
      · exact r2
      · exact r3
      · exact r4
      · exact r5
    refine ⟨by rw [hrow 5]; change z (segIdx 0 j₀) * z 11 = 0; rw [h2, mul_zero],
      h2, h3, sub_eq_zero.mpr h4, fun j k => ?_⟩
    rw [hrow j, hrow k]; ring

lemma isComplexSubmanifoldAt_Ytilde1_chart {p : ComplexProj 11} (hp : p ∈ Ytilde1)
    (j : Fin 12) (hj : p ∈ affineOpen 11 j)
    (fwd bwd : Fin 11 → Fin 11) (hfb : ∀ k, fwd (bwd k) = k) (hbf : ∀ k, bwd (fwd k) = k)
    (G : ℂ → ℂ → ℂ → Fin 11 → ℂ)
    (hG : Differentiable ℂ (fun y : Fin 3 → ℂ => G (y 0) (y 1) (y 2)))
    (hG_lt : ∀ y0 y1 y2 (k : Fin 11), k.1 < 3 → G y0 y1 y2 k = 0)
    (heq : ∀ w : Fin 11 → ℂ,
      affineEmbed 11 j w ∈ Ytilde1 ↔
        ∀ k : Fin 11, 3 ≤ k.1 →
          w (fwd k) = G (w (fwd 0)) (w (fwd 1)) (w (fwd 2)) k) :
    IsComplexSubmanifoldAt 11 3 Ytilde1 p :=
  isComplexSubmanifoldAt_of_globalGraph (by omega) hp j (affineHomeo 11 j ⟨p, hj⟩)
    (affineEmbed_affineHomeo j hj) fwd bwd hfb hbf
    (fun y : Fin 3 → ℂ => G (y 0) (y 1) (y 2)) hG (fun y k hk => hG_lt _ _ _ k hk) heq

lemma differentiable_vec11 {g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 : (Fin 3 → ℂ) → ℂ}
    (h0 : Differentiable ℂ g0) (h1 : Differentiable ℂ g1) (h2 : Differentiable ℂ g2)
    (h3 : Differentiable ℂ g3) (h4 : Differentiable ℂ g4) (h5 : Differentiable ℂ g5)
    (h6 : Differentiable ℂ g6) (h7 : Differentiable ℂ g7) (h8 : Differentiable ℂ g8)
    (h9 : Differentiable ℂ g9) (h10 : Differentiable ℂ g10) :
    Differentiable ℂ (fun z : Fin 3 → ℂ =>
      ![g0 z, g1 z, g2 z, g3 z, g4 z, g5 z, g6 z, g7 z, g8 z, g9 z, g10 z]) := by
  refine differentiable_pi.mpr fun i => ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10

lemma isComplexSubmanifoldAt_Ytilde1 (p : ComplexProj 11) (hp : p ∈ Ytilde1) :
    IsComplexSubmanifoldAt 11 3 Ytilde1 p := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep p
  obtain ⟨hz05, hz15, hz00, hz03, hmin⟩ := (mem_Ytilde1_projMk z.2).mp hp
  have hcov : z.1 1 ≠ 0 ∨ z.1 2 ≠ 0 ∨ z.1 4 ≠ 0 ∨ z.1 6 ≠ 0 ∨ z.1 9 ≠ 0 ∨ z.1 10 ≠ 0 := by
    by_contra h; push Not at h
    obtain ⟨h1, h2, h4, h6, h9, h10⟩ := h
    have h37 : z.1 3 = 0 ∧ z.1 7 = 0 := by
      have heq : z.1 3 = z.1 7 := sub_eq_zero.mp hz03
      have hsq : z.1 3 * z.1 7 = 0 := by
        have := hmin 3 1; change z.1 3 * z.1 7 = z.1 1 * z.1 9 at this
        rw [h1, h9, mul_zero] at this
        exact this
      rw [← heq] at hsq
      have h3 : z.1 3 = 0 := mul_self_eq_zero.mp hsq
      exact ⟨h3, heq.symm.trans h3⟩
    have h08 : z.1 0 = 0 ∧ z.1 8 = 0 := by
      have heq : z.1 8 = -z.1 0 := eq_neg_of_add_eq_zero_right hz00
      have hsq : z.1 0 * z.1 8 = 0 := by
        have := hmin 0 2; change z.1 0 * z.1 8 = z.1 2 * z.1 6 at this
        rw [h2, h6, mul_zero] at this
        exact this
      rw [heq, mul_neg, neg_eq_zero] at hsq
      have h0 : z.1 0 = 0 := mul_self_eq_zero.mp hsq
      exact ⟨h0, by rw [heq, h0, neg_zero]⟩
    exact z.2 (funext fun i => by
      fin_cases i
      · exact h08.1
      · exact h1
      · exact h2
      · exact h37.1
      · exact h4
      · exact hz05
      · exact h6
      · exact h37.2
      · exact h08.2
      · exact h9
      · exact h10
      · exact hz15)
  have hd0 : Differentiable ℂ (fun y : Fin 3 → ℂ => y 0) := differentiable_apply 0
  have hd1 : Differentiable ℂ (fun y : Fin 3 → ℂ => y 1) := differentiable_apply 1
  have hd2 : Differentiable ℂ (fun y : Fin 3 → ℂ => y 2) := differentiable_apply 2
  have hdz : Differentiable ℂ (fun _ : Fin 3 → ℂ => (0 : ℂ)) := differentiable_const 0
  rcases hcov with h1 | h2 | h4 | h6 | h9 | h10
  · -- Chart j = 1 (z_{0,1} = 1)
    let G : ℂ → ℂ → ℂ → Fin 11 → ℂ := fun y0 y1 y2 =>
      ![0, 0, 0, -(y0 * y1), y0, 0, -(y0 ^ 2 * y1), y0 * y1, y0 ^ 2, y0 * y2, 0]
    refine isComplexSubmanifoldAt_Ytilde1_chart hp 1 ((mem_affineOpen_projMk z.2).mpr h1)
      ![6, 1, 3, 0, 2, 4, 5, 7, 8, 9, 10] ![3, 1, 4, 2, 5, 6, 0, 7, 8, 9, 10]
      (by decide) (by decide) G
      (differentiable_vec11 hdz hdz hdz (hd0.mul hd1).neg hd0 hdz
        ((hd0.pow 2).mul hd1).neg (hd0.mul hd1) (hd0.pow 2) (hd0.mul hd2) hdz)
      (fun y0 y1 y2 k hk => by fin_cases k <;> simp_all [G]) fun w => ?_
    rw [affineEmbed_eq_projMk,
      mem_Ytilde1_of_row0 _ 1 1 7 rfl rfl
        (Fin.insertNth_apply_same (α := fun _ => ℂ) (1 : Fin 12) (1 : ℂ) w)]
    have h0' := insertNth_eq_succAbove 1 0 0 (by decide) w
    have h1' : (1 : Fin 12).insertNth (α := fun _ => ℂ) 1 w 1 = 1 := Fin.insertNth_apply_same _ _ _
    have h2' := insertNth_eq_succAbove 1 1 2 (by decide) w
    have h3' := insertNth_eq_succAbove 1 2 3 (by decide) w
    have h4' := insertNth_eq_succAbove 1 3 4 (by decide) w
    have h5' := insertNth_eq_succAbove 1 4 5 (by decide) w
    have h6' := insertNth_eq_succAbove 1 5 6 (by decide) w
    have h7' := insertNth_eq_succAbove 1 6 7 (by decide) w
    have h8' := insertNth_eq_succAbove 1 7 8 (by decide) w
    have h9' := insertNth_eq_succAbove 1 8 9 (by decide) w
    have h10' := insertNth_eq_succAbove 1 9 10 (by decide) w
    have h11' := insertNth_eq_succAbove 1 10 11 (by decide) w
    constructor
    · rintro ⟨ha, hb, hc, hr0, _, hr2, hr3, hr4, hr5⟩ k hk
      rw [h5'] at ha; rw [h0', h8'] at hb; rw [h3', h7'] at hc
      rw [h6', h7', h0'] at hr0; rw [h8', h7', h2'] at hr2
      rw [h9', h7', h3'] at hr3; rw [h10', h7', h4'] at hr4; rw [h11', h7', h5'] at hr5
      fin_cases k <;> (dsimp at hk ⊢; try omega)
      · dsimp [G]; linear_combination hb - hr2
      · dsimp [G]; exact hc
      · dsimp [G]; exact ha
      · dsimp [G]; rw [hr0]; linear_combination w 6 * (hb - hr2)
      · dsimp [G]; exact hr2
      · dsimp [G]; rw [hr3, hc]; ring
      · dsimp [G]; exact hr4
      · dsimp [G]; rw [hr5, ha, mul_zero]
    · intro h
      have e3 := h 3 (by decide); have e4 := h 4 (by decide); have e5 := h 5 (by decide)
      have e6 := h 6 (by decide); have e7 := h 7 (by decide); have e8 := h 8 (by decide)
      have e9 := h 9 (by decide); have e10 := h 10 (by decide)
      dsimp [G] at e3 e4 e5 e6 e7 e8 e9 e10
      exact ⟨by rw [h5']; exact e5,
        by rw [h0', h8']; linear_combination e3 + e7,
        by rw [h3', h7']; exact e4,
        by rw [h6', h7', h0', e6, e3]; ring,
        by rw [h7', h1', mul_one],
        by rw [h8', h7', h2']; exact e7,
        by rw [h9', h7', h3', e8, e4]; ring,
        by rw [h10', h7', h4']; exact e9,
        by rw [h11', h7', h5', e10, e5, mul_zero]⟩
  · -- Chart j = 2 (z_{0,2} = 1)
    let G : ℂ → ℂ → ℂ → Fin 11 → ℂ := fun y0 y1 y2 =>
      ![0, 0, 0, -y0, y0 * y1, 0, -(y0 ^ 2), y0 * y1, y0 ^ 2 * y1, y0 * y2, 0]
    refine isComplexSubmanifoldAt_Ytilde1_chart hp 2 ((mem_affineOpen_projMk z.2).mpr h2)
      ![7, 1, 3, 0, 2, 4, 5, 6, 8, 9, 10] ![3, 1, 4, 2, 5, 6, 7, 0, 8, 9, 10]
      (by decide) (by decide) G
      (differentiable_vec11 hdz hdz hdz hd0.neg (hd0.mul hd1) hdz
        (hd0.pow 2).neg (hd0.mul hd1) ((hd0.pow 2).mul hd1) (hd0.mul hd2) hdz)
      (fun y0 y1 y2 k hk => by fin_cases k <;> simp_all [G]) fun w => ?_
    rw [affineEmbed_eq_projMk,
      mem_Ytilde1_of_row0 _ 2 2 8 rfl rfl
        (Fin.insertNth_apply_same (α := fun _ => ℂ) (2 : Fin 12) (1 : ℂ) w)]
    have h0' := insertNth_eq_succAbove 2 0 0 (by decide) w
    have h1' := insertNth_eq_succAbove 2 1 1 (by decide) w
    have h2' : (2 : Fin 12).insertNth (α := fun _ => ℂ) 1 w 2 = 1 := Fin.insertNth_apply_same _ _ _
    have h3' := insertNth_eq_succAbove 2 2 3 (by decide) w
    have h4' := insertNth_eq_succAbove 2 3 4 (by decide) w
    have h5' := insertNth_eq_succAbove 2 4 5 (by decide) w
    have h6' := insertNth_eq_succAbove 2 5 6 (by decide) w
    have h7' := insertNth_eq_succAbove 2 6 7 (by decide) w
    have h8' := insertNth_eq_succAbove 2 7 8 (by decide) w
    have h9' := insertNth_eq_succAbove 2 8 9 (by decide) w
    have h10' := insertNth_eq_succAbove 2 9 10 (by decide) w
    have h11' := insertNth_eq_succAbove 2 10 11 (by decide) w
    constructor
    · rintro ⟨ha, hb, hc, hr0, hr1, _, hr3, hr4, hr5⟩ k hk
      rw [h5'] at ha; rw [h0', h8'] at hb; rw [h3', h7'] at hc
      rw [h6', h8', h0'] at hr0; rw [h7', h8', h1'] at hr1
      rw [h9', h8', h3'] at hr3; rw [h10', h8', h4'] at hr4; rw [h11', h8', h5'] at hr5
      fin_cases k <;> (dsimp at hk ⊢; try omega)
      · dsimp [G]; linear_combination hb
      · dsimp [G]; rw [hc, hr1]
      · dsimp [G]; exact ha
      · dsimp [G]; rw [hr0]; linear_combination w 7 * hb
      · dsimp [G]; exact hr1
      · dsimp [G]; rw [hr3, hc, hr1]; ring
      · dsimp [G]; exact hr4
      · dsimp [G]; rw [hr5, ha, mul_zero]
    · intro h
      have e3 := h 3 (by decide); have e4 := h 4 (by decide); have e5 := h 5 (by decide)
      have e6 := h 6 (by decide); have e7 := h 7 (by decide); have e8 := h 8 (by decide)
      have e9 := h 9 (by decide); have e10 := h 10 (by decide)
      dsimp [G] at e3 e4 e5 e6 e7 e8 e9 e10
      exact ⟨by rw [h5']; exact e5,
        by rw [h0', h8']; linear_combination e3,
        by rw [h3', h7']; linear_combination e4 - e7,
        by rw [h6', h8', h0', e6, e3]; ring,
        by rw [h7', h8', h1']; exact e7,
        by rw [h8', h2', mul_one],
        by rw [h9', h8', h3', e8, e4]; ring,
        by rw [h10', h8', h4']; exact e9,
        by rw [h11', h8', h5', e10, e5, mul_zero]⟩
  · -- Chart j = 4 (z_{0,4} = 1)
    let G : ℂ → ℂ → ℂ → Fin 11 → ℂ := fun y0 y1 y2 =>
      ![0, 0, 0, -(y0 * y2), y0 * y1, 0, -(y0 ^ 2 * y2), y0 * y1, y0 * y2, y0 ^ 2 * y1, 0]
    refine isComplexSubmanifoldAt_Ytilde1_chart hp 4 ((mem_affineOpen_projMk z.2).mpr h4)
      ![9, 1, 2, 0, 3, 4, 5, 6, 7, 8, 10] ![3, 1, 2, 4, 5, 6, 7, 8, 9, 0, 10]
      (by decide) (by decide) G
      (differentiable_vec11 hdz hdz hdz (hd0.mul hd2).neg (hd0.mul hd1) hdz
        ((hd0.pow 2).mul hd2).neg (hd0.mul hd1) (hd0.mul hd2) ((hd0.pow 2).mul hd1) hdz)
      (fun y0 y1 y2 k hk => by fin_cases k <;> simp_all [G]) fun w => ?_
    rw [affineEmbed_eq_projMk,
      mem_Ytilde1_of_row0 _ 4 4 10 rfl rfl
        (Fin.insertNth_apply_same (α := fun _ => ℂ) (4 : Fin 12) (1 : ℂ) w)]
    have h0' := insertNth_eq_succAbove 4 0 0 (by decide) w
    have h1' := insertNth_eq_succAbove 4 1 1 (by decide) w
    have h2' := insertNth_eq_succAbove 4 2 2 (by decide) w
    have h3' := insertNth_eq_succAbove 4 3 3 (by decide) w
    have h4' : (4 : Fin 12).insertNth (α := fun _ => ℂ) 1 w 4 = 1 := Fin.insertNth_apply_same _ _ _
    have h5' := insertNth_eq_succAbove 4 4 5 (by decide) w
    have h6' := insertNth_eq_succAbove 4 5 6 (by decide) w
    have h7' := insertNth_eq_succAbove 4 6 7 (by decide) w
    have h8' := insertNth_eq_succAbove 4 7 8 (by decide) w
    have h9' := insertNth_eq_succAbove 4 8 9 (by decide) w
    have h10' := insertNth_eq_succAbove 4 9 10 (by decide) w
    have h11' := insertNth_eq_succAbove 4 10 11 (by decide) w
    constructor
    · rintro ⟨ha, hb, hc, hr0, hr1, hr2, hr3, _, hr5⟩ k hk
      rw [h5'] at ha; rw [h0', h8'] at hb; rw [h3', h7'] at hc
      rw [h6', h10', h0'] at hr0; rw [h7', h10', h1'] at hr1; rw [h8', h10', h2'] at hr2
      rw [h9', h10', h3'] at hr3; rw [h11', h10', h5'] at hr5
      fin_cases k <;> (dsimp at hk ⊢; try omega)
      · dsimp [G]; linear_combination hb - hr2
      · dsimp [G]; rw [hc, hr1]
      · dsimp [G]; exact ha
      · dsimp [G]; rw [hr0]; linear_combination w 9 * (hb - hr2)
      · dsimp [G]; exact hr1
      · dsimp [G]; exact hr2
      · dsimp [G]; rw [hr3, hc, hr1]; ring
      · dsimp [G]; rw [hr5, ha, mul_zero]
    · intro h
      have e3 := h 3 (by decide); have e4 := h 4 (by decide); have e5 := h 5 (by decide)
      have e6 := h 6 (by decide); have e7 := h 7 (by decide); have e8 := h 8 (by decide)
      have e9 := h 9 (by decide); have e10 := h 10 (by decide)
      dsimp [G] at e3 e4 e5 e6 e7 e8 e9 e10
      exact ⟨by rw [h5']; exact e5,
        by rw [h0', h8']; linear_combination e3 + e8,
        by rw [h3', h7']; linear_combination e4 - e7,
        by rw [h6', h10', h0', e6, e3]; ring,
        by rw [h7', h10', h1']; exact e7,
        by rw [h8', h10', h2']; exact e8,
        by rw [h9', h10', h3', e9, e4]; ring,
        by rw [h10', h4', mul_one],
        by rw [h11', h10', h5', e10, e5, mul_zero]⟩
  · -- Chart j = 6 (z_{1,0} = 1)
    let G : ℂ → ℂ → ℂ → Fin 11 → ℂ := fun y0 y1 y2 =>
      ![0, 0, 0, y0 ^ 2 * y1, -(y0 ^ 2), y0 * y1, y0 * y2, 0, y0 * y1, -y0, 0]
    refine isComplexSubmanifoldAt_Ytilde1_chart hp 6 ((mem_affineOpen_projMk z.2).mpr h6)
      ![0, 8, 9, 1, 2, 3, 4, 5, 6, 7, 10] ![0, 3, 4, 5, 6, 7, 8, 9, 1, 2, 10]
      (by decide) (by decide) G
      (differentiable_vec11 hdz hdz hdz ((hd0.pow 2).mul hd1) (hd0.pow 2).neg
        (hd0.mul hd1) (hd0.mul hd2) hdz (hd0.mul hd1) hd0.neg hdz)
      (fun y0 y1 y2 k hk => by fin_cases k <;> simp_all [G]) fun w => ?_
    rw [affineEmbed_eq_projMk,
      mem_Ytilde1_of_row1 _ 0 0 6 rfl rfl
        (Fin.insertNth_apply_same (α := fun _ => ℂ) (6 : Fin 12) (1 : ℂ) w)]
    have h0' := insertNth_eq_succAbove 6 0 0 (by decide) w
    have h1' := insertNth_eq_succAbove 6 1 1 (by decide) w
    have h2' := insertNth_eq_succAbove 6 2 2 (by decide) w
    have h3' := insertNth_eq_succAbove 6 3 3 (by decide) w
    have h4' := insertNth_eq_succAbove 6 4 4 (by decide) w
    have h5' := insertNth_eq_succAbove 6 5 5 (by decide) w
    have h6' : (6 : Fin 12).insertNth (α := fun _ => ℂ) 1 w 6 = 1 := Fin.insertNth_apply_same _ _ _
    have h7' := insertNth_eq_succAbove 6 6 7 (by decide) w
    have h8' := insertNth_eq_succAbove 6 7 8 (by decide) w
    have h9' := insertNth_eq_succAbove 6 8 9 (by decide) w
    have h10' := insertNth_eq_succAbove 6 9 10 (by decide) w
    have h11' := insertNth_eq_succAbove 6 10 11 (by decide) w
    constructor
    · rintro ⟨ha, hb, hc, _, hr1, hr2, hr3, hr4, hr5⟩ k hk
      rw [h11'] at ha; rw [h0', h8'] at hb; rw [h3', h7'] at hc
      rw [h1', h0', h7'] at hr1; rw [h2', h0', h8'] at hr2; rw [h3', h0', h9'] at hr3
      rw [h4', h0', h10'] at hr4; rw [h5', h0', h11'] at hr5
      fin_cases k <;> (dsimp at hk ⊢; try omega)
      · dsimp [G]; rw [hr1, ← hc, hr3]; ring
      · dsimp [G]; rw [hr2]; linear_combination w 0 * hb
      · dsimp [G]; exact hr3
      · dsimp [G]; exact hr4
      · dsimp [G]; rw [hr5, ha, mul_zero]
      · dsimp [G]; rw [← hc, hr3]
      · dsimp [G]; linear_combination hb
      · dsimp [G]; exact ha
    · intro h
      have e3 := h 3 (by decide); have e4 := h 4 (by decide); have e5 := h 5 (by decide)
      have e6 := h 6 (by decide); have e7 := h 7 (by decide); have e8 := h 8 (by decide)
      have e9 := h 9 (by decide); have e10 := h 10 (by decide)
      dsimp [G] at e3 e4 e5 e6 e7 e8 e9 e10
      exact ⟨by rw [h11']; exact e10,
        by rw [h0', h8']; linear_combination e9,
        by rw [h3', h7']; linear_combination e5 - e8,
        by rw [h0', h6', mul_one],
        by rw [h1', h0', h7', e3, e8]; ring,
        by rw [h2', h0', h8', e4, e9]; ring,
        by rw [h3', h0', h9']; exact e5,
        by rw [h4', h0', h10']; exact e6,
        by rw [h5', h0', h11', e7, e10, mul_zero]⟩
  · -- Chart j = 9 (z_{1,3} = 1)
    let G : ℂ → ℂ → ℂ → Fin 11 → ℂ := fun y0 y1 y2 =>
      ![0, 0, 0, y0 * y1, y0 ^ 2, -(y0 ^ 2 * y1), y0 * y2, 0, y0, -(y0 * y1), 0]
    refine isComplexSubmanifoldAt_Ytilde1_chart hp 9 ((mem_affineOpen_projMk z.2).mpr h9)
      ![3, 6, 9, 0, 1, 2, 4, 5, 7, 8, 10] ![3, 4, 5, 0, 6, 7, 1, 8, 9, 2, 10]
      (by decide) (by decide) G
      (differentiable_vec11 hdz hdz hdz (hd0.mul hd1) (hd0.pow 2)
        ((hd0.pow 2).mul hd1).neg (hd0.mul hd2) hdz hd0 (hd0.mul hd1).neg hdz)
      (fun y0 y1 y2 k hk => by fin_cases k <;> simp_all [G]) fun w => ?_
    rw [affineEmbed_eq_projMk,
      mem_Ytilde1_of_row1 _ 3 3 9 rfl rfl
        (Fin.insertNth_apply_same (α := fun _ => ℂ) (9 : Fin 12) (1 : ℂ) w)]
    have h0' := insertNth_eq_succAbove 9 0 0 (by decide) w
    have h1' := insertNth_eq_succAbove 9 1 1 (by decide) w
    have h2' := insertNth_eq_succAbove 9 2 2 (by decide) w
    have h3' := insertNth_eq_succAbove 9 3 3 (by decide) w
    have h4' := insertNth_eq_succAbove 9 4 4 (by decide) w
    have h5' := insertNth_eq_succAbove 9 5 5 (by decide) w
    have h6' := insertNth_eq_succAbove 9 6 6 (by decide) w
    have h7' := insertNth_eq_succAbove 9 7 7 (by decide) w
    have h8' := insertNth_eq_succAbove 9 8 8 (by decide) w
    have h9' : (9 : Fin 12).insertNth (α := fun _ => ℂ) 1 w 9 = 1 := Fin.insertNth_apply_same _ _ _
    have h10' := insertNth_eq_succAbove 9 9 10 (by decide) w
    have h11' := insertNth_eq_succAbove 9 10 11 (by decide) w
    constructor
    · rintro ⟨ha, hb, hc, hr0, hr1, hr2, _, hr4, hr5⟩ k hk
      rw [h11'] at ha; rw [h0', h8'] at hb; rw [h3', h7'] at hc
      rw [h0', h3', h6'] at hr0; rw [h1', h3', h7'] at hr1; rw [h2', h3', h8'] at hr2
      rw [h4', h3', h10'] at hr4; rw [h5', h3', h11'] at hr5
      fin_cases k <;> (dsimp at hk ⊢; try omega)
      · dsimp [G]; exact hr0
      · dsimp [G]; rw [hr1, ← hc]; ring
      · dsimp [G]; rw [hr2]; linear_combination w 3 * (hb - hr0)
      · dsimp [G]; exact hr4
      · dsimp [G]; rw [hr5, ha, mul_zero]
      · dsimp [G]; exact hc.symm
      · dsimp [G]; linear_combination hb - hr0
      · dsimp [G]; exact ha
    · intro h
      have e3 := h 3 (by decide); have e4 := h 4 (by decide); have e5 := h 5 (by decide)
      have e6 := h 6 (by decide); have e7 := h 7 (by decide); have e8 := h 8 (by decide)
      have e9 := h 9 (by decide); have e10 := h 10 (by decide)
      dsimp [G] at e3 e4 e5 e6 e7 e8 e9 e10
      exact ⟨by rw [h11']; exact e10,
        by rw [h0', h8']; linear_combination e3 + e9,
        by rw [h3', h7']; exact e8.symm,
        by rw [h0', h3', h6']; exact e3,
        by rw [h1', h3', h7', e4, e8]; ring,
        by rw [h2', h3', h8', e5, e9]; ring,
        by rw [h3', h9', mul_one],
        by rw [h4', h3', h10']; exact e6,
        by rw [h5', h3', h11', e7, e10, mul_zero]⟩
  · -- Chart j = 10 (z_{1,4} = 1)
    let G : ℂ → ℂ → ℂ → Fin 11 → ℂ := fun y0 y1 y2 =>
      ![0, 0, 0, y0 * y1, y0 ^ 2 * y2, -(y0 ^ 2 * y1), y0 * y2, 0, y0 * y2, -(y0 * y1), 0]
    refine isComplexSubmanifoldAt_Ytilde1_chart hp 10 ((mem_affineOpen_projMk z.2).mpr h10)
      ![4, 6, 9, 0, 1, 2, 3, 5, 7, 8, 10] ![3, 4, 5, 6, 0, 7, 1, 8, 9, 2, 10]
      (by decide) (by decide) G
      (differentiable_vec11 hdz hdz hdz (hd0.mul hd1) ((hd0.pow 2).mul hd2)
        ((hd0.pow 2).mul hd1).neg (hd0.mul hd2) hdz (hd0.mul hd2) (hd0.mul hd1).neg hdz)
      (fun y0 y1 y2 k hk => by fin_cases k <;> simp_all [G]) fun w => ?_
    rw [affineEmbed_eq_projMk,
      mem_Ytilde1_of_row1 _ 4 4 10 rfl rfl
        (Fin.insertNth_apply_same (α := fun _ => ℂ) (10 : Fin 12) (1 : ℂ) w)]
    have h0' := insertNth_eq_succAbove 10 0 0 (by decide) w
    have h1' := insertNth_eq_succAbove 10 1 1 (by decide) w
    have h2' := insertNth_eq_succAbove 10 2 2 (by decide) w
    have h3' := insertNth_eq_succAbove 10 3 3 (by decide) w
    have h4' := insertNth_eq_succAbove 10 4 4 (by decide) w
    have h5' := insertNth_eq_succAbove 10 5 5 (by decide) w
    have h6' := insertNth_eq_succAbove 10 6 6 (by decide) w
    have h7' := insertNth_eq_succAbove 10 7 7 (by decide) w
    have h8' := insertNth_eq_succAbove 10 8 8 (by decide) w
    have h9' := insertNth_eq_succAbove 10 9 9 (by decide) w
    have h10' : (10 : Fin 12).insertNth (α := fun _ => ℂ) 1 w 10 = 1 :=
      Fin.insertNth_apply_same _ _ _
    have h11' := insertNth_eq_succAbove 10 10 11 (by decide) w
    constructor
    · rintro ⟨ha, hb, hc, hr0, hr1, hr2, hr3, _, hr5⟩ k hk
      rw [h11'] at ha; rw [h0', h8'] at hb; rw [h3', h7'] at hc
      rw [h0', h4', h6'] at hr0; rw [h1', h4', h7'] at hr1; rw [h2', h4', h8'] at hr2
      rw [h3', h4', h9'] at hr3; rw [h5', h4', h11'] at hr5
      fin_cases k <;> (dsimp at hk ⊢; try omega)
      · dsimp [G]; exact hr0
      · dsimp [G]; rw [hr1, ← hc, hr3]; ring
      · dsimp [G]; rw [hr2]; linear_combination w 4 * (hb - hr0)
      · dsimp [G]; exact hr3
      · dsimp [G]; rw [hr5, ha, mul_zero]
      · dsimp [G]; rw [← hc, hr3]
      · dsimp [G]; linear_combination hb - hr0
      · dsimp [G]; exact ha
    · intro h
      have e3 := h 3 (by decide); have e4 := h 4 (by decide); have e5 := h 5 (by decide)
      have e6 := h 6 (by decide); have e7 := h 7 (by decide); have e8 := h 8 (by decide)
      have e9 := h 9 (by decide); have e10 := h 10 (by decide)
      dsimp [G] at e3 e4 e5 e6 e7 e8 e9 e10
      exact ⟨by rw [h11']; exact e10,
        by rw [h0', h8']; linear_combination e3 + e9,
        by rw [h3', h7']; linear_combination e6 - e8,
        by rw [h0', h4', h6']; exact e3,
        by rw [h1', h4', h7', e4, e8]; ring,
        by rw [h2', h4', h8', e5, e9]; ring,
        by rw [h3', h4', h9']; exact e6,
        by rw [h4', h10', mul_one],
        by rw [h5', h4', h11', e7, e10, mul_zero]⟩

lemma Ytilde1_factor {z : Fin 12 → ℂ} (hz : z ≠ 0) (hm : projMk 11 z hz ∈ Ytilde1) :
    ∃ (s : Fin 2 → ℂ) (x : Fin 6 → ℂ), s ≠ 0 ∧ x ≠ 0 ∧
      x 5 = 0 ∧ s 0 * x 0 + s 1 * x 2 = 0 ∧ s 0 * x 3 - s 1 * x 1 = 0 ∧
      ∀ (a : Fin 2) (j : Fin 6), z (segIdx a j) = s a * x j := by
  obtain ⟨hz05, hz15, hz00, hz03, hmin⟩ := (mem_Ytilde1_projMk hz).mp hm
  have hex : ∃ (a : Fin 2) (j : Fin 6), z (segIdx a j) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hz (funext fun i => by
      have hi : i = segIdx ⟨i.1 / 6, by omega⟩ ⟨i.1 % 6, by omega⟩ := by
        ext; simp [segIdx]; omega
      rw [hi]; exact hall _ _)
  obtain ⟨a₀, j₀, hne⟩ := hex
  let s : Fin 2 → ℂ := fun a => z (segIdx a j₀) / z (segIdx a₀ j₀)
  let x : Fin 6 → ℂ := fun j => z (segIdx a₀ j)
  have hs : s ≠ 0 := fun h => by
    have := congrFun h a₀; simp [s, div_self hne] at this
  have hx : x ≠ 0 := fun h => hne (congrFun h j₀)
  have hfac : ∀ (a : Fin 2) (j : Fin 6), z (segIdx a j) = s a * x j := by
    intro a j
    fin_cases a₀ <;> fin_cases a
    · change z (segIdx 0 j) = z (segIdx 0 j₀) / z (segIdx 0 j₀) * z (segIdx 0 j)
      have hne0 : z (segIdx 0 j₀) ≠ 0 := hne
      rw [div_self hne0, one_mul]
    · change z (segIdx 1 j) = z (segIdx 1 j₀) / z (segIdx 0 j₀) * z (segIdx 0 j)
      have hne0 : z (segIdx 0 j₀) ≠ 0 := hne
      rw [div_mul_eq_mul_div, mul_comm, ← hmin j₀ j, mul_div_cancel_left₀ _ hne0]
    · change z (segIdx 0 j) = z (segIdx 0 j₀) / z (segIdx 1 j₀) * z (segIdx 1 j)
      have hne1 : z (segIdx 1 j₀) ≠ 0 := hne
      rw [div_mul_eq_mul_div, ← hmin j j₀, mul_div_cancel_right₀ _ hne1]
    · change z (segIdx 1 j) = z (segIdx 1 j₀) / z (segIdx 1 j₀) * z (segIdx 1 j)
      have hne1 : z (segIdx 1 j₀) ≠ 0 := hne
      rw [div_self hne1, one_mul]
  have hx5 : x 5 = 0 := by
    fin_cases a₀
    · exact hz05
    · exact hz15
  have hlin1 : s 0 * x 0 + s 1 * x 2 = 0 := by rw [← hfac 0 0, ← hfac 1 2]; exact hz00
  have hlin2 : s 0 * x 3 - s 1 * x 1 = 0 := by rw [← hfac 0 3, ← hfac 1 1]; exact hz03
  exact ⟨s, x, hs, hx, hx5, hlin1, hlin2, hfac⟩

lemma Ytilde1_subset_closure_affine1 : Ytilde1 ⊆ closure (Ytilde1 ∩ affineOpen 11 1) := by
  intro p hp
  obtain ⟨z, rfl⟩ := Quotient.exists_rep p
  obtain ⟨s, x, hs, hx, hx5, hlin1, hlin2, hfac⟩ := Ytilde1_factor z.2 hp
  let t : ℕ → ℂ := fun n => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)
  have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) := tendsto_inv_nat_complex
  have ht_ne : ∀ n, t n ≠ 0 := fun n =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  by_cases hs0 : s 0 ≠ 0
  · let xseq : ℕ → Fin 6 → ℂ := fun n =>
      ![x 0, x 1 + t n, x 2, x 3 + (s 1 / s 0) * t n, x 4, 0]
    let zseq : ℕ → Fin 12 → ℂ := fun n i => s ⟨i.1 / 6, by omega⟩ * xseq n ⟨i.1 % 6, by omega⟩
    have hz_ev : ∀ᶠ n in Filter.atTop, zseq n 1 ≠ 0 := by
      filter_upwards [eventually_add_inv_nat_ne_zero (x 1)] with n hn
      exact mul_ne_zero hs0 hn
    have hz_lim : Filter.Tendsto zseq Filter.atTop (nhds z.1) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      have hi : z.1 i = s ⟨i.1 / 6, by omega⟩ * x ⟨i.1 % 6, by omega⟩ := by
        have heq : i = segIdx ⟨i.1 / 6, by omega⟩ ⟨i.1 % 6, by omega⟩ := by
          ext; simp [segIdx]; omega
        conv_lhs => rw [heq]
        exact hfac _ _
      rw [hi]
      refine tendsto_const_nhds.mul ?_
      generalize (⟨i.1 % 6, by omega⟩ : Fin 6) = m
      fin_cases m
      · exact tendsto_const_nhds
      · simpa [xseq] using tendsto_const_nhds.add ht_lim
      · exact tendsto_const_nhds
      · simpa [xseq] using tendsto_const_nhds.add (tendsto_const_nhds.mul ht_lim)
      · exact tendsto_const_nhds
      · simp [xseq, hx5]

    let useq : ℕ → {u : Fin 12 → ℂ // u ≠ 0} := fun n =>
      if h : zseq n ≠ 0 then ⟨zseq n, h⟩ else z
    have huseq_lim : Filter.Tendsto useq Filter.atTop (nhds z) := by
      rw [tendsto_subtype_rng]
      refine hz_lim.congr' ?_
      filter_upwards [hz_ev] with n hn
      have hne : zseq n ≠ 0 := fun hc => hn (congrFun hc 1)
      simp [useq, hne]
    refine mem_closure_of_tendsto ((continuous_projMk 11).continuousAt.tendsto.comp huseq_lim) ?_
    filter_upwards [hz_ev] with n hn
    have hne : zseq n ≠ 0 := fun hc => hn (congrFun hc 1)
    have hueq : useq n = ⟨zseq n, hne⟩ := by simp [useq, hne]
    dsimp only [Function.comp_apply]
    rw [hueq]
    refine ⟨(mem_Ytilde1_projMk hne).mpr ⟨by simp [zseq, segIdx, xseq],
      by simp [zseq, segIdx, xseq], ?_, ?_, fun j k => ?_⟩,
      (mem_affineOpen_projMk hne).mpr hn⟩
    · change s 0 * x 0 + s 1 * x 2 = 0; exact hlin1
    · change s 0 * (x 3 + (s 1 / s 0) * t n) - s 1 * (x 1 + t n) = 0
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hs0]; linear_combination hlin2
    · have h0j : zseq n (segIdx 0 j) = s 0 * xseq n j := by
        simp [zseq, segIdx, Nat.div_eq_of_lt j.2, Nat.mod_eq_of_lt j.2]
      have h0k : zseq n (segIdx 0 k) = s 0 * xseq n k := by
        simp [zseq, segIdx, Nat.div_eq_of_lt k.2, Nat.mod_eq_of_lt k.2]
      have h1j : zseq n (segIdx 1 j) = s 1 * xseq n j := by
        simp only [zseq, segIdx]
        have hd : (6 * 1 + j.1) / 6 = 1 := by omega
        have hm : (6 * 1 + j.1) % 6 = j.1 := by omega
        simp [hd, hm]
      have h1k : zseq n (segIdx 1 k) = s 1 * xseq n k := by
        simp only [zseq, segIdx]
        have hd : (6 * 1 + k.1) / 6 = 1 := by omega
        have hm : (6 * 1 + k.1) % 6 = k.1 := by omega
        simp [hd, hm]
      rw [h0j, h0k, h1j, h1k]; ring
  · push Not at hs0
    have hs1 : s 1 ≠ 0 := fun hc => hs (funext fun a => by
      fin_cases a
      · exact hs0
      · exact hc)
    have hx2 : x 2 = 0 := by
      rw [hs0, zero_mul, zero_add] at hlin1; exact (mul_eq_zero.mp hlin1).resolve_left hs1
    have hx1 : x 1 = 0 := by
      rw [hs0, zero_mul, zero_sub, neg_eq_zero] at hlin2
      exact (mul_eq_zero.mp hlin2).resolve_left hs1
    let sseq : ℕ → Fin 2 → ℂ := fun n => ![t n, s 1]
    let xseq : ℕ → Fin 6 → ℂ := fun n =>
      ![x 0, t n * (x 3 + t n) / s 1, -(t n * x 0 / s 1), x 3 + t n, x 4, 0]
    let zseq : ℕ → Fin 12 → ℂ := fun n i => sseq n ⟨i.1 / 6, by omega⟩ * xseq n ⟨i.1 % 6, by omega⟩
    have hz_ev : ∀ᶠ n in Filter.atTop, zseq n 1 ≠ 0 := by
      filter_upwards [eventually_add_inv_nat_ne_zero (x 3)] with n hn
      change t n * (t n * (x 3 + t n) / s 1) ≠ 0
      exact mul_ne_zero (ht_ne n) (div_ne_zero (mul_ne_zero (ht_ne n) hn) hs1)
    have hz_lim : Filter.Tendsto zseq Filter.atTop (nhds z.1) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      have hi : z.1 i = s ⟨i.1 / 6, by omega⟩ * x ⟨i.1 % 6, by omega⟩ := by
        have heq : i = segIdx ⟨i.1 / 6, by omega⟩ ⟨i.1 % 6, by omega⟩ := by
          ext; simp [segIdx]; omega
        conv_lhs => rw [heq]; exact hfac _ _
      rw [hi]
      refine Filter.Tendsto.mul ?_ ?_
      · generalize (⟨i.1 / 6, by omega⟩ : Fin 2) = a
        fin_cases a
        · simpa [sseq, hs0] using ht_lim
        · exact tendsto_const_nhds
      · generalize (⟨i.1 % 6, by omega⟩ : Fin 6) = m
        fin_cases m
        · exact tendsto_const_nhds
        · simpa [xseq, hx1] using (ht_lim.mul (tendsto_const_nhds.add ht_lim)).div_const (s 1)
        · simpa [xseq, hx2] using ((ht_lim.mul_const (x 0)).div_const (s 1)).neg
        · simpa [xseq] using tendsto_const_nhds.add ht_lim
        · exact tendsto_const_nhds
        · simp [xseq, hx5]
    let useq : ℕ → {u : Fin 12 → ℂ // u ≠ 0} := fun n =>
      if h : zseq n ≠ 0 then ⟨zseq n, h⟩ else z
    have huseq_lim : Filter.Tendsto useq Filter.atTop (nhds z) := by
      rw [tendsto_subtype_rng]
      refine hz_lim.congr' ?_
      filter_upwards [hz_ev] with n hn
      have hne : zseq n ≠ 0 := fun hc => hn (congrFun hc 1)
      simp [useq, hne]
    refine mem_closure_of_tendsto ((continuous_projMk 11).continuousAt.tendsto.comp huseq_lim) ?_
    filter_upwards [hz_ev] with n hn
    have hne : zseq n ≠ 0 := fun hc => hn (congrFun hc 1)
    have hueq : useq n = ⟨zseq n, hne⟩ := by simp [useq, hne]
    dsimp only [Function.comp_apply]
    rw [hueq]
    refine ⟨(mem_Ytilde1_projMk hne).mpr
      ⟨by simp [zseq, segIdx, xseq], by simp [zseq, segIdx, xseq],
      ?_, ?_, fun j k => ?_⟩, (mem_affineOpen_projMk hne).mpr hn⟩
    · change t n * x 0 + s 1 * -(t n * x 0 / s 1) = 0
      rw [mul_neg, mul_div_cancel₀ _ hs1]; ring
    · change t n * (x 3 + t n) - s 1 * (t n * (x 3 + t n) / s 1) = 0
      rw [mul_div_cancel₀ _ hs1]; ring
    · have h0j : zseq n (segIdx 0 j) = sseq n 0 * xseq n j := by
        simp [zseq, segIdx, Nat.div_eq_of_lt j.2, Nat.mod_eq_of_lt j.2]
      have h0k : zseq n (segIdx 0 k) = sseq n 0 * xseq n k := by
        simp [zseq, segIdx, Nat.div_eq_of_lt k.2, Nat.mod_eq_of_lt k.2]
      have h1j : zseq n (segIdx 1 j) = sseq n 1 * xseq n j := by
        simp only [zseq, segIdx]
        have hd : (6 * 1 + j.1) / 6 = 1 := by omega
        have hm : (6 * 1 + j.1) % 6 = j.1 := by omega
        simp [hd, hm]
      have h1k : zseq n (segIdx 1 k) = sseq n 1 * xseq n k := by
        simp only [zseq, segIdx]
        have hd : (6 * 1 + k.1) / 6 = 1 := by omega
        have hm : (6 * 1 + k.1) % 6 = k.1 := by omega
        simp [hd, hm]
      rw [h0j, h0k, h1j, h1k]; ring

lemma isProjectiveComplexManifold_Ytilde1 : IsProjectiveComplexManifold 11 3 Ytilde1 := by
  let param : (Fin 3 → ℂ) → ComplexProj 11 := fun y =>
    affineEmbed 11 1
      ![-(y 0 * y 1), y 1, y 0, y 2, 0, -(y 0 ^ 2 * y 1), y 0, y 0 * y 1, y 0 ^ 2, y 0 * y 2, 0]
  have hparam_cont : Continuous param := by
    refine (continuous_affineEmbed 11 1).comp (continuous_pi fun i => ?_)
    have c0 : Continuous (fun y : Fin 3 → ℂ => y 0) := continuous_apply 0
    have c1 : Continuous (fun y : Fin 3 → ℂ => y 1) := continuous_apply 1
    have c2 : Continuous (fun y : Fin 3 → ℂ => y 2) := continuous_apply 2
    fin_cases i
    · exact (c0.mul c1).neg
    · exact c1
    · exact c0
    · exact c2
    · exact continuous_const
    · exact ((c0.pow 2).mul c1).neg
    · exact c0
    · exact c0.mul c1
    · exact c0.pow 2
    · exact c0.mul c2
    · exact continuous_const
  have hrange : Set.range param = Ytilde1 ∩ affineOpen 11 1 := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨?_, (mem_affineOpen_projMk _).mpr (by
        change (1 : Fin 12).insertNth (α := fun _ => ℂ) (1 : ℂ) _ 1 ≠ 0
        rw [Fin.insertNth_apply_same]; exact one_ne_zero)⟩
      dsimp only [param]
      rw [affineEmbed_eq_projMk,
        mem_Ytilde1_of_row0 _ 1 1 7 rfl rfl
          (Fin.insertNth_apply_same (α := fun _ => ℂ) (1 : Fin 12) (1 : ℂ) _)]
      exact ⟨by rw [insertNth_eq_succAbove 1 4 5 (by decide)]; rfl,
        by rw [insertNth_eq_succAbove 1 0 0 (by decide), insertNth_eq_succAbove 1 7 8 (by decide)]
           change -(y 0 * y 1) + y 0 * y 1 = 0; ring,
        by rw [insertNth_eq_succAbove 1 2 3 (by decide),
             insertNth_eq_succAbove 1 6 7 (by decide)]; rfl,
        by rw [insertNth_eq_succAbove 1 5 6 (by decide), insertNth_eq_succAbove 1 6 7 (by decide),
             insertNth_eq_succAbove 1 0 0 (by decide)]
           change -(y 0 ^ 2 * y 1) = y 0 * -(y 0 * y 1); ring,
        by rw [insertNth_eq_succAbove 1 6 7 (by decide), Fin.insertNth_apply_same, mul_one],
        by rw [insertNth_eq_succAbove 1 7 8 (by decide), insertNth_eq_succAbove 1 6 7 (by decide),
             insertNth_eq_succAbove 1 1 2 (by decide)]; rfl,
        by rw [insertNth_eq_succAbove 1 8 9 (by decide), insertNth_eq_succAbove 1 6 7 (by decide),
             insertNth_eq_succAbove 1 2 3 (by decide)]
           change y 0 ^ 2 = y 0 * y 0; ring,
        by rw [insertNth_eq_succAbove 1 9 10 (by decide), insertNth_eq_succAbove 1 6 7 (by decide),
             insertNth_eq_succAbove 1 3 4 (by decide)]; rfl,
        by rw [insertNth_eq_succAbove 1 10 11 (by decide), insertNth_eq_succAbove 1 6 7 (by decide),
             insertNth_eq_succAbove 1 4 5 (by decide)]
           change 0 = y 0 * 0; ring⟩
    · rintro ⟨hpY, hp1⟩
      let w := affineHomeo 11 1 ⟨p, hp1⟩
      have hwY := (mem_Ytilde1_of_row0 _ 1 1 7 rfl rfl
        (Fin.insertNth_apply_same (α := fun _ => ℂ) (1 : Fin 12) (1 : ℂ) w)).mp
        (by rw [← affineEmbed_eq_projMk 11 1 w, affineEmbed_affineHomeo 1 hp1]; exact hpY)
      obtain ⟨ha, hb, hc, hr0, _, hr2, hr3, hr4, hr5⟩ := hwY
      have h0' := insertNth_eq_succAbove 1 0 0 (by decide) w
      have h2' := insertNth_eq_succAbove 1 1 2 (by decide) w
      have h3' := insertNth_eq_succAbove 1 2 3 (by decide) w
      have h4' := insertNth_eq_succAbove 1 3 4 (by decide) w
      have h5' := insertNth_eq_succAbove 1 4 5 (by decide) w
      have h6' := insertNth_eq_succAbove 1 5 6 (by decide) w
      have h7' := insertNth_eq_succAbove 1 6 7 (by decide) w
      have h8' := insertNth_eq_succAbove 1 7 8 (by decide) w
      have h9' := insertNth_eq_succAbove 1 8 9 (by decide) w
      have h10' := insertNth_eq_succAbove 1 9 10 (by decide) w
      have h11' := insertNth_eq_succAbove 1 10 11 (by decide) w
      rw [h5'] at ha; rw [h0', h8'] at hb; rw [h3', h7'] at hc
      rw [h6', h7', h0'] at hr0; rw [h8', h7', h2'] at hr2
      rw [h9', h7', h3'] at hr3; rw [h10', h7', h4'] at hr4; rw [h11', h7', h5'] at hr5
      refine ⟨![w 6, w 1, w 3], ?_⟩
      rw [← affineEmbed_affineHomeo 1 hp1]
      dsimp only [param]
      congr 1
      funext i; fin_cases i
      · change -(w 6 * w 1) = w 0; linear_combination -hb + hr2
      · rfl
      · change w 6 = w 2; exact hc.symm
      · rfl
      · change 0 = w 4; exact ha.symm
      · change -(w 6 ^ 2 * w 1) = w 5; rw [hr0]; linear_combination -w 6 * hb + w 6 * hr2
      · rfl
      · change w 6 * w 1 = w 7; exact hr2.symm
      · change w 6 ^ 2 = w 8; rw [hr3, hc]; ring
      · change w 6 * w 3 = w 9; exact hr4.symm
      · change 0 = w 10; rw [hr5, ha, mul_zero]
  have hconn_patch : IsConnected (Ytilde1 ∩ affineOpen 11 1) := by
    rw [← hrange, ← Set.image_univ]
    exact isConnected_univ.image param hparam_cont.continuousOn
  exact ⟨isClosed_projZeroLocus isHomogeneous_P_Ytilde1,
    hconn_patch.nonempty.mono Set.inter_subset_left,
    hconn_patch.subset_closure Set.inter_subset_left Ytilde1_subset_closure_affine1,
    ⟨P_Ytilde1, isHomogeneous_P_Ytilde1, rfl⟩, isComplexSubmanifoldAt_Ytilde1⟩

noncomputable def fResFun : ComplexProj 11 → ComplexProj 5 :=
  Quotient.lift
    (fun z : {z : Fin 12 → ℂ // z ≠ 0} =>
      if h0 : (fun j : Fin 6 => z.1 (segIdx 0 j)) ≠ 0 then
        projMk 5 (fun j : Fin 6 => z.1 (segIdx 0 j)) h0
      else if h1 : (fun j : Fin 6 => z.1 (segIdx 1 j)) ≠ 0 then
        projMk 5 (fun j : Fin 6 => z.1 (segIdx 1 j)) h1
      else projMk 5 ![0, 1, 0, 0, 0, 0] (fun hc => one_ne_zero (congrFun hc 1)))
    (fun v w ⟨a, ha⟩ => by
      have hrel0 :
          (fun j : Fin 6 => v.1 (segIdx 0 j)) = a • (fun j : Fin 6 => w.1 (segIdx 0 j)) := by
        funext j; exact (congrFun ha (segIdx 0 j)).symm
      have hrel1 :
          (fun j : Fin 6 => v.1 (segIdx 1 j)) = a • (fun j : Fin 6 => w.1 (segIdx 1 j)) := by
        funext j; exact (congrFun ha (segIdx 1 j)).symm
      have hiff0 : (fun j : Fin 6 => v.1 (segIdx 0 j)) ≠ 0 ↔
          (fun j : Fin 6 => w.1 (segIdx 0 j)) ≠ 0 := by
        rw [hrel0]; exact ⟨fun h h0 => h (by rw [h0, smul_zero]), fun h => smul_ne_zero a.ne_zero h⟩
      have hiff1 : (fun j : Fin 6 => v.1 (segIdx 1 j)) ≠ 0 ↔
          (fun j : Fin 6 => w.1 (segIdx 1 j)) ≠ 0 := by
        rw [hrel1]; exact ⟨fun h h0 => h (by rw [h0, smul_zero]), fun h => smul_ne_zero a.ne_zero h⟩
      by_cases hw0 : (fun j : Fin 6 => w.1 (segIdx 0 j)) ≠ 0
      · have hv0 := hiff0.mpr hw0
        rw [dif_pos hv0, dif_pos hw0, projMk_eq_iff]; exact ⟨a, hrel0.symm⟩
      · have hv0 : ¬ (fun j : Fin 6 => v.1 (segIdx 0 j)) ≠ 0 := mt hiff0.mp hw0
        rw [dif_neg hv0, dif_neg hw0]
        by_cases hw1 : (fun j : Fin 6 => w.1 (segIdx 1 j)) ≠ 0
        · have hv1 := hiff1.mpr hw1
          rw [dif_pos hv1, dif_pos hw1, projMk_eq_iff]; exact ⟨a, hrel1.symm⟩
        · have hv1 : ¬ (fun j : Fin 6 => v.1 (segIdx 1 j)) ≠ 0 := mt hiff1.mp hw1
          rw [dif_neg hv1, dif_neg hw1])

lemma fResFun_eq_row {z : Fin 12 → ℂ} (hz : z ≠ 0) (hm : projMk 11 z hz ∈ Ytilde1)
    (a : Fin 2) (ha : (fun j : Fin 6 => z (segIdx a j)) ≠ 0) :
    fResFun (projMk 11 z hz) = projMk 5 (fun j : Fin 6 => z (segIdx a j)) ha := by
  obtain ⟨s, x, hs, hx, _, _, _, hfac⟩ := Ytilde1_factor hz hm
  have hrow : ∀ b : Fin 2, (fun j : Fin 6 => z (segIdx b j)) = s b • x := by
    intro b; funext j; exact hfac b j
  have hsa : s a ≠ 0 := fun h0 => ha (by rw [hrow a, h0, zero_smul])
  change (if h0 : _ then _ else if h1 : _ then _ else _) = _
  by_cases h0 : (fun j : Fin 6 => z (segIdx 0 j)) ≠ 0
  · rw [dif_pos h0, projMk_eq_iff]
    have hs0 : s 0 ≠ 0 := fun hc => h0 (by rw [hrow 0, hc, zero_smul])
    refine ⟨Units.mk0 (s 0 / s a) (div_ne_zero hs0 hsa), ?_⟩
    funext j; simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0, hfac]
    field_simp [hsa]
  · rw [dif_neg h0]
    have ha1 : a = 1 := by
      fin_cases a
      · exact absurd ha h0
      · rfl
    subst ha1
    rw [dif_pos ha]

lemma fResFun_mem_Y4 {p : ComplexProj 11} (hp : p ∈ Ytilde1) : fResFun p ∈ Y4 := by
  obtain ⟨z, hz, rfl⟩ := exists_projMk p
  obtain ⟨s, x, hs, hx, hx5, hlin1, hlin2, hfac⟩ := Ytilde1_factor hz hp
  have hex : ∃ a : Fin 2, s a ≠ 0 := by
    by_contra hall; push Not at hall
    exact hs (funext fun a => hall a)
  obtain ⟨a, hsa⟩ := hex
  have hrow : (fun j : Fin 6 => z (segIdx a j)) ≠ 0 := fun hc =>
    hx (funext fun j => (mul_eq_zero.mp ((hfac a j).symm.trans (congrFun hc j))).resolve_left hsa)
  rw [fResFun_eq_row hz hp a hrow, mem_Y4_projMk]
  have hquad : x 0 * x 1 + x 2 * x 3 = 0 := by
    have hdet : s 0 * (x 0 * x 1 + x 2 * x 3) = 0 := by
      linear_combination x 1 * hlin1 + x 2 * hlin2
    have hdet1 : s 1 * (x 0 * x 1 + x 2 * x 3) = 0 := by
      linear_combination x 3 * hlin1 - x 0 * hlin2
    fin_cases a
    · exact (mul_eq_zero.mp hdet).resolve_left hsa
    · exact (mul_eq_zero.mp hdet1).resolve_left hsa
  refine ⟨?_, by rw [hfac a 5, hx5, mul_zero]⟩
  rw [hfac a 0, hfac a 1, hfac a 2, hfac a 3]
  linear_combination (s a) ^ 2 * hquad

noncomputable def fRes : ↥Ytilde1 → ↥Y4 := fun y => ⟨fResFun y.1, fResFun_mem_Y4 y.2⟩

noncomputable def gResFun : ComplexProj 5 → ComplexProj 11 :=
  Quotient.lift
    (fun v : {v : Fin 6 → ℂ // v ≠ 0} =>
      if h02 : v.1 0 ≠ 0 ∨ v.1 2 ≠ 0 then
        projMk 11 (fun i => (![-v.1 2, v.1 0] : Fin 2 → ℂ) ⟨i.1 / 6, by omega⟩ *
          v.1 ⟨i.1 % 6, by omega⟩) (by
          intro hc
          rcases h02 with h0 | h2
          · have := congrFun hc (segIdx 1 0)
            simp [segIdx] at this; exact h0 this
          · have := congrFun hc (segIdx 0 2)
            simp [segIdx] at this; exact h2 this)
      else if h13 : v.1 1 ≠ 0 ∨ v.1 3 ≠ 0 then
        projMk 11 (fun i => (![v.1 1, v.1 3] : Fin 2 → ℂ) ⟨i.1 / 6, by omega⟩ *
          v.1 ⟨i.1 % 6, by omega⟩) (by
          intro hc
          rcases h13 with h1 | h3
          · have := congrFun hc (segIdx 0 1)
            simp [segIdx] at this; exact h1 this
          · have := congrFun hc (segIdx 1 3)
            simp [segIdx] at this; exact h3 this)
      else projMk 11 (fun i => if i = 1 then 1 else 0) (fun hc => by simpa using congrFun hc 1))
    (fun v w ⟨a, ha⟩ => by
      have hcoord : ∀ j : Fin 6, v.1 j = (a : ℂ) * w.1 j := fun j => by
        simpa [Units.smul_def, smul_eq_mul] using (congrFun ha j).symm
      have hiff02 : (v.1 0 ≠ 0 ∨ v.1 2 ≠ 0) ↔ (w.1 0 ≠ 0 ∨ w.1 2 ≠ 0) := by
        simp [hcoord, a.ne_zero]
      have hiff13 : (v.1 1 ≠ 0 ∨ v.1 3 ≠ 0) ↔ (w.1 1 ≠ 0 ∨ w.1 3 ≠ 0) := by
        simp [hcoord, a.ne_zero]
      by_cases hw02 : w.1 0 ≠ 0 ∨ w.1 2 ≠ 0
      · rw [dif_pos (hiff02.mpr hw02), dif_pos hw02, projMk_eq_iff]
        refine ⟨a * a, ?_⟩
        funext i
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mul, hcoord]
        rcases (show i.1 / 6 = 0 ∨ i.1 / 6 = 1 by omega) with h | h <;> simp [h] <;> ring
      · rw [dif_neg (mt hiff02.mp hw02), dif_neg hw02]
        by_cases hw13 : w.1 1 ≠ 0 ∨ w.1 3 ≠ 0
        · rw [dif_pos (hiff13.mpr hw13), dif_pos hw13, projMk_eq_iff]
          refine ⟨a * a, ?_⟩
          funext i
          simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mul, hcoord]
          rcases (show i.1 / 6 = 0 ∨ i.1 / 6 = 1 by omega) with h | h <;> simp [h] <;> ring
        · rw [dif_neg (mt hiff13.mp hw13), dif_neg hw13])

lemma gResFun_eq_of_s {v : Fin 6 → ℂ} (hv : v ≠ 0) (hY : projMk 5 v hv ∈ Y4)
    (s : Fin 2 → ℂ) (hs : s ≠ 0) (h1 : s 0 * v 0 + s 1 * v 2 = 0) (h2 : s 0 * v 3 - s 1 * v 1 = 0)
    (hU : projMk 5 v hv ∈ U_reg) :
    gResFun (projMk 5 v hv) =
      projMk 11 (fun i => s ⟨i.1 / 6, by omega⟩ * v ⟨i.1 % 6, by omega⟩) (by
        intro hc
        have hex_s : ∃ a : Fin 2, s a ≠ 0 := by
          by_contra hall; push Not at hall; exact hs (funext hall)
        have hex_v : ∃ j : Fin 6, v j ≠ 0 := by
          by_contra hall; push Not at hall; exact hv (funext hall)
        obtain ⟨a, hsa⟩ := hex_s; obtain ⟨j, hvj⟩ := hex_v
        have := congrFun hc (segIdx a j)
        have hd : (6 * a.1 + j.1) / 6 = a.1 := by omega
        have hm : (6 * a.1 + j.1) % 6 = j.1 := by omega
        simp only [segIdx, Pi.zero_apply, hd, hm] at this
        exact mul_ne_zero hsa hvj this) := by
  have hprop : ∀ (s' : Fin 2 → ℂ), s' ≠ 0 → s' 0 * v 0 + s' 1 * v 2 = 0 →
      s' 0 * v 3 - s' 1 * v 1 = 0 →
      ∃ c : ℂˣ, c • s = s' := by
    intro s' hs' h1' h2'

    have hdet : s' 0 * s 1 - s' 1 * s 0 = 0 := by
      have hd0 : (s' 0 * s 1 - s' 1 * s 0) * v 0 = 0 := by linear_combination s 1 * h1' - s' 1 * h1
      have hd2 : (s' 0 * s 1 - s' 1 * s 0) * v 2 = 0 := by linear_combination -s 0 * h1' + s' 0 * h1
      have hd3 : (s' 0 * s 1 - s' 1 * s 0) * v 3 = 0 := by linear_combination s 1 * h2' - s' 1 * h2
      have hd1 : (s' 0 * s 1 - s' 1 * s 0) * v 1 = 0 := by linear_combination s 0 * h2' - s' 0 * h2
      rcases hU with ((hv0 | hv1) | hv2) | hv3
      · exact (mul_eq_zero.mp hd0).resolve_right ((mem_affineOpen_projMk hv).mp hv0)
      · exact (mul_eq_zero.mp hd1).resolve_right ((mem_affineOpen_projMk hv).mp hv1)
      · exact (mul_eq_zero.mp hd2).resolve_right ((mem_affineOpen_projMk hv).mp hv2)
      · exact (mul_eq_zero.mp hd3).resolve_right ((mem_affineOpen_projMk hv).mp hv3)
    by_cases hs0 : s 0 ≠ 0
    · have hs'0 : s' 0 ≠ 0 := by
        intro hc; rw [hc, zero_mul, zero_sub, neg_eq_zero] at hdet
        have hs'1 := (mul_eq_zero.mp hdet).resolve_right hs0
        exact hs' (funext fun a => by
          fin_cases a
          · exact hc
          · exact hs'1)
      refine ⟨Units.mk0 (s' 0 / s 0) (div_ne_zero hs'0 hs0), funext fun a => ?_⟩
      fin_cases a
      · simp [Units.smul_def, div_mul_cancel₀ _ hs0]
      · change (s' 0 / s 0) * s 1 = s' 1
        rw [div_mul_eq_mul_div, div_eq_iff hs0]; linear_combination hdet
    · push Not at hs0
      have hs1 : s 1 ≠ 0 := fun hc => hs (funext fun a => by
        fin_cases a
        · exact hs0
        · exact hc)
      have hs'0 : s' 0 = 0 := by
        rw [hs0, mul_zero, sub_zero] at hdet; exact (mul_eq_zero.mp hdet).resolve_right hs1
      have hs'1 : s' 1 ≠ 0 := fun hc => hs' (funext fun a => by
        fin_cases a
        · exact hs'0
        · exact hc)
      refine ⟨Units.mk0 (s' 1 / s 1) (div_ne_zero hs'1 hs1), funext fun a => ?_⟩
      fin_cases a
      · simp [hs0, hs'0]
      · simp [Units.smul_def, div_mul_cancel₀ _ hs1]
  obtain ⟨hQ, _⟩ := (mem_Y4_projMk hv).mp hY
  change (if h02 : _ then _ else if h13 : _ then _ else _) = _
  by_cases h02 : v 0 ≠ 0 ∨ v 2 ≠ 0
  · rw [dif_pos h02, projMk_eq_iff]
    obtain ⟨c, hc⟩ := hprop ![-v 2, v 0]
      (fun h => h02.elim (fun h0 => h0 (congrFun h 1))
        (fun h2 => h2 (neg_eq_zero.mp (congrFun h 0))))
      (by dsimp; ring) (by dsimp; linear_combination -hQ)
    refine ⟨c, funext fun i => ?_⟩
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc]
    have hci : (c : ℂ) * s ⟨i.1 / 6, by omega⟩ =
        (![-v 2, v 0] : Fin 2 → ℂ) ⟨i.1 / 6, by omega⟩ := by
      simpa [Units.smul_def, smul_eq_mul] using congrFun hc ⟨i.1 / 6, by omega⟩
    rw [hci]
  · rw [dif_neg h02]
    have h13 : v 1 ≠ 0 ∨ v 3 ≠ 0 := by
      rcases hU with ((hv0 | hv1) | hv2) | hv3
      · exact absurd ((mem_affineOpen_projMk hv).mp hv0) (not_or.mp h02).1
      · exact Or.inl ((mem_affineOpen_projMk hv).mp hv1)
      · exact absurd ((mem_affineOpen_projMk hv).mp hv2) (not_or.mp h02).2
      · exact Or.inr ((mem_affineOpen_projMk hv).mp hv3)
    rw [dif_pos h13, projMk_eq_iff]
    obtain ⟨c, hc⟩ := hprop ![v 1, v 3]
      (fun h => h13.elim (fun h1 => h1 (congrFun h 0)) (fun h3 => h3 (congrFun h 1)))
      (by dsimp; linear_combination hQ) (by dsimp; ring)
    refine ⟨c, funext fun i => ?_⟩
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc]
    have hci : (c : ℂ) * s ⟨i.1 / 6, by omega⟩ = (![v 1, v 3] : Fin 2 → ℂ) ⟨i.1 / 6, by omega⟩ := by
      simpa [Units.smul_def, smul_eq_mul] using congrFun hc ⟨i.1 / 6, by omega⟩
    rw [hci]

lemma gResFun_mem_Ytilde1 {p : ComplexProj 5} (hp : p ∈ Y4 ∩ U_reg) :
    gResFun p ∈ Ytilde1 := by
  obtain ⟨v, hv, rfl⟩ := exists_projMk p
  obtain ⟨hQ, hv5⟩ := (mem_Y4_projMk hv).mp hp.1
  rcases hp.2 with ((hv0 | hv1) | hv2) | hv3
  · have h0 : v 0 ≠ 0 := (mem_affineOpen_projMk hv).mp hv0
    rw [gResFun_eq_of_s hv hp.1 ![-v 2, v 0] (fun h => h0 (congrFun h 1))
      (by dsimp; ring) (by dsimp; linear_combination -hQ) hp.2, mem_Ytilde1_projMk]
    refine ⟨by simp [segIdx, hv5], by simp [segIdx, hv5], by simp [segIdx]; ring,
      by simp [segIdx]; linear_combination -hQ, fun j k => ?_⟩
    have hd1 : ∀ r : Fin 6, (6 * 1 + r.1) / 6 = 1 := fun r => by omega
    have hm1 : ∀ r : Fin 6, (6 * 1 + r.1) % 6 = r.1 := fun r => by omega
    simp [segIdx, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, hd1, hm1]; ring
  · have h1 : v 1 ≠ 0 := (mem_affineOpen_projMk hv).mp hv1
    rw [gResFun_eq_of_s hv hp.1 ![v 1, v 3] (fun h => h1 (congrFun h 0))
      (by dsimp; linear_combination hQ) (by dsimp; ring) hp.2, mem_Ytilde1_projMk]
    refine ⟨by simp [segIdx, hv5], by simp [segIdx, hv5], by simp [segIdx]; linear_combination hQ,
      by simp [segIdx]; ring, fun j k => ?_⟩
    have hd1 : ∀ r : Fin 6, (6 * 1 + r.1) / 6 = 1 := fun r => by omega
    have hm1 : ∀ r : Fin 6, (6 * 1 + r.1) % 6 = r.1 := fun r => by omega
    simp [segIdx, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, hd1, hm1]; ring
  · have h2 : v 2 ≠ 0 := (mem_affineOpen_projMk hv).mp hv2
    rw [gResFun_eq_of_s hv hp.1 ![-v 2, v 0] (fun h => h2 (neg_eq_zero.mp (congrFun h 0)))
      (by dsimp; ring) (by dsimp; linear_combination -hQ) hp.2, mem_Ytilde1_projMk]
    refine ⟨by simp [segIdx, hv5], by simp [segIdx, hv5], by simp [segIdx]; ring,
      by simp [segIdx]; linear_combination -hQ, fun j k => ?_⟩
    have hd1 : ∀ r : Fin 6, (6 * 1 + r.1) / 6 = 1 := fun r => by omega
    have hm1 : ∀ r : Fin 6, (6 * 1 + r.1) % 6 = r.1 := fun r => by omega
    simp [segIdx, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, hd1, hm1]; ring
  · have h3 : v 3 ≠ 0 := (mem_affineOpen_projMk hv).mp hv3
    rw [gResFun_eq_of_s hv hp.1 ![v 1, v 3] (fun h => h3 (congrFun h 1))
      (by dsimp; linear_combination hQ) (by dsimp; ring) hp.2, mem_Ytilde1_projMk]
    refine ⟨by simp [segIdx, hv5], by simp [segIdx, hv5], by simp [segIdx]; linear_combination hQ,
      by simp [segIdx]; ring, fun j k => ?_⟩
    have hd1 : ∀ r : Fin 6, (6 * 1 + r.1) / 6 = 1 := fun r => by omega
    have hm1 : ∀ r : Fin 6, (6 * 1 + r.1) % 6 = r.1 := fun r => by omega
    simp [segIdx, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, hd1, hm1]; ring

noncomputable def gRes : ↥(Y4 ∩ U_reg) → ↥Ytilde1 := fun y => ⟨gResFun y.1, gResFun_mem_Ytilde1 y.2⟩

lemma continuous_of_isHolomorphicProjMap {M N : ℕ}
    {A : Set (ComplexProj M)} {B : Set (ComplexProj N)}
    {f : A → B} (hf : IsHolomorphicProjMap M N A B f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨jM, jN, w₀, U, g, hw₀, hUopen, hw₀U, hgdiff, hagree⟩ := hf y
  have hy_aff : y.1 ∈ affineOpen M jM := by
    rw [← hw₀]; exact (mem_affineOpen_projMk _).mpr (by
      change jM.insertNth (α := fun _ => ℂ) (1 : ℂ) w₀ jM ≠ 0
      rw [Fin.insertNth_apply_same]; exact one_ne_zero)
  let W : Set A := {x : A | ∃ hx : x.1 ∈ affineOpen M jM, affineHomeo M jM ⟨x.1, hx⟩ ∈ U}
  have hWopen : IsOpen W := by
    have hpre : IsOpen ((Subtype.val : A → ComplexProj M) ⁻¹' affineOpen M jM) :=
      (isOpen_affineOpen M jM).preimage continuous_subtype_val
    have heq : W = Subtype.val ⁻¹' (Subtype.val '' ((affineHomeo M jM) ⁻¹' U)) := by
      ext x
      simp only [W, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hx, hU⟩; exact ⟨⟨x.1, hx⟩, hU, rfl⟩
      · rintro ⟨⟨p, hp⟩, hU, rfl⟩; exact ⟨hp, hU⟩
    rw [heq]
    have hopenU : IsOpen ((Subtype.val : ↥(affineOpen M jM) → ComplexProj M) ''
        ((affineHomeo M jM) ⁻¹' U)) :=
      (isOpen_affineOpen M jM).isOpenMap_subtype_val _
        (hUopen.preimage (affineHomeo M jM).continuous)
    exact hopenU.preimage continuous_subtype_val
  have hyW : y ∈ W := by
    refine ⟨hy_aff, ?_⟩
    have : affineHomeo M jM ⟨y.1, hy_aff⟩ = w₀ := by
      have h := (affineHomeo M jM).apply_symm_apply w₀
      convert h using 2; apply Subtype.ext; exact hw₀.symm
    rwa [this]

  rw [Topology.IsInducing.subtypeVal.continuousAt_iff,
    ← (hWopen.isOpenEmbedding_subtypeVal).continuousAt_iff (x := ⟨y, hyW⟩)]
  have hcont_on : ContinuousOn (fun p : ↥(affineOpen M jM) =>
      affineEmbed N jN (g (affineHomeo M jM p))) ((affineHomeo M jM) ⁻¹' U) :=
    (continuous_affineEmbed N jN).comp_continuousOn
      (hgdiff.continuousOn.comp (affineHomeo M jM).continuous.continuousOn
        (Set.mapsTo_preimage _ _))
  let hmap : ↥W → ↥(affineOpen M jM) := fun x => ⟨x.1.1, x.2.1⟩
  have hhmap_cont : Continuous hmap :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hcont_W : ContinuousAt
      ((fun p : ↥(affineOpen M jM) => affineEmbed N jN (g (affineHomeo M jM p))) ∘ hmap)
      ⟨y, hyW⟩ :=
    (hcont_on.continuousAt
      ((hUopen.preimage (affineHomeo M jM).continuous).mem_nhds hyW.2)).comp
      hhmap_cont.continuousAt
  refine hcont_W.congr (Filter.Eventually.of_forall fun x => ?_)
  have hx_eq : affineEmbed M jM (affineHomeo M jM (hmap x)) = x.1.1 :=
    affineEmbed_affineHomeo jM x.2.1
  have hx_mem : affineEmbed M jM (affineHomeo M jM (hmap x)) ∈ A := by rw [hx_eq]; exact x.1.2
  have h := hagree (affineHomeo M jM (hmap x)) x.2.2 hx_mem
  have hsub : (⟨affineEmbed M jM (affineHomeo M jM (hmap x)), hx_mem⟩ : A) = x.1 :=
    Subtype.ext hx_eq
  rw [hsub] at h
  exact h

lemma isHolomorphicProjMap_fRes : IsHolomorphicProjMap 11 5 Ytilde1 Y4 fRes := by
  intro y
  obtain ⟨z, hz_eq⟩ := Quotient.exists_rep y.1
  have hex : ∃ (a : Fin 2) (j : Fin 6), z.1 (segIdx a j) ≠ 0 := by
    by_contra hall; push Not at hall
    exact z.2 (funext fun i => by
      have hi : i = segIdx ⟨i.1 / 6, by omega⟩ ⟨i.1 % 6, by omega⟩ := by
        ext; simp [segIdx]; omega
      rw [hi]; exact hall _ _)
  obtain ⟨a, j, hne⟩ := hex
  have hy_aff : y.1 ∈ affineOpen 11 (segIdx a j) := by
    rw [← hz_eq]; exact (mem_affineOpen_projMk z.2).mpr hne
  let g : (Fin 11 → ℂ) → (Fin 5 → ℂ) := fun w k =>
    (segIdx a j).insertNth (α := fun _ => ℂ) (1 : ℂ) w (segIdx a (j.succAbove k))
  have hg_diff : Differentiable ℂ g := by
    refine differentiable_pi.mpr fun k => ?_
    have hneq : segIdx a (j.succAbove k) ≠ segIdx a j := by
      intro hc
      have hval : (segIdx a (j.succAbove k)).1 = (segIdx a j).1 := congrArg Fin.val hc
      simp only [segIdx] at hval
      have hk : j.succAbove k = j := Fin.ext (by omega)
      exact Fin.succAbove_ne j k hk
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hneq
    have heq : (fun w : Fin 11 → ℂ => g w k) = fun w => w m := by
      funext w; dsimp only [g]; rw [← hm, Fin.insertNth_apply_succAbove]
    rw [heq]
    exact differentiable_apply m
  refine ⟨segIdx a j, j, affineHomeo 11 (segIdx a j) ⟨y.1, hy_aff⟩, Set.univ, g,
    affineEmbed_affineHomeo (segIdx a j) hy_aff, isOpen_univ, trivial,
    hg_diff.differentiableOn, fun w _ hw => ?_⟩
  change affineEmbed 5 j (g w) = fResFun (affineEmbed 11 (segIdx a j) w)
  have hrow : (fun r : Fin 6 =>
      (segIdx a j).insertNth (α := fun _ => ℂ) (1 : ℂ) w (segIdx a r)) ≠ 0 := fun hc => by
    have := congrFun hc j
    rw [Fin.insertNth_apply_same] at this
    exact one_ne_zero this
  rw [affineEmbed_eq_projMk, affineEmbed_eq_projMk, fResFun_eq_row _ hw a hrow]
  congr 1
  funext r
  refine Fin.succAboveCases j ?_ (fun k => ?_) r
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]

lemma isHolomorphicProjMap_gRes : IsHolomorphicProjMap 5 11 (Y4 ∩ U_reg) Ytilde1 gRes := by
  intro y

  have hchart : ∀ (j5 : Fin 6) (hy5 : y.1 ∈ affineOpen 5 j5) (a : Fin 2)
      (s : (Fin 5 → ℂ) → (Fin 2 → ℂ)),
      Differentiable ℂ s →
      (∀ w, s w a = 1) →
      (∀ w, affineEmbed 5 j5 w ∈ Y4 →
        let v := j5.insertNth (α := fun _ => ℂ) (1 : ℂ) w
        s w 0 * v 0 + s w 1 * v 2 = 0 ∧ s w 0 * v 3 - s w 1 * v 1 = 0) →
      ∃ (jM : Fin 6) (jN : Fin 12) (w₀ : Fin 5 → ℂ) (U : Set (Fin 5 → ℂ))
        (g : (Fin 5 → ℂ) → (Fin 11 → ℂ)),
        affineEmbed 5 jM w₀ = y.1 ∧ IsOpen U ∧ w₀ ∈ U ∧ DifferentiableOn ℂ g U ∧
        ∀ w ∈ U, ∀ hw : affineEmbed 5 jM w ∈ Y4 ∩ U_reg,
          affineEmbed 11 jN (g w) = (gRes ⟨affineEmbed 5 jM w, hw⟩).1 := by
    intro j5 hy5 a s hs_diff hsa hlin
    let j11 := segIdx a j5
    let g : (Fin 5 → ℂ) → (Fin 11 → ℂ) := fun w k =>
      let idx := j11.succAbove k
      s w ⟨idx.1 / 6, by omega⟩ *
        j5.insertNth (α := fun _ => ℂ) (1 : ℂ) w ⟨idx.1 % 6, by omega⟩
    have hg_diff : Differentiable ℂ g := by
      refine differentiable_pi.mpr fun k => ?_
      refine ((differentiable_apply _).comp hs_diff).mul ?_
      refine Fin.succAboveCases j5 ?_ (fun m => ?_) ⟨(j11.succAbove k).1 % 6, by omega⟩
      · simp only [Fin.insertNth_apply_same]; exact differentiable_const 1
      · simp only [Fin.insertNth_apply_succAbove]; exact differentiable_apply m
    refine ⟨j5, j11, affineHomeo 5 j5 ⟨y.1, hy5⟩, Set.univ, g,
      affineEmbed_affineHomeo j5 hy5, isOpen_univ, trivial, hg_diff.differentiableOn,
      fun w _ hw => ?_⟩
    change affineEmbed 11 j11 (g w) = gResFun (affineEmbed 5 j5 w)
    have hsw_ne : s w ≠ 0 := fun hc => one_ne_zero ((hsa w).symm.trans (congrFun hc a))
    obtain ⟨hl1, hl2⟩ := hlin w hw.1
    rw [affineEmbed_eq_projMk, affineEmbed_eq_projMk,
      gResFun_eq_of_s _ hw.1 (s w) hsw_ne hl1 hl2 hw.2]
    congr 1
    funext i
    refine Fin.succAboveCases j11 ?_ (fun k => ?_) i
    · rw [Fin.insertNth_apply_same]
      have hd : (6 * a.1 + j5.1) / 6 = a.1 := by omega
      have hm : (6 * a.1 + j5.1) % 6 = j5.1 := by omega
      have h1 : (⟨j11.1 / 6, by omega⟩ : Fin 2) = a := Fin.ext hd
      have h2 : (⟨j11.1 % 6, by omega⟩ : Fin 6) = j5 := Fin.ext hm
      rw [h1, h2, hsa w, Fin.insertNth_apply_same, one_mul]
    · rw [Fin.insertNth_apply_succAbove]
  rcases y.2.2 with ((h0 | h1) | h2) | h3
  · refine hchart 0 h0 1 (fun w => ![-w 1, 1])
      (differentiable_pi.mpr fun a => by
        fin_cases a
        · exact (differentiable_apply 1).neg
        · exact differentiable_const 1)
      (fun _ => rfl) (fun w hw => ?_)
    have hQ := ((mem_Y4_affineEmbed 0 w).mp hw).1
    dsimp only at hQ ⊢
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 0 0 1 (by decide), insertNth_eq_succAbove 0 1 2 (by decide),
      insertNth_eq_succAbove 0 2 3 (by decide)] at hQ ⊢
    exact ⟨by change (-w 1) * 1 + 1 * w 1 = 0; ring,
           by change (-w 1) * w 2 - 1 * w 0 = 0; linear_combination -hQ⟩
  · refine hchart 1 h1 0 (fun w => ![1, w 2])
      (differentiable_pi.mpr fun a => by
        fin_cases a
        · exact differentiable_const 1
        · exact differentiable_apply 2)
      (fun _ => rfl) (fun w hw => ?_)
    have hQ := ((mem_Y4_affineEmbed 1 w).mp hw).1
    dsimp only at hQ ⊢
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 1 0 0 (by decide), insertNth_eq_succAbove 1 1 2 (by decide),
      insertNth_eq_succAbove 1 2 3 (by decide)] at hQ ⊢
    exact ⟨by change 1 * w 0 + w 2 * w 1 = 0; linear_combination hQ,
           by change 1 * w 2 - w 2 * 1 = 0; ring⟩
  · refine hchart 2 h2 0 (fun w => ![1, -w 0])
      (differentiable_pi.mpr fun a => by
        fin_cases a
        · exact differentiable_const 1
        · exact (differentiable_apply 0).neg)
      (fun _ => rfl) (fun w hw => ?_)
    have hQ := ((mem_Y4_affineEmbed 2 w).mp hw).1
    dsimp only at hQ ⊢
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 2 0 0 (by decide), insertNth_eq_succAbove 2 1 1 (by decide),
      insertNth_eq_succAbove 2 2 3 (by decide)] at hQ ⊢
    exact ⟨by change 1 * w 0 + (-w 0) * 1 = 0; ring,
           by change 1 * w 2 - (-w 0) * w 1 = 0; linear_combination hQ⟩
  · refine hchart 3 h3 1 (fun w => ![w 1, 1])
      (differentiable_pi.mpr fun a => by
        fin_cases a
        · exact differentiable_apply 1
        · exact differentiable_const 1)
      (fun _ => rfl) (fun w hw => ?_)
    have hQ := ((mem_Y4_affineEmbed 3 w).mp hw).1
    dsimp only at hQ ⊢
    rw [Fin.insertNth_apply_same,
      insertNth_eq_succAbove 3 0 0 (by decide), insertNth_eq_succAbove 3 1 1 (by decide),
      insertNth_eq_succAbove 3 2 2 (by decide)] at hQ ⊢
    exact ⟨by change w 1 * w 0 + 1 * w 2 = 0; linear_combination hQ,
           by change w 1 * 1 - 1 * w 1 = 0; ring⟩

lemma isDesingularization_fRes : IsDesingularization 5 4 11 Y4 Ytilde1 fRes := by
  have hf_hol := isHolomorphicProjMap_fRes
  have hg_hol := isHolomorphicProjMap_gRes
  have hf_cont : Continuous fRes := continuous_of_isHolomorphicProjMap hf_hol
  have hg_cont : Continuous gRes := continuous_of_isHolomorphicProjMap hg_hol
  have hfg : ∀ y : ↥(Y4 ∩ U_reg), (fRes (gRes y)).1 = y.1 := by
    intro y
    obtain ⟨v, hv, hv_eq⟩ := exists_projMk y.1
    change fResFun (gResFun y.1) = y.1
    rw [← hv_eq]
    have hyY : projMk 5 v hv ∈ Y4 := hv_eq.symm ▸ y.2.1
    have hyU : projMk 5 v hv ∈ U_reg := hv_eq.symm ▸ y.2.2
    obtain ⟨hQ, _⟩ := (mem_Y4_projMk hv).mp hyY

    have hs_ex : ∃ s : Fin 2 → ℂ, s ≠ 0 ∧ s 0 * v 0 + s 1 * v 2 = 0 ∧
        s 0 * v 3 - s 1 * v 1 = 0 := by
      rcases hyU with ((h0 | h1) | h2) | h3
      · exact ⟨![-v 2, v 0], fun h => (mem_affineOpen_projMk hv).mp h0 (congrFun h 1),
          by dsimp; ring, by dsimp; linear_combination -hQ⟩
      · exact ⟨![v 1, v 3], fun h => (mem_affineOpen_projMk hv).mp h1 (congrFun h 0),
          by dsimp; linear_combination hQ, by dsimp; ring⟩
      · exact ⟨![-v 2, v 0],
          fun h => (mem_affineOpen_projMk hv).mp h2 (neg_eq_zero.mp (congrFun h 0)),
          by dsimp; ring, by dsimp; linear_combination -hQ⟩
      · exact ⟨![v 1, v 3], fun h => (mem_affineOpen_projMk hv).mp h3 (congrFun h 1),
          by dsimp; linear_combination hQ, by dsimp; ring⟩
    obtain ⟨s, hs, h1, h2⟩ := hs_ex
    have hg_eq := gResFun_eq_of_s hv hyY s hs h1 h2 hyU
    have hg_mem : gResFun (projMk 5 v hv) ∈ Ytilde1 := gResFun_mem_Ytilde1 ⟨hyY, hyU⟩
    rw [hg_eq] at hg_mem ⊢
    have hex_a : ∃ a : Fin 2, s a ≠ 0 := by
      by_contra hall; push Not at hall; exact hs (funext hall)
    obtain ⟨a, hsa⟩ := hex_a
    have hrow_eq : (fun j : Fin 6 =>
        s ⟨(segIdx a j).1 / 6, by omega⟩ * v ⟨(segIdx a j).1 % 6, by omega⟩) =
        (Units.mk0 (s a) hsa) • v := by
      funext j
      have hd : (6 * a.1 + j.1) / 6 = a.1 := by omega
      have hm : (6 * a.1 + j.1) % 6 = j.1 := by omega
      have h1' : (⟨(segIdx a j).1 / 6, by omega⟩ : Fin 2) = a := Fin.ext hd
      have h2' : (⟨(segIdx a j).1 % 6, by omega⟩ : Fin 6) = j := Fin.ext hm
      rw [h1', h2']; rfl
    have hrow_ne : (fun j : Fin 6 =>
        s ⟨(segIdx a j).1 / 6, by omega⟩ * v ⟨(segIdx a j).1 % 6, by omega⟩) ≠ 0 := by
      rw [hrow_eq]; exact smul_ne_zero hsa hv
    rw [fResFun_eq_row _ hg_mem a hrow_ne, projMk_eq_iff]
    exact ⟨Units.mk0 (s a) hsa, hrow_eq.symm⟩
  have hgf : ∀ (x : ↥Ytilde1) (hx : (fRes x).1 ∈ U_reg), gRes ⟨(fRes x).1, (fRes x).2, hx⟩ = x := by
    intro x hx
    apply Subtype.ext
    obtain ⟨z, hz, hz_eq⟩ := exists_projMk x.1
    change gResFun (fResFun x.1) = x.1
    rw [← hz_eq]
    have hxY : projMk 11 z hz ∈ Ytilde1 := hz_eq.symm ▸ x.2
    obtain ⟨s, v, hs, hv, hv5, hlin1, hlin2, hfac⟩ := Ytilde1_factor hz hxY
    have hex_a : ∃ a : Fin 2, s a ≠ 0 := by
      by_contra hall; push Not at hall; exact hs (funext hall)
    obtain ⟨a, hsa⟩ := hex_a
    have hrow_eq : (fun j : Fin 6 => z (segIdx a j)) = (Units.mk0 (s a) hsa) • v := by
      funext j; exact hfac a j
    have hrow_ne : (fun j : Fin 6 => z (segIdx a j)) ≠ 0 := by
      rw [hrow_eq]; exact smul_ne_zero hsa hv
    have hf_eq : fResFun (projMk 11 z hz) = projMk 5 v hv := by
      rw [fResFun_eq_row hz hxY a hrow_ne, projMk_eq_iff]
      exact ⟨Units.mk0 (s a) hsa, hrow_eq.symm⟩
    have hvY : projMk 5 v hv ∈ Y4 := by rw [← hf_eq]; exact fResFun_mem_Y4 hxY
    have hvU : projMk 5 v hv ∈ U_reg := by rw [← hf_eq, hz_eq]; exact hx
    rw [hf_eq, gResFun_eq_of_s hv hvY s hs hlin1 hlin2 hvU]
    congr 1
    funext i
    have hi : i = segIdx ⟨i.1 / 6, by omega⟩ ⟨i.1 % 6, by omega⟩ := by
      ext; simp [segIdx]; omega
    conv_rhs => rw [hi]
    exact (hfac _ _).symm
  have hf_surj : Function.Surjective fRes := by
    intro y
    by_cases hyU : y.1 ∈ U_reg
    · exact ⟨gRes ⟨y.1, y.2, hyU⟩, Subtype.ext (hfg ⟨y.1, y.2, hyU⟩)⟩
    · -- Only point outside U_reg on Y4 is [0:0:0:0:1:0], hit by s=(1,0), x=(0,0,0,0,1,0)
      obtain ⟨v, hv, hv_eq⟩ := exists_projMk y.1
      have hyY : projMk 5 v hv ∈ Y4 := hv_eq.symm ▸ y.2
      have hnotU : projMk 5 v hv ∉ U_reg := hv_eq.symm ▸ hyU
      have hv0 : v 0 = 0 := not_ne_iff.mp fun h =>
        hnotU (Or.inl (Or.inl (Or.inl ((mem_affineOpen_projMk hv).mpr h))))
      have hv1 : v 1 = 0 := not_ne_iff.mp fun h =>
        hnotU (Or.inl (Or.inl (Or.inr ((mem_affineOpen_projMk hv).mpr h))))
      have hv2 : v 2 = 0 := not_ne_iff.mp fun h =>
        hnotU (Or.inl (Or.inr ((mem_affineOpen_projMk hv).mpr h)))
      have hv3 : v 3 = 0 := not_ne_iff.mp fun h => hnotU (Or.inr ((mem_affineOpen_projMk hv).mpr h))
      have hv5 : v 5 = 0 := ((mem_Y4_projMk hv).mp hyY).2
      have hv4 : v 4 ≠ 0 := fun h4 => hv (funext fun i => by
        fin_cases i
        · exact hv0
        · exact hv1
        · exact hv2
        · exact hv3
        · exact h4
        · exact hv5)
      let z0 : Fin 12 → ℂ := fun i => if i = segIdx 0 4 then 1 else 0
      have hz0_ne : z0 ≠ 0 :=
        fun hc => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [z0] using congrFun hc (segIdx 0 4))
      have hz0_mem : projMk 11 z0 hz0_ne ∈ Ytilde1 :=
        (mem_Ytilde1_projMk hz0_ne).mpr ⟨by simp [z0, segIdx], by simp [z0, segIdx],
          by simp [z0, segIdx], by simp [z0, segIdx], fun j k => by
            have hj : segIdx 1 j ≠ segIdx 0 4 := fun h => by
              have := congrArg Fin.val h; simp [segIdx] at this; omega
            have hk : segIdx 1 k ≠ segIdx 0 4 := fun h => by
              have := congrArg Fin.val h; simp [segIdx] at this; omega
            simp [z0, hj, hk]⟩
      refine ⟨⟨projMk 11 z0 hz0_ne, hz0_mem⟩, Subtype.ext ?_⟩
      change fResFun (projMk 11 z0 hz0_ne) = y.1
      rw [← hv_eq]
      have hrow : (fun j : Fin 6 => z0 (segIdx 0 j)) ≠ 0 := fun hc =>
        (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [z0] using congrFun hc 4)
      rw [fResFun_eq_row hz0_ne hz0_mem 0 hrow, projMk_eq_iff]
      refine ⟨Units.mk0 (v 4)⁻¹ (inv_ne_zero hv4), funext fun j => ?_⟩
      fin_cases j
      · simp [z0, segIdx, hv0]
      · simp [z0, segIdx, hv1]
      · simp [z0, segIdx, hv2]
      · simp [z0, segIdx, hv3]
      · simp [z0, segIdx, Units.smul_def, inv_mul_cancel₀ hv4]
      · simp [z0, segIdx, hv5]
  have hY_dense : Y4 ⊆ closure (Y4 ∩ U_reg) :=
    Y4_subset_closure_affine1.trans (closure_mono fun _ hx => ⟨hx.1, Or.inl (Or.inl (Or.inr hx.2))⟩)
  have hYt_dense : Ytilde1 ⊆
      closure {p : ComplexProj 11 | ∃ hp : p ∈ Ytilde1, (fRes ⟨p, hp⟩).1 ∈ U_reg} := by
    refine Ytilde1_subset_closure_affine1.trans (closure_mono ?_)
    rintro p ⟨hpY, hp1⟩
    refine ⟨hpY, ?_⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep p
    have hz1 : z.1 (segIdx 0 1) ≠ 0 := (mem_affineOpen_projMk z.2).mp hp1
    have hrow : (fun j : Fin 6 => z.1 (segIdx 0 j)) ≠ 0 := fun hc => hz1 (congrFun hc 1)
    change fResFun (projMk 11 z.1 z.2) ∈ U_reg
    rw [fResFun_eq_row z.2 hpY 0 hrow]
    exact Or.inl (Or.inl (Or.inr ((mem_affineOpen_projMk hrow).mpr hz1)))
  exact ⟨isProjectiveComplexManifold_Ytilde1, hf_cont, hf_surj, hf_hol,
    U_reg, gRes, isOpen_U_reg, Y4_inter_U_reg_subset_smoothLocus, hY_dense, hYt_dense,
    hg_cont, hg_hol, hfg, hgf⟩

lemma fin3_eq_zero {v : Fin 3 → ℂ} (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) : v = 0 :=
  funext fun i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

lemma continuous_vec2 {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f₀ f₁ : α → β} (h₀ : Continuous f₀) (h₁ : Continuous f₁) :
    Continuous (fun x => (![f₀ x, f₁ x] : Fin 2 → β)) :=
  continuous_pi fun i => by
    fin_cases i
    · exact h₀
    · exact h₁

lemma continuous_vec3 {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f₀ f₁ f₂ : α → β} (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun x => (![f₀ x, f₁ x, f₂ x] : Fin 3 → β)) :=
  continuous_pi fun i => by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

lemma continuous_vec6 {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f₀ f₁ f₂ f₃ f₄ f₅ : α → β} (h₀ : Continuous f₀) (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄) (h₅ : Continuous f₅) :
    Continuous (fun x => (![f₀ x, f₁ x, f₂ x, f₃ x, f₄ x, f₅ x] : Fin 6 → β)) :=
  continuous_pi fun i => by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅

lemma projMk_congr {N : ℕ} {v w : Fin (N + 1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (h : v = w) :
    projMk N v hv = projMk N w hw := by
  subst h; rfl

lemma continuousAt_of_open_restrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {W : Set X} (hW : IsOpen W) {x : X} (hx : x ∈ W)
    (hcont : Continuous (fun y : ↥W => f y.1)) : ContinuousAt f x :=
  (hW.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).mp hcont.continuousAt

def dualEval {M : Type*} [AddCommGroup M] [Module ℚ M] (m : M) : Module.Dual ℚ M →ₗ[ℚ] ℚ where
  toFun φ := φ m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma singHomMap_congr_eq {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {f g : Z₁ → Z₂} (hf : Continuous f) (hg : Continuous g) (k : ℕ) (h : ∀ x, f x = g x) :
    singHomMap f hf k = singHomMap g hg k := by
  have hfg : f = g := funext h
  subst hfg; rfl

lemma singHomMap_const_succ {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {f : Z₁ → Z₂} (hf : Continuous f) (b₀ : Z₂) (h : ∀ x, f x = b₀) (k : ℕ) :
    singHomMap f hf (k + 1) = 0 := by
  let g1 : Z₁ → PUnit.{1} := fun _ => PUnit.unit
  let g2 : PUnit.{1} → Z₂ := fun _ => b₀
  rw [singHomMap_congr_eq hf ((continuous_const : Continuous g2).comp
    (continuous_const : Continuous g1)) (k + 1) h,
    singHomMap_comp g2 continuous_const g1 continuous_const]
  have : Subsingleton (SingHom PUnit.{1} (k + 1)) := singHom_punit_succ k
  rw [linearMap_eq_zero_of_subsingleton_dom (singHomMap g2 continuous_const _), LinearMap.zero_comp]

lemma singHomMap_comp_apply {Z₁ Z₂ Z₃ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace Z₃] (g : Z₂ → Z₃) (hg : Continuous g) (f : Z₁ → Z₂) (hf : Continuous f)
    (k : ℕ) (x : SingHom Z₁ k) :
    singHomMap (g ∘ f) (hg.comp hf) k x = singHomMap g hg k (singHomMap f hf k x) := by
  rw [singHomMap_comp, LinearMap.comp_apply]

noncomputable def homotopyEquivProdCongr {A₁ A₂ B₁ B₂ : Type}
    [TopologicalSpace A₁] [TopologicalSpace A₂] [TopologicalSpace B₁] [TopologicalSpace B₂]
    (eA : ContinuousMap.HomotopyEquiv A₁ A₂) (eB : ContinuousMap.HomotopyEquiv B₁ B₂) :
    ContinuousMap.HomotopyEquiv (A₁ × B₁) (A₂ × B₂) where
  toFun := ⟨Prod.map eA.toFun eB.toFun, eA.toFun.continuous.prodMap eB.toFun.continuous⟩
  invFun := ⟨Prod.map eA.invFun eB.invFun, eA.invFun.continuous.prodMap eB.invFun.continuous⟩
  left_inv := by
    obtain ⟨HA⟩ := eA.left_inv; obtain ⟨HB⟩ := eB.left_inv
    refine ⟨{
      toFun := fun p => (HA (p.1, p.2.1), HB (p.1, p.2.2))
      continuous_toFun :=
        (HA.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (HB.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      map_zero_left := fun ⟨a, b⟩ => Prod.ext (HA.map_zero_left a) (HB.map_zero_left b)
      map_one_left := fun ⟨a, b⟩ => Prod.ext (HA.map_one_left a) (HB.map_one_left b)
    }⟩
  right_inv := by
    obtain ⟨HA⟩ := eA.right_inv; obtain ⟨HB⟩ := eB.right_inv
    refine ⟨{
      toFun := fun p => (HA (p.1, p.2.1), HB (p.1, p.2.2))
      continuous_toFun :=
        (HA.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (HB.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      map_zero_left := fun ⟨a, b⟩ => Prod.ext (HA.map_zero_left a) (HB.map_zero_left b)
      map_one_left := fun ⟨a, b⟩ => Prod.ext (HA.map_one_left a) (HB.map_one_left b)
    }⟩

noncomputable def projMkSub (N : ℕ) (S : Set (ComplexProj N))
    (v : {v : {v : Fin (N + 1) → ℂ // v ≠ 0} // projMk N v.1 v.2 ∈ S}) : ↥S :=
  ⟨projMk N v.1.1 v.1.2, v.2⟩

lemma continuous_projMkSub (N : ℕ) (S : Set (ComplexProj N)) : Continuous (projMkSub N S) :=
  ((continuous_projMk N).comp continuous_subtype_val).subtype_mk _

lemma isOpenMap_projMkSub (N : ℕ) (S : Set (ComplexProj N)) : IsOpenMap (projMkSub N S) := by
  intro U hU
  rw [isOpen_induced_iff] at hU ⊢
  obtain ⟨W, hW, rfl⟩ := hU
  refine ⟨(fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => projMk N v.1 v.2) '' W,
    isOpenMap_projMk N W hW, ?_⟩
  ext ⟨y, hyS⟩
  constructor
  · rintro ⟨v, hvW, hvy⟩; exact ⟨⟨v, by simpa [hvy] using hyS⟩, hvW, Subtype.ext hvy⟩
  · rintro ⟨⟨v, _⟩, hvW, hvy⟩; exact ⟨v, hvW, congrArg Subtype.val hvy⟩

lemma surjective_projMkSub (N : ℕ) (S : Set (ComplexProj N)) :
    Function.Surjective (projMkSub N S) := by
  rintro ⟨p, hp⟩; obtain ⟨v, hv, rfl⟩ := exists_projMk p; exact ⟨⟨⟨v, hv⟩, hp⟩, rfl⟩

lemma isQuotientMap_projMkSub (N : ℕ) (S : Set (ComplexProj N)) :
    Topology.IsQuotientMap (projMkSub N S) :=
  isQuotientMap_of_isOpenMap (continuous_projMkSub N S) (isOpenMap_projMkSub N S)
    (surjective_projMkSub N S)

lemma isQuotientMap_prod_projMkSub (T : Type*) [TopologicalSpace T] (N : ℕ)
    (S : Set (ComplexProj N)) :
    Topology.IsQuotientMap (Prod.map (id : T → T) (projMkSub N S)) :=
  isQuotientMap_of_isOpenMap (continuous_id.prodMap (continuous_projMkSub N S))
    (IsOpenMap.id.prodMap (isOpenMap_projMkSub N S))
    (Function.surjective_id.prodMap (surjective_projMkSub N S))

noncomputable def liftProjSub {N : ℕ} {S : Set (ComplexProj N)} {Z : Type*}
    (f : (v : Fin (N + 1) → ℂ) → (hv : v ≠ 0) → projMk N v hv ∈ S → Z)
    (_hf : ∀ v w hv hw hS hS' (c : ℂˣ), (∀ j, (c : ℂ) * w j = v j) → f v hv hS = f w hw hS')
    (x : ↥S) : Z :=
  f (exists_projMk x.1).choose (exists_projMk x.1).choose_spec.choose
    (by rw [(exists_projMk x.1).choose_spec.choose_spec]; exact x.2)

lemma liftProjSub_projMk {N : ℕ} {S : Set (ComplexProj N)} {Z : Type*}
    (f : (v : Fin (N + 1) → ℂ) → (hv : v ≠ 0) → projMk N v hv ∈ S → Z)
    (hf : ∀ v w hv hw hS hS' (c : ℂˣ), (∀ j, (c : ℂ) * w j = v j) → f v hv hS = f w hw hS')
    {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) (hS : projMk N v hv ∈ S) :
    liftProjSub f hf ⟨projMk N v hv, hS⟩ = f v hv hS := by
  dsimp only [liftProjSub]
  have heq := (exists_projMk (projMk N v hv)).choose_spec.choose_spec
  obtain ⟨c, hc⟩ := (projMk_eq_iff _ _).mp heq
  exact hf _ _ _ _ _ _ c (fun j => by simpa [Units.smul_def, smul_eq_mul] using congrFun hc j)

noncomputable def c1HomEquivS1 : ContinuousMap.HomotopyEquiv {z : ℂ // z ≠ 0} (Sphere 1) := by
  have hpos : ∀ z : {z : ℂ // z ≠ 0}, 0 < Complex.normSq z.1 :=
    fun z => Complex.normSq_pos.mpr z.2
  let toS1 : C({z : ℂ // z ≠ 0}, Sphere 1) :=
    ⟨fun z =>
      let r := Real.sqrt (Complex.normSq z.1)
      ⟨![z.1.re / r, z.1.im / r], by
        rw [Fin.sum_univ_two]
        have hr2 : r ^ 2 = Complex.normSq z.1 := Real.sq_sqrt (le_of_lt (hpos z))
        have hrne : r ^ 2 ≠ 0 := by rw [hr2]; exact ne_of_gt (hpos z)
        dsimp; simp only [div_pow]
        rw [← add_div, div_eq_one_iff_eq hrne, hr2, Complex.normSq_apply]; ring⟩,
     by
      have hr : Continuous (fun z : {z : ℂ // z ≠ 0} => Real.sqrt (Complex.normSq z.1)) :=
        Real.continuous_sqrt.comp (Complex.continuous_normSq.comp continuous_subtype_val)
      have hne : ∀ z : {z : ℂ // z ≠ 0}, Real.sqrt (Complex.normSq z.1) ≠ 0 :=
        fun z => ne_of_gt (Real.sqrt_pos.mpr (hpos z))
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      fin_cases i
      · dsimp; exact (Complex.continuous_re.comp continuous_subtype_val).div hr hne
      · dsimp; exact (Complex.continuous_im.comp continuous_subtype_val).div hr hne⟩
  let fromS1 : C(Sphere 1, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨(x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I, fun h => by
        have h0 : x.1 0 = 0 := by simpa using congrArg Complex.re h
        have h1 : x.1 1 = 0 := by simpa using congrArg Complex.im h
        have hx := x.2; rw [Fin.sum_univ_two, h0, h1] at hx; norm_num at hx⟩,
     Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_subtype_val)).add
        ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_subtype_val)).mul
          continuous_const)) _⟩
  have hright : toS1.comp fromS1 = ContinuousMap.id _ := by
    ext x i
    have hn : Complex.normSq ((fromS1 x).1) = 1 := by
      have hx := x.2; rw [Fin.sum_univ_two] at hx
      simp [fromS1, Complex.normSq_apply, sq] at hx ⊢; linarith
    change (toS1 (fromS1 x)).1 i = x.1 i
    dsimp only [toS1, ContinuousMap.coe_mk]
    rw [hn, Real.sqrt_one]; fin_cases i <;> simp [fromS1]
  have hsc_pos : ∀ p : unitInterval × {z : ℂ // z ≠ 0},
      0 < (1 - p.1.1) / Real.sqrt (Complex.normSq p.2.1) + p.1.1 := fun p => by
    have hr := Real.sqrt_pos.mpr (hpos p.2)
    by_cases ht : p.1.1 = 0
    · simp [ht, hr]
    · have ht0 : 0 < p.1.1 := lt_of_le_of_ne p.1.2.1 (Ne.symm ht)
      have hdiv : 0 ≤ (1 - p.1.1) / Real.sqrt (Complex.normSq p.2.1) :=
        div_nonneg (by linarith [p.1.2.2]) (le_of_lt hr)
      linarith
  exact {
    toFun := toS1, invFun := fromS1
    left_inv := ⟨{
      toFun := fun p =>
        let sc : ℝ := (1 - p.1.1) / Real.sqrt (Complex.normSq p.2.1) + p.1.1
        ⟨(sc : ℂ) * p.2.1, mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hsc_pos p))) p.2.2⟩
      continuous_toFun := by
        have hr : Continuous (fun p : unitInterval × {z : ℂ // z ≠ 0} =>
            Real.sqrt (Complex.normSq p.2.1)) :=
          Real.continuous_sqrt.comp
            (Complex.continuous_normSq.comp (continuous_subtype_val.comp continuous_snd))
        have hsc : Continuous (fun p : unitInterval × {z : ℂ // z ≠ 0} =>
            (1 - p.1.1) / Real.sqrt (Complex.normSq p.2.1) + p.1.1) :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div hr
            (fun p => ne_of_gt (Real.sqrt_pos.mpr (hpos p.2)))).add
            (continuous_subtype_val.comp continuous_fst)
        exact Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp hsc).mul (continuous_subtype_val.comp continuous_snd)) _
      map_zero_left := fun z => by
        apply Subtype.ext; apply Complex.ext <;> simp [fromS1, toS1, div_eq_inv_mul]
      map_one_left := fun z => by apply Subtype.ext; simp
    }⟩
    right_inv := by rw [hright]
  }

noncomputable def homeoQ4DiffY4 : ↥(Q4 \ Y4) ≃ₜ (Fin 4 → ℂ) := by
  have hmem5 : ∀ x : ↥(Q4 \ Y4), x.1 ∈ affineOpen 5 5 :=
    fun x => ((Set.ext_iff.mp Q4_diff_Y4_eq x.1).mp x.2).2
  let toFun : ↥(Q4 \ Y4) → (Fin 4 → ℂ) := fun x i =>
    affineHomeo 5 5 ⟨x.1, hmem5 x⟩ i.castSucc
  let invFun : (Fin 4 → ℂ) → ↥(Q4 \ Y4) := fun u =>
    let v : Fin 5 → ℂ := ![u 0, u 1, u 2, u 3, -(u 0 * u 1 + u 2 * u 3)]
    ⟨affineEmbed 5 5 v, by
      rw [Q4_diff_Y4_eq]
      refine ⟨(mem_Q4_affineEmbed 5 v).mpr ?_, ?_⟩
      · have h0 := insertNth_eq_succAbove (N := 5) 5 0 0 (by decide) v
        have h1 := insertNth_eq_succAbove (N := 5) 5 1 1 (by decide) v
        have h2 := insertNth_eq_succAbove (N := 5) 5 2 2 (by decide) v
        have h3 := insertNth_eq_succAbove (N := 5) 5 3 3 (by decide) v
        have h4 := insertNth_eq_succAbove (N := 5) 5 4 4 (by decide) v
        have h5 : (5 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) v 5 = 1 :=
          Fin.insertNth_apply_same _ _ _
        dsimp only; rw [h0, h1, h2, h3, h4, h5]; dsimp [v]; ring
      · rw [affineEmbed_eq_projMk, mem_affineOpen_projMk]
        change (5 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) v 5 ≠ 0
        rw [Fin.insertNth_apply_same]; exact one_ne_zero⟩
  have hleft : ∀ x, invFun (toFun x) = x := fun x => by
    apply Subtype.ext
    have hx5 := hmem5 x
    let w := affineHomeo 5 5 ⟨x.1, hx5⟩
    have hQ := (mem_Q4_affineEmbed 5 w).mp (by rw [affineEmbed_affineHomeo 5 hx5]; exact x.2.1)
    have h0 := insertNth_eq_succAbove (N := 5) 5 0 0 (by decide) w
    have h1 := insertNth_eq_succAbove (N := 5) 5 1 1 (by decide) w
    have h2 := insertNth_eq_succAbove (N := 5) 5 2 2 (by decide) w
    have h3 := insertNth_eq_succAbove (N := 5) 5 3 3 (by decide) w
    have h4 := insertNth_eq_succAbove (N := 5) 5 4 4 (by decide) w
    have h5 : (5 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w 5 = 1 :=
      Fin.insertNth_apply_same _ _ _
    dsimp only at hQ; rw [h0, h1, h2, h3, h4, h5, mul_one] at hQ
    change affineEmbed 5 5 _ = x.1
    rw [← affineEmbed_affineHomeo 5 hx5]
    congr 1; funext i; fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · change -(w 0 * w 1 + w 2 * w 3) = w 4; linear_combination -hQ
  have hright : ∀ u, toFun (invFun u) = u := fun u => by
    funext i
    have hval : affineHomeo 5 5 ⟨(invFun u).1, hmem5 (invFun u)⟩ =
        ![u 0, u 1, u 2, u 3, -(u 0 * u 1 + u 2 * u 3)] :=
      (affineHomeo 5 5).apply_symm_apply _
    change affineHomeo 5 5 ⟨(invFun u).1, hmem5 (invFun u)⟩ i.castSucc = u i
    rw [hval]; fin_cases i <;> rfl
  have hcont_to : Continuous toFun :=
    continuous_pi fun i : Fin 4 =>
      (continuous_apply i.castSucc).comp
        ((affineHomeo 5 5).continuous.comp (continuous_subtype_val.subtype_mk _))
  have hcont_inv : Continuous invFun := by
    have hvec : Continuous (fun u : Fin 4 → ℂ =>
        ![u 0, u 1, u 2, u 3, -(u 0 * u 1 + u 2 * u 3)]) :=
      continuous_pi fun i => by
        fin_cases i
        · dsimp; exact continuous_apply 0
        · dsimp; exact continuous_apply 1
        · dsimp; exact continuous_apply 2
        · dsimp; exact continuous_apply 3
        · dsimp
          exact (((continuous_apply 0).mul (continuous_apply 1)).add
            ((continuous_apply 2).mul (continuous_apply 3))).neg
    exact (continuous_subtype_val.comp ((affineHomeo 5 5).symm.continuous.comp hvec)).subtype_mk _
  exact {
    toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
    continuous_toFun := hcont_to, continuous_invFun := hcont_inv
  }

lemma subsingleton_singHom_Q4_diff_Y4 : Subsingleton (SingHom ↥(Q4 \ Y4) 4) := by
  have : ContractibleSpace ↥(Q4 \ Y4) := homeoQ4DiffY4.contractibleSpace
  exact singHom_contractible_succ 3

abbrev U_Y : Set ↥Y4 := {x | x.1 ∈ U_reg}
abbrev V_Y : Set ↥Y4 := {x | x.1 ∈ affineOpen 5 4}

lemma isOpen_U_Y : IsOpen U_Y := isOpen_U_reg.preimage continuous_subtype_val
lemma isOpen_V_Y : IsOpen V_Y := (isOpen_affineOpen 5 4).preimage continuous_subtype_val

lemma U_Y_union_V_Y : U_Y ∪ V_Y = Set.univ := by
  ext ⟨p, hp⟩
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  change p ∈ U_reg ∨ p ∈ affineOpen 5 4
  obtain ⟨v, hv, rfl⟩ := exists_projMk p
  have hv5 : v 5 = 0 := ((mem_Y4_projMk hv).mp hp).2
  by_contra h; push Not at h
  obtain ⟨hU, hV⟩ := h
  simp only [U_reg, Set.mem_union, mem_affineOpen_projMk, not_or, not_not] at hU hV
  exact hv (funext fun i => by
    fin_cases i
    · exact hU.1.1.1
    · exact hU.1.1.2
    · exact hU.1.2
    · exact hU.2
    · exact hV
    · exact hv5)

noncomputable def homeoVY :
    ↥V_Y ≃ₜ {w : Fin 4 → ℂ // w 0 * w 1 + w 2 * w 3 = 0} := by
  let toFun : ↥V_Y → {w : Fin 4 → ℂ // w 0 * w 1 + w 2 * w 3 = 0} := fun x =>
    let w := affineHomeo 5 4 ⟨x.1.1, x.2⟩
    ⟨fun i : Fin 4 => w i.castSucc, by
      have hY := ((mem_Y4_affineEmbed 4 w).mp
        (by rw [affineEmbed_affineHomeo 4 x.2]; exact x.1.2)).1
      have h0 := insertNth_eq_succAbove (N := 5) 4 0 0 (by decide) w
      have h1 := insertNth_eq_succAbove (N := 5) 4 1 1 (by decide) w
      have h2 := insertNth_eq_succAbove (N := 5) 4 2 2 (by decide) w
      have h3 := insertNth_eq_succAbove (N := 5) 4 3 3 (by decide) w
      rw [h0, h1, h2, h3] at hY; exact hY⟩
  let invFun : {w : Fin 4 → ℂ // w 0 * w 1 + w 2 * w 3 = 0} → ↥V_Y := fun w =>
    let v : Fin 5 → ℂ := ![w.1 0, w.1 1, w.1 2, w.1 3, 0]
    ⟨⟨affineEmbed 5 4 v,
      (mem_Y4_affineEmbed 4 v).mpr ⟨by
        have h0 := insertNth_eq_succAbove (N := 5) 4 0 0 (by decide) v
        have h1 := insertNth_eq_succAbove (N := 5) 4 1 1 (by decide) v
        have h2 := insertNth_eq_succAbove (N := 5) 4 2 2 (by decide) v
        have h3 := insertNth_eq_succAbove (N := 5) 4 3 3 (by decide) v
        rw [h0, h1, h2, h3]; exact w.2,
       by have h5 := insertNth_eq_succAbove (N := 5) 4 4 5 (by decide) v; rw [h5]; rfl⟩⟩,
     by change affineEmbed 5 4 v ∈ affineOpen 5 4
        rw [affineEmbed_eq_projMk, mem_affineOpen_projMk]
        change (4 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) v 4 ≠ 0
        rw [Fin.insertNth_apply_same]; exact one_ne_zero⟩
  have hleft : ∀ x, invFun (toFun x) = x := fun x => by
    apply Subtype.ext; apply Subtype.ext
    let w := affineHomeo 5 4 ⟨x.1.1, x.2⟩
    have hY5 := ((mem_Y4_affineEmbed 4 w).mp
      (by rw [affineEmbed_affineHomeo 4 x.2]; exact x.1.2)).2
    have h5 := insertNth_eq_succAbove (N := 5) 4 4 5 (by decide) w
    rw [h5] at hY5
    change affineEmbed 5 4 _ = x.1.1
    rw [← affineEmbed_affineHomeo 4 x.2]
    congr 1; funext i; fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hY5.symm
  have hright : ∀ w, toFun (invFun w) = w := fun w => by
    apply Subtype.ext; funext i
    have hval : affineHomeo 5 4 ⟨(invFun w).1.1, (invFun w).2⟩ =
        ![w.1 0, w.1 1, w.1 2, w.1 3, 0] :=
      (affineHomeo 5 4).apply_symm_apply _
    change affineHomeo 5 4 ⟨(invFun w).1.1, (invFun w).2⟩ i.castSucc = w.1 i
    rw [hval]; fin_cases i <;> rfl
  have hcont_to : Continuous toFun :=
    Continuous.subtype_mk (continuous_pi fun i : Fin 4 =>
      (continuous_apply i.castSucc).comp
        ((affineHomeo 5 4).continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))) _
  have hcont_inv : Continuous invFun := by
    have hvec : Continuous (fun w : {w : Fin 4 → ℂ // w 0 * w 1 + w 2 * w 3 = 0} =>
        ![w.1 0, w.1 1, w.1 2, w.1 3, (0 : ℂ)]) :=
      continuous_pi fun i => by
        fin_cases i
        · dsimp; exact (continuous_apply 0).comp continuous_subtype_val
        · dsimp; exact (continuous_apply 1).comp continuous_subtype_val
        · dsimp; exact (continuous_apply 2).comp continuous_subtype_val
        · dsimp; exact (continuous_apply 3).comp continuous_subtype_val
        · dsimp; exact continuous_const
    exact ((continuous_subtype_val.comp
      ((affineHomeo 5 4).symm.continuous.comp hvec)).subtype_mk _).subtype_mk _
  exact {
    toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
    continuous_toFun := hcont_to, continuous_invFun := hcont_inv
  }

lemma homeoVY_apply (x : ↥V_Y) (i : Fin 4) :
    (homeoVY x).1 i = affineHomeo 5 4 ⟨x.1.1, x.2⟩ i.castSucc := rfl

lemma homeoVY_symm_val (w : {w : Fin 4 → ℂ // w 0 * w 1 + w 2 * w 3 = 0}) :
    (homeoVY.symm w).1.1 = affineEmbed 5 4 ![w.1 0, w.1 1, w.1 2, w.1 3, 0] := rfl

noncomputable def homotopyEquivVYPUnit : ContinuousMap.HomotopyEquiv ↥V_Y PUnit.{1} := by
  let Cone := {w : Fin 4 → ℂ // w 0 * w 1 + w 2 * w 3 = 0}
  let eCone : ContinuousMap.HomotopyEquiv Cone PUnit.{1} := {
    toFun := ⟨fun _ => PUnit.unit, continuous_const⟩
    invFun := ⟨fun _ => ⟨0, by simp⟩, continuous_const⟩
    left_inv := ⟨{
      toFun := fun p =>
        ⟨fun i => (p.1.1 : ℂ) * p.2.1 i, by
          have h := p.2.2; linear_combination (p.1.1 : ℂ) ^ 2 * h⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun i =>
          (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
        (fun p => by
          have h := p.2.2
          change ((p.1.1 : ℂ) * p.2.1 0) * ((p.1.1 : ℂ) * p.2.1 1) +
            ((p.1.1 : ℂ) * p.2.1 2) * ((p.1.1 : ℂ) * p.2.1 3) = 0
          linear_combination (p.1.1 : ℂ) ^ 2 * h)
      map_zero_left := fun _ => by apply Subtype.ext; funext i; simp
      map_one_left := fun _ => by apply Subtype.ext; funext i; simp
    }⟩
    right_inv := by
      have : (⟨fun _ => PUnit.unit, continuous_const⟩ : C(Cone, PUnit.{1})).comp
          ⟨fun _ => ⟨0, by simp⟩, continuous_const⟩ = ContinuousMap.id PUnit.{1} := by ext ⟨⟩
      rw [this]
  }
  exact ContinuousMap.HomotopyEquiv.trans homeoVY.toHomotopyEquiv eCone

lemma subsingleton_singHom_VY_two : Subsingleton (SingHom ↥V_Y 2) := by
  have := singHom_punit_succ 1
  exact (singHomEquivOfHomotopyEquiv homotopyEquivVYPUnit 2).toEquiv.subsingleton

def qMul (a b : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]

def qConj (a : Fin 4 → ℝ) : Fin 4 → ℝ := ![a 0, -a 1, -a 2, -a 3]

lemma qMul_norm_sq (a b : Fin 4 → ℝ) :
    ∑ i, (qMul a b i) ^ 2 = (∑ i, (a i) ^ 2) * (∑ i, (b i) ^ 2) := by
  simp only [Fin.sum_univ_four, qMul]; dsimp; ring

lemma qMul_orth_pure (a : Fin 4 → ℝ) (q : Fin 3 → ℝ) :
    ∑ i, a i * qMul a ![0, q 0, q 1, q 2] i = 0 := by
  simp only [Fin.sum_univ_four, qMul]; dsimp; ring

lemma qMul_conj_left (a b : Fin 4 → ℝ) (i : Fin 4) :
    qMul (qConj a) (qMul a b) i = (∑ j, (a j) ^ 2) * b i := by
  rw [Fin.sum_univ_four]; fin_cases i <;> (dsimp [qMul, qConj]; ring)

lemma qMul_conj_right (a b : Fin 4 → ℝ) (i : Fin 4) :
    qMul a (qMul (qConj a) b) i = (∑ j, (a j) ^ 2) * b i := by
  rw [Fin.sum_univ_four]; fin_cases i <;> (dsimp [qMul, qConj]; ring)

lemma qMul_conj_zero (a b : Fin 4 → ℝ) :
    qMul (qConj a) b 0 = ∑ i, a i * b i := by
  simp only [Fin.sum_univ_four, qMul, qConj]; dsimp; ring

lemma continuous_qMul : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => qMul p.1 p.2) := by
  refine continuous_pi fun i => ?_
  have h1 : ∀ j : Fin 4, Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 j) :=
    fun j => (continuous_apply j).comp continuous_fst
  have h2 : ∀ j : Fin 4, Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.2 j) :=
    fun j => (continuous_apply j).comp continuous_snd
  fin_cases i
  · dsimp; exact ((((h1 0).mul (h2 0)).sub ((h1 1).mul (h2 1))).sub
      ((h1 2).mul (h2 2))).sub ((h1 3).mul (h2 3))
  · dsimp; exact ((((h1 0).mul (h2 1)).add ((h1 1).mul (h2 0))).add
      ((h1 2).mul (h2 3))).sub ((h1 3).mul (h2 2))
  · dsimp; exact ((((h1 0).mul (h2 2)).sub ((h1 1).mul (h2 3))).add
      ((h1 2).mul (h2 0))).add ((h1 3).mul (h2 1))
  · dsimp; exact ((((h1 0).mul (h2 3)).add ((h1 1).mul (h2 2))).sub
      ((h1 2).mul (h2 1))).add ((h1 3).mul (h2 0))

lemma continuous_qConj : Continuous qConj := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · dsimp; exact continuous_apply 0
  · dsimp; exact (continuous_apply 1).neg
  · dsimp; exact (continuous_apply 2).neg
  · dsimp; exact (continuous_apply 3).neg

lemma subsingleton_singHom_UVY_one : Subsingleton (SingHom ↥(U_Y ∩ V_Y) 1) := by
  let PunctCone := {w : Fin 4 → ℂ // w ≠ 0 ∧ w 0 * w 1 + w 2 * w 3 = 0}
  let QuadZ := {z : Fin 4 → ℂ // z ≠ 0 ∧ ∑ i, z i ^ 2 = 0}
  let Stiefel := {p : Sphere 3 × Sphere 3 // ∑ i, p.1.1 i * p.2.1 i = 0}
  have hUV_ne : ∀ x : ↥(U_Y ∩ V_Y), (homeoVY ⟨x.1, x.2.2⟩).1 ≠ 0 := fun x hc => by
    have hxU : x.1.1 ∈ U_reg := x.2.1
    let w := affineHomeo 5 4 ⟨x.1.1, x.2.2⟩
    have hw0 : w 0 = 0 := (homeoVY_apply ⟨x.1, x.2.2⟩ 0).symm.trans (congrFun hc 0)
    have hw1 : w 1 = 0 := (homeoVY_apply ⟨x.1, x.2.2⟩ 1).symm.trans (congrFun hc 1)
    have hw2 : w 2 = 0 := (homeoVY_apply ⟨x.1, x.2.2⟩ 2).symm.trans (congrFun hc 2)
    have hw3 : w 3 = 0 := (homeoVY_apply ⟨x.1, x.2.2⟩ 3).symm.trans (congrFun hc 3)
    rw [← affineEmbed_affineHomeo 4 x.2.2, affineEmbed_eq_projMk] at hxU
    have h0 := insertNth_eq_succAbove (N := 5) 4 0 0 (by decide) w
    have h1 := insertNth_eq_succAbove (N := 5) 4 1 1 (by decide) w
    have h2 := insertNth_eq_succAbove (N := 5) 4 2 2 (by decide) w
    have h3 := insertNth_eq_succAbove (N := 5) 4 3 3 (by decide) w
    simp only [U_reg, Set.mem_union, mem_affineOpen_projMk] at hxU
    rcases hxU with ((ha | hb) | hc') | hd
    · exact ha (h0.trans hw0)
    · exact hb (h1.trans hw1)
    · exact hc' (h2.trans hw2)
    · exact hd (h3.trans hw3)
  have hinv_U : ∀ w : PunctCone, (homeoVY.symm ⟨w.1, w.2.2⟩).1 ∈ U_Y := fun w => by
    show (homeoVY.symm ⟨w.1, w.2.2⟩).1.1 ∈ U_reg
    rw [homeoVY_symm_val, affineEmbed_eq_projMk]
    simp only [U_reg, Set.mem_union, mem_affineOpen_projMk]
    have h0 := insertNth_eq_succAbove (N := 5) 4 0 0 (by decide) ![w.1 0, w.1 1, w.1 2, w.1 3, 0]
    have h1 := insertNth_eq_succAbove (N := 5) 4 1 1 (by decide) ![w.1 0, w.1 1, w.1 2, w.1 3, 0]
    have h2 := insertNth_eq_succAbove (N := 5) 4 2 2 (by decide) ![w.1 0, w.1 1, w.1 2, w.1 3, 0]
    have h3 := insertNth_eq_succAbove (N := 5) 4 3 3 (by decide) ![w.1 0, w.1 1, w.1 2, w.1 3, 0]
    rw [h0, h1, h2, h3]
    by_contra h; push Not at h
    exact w.2.1 (funext fun i => by
      fin_cases i
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2)
  let e1 : ↥(U_Y ∩ V_Y) ≃ₜ PunctCone := {
    toFun := fun x => ⟨(homeoVY ⟨x.1, x.2.2⟩).1, hUV_ne x, (homeoVY ⟨x.1, x.2.2⟩).2⟩
    invFun := fun w => ⟨(homeoVY.symm ⟨w.1, w.2.2⟩).1, hinv_U w, (homeoVY.symm ⟨w.1, w.2.2⟩).2⟩
    left_inv := fun x => by
      apply Subtype.ext; simp
    right_inv := fun w => by
      apply Subtype.ext; simp
    continuous_toFun := Continuous.subtype_mk
      (continuous_subtype_val.comp
        (homeoVY.continuous.comp (continuous_subtype_val.subtype_mk fun x => x.2.2))) _
    continuous_invFun := Continuous.subtype_mk
      (continuous_subtype_val.comp
        (homeoVY.symm.continuous.comp (continuous_subtype_val.subtype_mk fun w => w.2.2))) _
  }
  let L : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun w =>
    ![(w 0 + w 1) / 2, (w 0 - w 1) / (2 * Complex.I),
      (w 2 + w 3) / 2, (w 2 - w 3) / (2 * Complex.I)]
  let Linv : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun z =>
    ![z 0 + Complex.I * z 1, z 0 - Complex.I * z 1,
      z 2 + Complex.I * z 3, z 2 - Complex.I * z 3]
  have hLinvL : ∀ w, Linv (L w) = w := fun w => by
    funext i; fin_cases i
    · change (w 0 + w 1) / 2 + Complex.I * ((w 0 - w 1) / (2 * Complex.I)) = w 0
      field_simp [Complex.I_ne_zero]; ring
    · change (w 0 + w 1) / 2 - Complex.I * ((w 0 - w 1) / (2 * Complex.I)) = w 1
      field_simp [Complex.I_ne_zero]; ring
    · change (w 2 + w 3) / 2 + Complex.I * ((w 2 - w 3) / (2 * Complex.I)) = w 2
      field_simp [Complex.I_ne_zero]; ring
    · change (w 2 + w 3) / 2 - Complex.I * ((w 2 - w 3) / (2 * Complex.I)) = w 3
      field_simp [Complex.I_ne_zero]; ring
  have hLLinv : ∀ z, L (Linv z) = z := fun z => by
    funext i; fin_cases i
    · change (z 0 + Complex.I * z 1 + (z 0 - Complex.I * z 1)) / 2 = z 0; ring
    · change (z 0 + Complex.I * z 1 - (z 0 - Complex.I * z 1)) / (2 * Complex.I) = z 1
      field_simp [Complex.I_ne_zero]; ring
    · change (z 2 + Complex.I * z 3 + (z 2 - Complex.I * z 3)) / 2 = z 2; ring
    · change (z 2 + Complex.I * z 3 - (z 2 - Complex.I * z 3)) / (2 * Complex.I) = z 3
      field_simp [Complex.I_ne_zero]; ring
  have hQ_Linv : ∀ z : Fin 4 → ℂ,
      Linv z 0 * Linv z 1 + Linv z 2 * Linv z 3 = ∑ i, z i ^ 2 := fun z => by
    rw [Fin.sum_univ_four]; dsimp [Linv]
    linear_combination -(z 1 ^ 2 + z 3 ^ 2) * Complex.I_sq
  let e2 : PunctCone ≃ₜ QuadZ := {
    toFun := fun w => ⟨L w.1,
      fun h => w.2.1 (by rw [← hLinvL w.1, h]; funext i; fin_cases i <;> simp [Linv]),
      by rw [← hQ_Linv (L w.1), hLinvL w.1]; exact w.2.2⟩
    invFun := fun z => ⟨Linv z.1,
      fun h => z.2.1 (by rw [← hLLinv z.1, h]; funext i; fin_cases i <;> simp [L]),
      by rw [hQ_Linv z.1]; exact z.2.2⟩
    left_inv := fun w => Subtype.ext (hLinvL w.1)
    right_inv := fun z => Subtype.ext (hLLinv z.1)
    continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => by
      have h : ∀ j : Fin 4, Continuous (fun w : PunctCone => w.1 j) :=
        fun j => (continuous_apply j).comp continuous_subtype_val
      fin_cases i
      · dsimp; exact ((h 0).add (h 1)).div_const 2
      · dsimp; exact ((h 0).sub (h 1)).div_const (2 * Complex.I)
      · dsimp; exact ((h 2).add (h 3)).div_const 2
      · dsimp; exact ((h 2).sub (h 3)).div_const (2 * Complex.I)) _
    continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
      have h : ∀ j : Fin 4, Continuous (fun z : QuadZ => z.1 j) :=
        fun j => (continuous_apply j).comp continuous_subtype_val
      fin_cases i
      · dsimp; exact (h 0).add (continuous_const.mul (h 1))
      · dsimp; exact (h 0).sub (continuous_const.mul (h 1))
      · dsimp; exact (h 2).add (continuous_const.mul (h 3))
      · dsimp; exact (h 2).sub (continuous_const.mul (h 3))) _
  }
  have hre_im : ∀ z : QuadZ,
      (∑ i, (z.1 i).re ^ 2 = ∑ i, (z.1 i).im ^ 2) ∧
      (∑ i, (z.1 i).re * (z.1 i).im = 0) ∧
      (0 < ∑ i, (z.1 i).re ^ 2) := fun z => by
    have hre := congrArg Complex.re z.2.2
    have him := congrArg Complex.im z.2.2
    simp only [Complex.re_sum, Complex.im_sum, Complex.zero_re, Complex.zero_im, sq,
      Complex.mul_re, Complex.mul_im] at hre him
    have h1 : ∑ i, (z.1 i).re ^ 2 = ∑ i, (z.1 i).im ^ 2 := by
      simp only [sq]; rw [Finset.sum_sub_distrib] at hre; linarith
    have h2 : ∑ i, (z.1 i).re * (z.1 i).im = 0 := by
      have : ∑ i, ((z.1 i).re * (z.1 i).im + (z.1 i).im * (z.1 i).re) =
          2 * ∑ i, (z.1 i).re * (z.1 i).im := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have h3 : 0 < ∑ i, (z.1 i).re ^ 2 := by
      by_contra hle
      have hre0 : ∑ i, (z.1 i).re ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have him0 : ∑ i, (z.1 i).im ^ 2 = 0 := by linarith
      have hr : ∀ i, (z.1 i).re = 0 := fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hre0 i
          (Finset.mem_univ i))
      have hi : ∀ i, (z.1 i).im = 0 := fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp him0 i
          (Finset.mem_univ i))
      exact z.2.1 (funext fun i => Complex.ext (hr i) (hi i))
    exact ⟨h1, h2, h3⟩
  let toStiefel : C(QuadZ, Stiefel) :=
    ⟨fun z =>
      let r := Real.sqrt (∑ i, (z.1 i).re ^ 2)
      have hr2 : r ^ 2 = ∑ i, (z.1 i).re ^ 2 := Real.sq_sqrt (le_of_lt (hre_im z).2.2)
      have hrne : r ^ 2 ≠ 0 := by rw [hr2]; exact ne_of_gt (hre_im z).2.2
      ⟨(⟨fun i => (z.1 i).re / r, by
          simp only [div_pow, ← Finset.sum_div]; rw [div_eq_one_iff_eq hrne, hr2]⟩,
        ⟨fun i => (z.1 i).im / r, by
          simp only [div_pow, ← Finset.sum_div]; rw [div_eq_one_iff_eq hrne, hr2]
          exact (hre_im z).1.symm⟩),
       by
        have : ∑ i, ((z.1 i).re / r) * ((z.1 i).im / r) =
            (∑ i, (z.1 i).re * (z.1 i).im) / r ^ 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, (hre_im z).2.1, zero_div]⟩,
     by
      have hr : Continuous (fun z : QuadZ => Real.sqrt (∑ i, (z.1 i).re ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val)).pow 2)
      have hne : ∀ z : QuadZ, Real.sqrt (∑ i, (z.1 i).re ^ 2) ≠ 0 :=
        fun z => ne_of_gt (Real.sqrt_pos.mpr (hre_im z).2.2)
      exact Continuous.subtype_mk
        ((Continuous.subtype_mk (continuous_pi fun i =>
            (Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val)).div
              hr hne) _).prodMk
          (Continuous.subtype_mk (continuous_pi fun i =>
            (Complex.continuous_im.comp ((continuous_apply i).comp continuous_subtype_val)).div
              hr hne) _)) _⟩
  let fromStiefel : C(Stiefel, QuadZ) :=
    ⟨fun p =>
      ⟨fun i => (p.1.1.1 i : ℂ) + Complex.I * (p.1.2.1 i : ℂ),
       fun h => by
        have ha : ∀ i, p.1.1.1 i = 0 := fun i => by simpa using congrArg Complex.re (congrFun h i)
        have hsum := p.1.1.2; simp [ha] at hsum,
       by
        apply Complex.ext
        · simp [Complex.re_sum, sq, Finset.sum_sub_distrib]
          have h1 := p.1.1.2; have h2 := p.1.2.2
          simp only [sq] at h1 h2; linarith
        · simp [Complex.im_sum, sq]
          have h12 := p.2
          have : ∑ i, (p.1.1.1 i * p.1.2.1 i + p.1.2.1 i * p.1.1.1 i) =
              2 * ∑ i, p.1.1.1 i * p.1.2.1 i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          linarith⟩,
     Continuous.subtype_mk (continuous_pi fun i =>
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))))) _⟩
  have hright3 : toStiefel.comp fromStiefel = ContinuousMap.id _ := by
    ext p i
    · have hr : ∑ j, ((fromStiefel p).1 j).re ^ 2 = 1 := by simpa [fromStiefel] using p.1.1.2
      change (toStiefel (fromStiefel p)).1.1.1 i = p.1.1.1 i
      dsimp only [toStiefel, ContinuousMap.coe_mk]; rw [hr, Real.sqrt_one]; simp [fromStiefel]
    · have hr : ∑ j, ((fromStiefel p).1 j).re ^ 2 = 1 := by simpa [fromStiefel] using p.1.1.2
      change (toStiefel (fromStiefel p)).1.2.1 i = p.1.2.1 i
      dsimp only [toStiefel, ContinuousMap.coe_mk]; rw [hr, Real.sqrt_one]; simp [fromStiefel]
  have hsc3_pos : ∀ p : unitInterval × QuadZ,
      0 < (1 - p.1.1) / Real.sqrt (∑ i, (p.2.1 i).re ^ 2) + p.1.1 := fun p => by
    have hr := Real.sqrt_pos.mpr (hre_im p.2).2.2
    by_cases ht : p.1.1 = 0
    · simp [ht, hr]
    · have ht0 : 0 < p.1.1 := lt_of_le_of_ne p.1.2.1 (Ne.symm ht)
      have hdiv : 0 ≤ (1 - p.1.1) / Real.sqrt (∑ i, (p.2.1 i).re ^ 2) :=
        div_nonneg (by linarith [p.1.2.2]) (le_of_lt hr)
      linarith
  let e3 : ContinuousMap.HomotopyEquiv QuadZ Stiefel := {
    toFun := toStiefel, invFun := fromStiefel
    left_inv := ⟨{
      toFun := fun p =>
        let sc : ℝ := (1 - p.1.1) / Real.sqrt (∑ i, (p.2.1 i).re ^ 2) + p.1.1
        ⟨fun i => (sc : ℂ) * p.2.1 i,
         fun h => p.2.2.1 (funext fun i => by
           have hi := congrFun h i
           simp only [Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hi
           exact hi.resolve_left (ne_of_gt (hsc3_pos p))),
         by
          have : ∑ i, ((sc : ℂ) * p.2.1 i) ^ 2 = (sc : ℂ) ^ 2 * ∑ i, p.2.1 i ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, p.2.2.2, mul_zero]⟩
      continuous_toFun := by
        have hr : Continuous (fun p : unitInterval × QuadZ =>
            Real.sqrt (∑ i, (p.2.1 i).re ^ 2)) :=
          Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_re.comp ((continuous_apply i).comp
              (continuous_subtype_val.comp continuous_snd))).pow 2)
        have hsc : Continuous (fun p : unitInterval × QuadZ =>
            (1 - p.1.1) / Real.sqrt (∑ i, (p.2.1 i).re ^ 2) + p.1.1) :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div hr
            (fun p => ne_of_gt (Real.sqrt_pos.mpr (hre_im p.2).2.2))).add
            (continuous_subtype_val.comp continuous_fst)
        exact Continuous.subtype_mk (continuous_pi fun i =>
          (Complex.continuous_ofReal.comp hsc).mul
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun z => by
        apply Subtype.ext; funext i
        apply Complex.ext <;> simp [fromStiefel, toStiefel, div_eq_inv_mul]
      map_one_left := fun z => by apply Subtype.ext; funext i; simp
    }⟩
    right_inv := by rw [hright3]
  }
  have hnorm_inv : ∀ s : Stiefel,
      ∑ i : Fin 3, (qMul (qConj s.1.1.1) s.1.2.1 i.succ) ^ 2 = 1 := fun s => by
    have hnorm : ∑ j, (qMul (qConj s.1.1.1) s.1.2.1 j) ^ 2 = 1 := by
      rw [qMul_norm_sq, s.1.2.2, mul_one]
      have ha := s.1.1.2; rw [Fin.sum_univ_four] at ha ⊢
      dsimp [qConj]; simp only [neg_sq]; exact ha
    have h0 : qMul (qConj s.1.1.1) s.1.2.1 0 = 0 := by rw [qMul_conj_zero, s.2]
    rw [Fin.sum_univ_four, h0] at hnorm; rw [Fin.sum_univ_three]
    change qMul (qConj s.1.1.1) s.1.2.1 1 ^ 2 + qMul (qConj s.1.1.1) s.1.2.1 2 ^ 2 +
      qMul (qConj s.1.1.1) s.1.2.1 3 ^ 2 = 1
    linarith
  let e4 : (Sphere 3 × Sphere 2) ≃ₜ Stiefel := {
    toFun := fun p =>
      ⟨(p.1, ⟨qMul p.1.1 ![0, p.2.1 0, p.2.1 1, p.2.1 2], by
        rw [qMul_norm_sq, p.1.2, one_mul]
        have hq := p.2.2; rw [Fin.sum_univ_three] at hq
        rw [Fin.sum_univ_four]; dsimp; linarith⟩),
       qMul_orth_pure p.1.1 p.2.1⟩
    invFun := fun s => (s.1.1, ⟨fun i : Fin 3 => qMul (qConj s.1.1.1) s.1.2.1 i.succ, hnorm_inv s⟩)
    left_inv := fun ⟨a, q⟩ => by
      refine Prod.ext rfl (Subtype.ext (funext fun i => ?_))
      change qMul (qConj a.1) (qMul a.1 ![0, q.1 0, q.1 1, q.1 2]) i.succ = q.1 i
      rw [qMul_conj_left, a.2, one_mul]; fin_cases i <;> rfl
    right_inv := fun s => by
      apply Subtype.ext; refine Prod.ext rfl (Subtype.ext (funext fun i => ?_))
      have h0 : qMul (qConj s.1.1.1) s.1.2.1 0 = 0 := by rw [qMul_conj_zero, s.2]
      have hvec : ![0, qMul (qConj s.1.1.1) s.1.2.1 1, qMul (qConj s.1.1.1) s.1.2.1 2,
          qMul (qConj s.1.1.1) s.1.2.1 3] = qMul (qConj s.1.1.1) s.1.2.1 := by
        funext j; fin_cases j
        · exact h0.symm
        · rfl
        · rfl
        · rfl
      change qMul s.1.1.1 ![0, qMul (qConj s.1.1.1) s.1.2.1 1, qMul (qConj s.1.1.1) s.1.2.1 2,
        qMul (qConj s.1.1.1) s.1.2.1 3] i = s.1.2.1 i
      rw [hvec, qMul_conj_right, s.1.1.2, one_mul]
    continuous_toFun := by
      have hpure : Continuous (fun p : Sphere 3 × Sphere 2 =>
          ![(0 : ℝ), p.2.1 0, p.2.1 1, p.2.1 2]) :=
        continuous_pi fun i => by
          fin_cases i
          · dsimp; exact continuous_const
          · dsimp; exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
          · dsimp; exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
          · dsimp; exact (continuous_apply 2).comp (continuous_subtype_val.comp continuous_snd)
      exact Continuous.subtype_mk (continuous_fst.prodMk (Continuous.subtype_mk
        (continuous_qMul.comp ((continuous_subtype_val.comp continuous_fst).prodMk hpure)) _)) _
    continuous_invFun :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_pi fun i : Fin 3 =>
          (continuous_apply i.succ).comp (continuous_qMul.comp
            ((continuous_qConj.comp
                (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
              (continuous_subtype_val.comp
                (continuous_snd.comp continuous_subtype_val))))) hnorm_inv)
  }
  let eHom : SingHom ↥(U_Y ∩ V_Y) 1 ≃ₗ[ℚ] SingHom (Sphere 3) 1 :=
    (singHomEquivOfHomeomorph (e1.trans e2) 1).trans
      ((singHomEquivOfHomotopyEquiv e3 1).trans
        ((singHomEquivOfHomeomorph e4.symm 1).trans
          (singHomProdSphereLt (Sphere 3) (by omega : 1 < 2))))
  have : Subsingleton (SingHom (Sphere 3) 1) :=
    singHomSphereSubsingleton (n := 3) (k := 1) (by omega) (by omega) (by omega)
  exact eHom.toEquiv.subsingleton

noncomputable def segreY : ComplexProj 1 × ComplexProj 1 → ↥U_Y := fun p =>
  Quotient.liftOn₂ p.1 p.2
    (fun a b =>
      let v : Fin 6 → ℂ := ![a.1 0 * b.1 0, a.1 1 * b.1 1, a.1 0 * b.1 1, -(a.1 1 * b.1 0), 0, 0]
      have hne : v ≠ 0 := by
        intro hc
        have h0 : a.1 0 * b.1 0 = 0 := congrFun hc 0
        have h1 : a.1 1 * b.1 1 = 0 := congrFun hc 1
        have h2 : a.1 0 * b.1 1 = 0 := congrFun hc 2
        have h3 : a.1 1 * b.1 0 = 0 := neg_eq_zero.mp (congrFun hc 3)
        by_cases ha0 : a.1 0 = 0
        · have ha1 : a.1 1 ≠ 0 := fun h => a.2 (fin2_eq_zero ha0 h)
          exact b.2 (fin2_eq_zero ((mul_eq_zero.mp h3).resolve_left ha1)
            ((mul_eq_zero.mp h1).resolve_left ha1))
        · exact b.2 (fin2_eq_zero ((mul_eq_zero.mp h0).resolve_left ha0)
            ((mul_eq_zero.mp h2).resolve_left ha0))
      ⟨⟨projMk 5 v hne, (mem_Y4_projMk hne).mpr ⟨by dsimp [v]; ring, rfl⟩⟩, by
        change projMk 5 v hne ∈ U_reg
        simp only [U_reg, Set.mem_union, mem_affineOpen_projMk]
        by_contra h; push Not at h
        exact hne (funext fun i => by
          fin_cases i
          · exact h.1.1.1
          · exact h.1.1.2
          · exact h.1.2
          · exact h.2
          · rfl
          · rfl)⟩)
    (fun a₁ b₁ a₂ b₂ ⟨ca, hca⟩ ⟨cb, hcb⟩ => by
      apply Subtype.ext; apply Subtype.ext
      change projMk 5 _ _ = projMk 5 _ _; rw [projMk_eq_iff]
      refine ⟨ca * cb, funext fun i => ?_⟩
      have ha : ∀ j, (ca : ℂ) * a₂.1 j = a₁.1 j := fun j => by
        simpa [Units.smul_def, smul_eq_mul] using congrFun hca j
      have hb : ∀ j, (cb : ℂ) * b₂.1 j = b₁.1 j := fun j => by
        simpa [Units.smul_def, smul_eq_mul] using congrFun hcb j
      fin_cases i
      · change (ca : ℂ) * (cb : ℂ) * (a₂.1 0 * b₂.1 0) = a₁.1 0 * b₁.1 0
        rw [← ha 0, ← hb 0]; ring
      · change (ca : ℂ) * (cb : ℂ) * (a₂.1 1 * b₂.1 1) = a₁.1 1 * b₁.1 1
        rw [← ha 1, ← hb 1]; ring
      · change (ca : ℂ) * (cb : ℂ) * (a₂.1 0 * b₂.1 1) = a₁.1 0 * b₁.1 1
        rw [← ha 0, ← hb 1]; ring
      · change (ca : ℂ) * (cb : ℂ) * -(a₂.1 1 * b₂.1 0) = -(a₁.1 1 * b₁.1 0)
        rw [← ha 1, ← hb 0]; ring
      · change (ca : ℂ) * (cb : ℂ) * 0 = 0; ring
      · change (ca : ℂ) * (cb : ℂ) * 0 = 0; ring)

lemma continuous_segreY : Continuous segreY := by
  have hsurj1 : Function.Surjective (fun v : {v : Fin 2 → ℂ // v ≠ 0} => projMk 1 v.1 v.2) :=
    fun p => let ⟨v, hv, h⟩ := exists_projMk p; ⟨⟨v, hv⟩, h⟩
  have hq : Topology.IsQuotientMap
      (Prod.map (fun v : {v : Fin 2 → ℂ // v ≠ 0} => projMk 1 v.1 v.2)
        (fun v : {v : Fin 2 → ℂ // v ≠ 0} => projMk 1 v.1 v.2)) :=
    isQuotientMap_of_isOpenMap ((continuous_projMk 1).prodMap (continuous_projMk 1))
      ((isOpenMap_projMk 1).prodMap (isOpenMap_projMk 1)) (hsurj1.prodMap hsurj1)
  rw [hq.continuous_iff]
  have hvec : Continuous (fun p : {v : Fin 2 → ℂ // v ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0} =>
      ![p.1.1 0 * p.2.1 0, p.1.1 1 * p.2.1 1, p.1.1 0 * p.2.1 1, -(p.1.1 1 * p.2.1 0),
        (0 : ℂ), (0 : ℂ)]) := by
    have ha : ∀ j, Continuous (fun p : {v : Fin 2 → ℂ // v ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0} =>
        p.1.1 j) := fun j => (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    have hb : ∀ j, Continuous (fun p : {v : Fin 2 → ℂ // v ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0} =>
        p.2.1 j) := fun j => (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    refine continuous_pi fun i => ?_
    fin_cases i
    · dsimp; exact (ha 0).mul (hb 0)
    · dsimp; exact (ha 1).mul (hb 1)
    · dsimp; exact (ha 0).mul (hb 1)
    · dsimp; exact ((ha 1).mul (hb 0)).neg
    · dsimp; exact continuous_const
    · dsimp; exact continuous_const
  have hne : ∀ p : {v : Fin 2 → ℂ // v ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0},
      (![p.1.1 0 * p.2.1 0, p.1.1 1 * p.2.1 1, p.1.1 0 * p.2.1 1, -(p.1.1 1 * p.2.1 0),
        (0 : ℂ), (0 : ℂ)] : Fin 6 → ℂ) ≠ 0 := fun p hc => by
    have h0 : p.1.1 0 * p.2.1 0 = 0 := congrFun hc 0
    have h1 : p.1.1 1 * p.2.1 1 = 0 := congrFun hc 1
    have h2 : p.1.1 0 * p.2.1 1 = 0 := congrFun hc 2
    have h3 : p.1.1 1 * p.2.1 0 = 0 := neg_eq_zero.mp (congrFun hc 3)
    by_cases ha0 : p.1.1 0 = 0
    · have ha1 : p.1.1 1 ≠ 0 := fun h => p.1.2 (fin2_eq_zero ha0 h)
      exact p.2.2 (fin2_eq_zero ((mul_eq_zero.mp h3).resolve_left ha1)
        ((mul_eq_zero.mp h1).resolve_left ha1))
    · exact p.2.2 (fin2_eq_zero ((mul_eq_zero.mp h0).resolve_left ha0)
        ((mul_eq_zero.mp h2).resolve_left ha0))
  exact Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_projMk 5).comp (hvec.subtype_mk hne)) _) _

noncomputable def pA_Y_sub : ↥(Y4 ∩ U_reg) → ComplexProj 1 :=
  liftProjSub
    (fun v hv hS =>
      if h1 : (![v 0, -v 3] : Fin 2 → ℂ) ≠ 0 then projMk 1 ![v 0, -v 3] h1
      else projMk 1 ![v 2, v 1] (fun hc => by
        have h0 : v 0 = 0 := by
          by_contra hv0; exact h1 (fun h => hv0 (congrFun h 0))
        have h3 : v 3 = 0 := by
          by_contra hv3; exact h1 (fun h => hv3 (neg_eq_zero.mp (congrFun h 1)))
        have hU := hS.2; simp only [U_reg, Set.mem_union, mem_affineOpen_projMk] at hU
        rcases hU with ((ha | hb) | hc') | hd
        · exact ha h0
        · exact hb (congrFun hc 1)
        · exact hc' (congrFun hc 0)
        · exact hd h3))
    (fun v w _ _ _ _ c hvw => by
      have hiff : (![v 0, -v 3] : Fin 2 → ℂ) ≠ 0 ↔ (![w 0, -w 3] : Fin 2 → ℂ) ≠ 0 := by
        constructor <;> intro h hc <;> apply h <;> refine fin2_eq_zero ?_ ?_
        · have h0 : w 0 = 0 := congrFun hc 0; dsimp; rw [← hvw 0, h0, mul_zero]
        · have h3 : w 3 = 0 := neg_eq_zero.mp (congrFun hc 1)
          dsimp; rw [← hvw 3, h3, mul_zero, neg_zero]
        · have h0 : v 0 = 0 := congrFun hc 0; dsimp
          exact (mul_eq_zero.mp (by rw [hvw 0]; exact h0)).resolve_left c.ne_zero
        · have h3 : v 3 = 0 := neg_eq_zero.mp (congrFun hc 1); dsimp
          exact neg_eq_zero.mpr ((mul_eq_zero.mp (by rw [hvw 3]; exact h3)).resolve_left c.ne_zero)
      by_cases h1 : (![v 0, -v 3] : Fin 2 → ℂ) ≠ 0
      · rw [dif_pos h1, dif_pos (hiff.mp h1), projMk_eq_iff]
        refine ⟨c, funext fun i => ?_⟩
        fin_cases i
        · change (c : ℂ) * w 0 = v 0; exact hvw 0
        · change (c : ℂ) * -w 3 = -v 3; rw [← hvw 3]; ring
      · rw [dif_neg h1, dif_neg (mt hiff.mpr h1), projMk_eq_iff]
        refine ⟨c, funext fun i => ?_⟩
        fin_cases i
        · change (c : ℂ) * w 2 = v 2; exact hvw 2
        · change (c : ℂ) * w 1 = v 1; exact hvw 1)

noncomputable def pB_Y_sub : ↥(Y4 ∩ U_reg) → ComplexProj 1 :=
  liftProjSub
    (fun v hv hS =>
      if h1 : (![v 0, v 2] : Fin 2 → ℂ) ≠ 0 then projMk 1 ![v 0, v 2] h1
      else projMk 1 ![v 3, -v 1] (fun hc => by
        have h0 : v 0 = 0 := by by_contra hv0; exact h1 (fun h => hv0 (congrFun h 0))
        have h2 : v 2 = 0 := by by_contra hv2; exact h1 (fun h => hv2 (congrFun h 1))
        have hU := hS.2; simp only [U_reg, Set.mem_union, mem_affineOpen_projMk] at hU
        rcases hU with ((ha | hb) | hc') | hd
        · exact ha h0
        · exact hb (neg_eq_zero.mp (congrFun hc 1))
        · exact hc' h2
        · exact hd (congrFun hc 0)))
    (fun v w _ _ _ _ c hvw => by
      have hiff : (![v 0, v 2] : Fin 2 → ℂ) ≠ 0 ↔ (![w 0, w 2] : Fin 2 → ℂ) ≠ 0 := by
        constructor <;> intro h hc <;> apply h <;> refine fin2_eq_zero ?_ ?_
        · have h0 : w 0 = 0 := congrFun hc 0; dsimp; rw [← hvw 0, h0, mul_zero]
        · have h2 : w 2 = 0 := congrFun hc 1; dsimp; rw [← hvw 2, h2, mul_zero]
        · have h0 : v 0 = 0 := congrFun hc 0; dsimp
          exact (mul_eq_zero.mp (by rw [hvw 0]; exact h0)).resolve_left c.ne_zero
        · have h2 : v 2 = 0 := congrFun hc 1; dsimp
          exact (mul_eq_zero.mp (by rw [hvw 2]; exact h2)).resolve_left c.ne_zero
      by_cases h1 : (![v 0, v 2] : Fin 2 → ℂ) ≠ 0
      · rw [dif_pos h1, dif_pos (hiff.mp h1), projMk_eq_iff]
        refine ⟨c, funext fun i => ?_⟩
        fin_cases i
        · change (c : ℂ) * w 0 = v 0; exact hvw 0
        · change (c : ℂ) * w 2 = v 2; exact hvw 2
      · rw [dif_neg h1, dif_neg (mt hiff.mpr h1), projMk_eq_iff]
        refine ⟨c, funext fun i => ?_⟩
        fin_cases i
        · change (c : ℂ) * w 3 = v 3; exact hvw 3
        · change (c : ℂ) * -w 1 = -v 1; rw [← hvw 1]; ring)

noncomputable def pA_Y (x : ↥U_Y) : ComplexProj 1 := pA_Y_sub ⟨x.1.1, x.1.2, x.2⟩
noncomputable def pB_Y (x : ↥U_Y) : ComplexProj 1 := pB_Y_sub ⟨x.1.1, x.1.2, x.2⟩

lemma pA_Y_eq_fst {v : Fin 6 → ℂ} (hv : v ≠ 0) (hY : projMk 5 v hv ∈ Y4)
    (hU : projMk 5 v hv ∈ U_reg) (h1 : (![v 0, -v 3] : Fin 2 → ℂ) ≠ 0) :
    pA_Y ⟨⟨projMk 5 v hv, hY⟩, hU⟩ = projMk 1 ![v 0, -v 3] h1 := by
  dsimp only [pA_Y, pA_Y_sub]
  exact (liftProjSub_projMk (S := Y4 ∩ U_reg) _ _ hv ⟨hY, hU⟩).trans (dif_pos h1)

lemma pA_Y_eq_snd {v : Fin 6 → ℂ} (hv : v ≠ 0) (hY : projMk 5 v hv ∈ Y4)
    (hU : projMk 5 v hv ∈ U_reg) (h2 : (![v 2, v 1] : Fin 2 → ℂ) ≠ 0) :
    pA_Y ⟨⟨projMk 5 v hv, hY⟩, hU⟩ = projMk 1 ![v 2, v 1] h2 := by
  have hQ : v 0 * v 1 + v 2 * v 3 = 0 := ((mem_Y4_projMk hv).mp hY).1
  dsimp only [pA_Y, pA_Y_sub]
  refine (liftProjSub_projMk (S := Y4 ∩ U_reg) _ _ hv ⟨hY, hU⟩).trans ?_
  by_cases h1 : (![v 0, -v 3] : Fin 2 → ℂ) ≠ 0
  · rw [dif_pos h1, projMk_eq_iff]
    by_cases hv2 : v 2 ≠ 0
    · refine ⟨Units.mk0 (v 0 / v 2) ?_, funext fun i => ?_⟩
      · intro h0; have hv0 : v 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right hv2
        rw [hv0, zero_mul, zero_add] at hQ
        exact h1 (fin2_eq_zero hv0 (neg_eq_zero.mpr ((mul_eq_zero.mp hQ).resolve_left hv2)))
      · fin_cases i
        · change (v 0 / v 2) * v 2 = v 0; exact div_mul_cancel₀ _ hv2
        · change (v 0 / v 2) * v 1 = -v 3
          rw [div_mul_eq_mul_div, div_eq_iff hv2]; linear_combination hQ
    · push Not at hv2
      have hv1 : v 1 ≠ 0 := fun h => h2 (fin2_eq_zero hv2 h)
      rw [hv2, zero_mul, add_zero] at hQ
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hQ).resolve_right hv1
      have hv3 : v 3 ≠ 0 := fun h => h1 (fin2_eq_zero hv0 (neg_eq_zero.mpr h))
      refine ⟨Units.mk0 (-v 3 / v 1) (div_ne_zero (neg_ne_zero.mpr hv3) hv1), funext fun i => ?_⟩
      fin_cases i
      · change (-v 3 / v 1) * v 2 = v 0; rw [hv0, hv2, mul_zero]
      · change (-v 3 / v 1) * v 1 = -v 3; exact div_mul_cancel₀ _ hv1
  · rw [dif_neg h1]

lemma pB_Y_eq_fst {v : Fin 6 → ℂ} (hv : v ≠ 0) (hY : projMk 5 v hv ∈ Y4)
    (hU : projMk 5 v hv ∈ U_reg) (h1 : (![v 0, v 2] : Fin 2 → ℂ) ≠ 0) :
    pB_Y ⟨⟨projMk 5 v hv, hY⟩, hU⟩ = projMk 1 ![v 0, v 2] h1 := by
  dsimp only [pB_Y, pB_Y_sub]
  exact (liftProjSub_projMk (S := Y4 ∩ U_reg) _ _ hv ⟨hY, hU⟩).trans (dif_pos h1)

lemma pB_Y_eq_snd {v : Fin 6 → ℂ} (hv : v ≠ 0) (hY : projMk 5 v hv ∈ Y4)
    (hU : projMk 5 v hv ∈ U_reg) (h2 : (![v 3, -v 1] : Fin 2 → ℂ) ≠ 0) :
    pB_Y ⟨⟨projMk 5 v hv, hY⟩, hU⟩ = projMk 1 ![v 3, -v 1] h2 := by
  have hQ : v 0 * v 1 + v 2 * v 3 = 0 := ((mem_Y4_projMk hv).mp hY).1
  dsimp only [pB_Y, pB_Y_sub]
  refine (liftProjSub_projMk (S := Y4 ∩ U_reg) _ _ hv ⟨hY, hU⟩).trans ?_
  by_cases h1 : (![v 0, v 2] : Fin 2 → ℂ) ≠ 0
  · rw [dif_pos h1, projMk_eq_iff]
    by_cases hv3 : v 3 ≠ 0
    · refine ⟨Units.mk0 (v 0 / v 3) ?_, funext fun i => ?_⟩
      · intro h0; have hv0 : v 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right hv3
        rw [hv0, zero_mul, zero_add] at hQ
        exact h1 (fin2_eq_zero hv0 ((mul_eq_zero.mp hQ).resolve_right hv3))
      · fin_cases i
        · change (v 0 / v 3) * v 3 = v 0; exact div_mul_cancel₀ _ hv3
        · change (v 0 / v 3) * -v 1 = v 2
          rw [div_mul_eq_mul_div, div_eq_iff hv3]; linear_combination -hQ
    · push Not at hv3
      have hv1 : v 1 ≠ 0 := fun h => h2 (fin2_eq_zero hv3 (neg_eq_zero.mpr h))
      rw [hv3, mul_zero, add_zero] at hQ
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hQ).resolve_right hv1
      have hv2 : v 2 ≠ 0 := fun h => h1 (fin2_eq_zero hv0 h)
      refine ⟨Units.mk0 (v 2 / -v 1) (div_ne_zero hv2 (neg_ne_zero.mpr hv1)), funext fun i => ?_⟩
      fin_cases i
      · change (v 2 / -v 1) * v 3 = v 0; rw [hv0, hv3, mul_zero]
      · change (v 2 / -v 1) * -v 1 = v 2; exact div_mul_cancel₀ _ (neg_ne_zero.mpr hv1)
  · rw [dif_neg h1]

lemma continuous_pA_Y : Continuous pA_Y := by
  rw [continuous_iff_continuousAt]
  intro x
  let S1 : Set (ComplexProj 5) := Y4 ∩ (affineOpen 5 0 ∪ affineOpen 5 3)
  let S2 : Set (ComplexProj 5) := Y4 ∩ (affineOpen 5 2 ∪ affineOpen 5 1)
  let W1 : Set ↥U_Y := {y | y.1.1 ∈ affineOpen 5 0 ∪ affineOpen 5 3}
  let W2 : Set ↥U_Y := {y | y.1.1 ∈ affineOpen 5 2 ∪ affineOpen 5 1}
  have h1open : IsOpen W1 := ((isOpen_affineOpen 5 0).union (isOpen_affineOpen 5 3)).preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  have h2open : IsOpen W2 := ((isOpen_affineOpen 5 2).union (isOpen_affineOpen 5 1)).preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  have hU1 : ∀ p ∈ S1, p ∈ U_reg := fun _ hp => by
    rcases hp.2 with h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr h
  have hU2 : ∀ p ∈ S2, p ∈ U_reg := fun _ hp => by
    rcases hp.2 with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr h))
  have hcont1 : Continuous (fun y : ↥S1 => pA_Y ⟨⟨y.1, y.2.1⟩, hU1 y.1 y.2⟩) := by
    rw [(isQuotientMap_projMkSub 5 S1).continuous_iff]
    have hne : ∀ v : {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S1},
        (![v.1.1 0, -v.1.1 3] : Fin 2 → ℂ) ≠ 0 := fun v hc => by
      rcases v.2.2 with h | h
      · exact (mem_affineOpen_projMk v.1.2).mp h (congrFun hc 0)
      · exact (mem_affineOpen_projMk v.1.2).mp h (neg_eq_zero.mp (congrFun hc 1))
    have hEq : ((fun y : ↥S1 => pA_Y ⟨⟨y.1, y.2.1⟩, hU1 y.1 y.2⟩) ∘ projMkSub 5 S1) =
        fun v => projMk 1 ![v.1.1 0, -v.1.1 3] (hne v) :=
      funext fun v => pA_Y_eq_fst v.1.2 v.2.1 (hU1 _ v.2) (hne v)
    rw [hEq]
    exact (continuous_projMk 1).comp (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)
      · dsimp; exact ((continuous_apply 3).comp
          (continuous_subtype_val.comp continuous_subtype_val)).neg) hne)
  have hcont2 : Continuous (fun y : ↥S2 => pA_Y ⟨⟨y.1, y.2.1⟩, hU2 y.1 y.2⟩) := by
    rw [(isQuotientMap_projMkSub 5 S2).continuous_iff]
    have hne : ∀ v : {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S2},
        (![v.1.1 2, v.1.1 1] : Fin 2 → ℂ) ≠ 0 := fun v hc => by
      rcases v.2.2 with h | h
      · exact (mem_affineOpen_projMk v.1.2).mp h (congrFun hc 0)
      · exact (mem_affineOpen_projMk v.1.2).mp h (congrFun hc 1)
    have hEq : ((fun y : ↥S2 => pA_Y ⟨⟨y.1, y.2.1⟩, hU2 y.1 y.2⟩) ∘ projMkSub 5 S2) =
        fun v => projMk 1 ![v.1.1 2, v.1.1 1] (hne v) :=
      funext fun v => pA_Y_eq_snd v.1.2 v.2.1 (hU2 _ v.2) (hne v)
    rw [hEq]
    have hvec : Continuous (fun v : {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S2} =>
        (![v.1.1 2, v.1.1 1] : Fin 2 → ℂ)) :=
      continuous_vec2
        ((continuous_apply 2).comp (continuous_subtype_val.comp continuous_subtype_val))
        ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val))
    exact (continuous_projMk 1).comp (hvec.subtype_mk hne)
  have hm1 : Continuous (fun y : ↥W1 => (⟨y.1.1.1, y.1.1.2, y.2⟩ : ↥S1)) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hm2 : Continuous (fun y : ↥W2 => (⟨y.1.1.1, y.1.1.2, y.2⟩ : ↥S2)) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  rcases x.2 with ((h0 | h1) | h2) | h3
  · exact continuousAt_of_open_restrict h1open (Or.inl h0) (hcont1.comp hm1)
  · exact continuousAt_of_open_restrict h2open (Or.inr h1) (hcont2.comp hm2)
  · exact continuousAt_of_open_restrict h2open (Or.inl h2) (hcont2.comp hm2)
  · exact continuousAt_of_open_restrict h1open (Or.inr h3) (hcont1.comp hm1)

lemma continuous_pB_Y : Continuous pB_Y := by
  rw [continuous_iff_continuousAt]
  intro x
  let S1 : Set (ComplexProj 5) := Y4 ∩ (affineOpen 5 0 ∪ affineOpen 5 2)
  let S2 : Set (ComplexProj 5) := Y4 ∩ (affineOpen 5 3 ∪ affineOpen 5 1)
  let W1 : Set ↥U_Y := {y | y.1.1 ∈ affineOpen 5 0 ∪ affineOpen 5 2}
  let W2 : Set ↥U_Y := {y | y.1.1 ∈ affineOpen 5 3 ∪ affineOpen 5 1}
  have h1open : IsOpen W1 := ((isOpen_affineOpen 5 0).union (isOpen_affineOpen 5 2)).preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  have h2open : IsOpen W2 := ((isOpen_affineOpen 5 3).union (isOpen_affineOpen 5 1)).preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  have hU1 : ∀ p ∈ S1, p ∈ U_reg := fun _ hp => by
    rcases hp.2 with h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
  have hU2 : ∀ p ∈ S2, p ∈ U_reg := fun _ hp => by
    rcases hp.2 with h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inr h))
  have hcont1 : Continuous (fun y : ↥S1 => pB_Y ⟨⟨y.1, y.2.1⟩, hU1 y.1 y.2⟩) := by
    rw [(isQuotientMap_projMkSub 5 S1).continuous_iff]
    have hne : ∀ v : {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S1},
        (![v.1.1 0, v.1.1 2] : Fin 2 → ℂ) ≠ 0 := fun v hc => by
      rcases v.2.2 with h | h
      · exact (mem_affineOpen_projMk v.1.2).mp h (congrFun hc 0)
      · exact (mem_affineOpen_projMk v.1.2).mp h (congrFun hc 1)
    have hEq : ((fun y : ↥S1 => pB_Y ⟨⟨y.1, y.2.1⟩, hU1 y.1 y.2⟩) ∘ projMkSub 5 S1) =
        fun v => projMk 1 ![v.1.1 0, v.1.1 2] (hne v) :=
      funext fun v => pB_Y_eq_fst v.1.2 v.2.1 (hU1 _ v.2) (hne v)
    rw [hEq]
    have hvec : Continuous (fun v : {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S1} =>
        (![v.1.1 0, v.1.1 2] : Fin 2 → ℂ)) :=
      continuous_vec2
        ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val))
        ((continuous_apply 2).comp (continuous_subtype_val.comp continuous_subtype_val))
    exact (continuous_projMk 1).comp (hvec.subtype_mk hne)
  have hcont2 : Continuous (fun y : ↥S2 => pB_Y ⟨⟨y.1, y.2.1⟩, hU2 y.1 y.2⟩) := by
    rw [(isQuotientMap_projMkSub 5 S2).continuous_iff]
    have hne : ∀ v : {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S2},
        (![v.1.1 3, -v.1.1 1] : Fin 2 → ℂ) ≠ 0 := fun v hc => by
      rcases v.2.2 with h | h
      · exact (mem_affineOpen_projMk v.1.2).mp h (congrFun hc 0)
      · exact (mem_affineOpen_projMk v.1.2).mp h (neg_eq_zero.mp (congrFun hc 1))
    have hEq : ((fun y : ↥S2 => pB_Y ⟨⟨y.1, y.2.1⟩, hU2 y.1 y.2⟩) ∘ projMkSub 5 S2) =
        fun v => projMk 1 ![v.1.1 3, -v.1.1 1] (hne v) :=
      funext fun v => pB_Y_eq_snd v.1.2 v.2.1 (hU2 _ v.2) (hne v)
    rw [hEq]
    exact (continuous_projMk 1).comp (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact (continuous_apply 3).comp (continuous_subtype_val.comp continuous_subtype_val)
      · dsimp; exact ((continuous_apply 1).comp
          (continuous_subtype_val.comp continuous_subtype_val)).neg) hne)
  have hm1 : Continuous (fun y : ↥W1 => (⟨y.1.1.1, y.1.1.2, y.2⟩ : ↥S1)) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hm2 : Continuous (fun y : ↥W2 => (⟨y.1.1.1, y.1.1.2, y.2⟩ : ↥S2)) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  rcases x.2 with ((h0 | h1) | h2) | h3
  · exact continuousAt_of_open_restrict h1open (Or.inl h0) (hcont1.comp hm1)
  · exact continuousAt_of_open_restrict h2open (Or.inr h1) (hcont2.comp hm2)
  · exact continuousAt_of_open_restrict h1open (Or.inr h2) (hcont1.comp hm1)
  · exact continuousAt_of_open_restrict h2open (Or.inl h3) (hcont2.comp hm2)

noncomputable def H_UY (t : unitInterval) : ↥(Y4 ∩ U_reg) → ↥U_Y :=
  liftProjSub
    (fun v hv hS =>
      let vt : Fin 6 → ℂ := ![v 0, v 1, v 2, v 3, (t.1 : ℂ) * v 4, 0]
      have hU : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        have hm := hS.2; simp only [U_reg, Set.mem_union, mem_affineOpen_projMk] at hm
        rcases hm with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have hne : vt ≠ 0 := fun hc => by
        rcases hU with h | h | h | h
        · exact h (congrFun hc 0)
        · exact h (congrFun hc 1)
        · exact h (congrFun hc 2)
        · exact h (congrFun hc 3)
      ⟨⟨projMk 5 vt hne, (mem_Y4_projMk hne).mpr ⟨((mem_Y4_projMk hv).mp hS.1).1, rfl⟩⟩, by
        change projMk 5 vt hne ∈ U_reg
        simp only [U_reg, Set.mem_union, mem_affineOpen_projMk]
        rcases hU with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h⟩)
    (fun v w _ _ _ _ c hvw => by
      apply Subtype.ext; apply Subtype.ext
      change projMk 5 _ _ = projMk 5 _ _; rw [projMk_eq_iff]
      refine ⟨c, funext fun i => ?_⟩
      fin_cases i
      · change (c : ℂ) * w 0 = v 0; exact hvw 0
      · change (c : ℂ) * w 1 = v 1; exact hvw 1
      · change (c : ℂ) * w 2 = v 2; exact hvw 2
      · change (c : ℂ) * w 3 = v 3; exact hvw 3
      · change (c : ℂ) * ((t.1 : ℂ) * w 4) = (t.1 : ℂ) * v 4; rw [← hvw 4]; ring
      · change (c : ℂ) * 0 = 0; ring)

lemma H_UY_projMk_val (t : unitInterval) {v : Fin 6 → ℂ} (hv : v ≠ 0)
    (hS : projMk 5 v hv ∈ Y4 ∩ U_reg)
    (hne : (![v 0, v 1, v 2, v 3, (t.1 : ℂ) * v 4, 0] : Fin 6 → ℂ) ≠ 0) :
    (H_UY t ⟨projMk 5 v hv, hS⟩).1.1 =
      projMk 5 ![v 0, v 1, v 2, v 3, (t.1 : ℂ) * v 4, 0] hne :=
  congrArg (fun x : ↥U_Y => x.1.1) (liftProjSub_projMk _ _ hv hS)

lemma continuous_H_UY : Continuous (fun p : unitInterval × ↥(Y4 ∩ U_reg) => H_UY p.1 p.2) := by
  rw [(isQuotientMap_prod_projMkSub unitInterval 5 (Y4 ∩ U_reg)).continuous_iff]
  have hne : ∀ p : unitInterval ×
      {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ Y4 ∩ U_reg},
      (![p.2.1.1 0, p.2.1.1 1, p.2.1.1 2, p.2.1.1 3, (p.1.1 : ℂ) * p.2.1.1 4, 0] :
        Fin 6 → ℂ) ≠ 0 := fun p hc => by
    have hm := p.2.2.2; simp only [U_reg, Set.mem_union, mem_affineOpen_projMk] at hm
    rcases hm with ((h | h) | h) | h
    · exact h (congrFun hc 0)
    · exact h (congrFun hc 1)
    · exact h (congrFun hc 2)
    · exact h (congrFun hc 3)
  have hEq : (fun p : unitInterval ×
      {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ Y4 ∩ U_reg} =>
      (H_UY p.1 (projMkSub 5 (Y4 ∩ U_reg) p.2)).1.1) =
      fun p => projMk 5 ![p.2.1.1 0, p.2.1.1 1, p.2.1.1 2, p.2.1.1 3,
        (p.1.1 : ℂ) * p.2.1.1 4, 0] (hne p) :=
    funext fun p => H_UY_projMk_val p.1 p.2.1.2 p.2.2 (hne p)
  have hval : Continuous (fun p : unitInterval ×
      {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ Y4 ∩ U_reg} =>
      (H_UY p.1 (projMkSub 5 (Y4 ∩ U_reg) p.2)).1.1) := by
    rw [hEq]
    have hv : ∀ j : Fin 6, Continuous (fun p : unitInterval ×
        {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ Y4 ∩ U_reg} => p.2.1.1 j) :=
      fun j => (continuous_apply j).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact (continuous_projMk 5).comp (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact hv 0
      · dsimp; exact hv 1
      · dsimp; exact hv 2
      · dsimp; exact hv 3
      · dsimp; exact (Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp continuous_fst)).mul (hv 4)
      · dsimp; exact continuous_const) hne)
  exact (hval.subtype_mk _).subtype_mk _

lemma H_UY_zero_eq_segre (x : ↥U_Y) :
    H_UY 0 ⟨x.1.1, x.1.2, x.2⟩ = segreY (pA_Y x, pB_Y x) := by
  obtain ⟨v, hv, hveq⟩ := exists_projMk x.1.1
  have hY : projMk 5 v hv ∈ Y4 := by rw [hveq]; exact x.1.2
  have hU : projMk 5 v hv ∈ U_reg := by rw [hveq]; exact x.2
  have hx_eq : x = ⟨⟨projMk 5 v hv, hY⟩, hU⟩ := Subtype.ext (Subtype.ext hveq.symm)
  rw [hx_eq]
  have hQ := ((mem_Y4_projMk hv).mp hY).1
  have hne0 : (![v 0, v 1, v 2, v 3, ((0 : unitInterval).1 : ℂ) * v 4, 0] : Fin 6 → ℂ) ≠ 0 := by
    intro hc
    simp only [U_reg, Set.mem_union, mem_affineOpen_projMk] at hU
    rcases hU with ((h | h) | h) | h
    · exact h (congrFun hc 0)
    · exact h (congrFun hc 1)
    · exact h (congrFun hc 2)
    · exact h (congrFun hc 3)
  apply Subtype.ext; apply Subtype.ext
  rw [H_UY_projMk_val 0 hv ⟨hY, hU⟩ hne0]
  simp only [U_reg, Set.mem_union, mem_affineOpen_projMk] at hU
  rcases hU with ((hv0 | hv1) | hv2) | hv3
  · have ha : (![v 0, -v 3] : Fin 2 → ℂ) ≠ 0 := fun hc => hv0 (congrFun hc 0)
    have hb : (![v 0, v 2] : Fin 2 → ℂ) ≠ 0 := fun hc => hv0 (congrFun hc 0)
    rw [pA_Y_eq_fst hv hY _ ha, pB_Y_eq_fst hv hY _ hb]
    change projMk 5 _ _ = projMk 5 _ _; rw [projMk_eq_iff]
    refine ⟨Units.mk0 (v 0)⁻¹ (inv_ne_zero hv0), funext fun i => ?_⟩
    fin_cases i
    · change (v 0)⁻¹ * (v 0 * v 0) = v 0; rw [← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
    · change (v 0)⁻¹ * (-v 3 * v 2) = v 1; rw [inv_mul_eq_iff_eq_mul₀ hv0]; linear_combination -hQ
    · change (v 0)⁻¹ * (v 0 * v 2) = v 2; rw [← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
    · change (v 0)⁻¹ * -(-v 3 * v 0) = v 3
      rw [inv_mul_eq_iff_eq_mul₀ hv0]; ring
    · change (v 0)⁻¹ * 0 = ((0 : ℝ) : ℂ) * v 4; simp
    · change (v 0)⁻¹ * 0 = 0; ring
  · have ha : (![v 2, v 1] : Fin 2 → ℂ) ≠ 0 := fun hc => hv1 (congrFun hc 1)
    have hb : (![v 3, -v 1] : Fin 2 → ℂ) ≠ 0 := fun hc => hv1 (neg_eq_zero.mp (congrFun hc 1))
    rw [pA_Y_eq_snd hv hY _ ha, pB_Y_eq_snd hv hY _ hb]
    change projMk 5 _ _ = projMk 5 _ _; rw [projMk_eq_iff]
    refine ⟨Units.mk0 (-v 1)⁻¹ (inv_ne_zero (neg_ne_zero.mpr hv1)), funext fun i => ?_⟩
    fin_cases i
    · change (-v 1)⁻¹ * (v 2 * v 3) = v 0
      rw [inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.mpr hv1)]; linear_combination hQ
    · change (-v 1)⁻¹ * (v 1 * -v 1) = v 1
      rw [inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.mpr hv1)]; ring
    · change (-v 1)⁻¹ * (v 2 * -v 1) = v 2
      rw [inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.mpr hv1)]; ring
    · change (-v 1)⁻¹ * -(v 1 * v 3) = v 3
      rw [inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.mpr hv1)]; ring
    · change (-v 1)⁻¹ * 0 = ((0 : ℝ) : ℂ) * v 4; simp
    · change (-v 1)⁻¹ * 0 = 0; ring
  · have ha : (![v 2, v 1] : Fin 2 → ℂ) ≠ 0 := fun hc => hv2 (congrFun hc 0)
    have hb : (![v 0, v 2] : Fin 2 → ℂ) ≠ 0 := fun hc => hv2 (congrFun hc 1)
    rw [pA_Y_eq_snd hv hY _ ha, pB_Y_eq_fst hv hY _ hb]
    change projMk 5 _ _ = projMk 5 _ _; rw [projMk_eq_iff]
    refine ⟨Units.mk0 (v 2)⁻¹ (inv_ne_zero hv2), funext fun i => ?_⟩
    fin_cases i
    · change (v 2)⁻¹ * (v 2 * v 0) = v 0; rw [← mul_assoc, inv_mul_cancel₀ hv2, one_mul]
    · change (v 2)⁻¹ * (v 1 * v 2) = v 1; rw [inv_mul_eq_iff_eq_mul₀ hv2]; ring
    · change (v 2)⁻¹ * (v 2 * v 2) = v 2; rw [← mul_assoc, inv_mul_cancel₀ hv2, one_mul]
    · change (v 2)⁻¹ * -(v 1 * v 0) = v 3; rw [inv_mul_eq_iff_eq_mul₀ hv2]; linear_combination -hQ
    · change (v 2)⁻¹ * 0 = ((0 : ℝ) : ℂ) * v 4; simp
    · change (v 2)⁻¹ * 0 = 0; ring
  · have ha : (![v 0, -v 3] : Fin 2 → ℂ) ≠ 0 := fun hc => hv3 (neg_eq_zero.mp (congrFun hc 1))
    have hb : (![v 3, -v 1] : Fin 2 → ℂ) ≠ 0 := fun hc => hv3 (congrFun hc 0)
    rw [pA_Y_eq_fst hv hY _ ha, pB_Y_eq_snd hv hY _ hb]
    change projMk 5 _ _ = projMk 5 _ _; rw [projMk_eq_iff]
    refine ⟨Units.mk0 (v 3)⁻¹ (inv_ne_zero hv3), funext fun i => ?_⟩
    fin_cases i
    · change (v 3)⁻¹ * (v 0 * v 3) = v 0; rw [inv_mul_eq_iff_eq_mul₀ hv3]; ring
    · change (v 3)⁻¹ * (-v 3 * -v 1) = v 1; rw [inv_mul_eq_iff_eq_mul₀ hv3]; ring
    · change (v 3)⁻¹ * (v 0 * -v 1) = v 2; rw [inv_mul_eq_iff_eq_mul₀ hv3]; linear_combination -hQ
    · change (v 3)⁻¹ * -(-v 3 * v 3) = v 3; rw [inv_mul_eq_iff_eq_mul₀ hv3]; ring
    · change (v 3)⁻¹ * 0 = ((0 : ℝ) : ℂ) * v 4; simp
    · change (v 3)⁻¹ * 0 = 0; ring

lemma segreY_right_inv (p : ComplexProj 1 × ComplexProj 1) :
    (pA_Y (segreY p), pB_Y (segreY p)) = p := by
  rcases p with ⟨pa, pb⟩
  obtain ⟨a, ha, rfl⟩ := exists_projMk pa
  obtain ⟨b, hb, rfl⟩ := exists_projMk pb
  refine Prod.ext ?_ ?_
  · by_cases hb0 : b 0 ≠ 0
    · have hne : (![a 0 * b 0, -(-(a 1 * b 0))] : Fin 2 → ℂ) ≠ 0 := fun hc =>
        ha (fin2_eq_zero ((mul_eq_zero.mp (congrFun hc 0)).resolve_right hb0)
          ((mul_eq_zero.mp (by simpa using congrFun hc 1)).resolve_right hb0))
      exact (pA_Y_eq_fst _ _ _ hne).trans ((projMk_eq_iff _ _).mpr
        ⟨Units.mk0 (b 0) hb0, funext fun i => by
          fin_cases i
          · change b 0 * a 0 = a 0 * b 0; ring
          · change b 0 * a 1 = -(-(a 1 * b 0)); ring⟩)
    · push Not at hb0
      have hb1 : b 1 ≠ 0 := fun h => hb (fin2_eq_zero hb0 h)
      have hne : (![a 0 * b 1, a 1 * b 1] : Fin 2 → ℂ) ≠ 0 := fun hc =>
        ha (fin2_eq_zero ((mul_eq_zero.mp (congrFun hc 0)).resolve_right hb1)
          ((mul_eq_zero.mp (congrFun hc 1)).resolve_right hb1))
      exact (pA_Y_eq_snd _ _ _ hne).trans ((projMk_eq_iff _ _).mpr
        ⟨Units.mk0 (b 1) hb1, funext fun i => by
          fin_cases i
          · change b 1 * a 0 = a 0 * b 1; ring
          · change b 1 * a 1 = a 1 * b 1; ring⟩)
  · by_cases ha0 : a 0 ≠ 0
    · have hne : (![a 0 * b 0, a 0 * b 1] : Fin 2 → ℂ) ≠ 0 := fun hc =>
        hb (fin2_eq_zero ((mul_eq_zero.mp (congrFun hc 0)).resolve_left ha0)
          ((mul_eq_zero.mp (congrFun hc 1)).resolve_left ha0))
      exact (pB_Y_eq_fst _ _ _ hne).trans ((projMk_eq_iff _ _).mpr
        ⟨Units.mk0 (a 0) ha0, funext fun i => by
          fin_cases i
          · change a 0 * b 0 = a 0 * b 0; rfl
          · change a 0 * b 1 = a 0 * b 1; rfl⟩)
    · push Not at ha0
      have ha1 : a 1 ≠ 0 := fun h => ha (fin2_eq_zero ha0 h)
      have hne : (![-(a 1 * b 0), -(a 1 * b 1)] : Fin 2 → ℂ) ≠ 0 := fun hc =>
        hb (fin2_eq_zero ((mul_eq_zero.mp (by simpa using congrFun hc 0)).resolve_left ha1)
          ((mul_eq_zero.mp (by simpa using congrFun hc 1)).resolve_left ha1))
      exact (pB_Y_eq_snd _ _ _ hne).trans ((projMk_eq_iff _ _).mpr
        ⟨Units.mk0 (-a 1) (neg_ne_zero.mpr ha1), funext fun i => by
          fin_cases i
          · change -a 1 * b 0 = -(a 1 * b 0); ring
          · change -a 1 * b 1 = -(a 1 * b 1); ring⟩)

abbrev toUY (x : ↥U_Y) : ↥(Y4 ∩ U_reg) := ⟨x.1.1, x.1.2, x.2⟩

lemma continuous_toUY : Continuous toUY :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

lemma continuous_H_UY_on_UY :
    Continuous (fun p : unitInterval × ↥U_Y => H_UY p.1 (toUY p.2)) := by
  have h := continuous_H_UY.comp (continuous_fst.prodMk (continuous_toUY.comp continuous_snd))
  exact h

lemma H_UY_one_eq_id (x : ↥U_Y) : H_UY 1 (toUY x) = x := by
  obtain ⟨v, hv, hveq⟩ := exists_projMk x.1.1
  have hY : projMk 5 v hv ∈ Y4 := by rw [hveq]; exact x.1.2
  have hU : projMk 5 v hv ∈ U_reg := by rw [hveq]; exact x.2
  have hx_eq : x = ⟨⟨projMk 5 v hv, hY⟩, hU⟩ := Subtype.ext (Subtype.ext hveq.symm)
  rw [hx_eq]
  have hv5 := ((mem_Y4_projMk hv).mp hY).2
  have hne1 : (![v 0, v 1, v 2, v 3, ((1 : unitInterval).1 : ℂ) * v 4, 0] : Fin 6 → ℂ) ≠ 0 := by
    intro hc
    exact hv (funext fun i => by
      fin_cases i
      · exact congrFun hc 0
      · exact congrFun hc 1
      · exact congrFun hc 2
      · exact congrFun hc 3
      · simpa using congrFun hc 4
      · exact hv5)
  apply Subtype.ext; apply Subtype.ext
  change (H_UY 1 ⟨projMk 5 v hv, hY, hU⟩).1.1 = projMk 5 v hv
  rw [H_UY_projMk_val 1 hv ⟨hY, hU⟩ hne1]
  exact projMk_congr _ _ (funext fun i => by fin_cases i <;> simp [hv5])

noncomputable def homotopyEquivUYCP1Prod :
    ContinuousMap.HomotopyEquiv ↥U_Y (ComplexProj 1 × ComplexProj 1) where
  toFun := ⟨fun x => (pA_Y x, pB_Y x), continuous_pA_Y.prodMk continuous_pB_Y⟩
  invFun := ⟨segreY, continuous_segreY⟩
  left_inv := ⟨{
    toFun := fun p => H_UY p.1 (toUY p.2)
    continuous_toFun := continuous_H_UY_on_UY
    map_zero_left := H_UY_zero_eq_segre
    map_one_left := H_UY_one_eq_id
  }⟩
  right_inv := by
    have hright : (⟨fun x => (pA_Y x, pB_Y x), continuous_pA_Y.prodMk continuous_pB_Y⟩ :
        C(↥U_Y, ComplexProj 1 × ComplexProj 1)).comp ⟨segreY, continuous_segreY⟩ =
        ContinuousMap.id _ := ContinuousMap.ext segreY_right_inv
    rw [hright]

lemma exists_gen_singHom_Y4_two :
    ∃ y₀ : SingHom ↥Y4 2, ∀ y : SingHom ↥Y4 2, ∃ c : ℚ, y = c • y₀ := by
  let sliceVec : {b : Fin 2 → ℂ // b ≠ 0} → Fin 6 → ℂ := fun b =>
    let r : ℂ := ((Complex.normSq (b.1 0) + Complex.normSq (b.1 1) : ℝ) : ℂ)
    ![(Complex.normSq (b.1 0) : ℂ) / r, (Complex.normSq (b.1 1) : ℂ) / r,
      starRingEnd ℂ (b.1 0) * b.1 1 / r, -(starRingEnd ℂ (b.1 1) * b.1 0) / r, 1, 0]
  have hslice_mem : ∀ b : {b : Fin 2 → ℂ // b ≠ 0},
      ∃ hne : sliceVec b ≠ 0,
        projMk 5 (sliceVec b) hne ∈ Y4 ∧
        projMk 5 (sliceVec b) hne ∈ U_reg ∧
        projMk 5 (sliceVec b) hne ∈ affineOpen 5 4 := fun b => by
    have hrne : ((Complex.normSq (b.1 0) + Complex.normSq (b.1 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq_pair_pos b.2))
    have hne : sliceVec b ≠ 0 := fun hc => one_ne_zero (congrFun hc 4)
    refine ⟨hne, (mem_Y4_projMk hne).mpr ⟨?_, rfl⟩, ?_,
      (mem_affineOpen_projMk hne).mpr one_ne_zero⟩
    · dsimp [sliceVec]
      have hc0 := Complex.mul_conj (b.1 0); have hc1 := Complex.mul_conj (b.1 1)
      field_simp [hrne]
      linear_combination -(b.1 0 * starRingEnd ℂ (b.1 0)) * hc1 -
        (Complex.normSq (b.1 1) : ℂ) * hc0
    · simp only [U_reg, Set.mem_union, mem_affineOpen_projMk]
      by_cases hb0 : b.1 0 ≠ 0
      · exact Or.inl (Or.inl (Or.inl (div_ne_zero
          (Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hb0))) hrne)))
      · push Not at hb0
        have hb1 : b.1 1 ≠ 0 := fun h => b.2 (fin2_eq_zero hb0 h)
        exact Or.inl (Or.inl (Or.inr (div_ne_zero
          (Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hb1))) hrne)))
  let sliceCP1 : ComplexProj 1 → ↥(U_Y ∩ V_Y) := fun p =>
    Quotient.liftOn p
      (fun b => ⟨⟨projMk 5 (sliceVec b) (hslice_mem b).1, (hslice_mem b).2.1⟩,
        (hslice_mem b).2.2.1, (hslice_mem b).2.2.2⟩)
      (fun b₁ b₂ ⟨c, hc⟩ => by
        apply Subtype.ext; apply Subtype.ext
        have hbc : ∀ j, (c : ℂ) * b₂.1 j = b₁.1 j := fun j => by
          simpa [Units.smul_def, smul_eq_mul] using congrFun hc j
        have hcns : (Complex.normSq (c : ℂ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr c.ne_zero))
        have hr1 : ((Complex.normSq (b₁.1 0) + Complex.normSq (b₁.1 1) : ℝ) : ℂ) =
            (Complex.normSq (c : ℂ) : ℂ) *
              ((Complex.normSq (b₂.1 0) + Complex.normSq (b₂.1 1) : ℝ) : ℂ) := by
          rw [← hbc 0, ← hbc 1, Complex.normSq_mul, Complex.normSq_mul]; push_cast; ring
        have hcc := Complex.mul_conj (c : ℂ)
        refine projMk_congr _ _ (funext fun i => ?_)
        fin_cases i
        · change (Complex.normSq (b₁.1 0) : ℂ) / _ = (Complex.normSq (b₂.1 0) : ℂ) / _
          rw [hr1, ← hbc 0, Complex.normSq_mul]; push_cast; rw [mul_div_mul_left _ _ hcns]
        · change (Complex.normSq (b₁.1 1) : ℂ) / _ = (Complex.normSq (b₂.1 1) : ℂ) / _
          rw [hr1, ← hbc 1, Complex.normSq_mul]; push_cast; rw [mul_div_mul_left _ _ hcns]
        · change starRingEnd ℂ (b₁.1 0) * b₁.1 1 / _ = starRingEnd ℂ (b₂.1 0) * b₂.1 1 / _
          rw [hr1, ← hbc 0, ← hbc 1, map_mul]
          have : starRingEnd ℂ (c : ℂ) * starRingEnd ℂ (b₂.1 0) * ((c : ℂ) * b₂.1 1) =
              (Complex.normSq (c : ℂ) : ℂ) * (starRingEnd ℂ (b₂.1 0) * b₂.1 1) := by
            linear_combination (starRingEnd ℂ (b₂.1 0) * b₂.1 1) * hcc
          rw [this, mul_div_mul_left _ _ hcns]
        · change -(starRingEnd ℂ (b₁.1 1) * b₁.1 0) / _ = -(starRingEnd ℂ (b₂.1 1) * b₂.1 0) / _
          rw [hr1, ← hbc 0, ← hbc 1, map_mul]
          have : -(starRingEnd ℂ (c : ℂ) * starRingEnd ℂ (b₂.1 1) * ((c : ℂ) * b₂.1 0)) =
              (Complex.normSq (c : ℂ) : ℂ) * (-(starRingEnd ℂ (b₂.1 1) * b₂.1 0)) := by
            linear_combination -(starRingEnd ℂ (b₂.1 1) * b₂.1 0) * hcc
          rw [this, mul_div_mul_left _ _ hcns]
        · rfl
        · rfl)
  have hslice_cont : Continuous sliceCP1 := by
    rw [(isQuotientMap_projMk 1).continuous_iff]
    have hr_cont : Continuous (fun b : {b : Fin 2 → ℂ // b ≠ 0} =>
        ((Complex.normSq (b.1 0) + Complex.normSq (b.1 1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((Complex.continuous_normSq.comp ((continuous_apply 0).comp continuous_subtype_val)).add
          (Complex.continuous_normSq.comp ((continuous_apply 1).comp continuous_subtype_val)))
    have hr_ne : ∀ b : {b : Fin 2 → ℂ // b ≠ 0},
        ((Complex.normSq (b.1 0) + Complex.normSq (b.1 1) : ℝ) : ℂ) ≠ 0 :=
      fun b => Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq_pair_pos b.2))
    have hvec : Continuous sliceVec := continuous_pi fun i => by
      have hb0 : Continuous (fun b : {b : Fin 2 → ℂ // b ≠ 0} => b.1 0) :=
        (continuous_apply 0).comp continuous_subtype_val
      have hb1 : Continuous (fun b : {b : Fin 2 → ℂ // b ≠ 0} => b.1 1) :=
        (continuous_apply 1).comp continuous_subtype_val
      fin_cases i
      · dsimp; exact (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hb0)).div
          hr_cont hr_ne
      · dsimp; exact (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hb1)).div
          hr_cont hr_ne
      · dsimp; exact ((Complex.continuous_conj.comp hb0).mul hb1).div hr_cont hr_ne
      · dsimp; exact (((Complex.continuous_conj.comp hb1).mul hb0).neg).div hr_cont hr_ne
      · dsimp; exact continuous_const
      · dsimp; exact continuous_const
    exact Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_projMk 5).comp (hvec.subtype_mk (fun b => (hslice_mem b).1))) _) _
  let iUV_U : ↥(U_Y ∩ V_Y) → ↥U_Y := fun x => ⟨x.1, x.2.1⟩
  have hiUV_U_cont : Continuous iUV_U := continuous_subtype_val.subtype_mk fun x => x.2.1
  have hsplit : ∀ p : ComplexProj 1, pB_Y (iUV_U (sliceCP1 p)) = p := fun p => by
    obtain ⟨b, hb, rfl⟩ := exists_projMk p
    have hrne : ((Complex.normSq (b 0) + Complex.normSq (b 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq_pair_pos hb))
    by_cases hb0 : b 0 ≠ 0
    · have hne0 : (![sliceVec ⟨b, hb⟩ 0, sliceVec ⟨b, hb⟩ 2] : Fin 2 → ℂ) ≠ 0 := fun hc =>
        (div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hb0))) hrne)
          (congrFun hc 0)
      refine (pB_Y_eq_fst (hslice_mem ⟨b, hb⟩).1 (hslice_mem ⟨b, hb⟩).2.1
        (hslice_mem ⟨b, hb⟩).2.2.1 hne0).trans ((projMk_eq_iff _ _).mpr ?_)
      refine ⟨Units.mk0 (starRingEnd ℂ (b 0) /
          ((Complex.normSq (b 0) + Complex.normSq (b 1) : ℝ) : ℂ))
        (div_ne_zero ((map_ne_zero _).mpr hb0) hrne), funext fun i => ?_⟩
      fin_cases i
      · change (starRingEnd ℂ (b 0) / _) * b 0 = (Complex.normSq (b 0) : ℂ) / _
        rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (b 0)), Complex.mul_conj]
      · change (starRingEnd ℂ (b 0) / _) * b 1 = starRingEnd ℂ (b 0) * b 1 / _
        rw [div_mul_eq_mul_div]
    · push Not at hb0
      have hb1 : b 1 ≠ 0 := fun h => hb (fin2_eq_zero hb0 h)
      have hne1 : (![sliceVec ⟨b, hb⟩ 3, -sliceVec ⟨b, hb⟩ 1] : Fin 2 → ℂ) ≠ 0 := fun hc =>
        (neg_ne_zero.mpr (div_ne_zero
          (Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hb1))) hrne))
          (congrFun hc 1)
      refine (pB_Y_eq_snd (hslice_mem ⟨b, hb⟩).1 (hslice_mem ⟨b, hb⟩).2.1
        (hslice_mem ⟨b, hb⟩).2.2.1 hne1).trans ((projMk_eq_iff _ _).mpr ?_)
      refine ⟨Units.mk0 (-starRingEnd ℂ (b 1) /
          ((Complex.normSq (b 0) + Complex.normSq (b 1) : ℝ) : ℂ))
        (div_ne_zero (neg_ne_zero.mpr ((map_ne_zero _).mpr hb1)) hrne), funext fun i => ?_⟩
      fin_cases i
      · change (-starRingEnd ℂ (b 1) / _) * b 0 = -(starRingEnd ℂ (b 1) * b 0) / _
        rw [hb0]; simp
      · change (-starRingEnd ℂ (b 1) / _) * b 1 = -((Complex.normSq (b 1) : ℂ) / _)
        rw [div_mul_eq_mul_div, neg_mul, neg_div, mul_comm (starRingEnd ℂ (b 1)), Complex.mul_conj]
  have hiUV_nonzero : ∃ w : SingHom ↥(U_Y ∩ V_Y) 2, singHomMap iUV_U hiUV_U_cont 2 w ≠ 0 := by
    let eCP1 : SingHom (ComplexProj 1) 2 ≃ₗ[ℚ] ℚ :=
      (singHomEquivOfHomeomorph complexProj1HomeoSphere2 2).trans
        (singHomSphereTop (n := 2) (by omega))
    let g := eCP1.symm 1
    have hg : g ≠ 0 := fun h => (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [g] using congrArg eCP1 h)
    refine ⟨singHomMap sliceCP1 hslice_cont 2 g, fun h0 => hg ?_⟩
    have hcomp : singHomMap (pB_Y ∘ (iUV_U ∘ sliceCP1))
        (continuous_pB_Y.comp (hiUV_U_cont.comp hslice_cont)) 2 g = g := by
      rw [singHomMap_congr_eq (continuous_pB_Y.comp (hiUV_U_cont.comp hslice_cont))
        continuous_id 2 hsplit, singHomMap_id, LinearMap.id_apply]
    rw [singHomMap_comp_apply pB_Y continuous_pB_Y (iUV_U ∘ sliceCP1)
        (hiUV_U_cont.comp hslice_cont),
      singHomMap_comp_apply iUV_U hiUV_U_cont sliceCP1 hslice_cont, h0, map_zero] at hcomp
    exact hcomp.symm
  have : Subsingleton (SingHom ↥(U_Y ∩ V_Y) 1) := subsingleton_singHom_UVY_one
  have : Subsingleton (SingHom ↥V_Y 2) := subsingleton_singHom_VY_two
  let jU : SingHom ↥U_Y 2 →ₗ[ℚ] SingHom ↥Y4 2 :=
    singHomMap (Subtype.val : ↥U_Y → ↥Y4) continuous_subtype_val 2
  have hjU_surj : Function.Surjective jU := by
    intro y
    have hmem : y ∈ LinearMap.range (mvSum U_Y V_Y 2) := by
      rw [mv_exact_at_Z isOpen_U_Y isOpen_V_Y U_Y_union_V_Y 1, LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    obtain ⟨⟨u, v⟩, huv⟩ := hmem
    refine ⟨u, ?_⟩
    have hv0 : v = 0 := Subsingleton.elim _ _
    rw [← huv, hv0]
    change jU u = jU u + singHomMap (Subtype.val : ↥V_Y → ↥Y4) continuous_subtype_val 2 0
    rw [map_zero, add_zero]
  obtain ⟨w, hw⟩ := hiUV_nonzero
  have hker_w : jU (singHomMap iUV_U hiUV_U_cont 2 w) = 0 := by
    have hmem : mvInc U_Y V_Y 2 w ∈ LinearMap.ker (mvSum U_Y V_Y 2) := by
      rw [← mv_exact_at_prod isOpen_U_Y isOpen_V_Y U_Y_union_V_Y 2]; exact ⟨w, rfl⟩
    rw [LinearMap.mem_ker] at hmem
    have hv0 : (mvInc U_Y V_Y 2 w).2 = 0 := Subsingleton.elim _ _
    change jU (singHomMap iUV_U hiUV_U_cont 2 w) +
      singHomMap (Subtype.val : ↥V_Y → ↥Y4) continuous_subtype_val 2 (mvInc U_Y V_Y 2 w).2 = 0
      at hmem
    rw [hv0, map_zero, add_zero] at hmem; exact hmem
  let eUY_Q2 : SingHom ↥U_Y 2 ≃ₗ[ℚ] ℚ × ℚ :=
    (singHomEquivOfHomotopyEquiv homotopyEquivUYCP1Prod 2).trans
      ((singHomEquivOfHomeomorph
          (complexProj1HomeoSphere2.prodCongr complexProj1HomeoSphere2) 2).trans
        ((singHomProdSphereGe (Sphere 2) (le_refl 2)).trans
          ((singHomSphereTop (n := 2) (by omega)).prodCongr
            (singHomSphereZero (n := 2) (by omega)))))
  let q : ℚ × ℚ →ₗ[ℚ] SingHom ↥Y4 2 := jU.comp eUY_Q2.symm.toLinearMap
  have hq_surj : Function.Surjective q := hjU_surj.comp eUY_Q2.symm.surjective
  let v₀ : ℚ × ℚ := eUY_Q2 (singHomMap iUV_U hiUV_U_cont 2 w)
  have hv₀_ne : v₀ ≠ 0 := fun h => hw (by simpa [v₀] using congrArg eUY_Q2.symm h)
  have hqv₀ : q v₀ = 0 := by simp [q, v₀, hker_w]
  by_cases hv2 : v₀.2 ≠ 0
  · refine ⟨q (1, 0), fun y => ?_⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := hq_surj y
    refine ⟨a - (b / v₀.2) * v₀.1, ?_⟩
    have hdec : (a, b) = (a - (b / v₀.2) * v₀.1) • ((1 : ℚ), (0 : ℚ)) + (b / v₀.2) • v₀ := by
      apply Prod.ext
      · simp
      · simp [div_mul_cancel₀ _ hv2]
    rw [hdec, map_add, map_smul, map_smul, hqv₀, smul_zero, add_zero]
  · push Not at hv2
    have hv1 : v₀.1 ≠ 0 := fun h => hv₀_ne (Prod.ext h hv2)
    refine ⟨q (0, 1), fun y => ?_⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := hq_surj y
    refine ⟨b, ?_⟩
    have hdec : (a, b) = b • ((0 : ℚ), (1 : ℚ)) + (a / v₀.1) • v₀ := by
      apply Prod.ext
      · simp [div_mul_cancel₀ _ hv1]
      · simp [hv2]
    rw [hdec, map_add, map_smul, map_smul, hqv₀, smul_zero, add_zero]

lemma singHom_prod_sphere3_decomp (w : SingHom (Sphere 3 × Sphere 3) 3) :
    w = singHomMap (fun a : Sphere 3 => (a, baseSphere 3))
          (continuous_id.prodMk continuous_const) 3
          (singHomMap Prod.fst continuous_fst 3 w) +
        singHomMap (fun b : Sphere 3 => (baseSphere 3, b))
          (continuous_const.prodMk continuous_id) 3
          (singHomMap Prod.snd continuous_snd 3 w) := by
  let i₁ : Sphere 3 → Sphere 3 × Sphere 3 := fun a => (a, baseSphere 3)
  let i₂ : Sphere 3 → Sphere 3 × Sphere 3 := fun b => (baseSphere 3, b)
  have hi₁ : Continuous i₁ := continuous_id.prodMk continuous_const
  have hi₂ : Continuous i₂ := continuous_const.prodMk continuous_id
  let p₁ := singHomMap (Prod.fst : Sphere 3 × Sphere 3 → Sphere 3) continuous_fst 3
  let p₂ := singHomMap (Prod.snd : Sphere 3 × Sphere 3 → Sphere 3) continuous_snd 3
  have hp₁i₁ : ∀ x, p₁ (singHomMap i₁ hi₁ 3 x) = x := fun x => by
    rw [← singHomMap_comp_apply,
      singHomMap_congr_eq (continuous_fst.comp hi₁) continuous_id 3 (fun _ => rfl),
      singHomMap_id, LinearMap.id_apply]
  have hp₂i₂ : ∀ x, p₂ (singHomMap i₂ hi₂ 3 x) = x := fun x => by
    rw [← singHomMap_comp_apply,
      singHomMap_congr_eq (continuous_snd.comp hi₂) continuous_id 3 (fun _ => rfl),
      singHomMap_id, LinearMap.id_apply]
  have hp₁i₂ : ∀ x, p₁ (singHomMap i₂ hi₂ 3 x) = 0 := fun x => by
    rw [← singHomMap_comp_apply,
      singHomMap_const_succ (continuous_fst.comp hi₂) (baseSphere 3) (fun _ => rfl) 2,
      LinearMap.zero_apply]
  have hp₂i₁ : ∀ x, p₂ (singHomMap i₁ hi₁ 3 x) = 0 := fun x => by
    rw [← singHomMap_comp_apply,
      singHomMap_const_succ (continuous_snd.comp hi₁) (baseSphere 3) (fun _ => rfl) 2,
      LinearMap.zero_apply]
  let u := w - singHomMap i₁ hi₁ 3 (p₁ w) - singHomMap i₂ hi₂ 3 (p₂ w)
  have hu1 : p₁ u = 0 := by simp [u, hp₁i₁, hp₁i₂]
  have hu2 : p₂ u = 0 := by simp [u, hp₂i₁, hp₂i₂]
  let eK : LinearMap.ker p₁ ≃ₗ[ℚ] ℚ :=
    (kerProdSphere_ge (Sphere 3) 3 3 (le_refl 3)).trans (singHomSphereZero (n := 3) (by omega))
  let g := (singHomSphereTop (n := 3) (by omega)).symm 1
  have hg : g ≠ 0 := fun h => (one_ne_zero : (1 : ℚ) ≠ 0)
    (by simpa [g] using congrArg (singHomSphereTop (n := 3) (by omega)) h)
  let k₀ : LinearMap.ker p₁ := ⟨singHomMap i₂ hi₂ 3 g, LinearMap.mem_ker.mpr (hp₁i₂ g)⟩
  have hk₀_ne : eK k₀ ≠ 0 := fun h => hg (by
    have hk0 : k₀ = 0 := by simpa using congrArg eK.symm h
    have hval : singHomMap i₂ hi₂ 3 g = 0 := congrArg Subtype.val hk0
    rw [← hp₂i₂ g, hval, map_zero])
  have hu_eq : (⟨u, LinearMap.mem_ker.mpr hu1⟩ : LinearMap.ker p₁) =
      (eK ⟨u, LinearMap.mem_ker.mpr hu1⟩ / eK k₀) • k₀ := by
    apply eK.injective; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hk₀_ne]
  have hcu : (eK ⟨u, LinearMap.mem_ker.mpr hu1⟩ / eK k₀) • g = 0 := by
    let c : ℚ := eK ⟨u, LinearMap.mem_ker.mpr hu1⟩ / eK k₀
    have hval : u = c • singHomMap i₂ hi₂ 3 g := congrArg Subtype.val hu_eq
    have h2 := congrArg p₂ hval
    rw [hu2, map_smul, hp₂i₂ g] at h2
    exact h2.symm
  have hc0 : eK ⟨u, LinearMap.mem_ker.mpr hu1⟩ / eK k₀ = 0 :=
    (smul_eq_zero.mp hcu).resolve_right hg
  have hu0 : u = 0 := by
    have := congrArg Subtype.val hu_eq; rw [hc0, zero_smul] at this; exact this
  exact sub_eq_zero.mp (by simpa [u, sub_sub] using hu0)

abbrev O1_Q : Set ↥Q4 := {x | x.1 ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5}
abbrev O2_Q : Set ↥Q4 := {x | x.1 ∈ affineOpen 5 0 ∪ affineOpen 5 2 ∪ affineOpen 5 4}

lemma isOpen_O1_Q : IsOpen O1_Q :=
  (((isOpen_affineOpen 5 1).union (isOpen_affineOpen 5 3)).union (isOpen_affineOpen 5 5)).preimage
    continuous_subtype_val

lemma isOpen_O2_Q : IsOpen O2_Q :=
  (((isOpen_affineOpen 5 0).union (isOpen_affineOpen 5 2)).union (isOpen_affineOpen 5 4)).preimage
    continuous_subtype_val

lemma O1_Q_union_O2_Q : O1_Q ∪ O2_Q = Set.univ := by
  ext ⟨p, _⟩
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨v, hv, rfl⟩ := exists_projMk p
  change projMk 5 v hv ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5 ∨
    projMk 5 v hv ∈ affineOpen 5 0 ∪ affineOpen 5 2 ∪ affineOpen 5 4
  simp only [Set.mem_union, mem_affineOpen_projMk]
  by_contra h; push Not at h
  exact hv (funext fun i => by
    fin_cases i
    · exact h.2.1.1
    · exact h.1.1.1
    · exact h.2.1.2
    · exact h.1.1.2
    · exact h.2.2
    · exact h.1.2)

noncomputable def homotopyEquivO1CP2 : ContinuousMap.HomotopyEquiv ↥O1_Q (ComplexProj 2) := by
  let S : Set (ComplexProj 5) := Q4 ∩ (affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5)
  let rS : ↥S → ComplexProj 2 :=
    liftProjSub
      (fun v hv hS => projMk 2 ![v 1, v 3, v 5] (fun hc => by
        rcases hS.2 with (h | h) | h
        · exact (mem_affineOpen_projMk hv).mp h (congrFun hc 0)
        · exact (mem_affineOpen_projMk hv).mp h (congrFun hc 1)
        · exact (mem_affineOpen_projMk hv).mp h (congrFun hc 2)))
      (fun v w _ _ _ _ c hvw => by
        rw [projMk_eq_iff]
        refine ⟨c, funext fun i => ?_⟩
        fin_cases i
        · change (c : ℂ) * w 1 = v 1; exact hvw 1
        · change (c : ℂ) * w 3 = v 3; exact hvw 3
        · change (c : ℂ) * w 5 = v 5; exact hvw 5)
  have hrS_cont : Continuous rS := by
    rw [(isQuotientMap_projMkSub 5 S).continuous_iff]
    have hne : ∀ v : {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S},
        (![v.1.1 1, v.1.1 3, v.1.1 5] : Fin 3 → ℂ) ≠ 0 := fun v hc => by
      rcases v.2.2 with (h | h) | h
      · exact (mem_affineOpen_projMk v.1.2).mp h (congrFun hc 0)
      · exact (mem_affineOpen_projMk v.1.2).mp h (congrFun hc 1)
      · exact (mem_affineOpen_projMk v.1.2).mp h (congrFun hc 2)
    have hEq : (rS ∘ projMkSub 5 S) =
        fun v => projMk 2 ![v.1.1 1, v.1.1 3, v.1.1 5] (hne v) :=
      funext fun v => by
        change rS ⟨projMk 5 v.1.1 v.1.2, v.2⟩ = _
        exact liftProjSub_projMk (S := S) _ _ v.1.2 v.2
    rw [hEq]
    have hvec : Continuous (fun v : {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S} =>
        (![v.1.1 1, v.1.1 3, v.1.1 5] : Fin 3 → ℂ)) :=
      continuous_vec3
        ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val))
        ((continuous_apply 3).comp (continuous_subtype_val.comp continuous_subtype_val))
        ((continuous_apply 5).comp (continuous_subtype_val.comp continuous_subtype_val))
    exact (continuous_projMk 2).comp (hvec.subtype_mk hne)
  let iCP : ComplexProj 2 → ↥O1_Q := fun p =>
    Quotient.liftOn p
      (fun a =>
        let v : Fin 6 → ℂ := ![0, a.1 0, 0, a.1 1, 0, a.1 2]
        have hne : v ≠ 0 := fun hc =>
          a.2 (fin3_eq_zero (congrFun hc 1) (congrFun hc 3) (congrFun hc 5))
        ⟨⟨projMk 5 v hne, (mem_Q4_projMk hne).mpr (by dsimp [v]; ring)⟩, by
          change projMk 5 v hne ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5
          simp only [Set.mem_union, mem_affineOpen_projMk]
          by_contra h; push Not at h
          exact a.2 (fin3_eq_zero h.1.1 h.1.2 h.2)⟩)
      (fun a b ⟨c, hc⟩ => by
        apply Subtype.ext; apply Subtype.ext
        change projMk 5 _ _ = projMk 5 _ _; rw [projMk_eq_iff]
        have hab : ∀ j, (c : ℂ) * b.1 j = a.1 j := fun j => by
          simpa [Units.smul_def, smul_eq_mul] using congrFun hc j
        refine ⟨c, funext fun i => ?_⟩
        fin_cases i
        · change (c : ℂ) * 0 = 0; ring
        · change (c : ℂ) * b.1 0 = a.1 0; exact hab 0
        · change (c : ℂ) * 0 = 0; ring
        · change (c : ℂ) * b.1 1 = a.1 1; exact hab 1
        · change (c : ℂ) * 0 = 0; ring
        · change (c : ℂ) * b.1 2 = a.1 2; exact hab 2)
  have hiCP_cont : Continuous iCP := by
    rw [(isQuotientMap_projMk 2).continuous_iff]
    have hvec : Continuous (fun a : {a : Fin 3 → ℂ // a ≠ 0} =>
        (![(0 : ℂ), a.1 0, (0 : ℂ), a.1 1, (0 : ℂ), a.1 2] : Fin 6 → ℂ)) :=
      continuous_vec6
        continuous_const
        ((continuous_apply 0).comp continuous_subtype_val)
        continuous_const
        ((continuous_apply 1).comp continuous_subtype_val)
        continuous_const
        ((continuous_apply 2).comp continuous_subtype_val)
    exact Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_projMk 5).comp (hvec.subtype_mk
        (fun a hc => a.2 (fin3_eq_zero (congrFun hc 1) (congrFun hc 3) (congrFun hc 5))))) _) _
  let Hfun (t : unitInterval) : ↥S → ↥O1_Q :=
    liftProjSub
      (fun v hv hS =>
        let vt : Fin 6 → ℂ :=
          ![(t.1 : ℂ) * v 0, v 1, (t.1 : ℂ) * v 2, v 3, (t.1 : ℂ) * v 4, v 5]
        have hO : v 1 ≠ 0 ∨ v 3 ≠ 0 ∨ v 5 ≠ 0 := by
          have hm := hS.2; simp only [Set.mem_union, mem_affineOpen_projMk] at hm
          rcases hm with (h | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hne : vt ≠ 0 := fun hc => by
          rcases hO with h | h | h
          · exact h (congrFun hc 1)
          · exact h (congrFun hc 3)
          · exact h (congrFun hc 5)
        ⟨⟨projMk 5 vt hne, (mem_Q4_projMk hne).mpr (by
          dsimp [vt]; linear_combination (t.1 : ℂ) * ((mem_Q4_projMk hv).mp hS.1))⟩, by
          change projMk 5 vt hne ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5
          simp only [Set.mem_union, mem_affineOpen_projMk]
          rcases hO with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h⟩)
      (fun v w _ _ _ _ c hvw => by
        apply Subtype.ext; apply Subtype.ext
        change projMk 5 _ _ = projMk 5 _ _; rw [projMk_eq_iff]
        refine ⟨c, funext fun i => ?_⟩
        fin_cases i
        · change (c : ℂ) * ((t.1 : ℂ) * w 0) = (t.1 : ℂ) * v 0; rw [← hvw 0]; ring
        · change (c : ℂ) * w 1 = v 1; exact hvw 1
        · change (c : ℂ) * ((t.1 : ℂ) * w 2) = (t.1 : ℂ) * v 2; rw [← hvw 2]; ring
        · change (c : ℂ) * w 3 = v 3; exact hvw 3
        · change (c : ℂ) * ((t.1 : ℂ) * w 4) = (t.1 : ℂ) * v 4; rw [← hvw 4]; ring
        · change (c : ℂ) * w 5 = v 5; exact hvw 5)
  have hH_cont : Continuous (fun p : unitInterval × ↥S => Hfun p.1 p.2) := by
    rw [(isQuotientMap_prod_projMkSub unitInterval 5 S).continuous_iff]
    have hne : ∀ p : unitInterval × {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S},
        (![(p.1.1 : ℂ) * p.2.1.1 0, p.2.1.1 1, (p.1.1 : ℂ) * p.2.1.1 2, p.2.1.1 3,
          (p.1.1 : ℂ) * p.2.1.1 4, p.2.1.1 5] : Fin 6 → ℂ) ≠ 0 := fun p hc => by
      rcases p.2.2.2 with (h | h) | h
      · exact (mem_affineOpen_projMk p.2.1.2).mp h (congrFun hc 1)
      · exact (mem_affineOpen_projMk p.2.1.2).mp h (congrFun hc 3)
      · exact (mem_affineOpen_projMk p.2.1.2).mp h (congrFun hc 5)
    have hEq : (fun p : unitInterval × {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S} =>
        (Hfun p.1 (projMkSub 5 S p.2)).1.1) =
        fun p => projMk 5 ![(p.1.1 : ℂ) * p.2.1.1 0, p.2.1.1 1, (p.1.1 : ℂ) * p.2.1.1 2,
          p.2.1.1 3, (p.1.1 : ℂ) * p.2.1.1 4, p.2.1.1 5] (hne p) :=
      funext fun p => congrArg (fun x : ↥O1_Q => x.1.1) (liftProjSub_projMk _ _ p.2.1.2 p.2.2)
    have hval : Continuous (fun p : unitInterval ×
        {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S} =>
        (Hfun p.1 (projMkSub 5 S p.2)).1.1) := by
      rw [hEq]
      have ht : Continuous (fun p : unitInterval ×
          {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S} => (p.1.1 : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      have hv : ∀ j : Fin 6, Continuous (fun p : unitInterval ×
          {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S} => p.2.1.1 j) :=
        fun j => (continuous_apply j).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      exact (continuous_projMk 5).comp (Continuous.subtype_mk (continuous_pi fun i => by
        fin_cases i
        · dsimp; exact ht.mul (hv 0)
        · dsimp; exact hv 1
        · dsimp; exact ht.mul (hv 2)
        · dsimp; exact hv 3
        · dsimp; exact ht.mul (hv 4)
        · dsimp; exact hv 5) hne)
    exact (hval.subtype_mk _).subtype_mk _
  let toS : ↥O1_Q → ↥S := fun x => ⟨x.1.1, x.1.2, x.2⟩
  have htoS : Continuous toS := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hright : (⟨rS ∘ toS, hrS_cont.comp htoS⟩ : C(↥O1_Q, ComplexProj 2)).comp
      ⟨iCP, hiCP_cont⟩ = ContinuousMap.id _ := by
    ext p
    obtain ⟨a, ha, rfl⟩ := exists_projMk p
    have hne : (![0, a 0, 0, a 1, 0, a 2] : Fin 6 → ℂ) ≠ 0 :=
      fun hc => ha (fin3_eq_zero (congrFun hc 1) (congrFun hc 3) (congrFun hc 5))
    have hr : rS (toS (iCP (projMk 2 a ha))) = projMk 2 ![a 0, a 1, a 2] (fun hc =>
        ha (fin3_eq_zero (congrFun hc 0) (congrFun hc 1) (congrFun hc 2))) :=
      liftProjSub_projMk _ _ hne _
    exact hr.trans (projMk_congr _ _ (funext fun i => by fin_cases i <;> rfl))
  exact {
    toFun := ⟨rS ∘ toS, hrS_cont.comp htoS⟩
    invFun := ⟨iCP, hiCP_cont⟩
    left_inv := ⟨{
      toFun := fun p => Hfun p.1 (toS p.2)
      continuous_toFun := hH_cont.comp (continuous_fst.prodMk (htoS.comp continuous_snd))
      map_zero_left := fun x => by
        obtain ⟨v, hv, hveq⟩ := exists_projMk x.1.1
        have hQ : projMk 5 v hv ∈ Q4 := by rw [hveq]; exact x.1.2
        have hO : projMk 5 v hv ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5 := by
          rw [hveq]; exact x.2
        have hx_eq : x = ⟨⟨projMk 5 v hv, hQ⟩, hO⟩ := Subtype.ext (Subtype.ext hveq.symm)
        rw [hx_eq]; apply Subtype.ext; apply Subtype.ext
        have hne1 : (![v 1, v 3, v 5] : Fin 3 → ℂ) ≠ 0 := fun hc => by
          rcases hO with (h | h) | h
          · exact (mem_affineOpen_projMk hv).mp h (congrFun hc 0)
          · exact (mem_affineOpen_projMk hv).mp h (congrFun hc 1)
          · exact (mem_affineOpen_projMk hv).mp h (congrFun hc 2)
        have hne0 : (![((0 : unitInterval).1 : ℂ) * v 0, v 1, ((0 : unitInterval).1 : ℂ) * v 2,
            v 3, ((0 : unitInterval).1 : ℂ) * v 4, v 5] : Fin 6 → ℂ) ≠ 0 := fun hc =>
          hne1 (fin3_eq_zero (congrFun hc 1) (congrFun hc 3) (congrFun hc 5))
        have h1 : (Hfun 0 ⟨projMk 5 v hv, hQ, hO⟩).1.1 = projMk 5 _ hne0 :=
          congrArg (fun y : ↥O1_Q => y.1.1) (liftProjSub_projMk (S := S) _ _ hv ⟨hQ, hO⟩)
        have h2 : rS ⟨projMk 5 v hv, hQ, hO⟩ = projMk 2 ![v 1, v 3, v 5] hne1 :=
          liftProjSub_projMk (S := S) _ _ hv ⟨hQ, hO⟩
        change (Hfun 0 ⟨projMk 5 v hv, hQ, hO⟩).1.1 = (iCP (rS ⟨projMk 5 v hv, hQ, hO⟩)).1.1
        rw [h1, h2]
        exact projMk_congr _ _ (funext fun i => by fin_cases i <;> simp)
      map_one_left := fun x => by
        obtain ⟨v, hv, hveq⟩ := exists_projMk x.1.1
        have hQ : projMk 5 v hv ∈ Q4 := by rw [hveq]; exact x.1.2
        have hO : projMk 5 v hv ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5 := by
          rw [hveq]; exact x.2
        have hx_eq : x = ⟨⟨projMk 5 v hv, hQ⟩, hO⟩ := Subtype.ext (Subtype.ext hveq.symm)
        rw [hx_eq]; apply Subtype.ext; apply Subtype.ext
        have hne1 : (![((1 : unitInterval).1 : ℂ) * v 0, v 1, ((1 : unitInterval).1 : ℂ) * v 2,
            v 3, ((1 : unitInterval).1 : ℂ) * v 4, v 5] : Fin 6 → ℂ) ≠ 0 := fun hc => by
          rcases hO with (h | h) | h
          · exact (mem_affineOpen_projMk hv).mp h (congrFun hc 1)
          · exact (mem_affineOpen_projMk hv).mp h (congrFun hc 3)
          · exact (mem_affineOpen_projMk hv).mp h (congrFun hc 5)
        have h1 : (Hfun 1 ⟨projMk 5 v hv, hQ, hO⟩).1.1 = projMk 5 _ hne1 :=
          congrArg (fun y : ↥O1_Q => y.1.1) (liftProjSub_projMk (S := S) _ _ hv ⟨hQ, hO⟩)
        change (Hfun 1 ⟨projMk 5 v hv, hQ, hO⟩).1.1 = projMk 5 v hv
        rw [h1]
        exact projMk_congr _ _ (funext fun i => by fin_cases i <;> simp)
    }⟩
    right_inv := by rw [hright]
  }

noncomputable def homeoO2O1 : ↥O2_Q ≃ₜ ↥O1_Q := by
  let swapV : (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun v => ![v 1, v 0, v 3, v 2, v 5, v 4]
  have hinv : ∀ v, swapV (swapV v) = v := fun v => funext fun i => by fin_cases i <;> rfl
  let swapP : ComplexProj 5 → ComplexProj 5 := fun p =>
    Quotient.liftOn p
      (fun v => projMk 5 (swapV v.1)
        (fun hc => v.2 (by rw [← hinv v.1, hc]; funext i; fin_cases i <;> rfl)))
      (fun v w ⟨c, hc⟩ => by
        rw [projMk_eq_iff]
        have hvw : ∀ j, (c : ℂ) * w.1 j = v.1 j := fun j => by
          simpa [Units.smul_def, smul_eq_mul] using congrFun hc j
        refine ⟨c, funext fun i => ?_⟩
        fin_cases i
        · change (c : ℂ) * w.1 1 = v.1 1; exact hvw 1
        · change (c : ℂ) * w.1 0 = v.1 0; exact hvw 0
        · change (c : ℂ) * w.1 3 = v.1 3; exact hvw 3
        · change (c : ℂ) * w.1 2 = v.1 2; exact hvw 2
        · change (c : ℂ) * w.1 5 = v.1 5; exact hvw 5
        · change (c : ℂ) * w.1 4 = v.1 4; exact hvw 4)
  have hswap_cont : Continuous swapP := by
    rw [(isQuotientMap_projMk 5).continuous_iff]
    have hvec : Continuous (fun v : {v : Fin 6 → ℂ // v ≠ 0} => swapV v.1) :=
      continuous_vec6
        ((continuous_apply 1).comp continuous_subtype_val)
        ((continuous_apply 0).comp continuous_subtype_val)
        ((continuous_apply 3).comp continuous_subtype_val)
        ((continuous_apply 2).comp continuous_subtype_val)
        ((continuous_apply 5).comp continuous_subtype_val)
        ((continuous_apply 4).comp continuous_subtype_val)
    exact (continuous_projMk 5).comp (hvec.subtype_mk
      (fun v hc => v.2 (by rw [← hinv v.1, hc]; funext i; fin_cases i <;> rfl)))
  have hswap_inv : ∀ p, swapP (swapP p) = p := fun p => by
    obtain ⟨v, hv, rfl⟩ := exists_projMk p; exact projMk_congr _ _ (hinv v)
  have hswap_Q : ∀ {p}, p ∈ Q4 → swapP p ∈ Q4 := fun {p} hp => by
    obtain ⟨v, hv, rfl⟩ := exists_projMk p
    exact (mem_Q4_projMk _).mpr (by dsimp [swapV]; linear_combination (mem_Q4_projMk hv).mp hp)
  have hswap_O21 : ∀ {p}, p ∈ affineOpen 5 0 ∪ affineOpen 5 2 ∪ affineOpen 5 4 →
      swapP p ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5 := fun {p} hp => by
    obtain ⟨v, hv, rfl⟩ := exists_projMk p
    change projMk 5 (swapV v) _ ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5
    simp only [Set.mem_union, mem_affineOpen_projMk] at hp ⊢
    rcases hp with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hswap_O12 : ∀ {p}, p ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5 →
      swapP p ∈ affineOpen 5 0 ∪ affineOpen 5 2 ∪ affineOpen 5 4 := fun {p} hp => by
    obtain ⟨v, hv, rfl⟩ := exists_projMk p
    change projMk 5 (swapV v) _ ∈ affineOpen 5 0 ∪ affineOpen 5 2 ∪ affineOpen 5 4
    simp only [Set.mem_union, mem_affineOpen_projMk] at hp ⊢
    rcases hp with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  exact {
    toFun := fun x => ⟨⟨swapP x.1.1, hswap_Q x.1.2⟩, hswap_O21 x.2⟩
    invFun := fun x => ⟨⟨swapP x.1.1, hswap_Q x.1.2⟩, hswap_O12 x.2⟩
    left_inv := fun x => Subtype.ext (Subtype.ext (hswap_inv x.1.1))
    right_inv := fun x => Subtype.ext (Subtype.ext (hswap_inv x.1.1))
    continuous_toFun :=
      ((hswap_cont.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
    continuous_invFun :=
      ((hswap_cont.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  }

abbrev E12p : Set (ComplexProj 5) :=
  {p ∈ Q4 | p ∉ affineOpen 5 0 ∧
    p ∈ affineOpen 5 2 ∪ affineOpen 5 4 ∧
    p ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5}

abbrev C1_E : Set ↥E12p := {x | x.1 ∈ affineOpen 5 2}
abbrev C2_E : Set ↥E12p := {x | x.1 ∈ affineOpen 5 4}

lemma isOpen_C1_E : IsOpen C1_E := (isOpen_affineOpen 5 2).preimage continuous_subtype_val
lemma isOpen_C2_E : IsOpen C2_E := (isOpen_affineOpen 5 4).preimage continuous_subtype_val

lemma C1_E_union_C2_E : C1_E ∪ C2_E = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
  exact x.2.2.2.1

noncomputable def homeoC1E : ↥C1_E ≃ₜ {w : Fin 2 → ℂ // w ≠ 0} × ℂ := by
  let toFun : ↥C1_E → {w : Fin 2 → ℂ // w ≠ 0} × ℂ := fun x =>
    let w := affineHomeo 5 2 ⟨x.1.1, x.2⟩
    (⟨![w 1, w 4], fun hc => by
      have hw1 : w 1 = 0 := congrFun hc 0; have hw4 : w 4 = 0 := congrFun hc 1
      have hQ := (mem_Q4_affineEmbed 2 w).mp (by rw [affineEmbed_affineHomeo 2 x.2]; exact x.1.2.1)
      have h0 := insertNth_eq_succAbove (N := 5) 2 0 0 (by decide) w
      have h1 := insertNth_eq_succAbove (N := 5) 2 1 1 (by decide) w
      have h2 : (2 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w 2 = 1 :=
        Fin.insertNth_apply_same _ _ _
      have h3 := insertNth_eq_succAbove (N := 5) 2 2 3 (by decide) w
      have h4 := insertNth_eq_succAbove (N := 5) 2 3 4 (by decide) w
      have h5 := insertNth_eq_succAbove (N := 5) 2 4 5 (by decide) w
      dsimp only at hQ; rw [h0, h1, h2, h3, h4, h5, hw1, hw4] at hQ
      have hw2 : w 2 = 0 := by linear_combination hQ
      have hO := x.1.2.2.2.2
      rw [← affineEmbed_affineHomeo 2 x.2, affineEmbed_eq_projMk] at hO
      simp only [Set.mem_union, mem_affineOpen_projMk] at hO
      rcases hO with (ha | hb) | hc'
      · exact ha (h1.trans hw1)
      · exact hb (h3.trans hw2)
      · exact hc' (h5.trans hw4)⟩, w 3)
  let invFun : {w : Fin 2 → ℂ // w ≠ 0} × ℂ → ↥C1_E := fun p =>
    let v : Fin 5 → ℂ := ![0, p.1.1 0, -(p.2 * p.1.1 1), p.2, p.1.1 1]
    have h0 := insertNth_eq_succAbove (N := 5) 2 0 0 (by decide) v
    have h1 := insertNth_eq_succAbove (N := 5) 2 1 1 (by decide) v
    have h2 : (2 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) v 2 = 1 :=
      Fin.insertNth_apply_same _ _ _
    have h3 := insertNth_eq_succAbove (N := 5) 2 2 3 (by decide) v
    have h4 := insertNth_eq_succAbove (N := 5) 2 3 4 (by decide) v
    have h5 := insertNth_eq_succAbove (N := 5) 2 4 5 (by decide) v
    ⟨⟨affineEmbed 5 2 v,
      (mem_Q4_affineEmbed 2 v).mpr (by dsimp only; rw [h0, h1, h2, h3, h4, h5]; dsimp [v]; ring),
      by rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h0]; simp [v],
      Or.inl (by rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h2]; exact one_ne_zero),
      by rw [affineEmbed_eq_projMk]; simp only [Set.mem_union, mem_affineOpen_projMk]
         by_contra h; push Not at h
         exact p.1.2 (fin2_eq_zero (h1.symm.trans h.1.1) (h5.symm.trans h.2))⟩,
     by change affineEmbed 5 2 v ∈ affineOpen 5 2
        rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h2]; exact one_ne_zero⟩
  have hleft : ∀ x, invFun (toFun x) = x := fun x => by
    apply Subtype.ext; apply Subtype.ext
    let w := affineHomeo 5 2 ⟨x.1.1, x.2⟩
    have h0 := insertNth_eq_succAbove (N := 5) 2 0 0 (by decide) w
    have h1 := insertNth_eq_succAbove (N := 5) 2 1 1 (by decide) w
    have h2 : (2 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w 2 = 1 :=
      Fin.insertNth_apply_same _ _ _
    have h3 := insertNth_eq_succAbove (N := 5) 2 2 3 (by decide) w
    have h4 := insertNth_eq_succAbove (N := 5) 2 3 4 (by decide) w
    have h5 := insertNth_eq_succAbove (N := 5) 2 4 5 (by decide) w
    have hw0 : w 0 = 0 := by
      have hx0 := x.1.2.2.1
      rw [← affineEmbed_affineHomeo 2 x.2, affineEmbed_eq_projMk, mem_affineOpen_projMk,
        not_not] at hx0
      exact h0.symm.trans hx0
    have hQ := (mem_Q4_affineEmbed 2 w).mp (by rw [affineEmbed_affineHomeo 2 x.2]; exact x.1.2.1)
    dsimp only at hQ; rw [h0, h1, h2, h3, h4, h5, hw0] at hQ
    change affineEmbed 5 2 _ = x.1.1; rw [← affineEmbed_affineHomeo 2 x.2]
    congr 1; funext i; fin_cases i
    · exact hw0.symm
    · rfl
    · change -(w 3 * w 4) = w 2; linear_combination -hQ
    · rfl
    · rfl
  have hright : ∀ p, toFun (invFun p) = p := fun p => by
    have hval : affineHomeo 5 2 ⟨(invFun p).1.1, (invFun p).2⟩ =
        ![0, p.1.1 0, -(p.2 * p.1.1 1), p.2, p.1.1 1] :=
      (affineHomeo 5 2).apply_symm_apply _
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
    · change (![affineHomeo 5 2 ⟨(invFun p).1.1, (invFun p).2⟩ 1,
        affineHomeo 5 2 ⟨(invFun p).1.1, (invFun p).2⟩ 4] : Fin 2 → ℂ) i = p.1.1 i
      rw [hval]; fin_cases i <;> rfl
    · change affineHomeo 5 2 ⟨(invFun p).1.1, (invFun p).2⟩ 3 = p.2; rw [hval]; rfl
  have hcont_to : Continuous toFun := by
    have hw : Continuous (fun x : ↥C1_E => affineHomeo 5 2 ⟨x.1.1, x.2⟩) :=
      (affineHomeo 5 2).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact (continuous_apply 1).comp hw
      · dsimp; exact (continuous_apply 4).comp hw) _).prodMk ((continuous_apply 3).comp hw)
  have hcont_inv : Continuous invFun := by
    have hvec : Continuous (fun p : {w : Fin 2 → ℂ // w ≠ 0} × ℂ =>
        ![(0 : ℂ), p.1.1 0, -(p.2 * p.1.1 1), p.2, p.1.1 1]) :=
      continuous_pi fun i => by
        fin_cases i
        · dsimp; exact continuous_const
        · dsimp; exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
        · dsimp; exact (continuous_snd.mul
            ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst))).neg
        · dsimp; exact continuous_snd
        · dsimp; exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
    exact ((continuous_subtype_val.comp
      ((affineHomeo 5 2).symm.continuous.comp hvec)).subtype_mk _).subtype_mk _
  exact {
    toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
    continuous_toFun := hcont_to, continuous_invFun := hcont_inv
  }

lemma homeoC1E_snd (x : ↥C1_E) : (homeoC1E x).2 = affineHomeo 5 2 ⟨x.1.1, x.2⟩ 3 := rfl
lemma homeoC1E_symm_val (p : {w : Fin 2 → ℂ // w ≠ 0} × ℂ) :
    (homeoC1E.symm p).1.1 = affineEmbed 5 2 ![0, p.1.1 0, -(p.2 * p.1.1 1), p.2, p.1.1 1] := rfl

noncomputable def homeoC2E : ↥C2_E ≃ₜ {w : Fin 2 → ℂ // w ≠ 0} × ℂ := by
  let toFun : ↥C2_E → {w : Fin 2 → ℂ // w ≠ 0} × ℂ := fun x =>
    let w := affineHomeo 5 4 ⟨x.1.1, x.2⟩
    (⟨![w 1, w 3], fun hc => by
      have hw1 : w 1 = 0 := congrFun hc 0; have hw3 : w 3 = 0 := congrFun hc 1
      have hQ := (mem_Q4_affineEmbed 4 w).mp (by rw [affineEmbed_affineHomeo 4 x.2]; exact x.1.2.1)
      have h0 := insertNth_eq_succAbove (N := 5) 4 0 0 (by decide) w
      have h1 := insertNth_eq_succAbove (N := 5) 4 1 1 (by decide) w
      have h2 := insertNth_eq_succAbove (N := 5) 4 2 2 (by decide) w
      have h3 := insertNth_eq_succAbove (N := 5) 4 3 3 (by decide) w
      have h4 : (4 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w 4 = 1 :=
        Fin.insertNth_apply_same _ _ _
      have h5 := insertNth_eq_succAbove (N := 5) 4 4 5 (by decide) w
      dsimp only at hQ; rw [h0, h1, h2, h3, h4, h5, hw1, hw3] at hQ
      have hw4 : w 4 = 0 := by linear_combination hQ
      have hO := x.1.2.2.2.2
      rw [← affineEmbed_affineHomeo 4 x.2, affineEmbed_eq_projMk] at hO
      simp only [Set.mem_union, mem_affineOpen_projMk] at hO
      rcases hO with (ha | hb) | hc'
      · exact ha (h1.trans hw1)
      · exact hb (h3.trans hw3)
      · exact hc' (h5.trans hw4)⟩, w 2)
  let invFun : {w : Fin 2 → ℂ // w ≠ 0} × ℂ → ↥C2_E := fun p =>
    let v : Fin 5 → ℂ := ![0, p.1.1 0, p.2, p.1.1 1, -(p.2 * p.1.1 1)]
    have h0 := insertNth_eq_succAbove (N := 5) 4 0 0 (by decide) v
    have h1 := insertNth_eq_succAbove (N := 5) 4 1 1 (by decide) v
    have h2 := insertNth_eq_succAbove (N := 5) 4 2 2 (by decide) v
    have h3 := insertNth_eq_succAbove (N := 5) 4 3 3 (by decide) v
    have h4 : (4 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) v 4 = 1 :=
      Fin.insertNth_apply_same _ _ _
    have h5 := insertNth_eq_succAbove (N := 5) 4 4 5 (by decide) v
    ⟨⟨affineEmbed 5 4 v,
      (mem_Q4_affineEmbed 4 v).mpr (by dsimp only; rw [h0, h1, h2, h3, h4, h5]; dsimp [v]; ring),
      by rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h0]; simp [v],
      Or.inr (by rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h4]; exact one_ne_zero),
      by rw [affineEmbed_eq_projMk]; simp only [Set.mem_union, mem_affineOpen_projMk]
         by_contra h; push Not at h
         exact p.1.2 (fin2_eq_zero (h1.symm.trans h.1.1) (h3.symm.trans h.1.2))⟩,
     by change affineEmbed 5 4 v ∈ affineOpen 5 4
        rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h4]; exact one_ne_zero⟩
  have hleft : ∀ x, invFun (toFun x) = x := fun x => by
    apply Subtype.ext; apply Subtype.ext
    let w := affineHomeo 5 4 ⟨x.1.1, x.2⟩
    have h0 := insertNth_eq_succAbove (N := 5) 4 0 0 (by decide) w
    have h1 := insertNth_eq_succAbove (N := 5) 4 1 1 (by decide) w
    have h2 := insertNth_eq_succAbove (N := 5) 4 2 2 (by decide) w
    have h3 := insertNth_eq_succAbove (N := 5) 4 3 3 (by decide) w
    have h4 : (4 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w 4 = 1 :=
      Fin.insertNth_apply_same _ _ _
    have h5 := insertNth_eq_succAbove (N := 5) 4 4 5 (by decide) w
    have hw0 : w 0 = 0 := by
      have hx0 := x.1.2.2.1
      rw [← affineEmbed_affineHomeo 4 x.2, affineEmbed_eq_projMk, mem_affineOpen_projMk,
        not_not] at hx0
      exact h0.symm.trans hx0
    have hQ := (mem_Q4_affineEmbed 4 w).mp (by rw [affineEmbed_affineHomeo 4 x.2]; exact x.1.2.1)
    dsimp only at hQ; rw [h0, h1, h2, h3, h4, h5, hw0] at hQ
    change affineEmbed 5 4 _ = x.1.1; rw [← affineEmbed_affineHomeo 4 x.2]
    congr 1; funext i; fin_cases i
    · exact hw0.symm
    · rfl
    · rfl
    · rfl
    · change -(w 2 * w 3) = w 4; linear_combination -hQ
  have hright : ∀ p, toFun (invFun p) = p := fun p => by
    have hval : affineHomeo 5 4 ⟨(invFun p).1.1, (invFun p).2⟩ =
        ![0, p.1.1 0, p.2, p.1.1 1, -(p.2 * p.1.1 1)] :=
      (affineHomeo 5 4).apply_symm_apply _
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
    · change (![affineHomeo 5 4 ⟨(invFun p).1.1, (invFun p).2⟩ 1,
        affineHomeo 5 4 ⟨(invFun p).1.1, (invFun p).2⟩ 3] : Fin 2 → ℂ) i = p.1.1 i
      rw [hval]; fin_cases i <;> rfl
    · change affineHomeo 5 4 ⟨(invFun p).1.1, (invFun p).2⟩ 2 = p.2; rw [hval]; rfl
  have hcont_to : Continuous toFun := by
    have hw : Continuous (fun x : ↥C2_E => affineHomeo 5 4 ⟨x.1.1, x.2⟩) :=
      (affineHomeo 5 4).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact (continuous_apply 1).comp hw
      · dsimp; exact (continuous_apply 3).comp hw) _).prodMk ((continuous_apply 2).comp hw)
  have hcont_inv : Continuous invFun := by
    have hvec : Continuous (fun p : {w : Fin 2 → ℂ // w ≠ 0} × ℂ =>
        ![(0 : ℂ), p.1.1 0, p.2, p.1.1 1, -(p.2 * p.1.1 1)]) :=
      continuous_pi fun i => by
        fin_cases i
        · dsimp; exact continuous_const
        · dsimp; exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
        · dsimp; exact continuous_snd
        · dsimp; exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
        · dsimp; exact (continuous_snd.mul
            ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst))).neg
    exact ((continuous_subtype_val.comp
      ((affineHomeo 5 4).symm.continuous.comp hvec)).subtype_mk _).subtype_mk _
  exact {
    toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
    continuous_toFun := hcont_to, continuous_invFun := hcont_inv
  }

lemma homeoC2E_fst (x : ↥C2_E) :
    (homeoC2E x).1.1 = ![affineHomeo 5 4 ⟨x.1.1, x.2⟩ 1, affineHomeo 5 4 ⟨x.1.1, x.2⟩ 3] := rfl

lemma singHom_E12p_from_C12 :
    Subsingleton (SingHom ↥E12p 4) ∧
    Function.Injective
      (singHomMap (Subtype.val : ↥C1_E → ↥E12p) continuous_subtype_val 3) := by
  have hC12_ne : ∀ x : ↥(C1_E ∩ C2_E), (homeoC1E ⟨x.1, x.2.1⟩).2 ≠ 0 := fun x hc => by
    have hx4 : x.1.1 ∈ affineOpen 5 4 := x.2.2
    let w := affineHomeo 5 2 ⟨x.1.1, x.2.1⟩
    have h4 := insertNth_eq_succAbove (N := 5) 2 3 4 (by decide) w
    rw [← affineEmbed_affineHomeo 2 x.2.1, affineEmbed_eq_projMk, mem_affineOpen_projMk] at hx4
    exact hx4 (h4.trans ((homeoC1E_snd ⟨x.1, x.2.1⟩).symm.trans hc))
  have hinv_C2 : ∀ p : {w : Fin 2 → ℂ // w ≠ 0} × {z : ℂ // z ≠ 0},
      (homeoC1E.symm (p.1, p.2.1)).1 ∈ C2_E := fun p => by
    show (homeoC1E.symm (p.1, p.2.1)).1.1 ∈ affineOpen 5 4
    rw [homeoC1E_symm_val, affineEmbed_eq_projMk, mem_affineOpen_projMk]
    have h4 := insertNth_eq_succAbove (N := 5) 2 3 4 (by decide)
      ![0, p.1.1 0, -(p.2.1 * p.1.1 1), p.2.1, p.1.1 1]
    rw [h4]; exact p.2.2
  let eC12 : ↥(C1_E ∩ C2_E) ≃ₜ {w : Fin 2 → ℂ // w ≠ 0} × {z : ℂ // z ≠ 0} := {
    toFun := fun x => ((homeoC1E ⟨x.1, x.2.1⟩).1, ⟨(homeoC1E ⟨x.1, x.2.1⟩).2, hC12_ne x⟩)
    invFun := fun p => ⟨(homeoC1E.symm (p.1, p.2.1)).1, (homeoC1E.symm (p.1, p.2.1)).2, hinv_C2 p⟩
    left_inv := fun x => by apply Subtype.ext; simp
    right_inv := fun p => by
      have h := homeoC1E.apply_symm_apply (p.1, p.2.1)
      exact Prod.ext (by simp [h])
        (Subtype.ext (by simp [h]))
    continuous_toFun :=
      (continuous_fst.comp (homeoC1E.continuous.comp
        (continuous_subtype_val.subtype_mk fun x => x.2.1))).prodMk
        (Continuous.subtype_mk (continuous_snd.comp (homeoC1E.continuous.comp
          (continuous_subtype_val.subtype_mk fun x => x.2.1))) _)
    continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
      (homeoC1E.symm.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)))) _
  }
  let heC1 : ContinuousMap.HomotopyEquiv ↥C1_E (Sphere 3) :=
    ContinuousMap.HomotopyEquiv.trans homeoC1E.toHomotopyEquiv
      (ContinuousMap.HomotopyEquiv.trans
        (homotopyEquivProdContractible {w : Fin 2 → ℂ // w ≠ 0} ℂ 0) c2HomEquivS3)
  let heC2 : ContinuousMap.HomotopyEquiv ↥C2_E (Sphere 3) :=
    ContinuousMap.HomotopyEquiv.trans homeoC2E.toHomotopyEquiv
      (ContinuousMap.HomotopyEquiv.trans
        (homotopyEquivProdContractible {w : Fin 2 → ℂ // w ≠ 0} ℂ 0) c2HomEquivS3)
  let heC12 : ContinuousMap.HomotopyEquiv ↥(C1_E ∩ C2_E) (Sphere 3 × Sphere 1) :=
    ContinuousMap.HomotopyEquiv.trans eC12.toHomotopyEquiv
      (homotopyEquivProdCongr c2HomEquivS3 c1HomEquivS1)
  have : Subsingleton (SingHom ↥C1_E 4) := by
    have := singHomSphereSubsingleton (n := 3) (k := 4) (by omega) (by omega) (by omega)
    exact (singHomEquivOfHomotopyEquiv heC1 4).toEquiv.subsingleton
  have : Subsingleton (SingHom ↥C2_E 4) := by
    have := singHomSphereSubsingleton (n := 3) (k := 4) (by omega) (by omega) (by omega)
    exact (singHomEquivOfHomotopyEquiv heC2 4).toEquiv.subsingleton
  have hfst_bij : Function.Bijective
      (singHomMap (Prod.fst : Sphere 3 × Sphere 1 → Sphere 3) continuous_fst 3) := by
    have : Subsingleton (SingHom (Sphere 3) 2) :=
      singHomSphereSubsingleton (n := 3) (k := 2) (by omega) (by omega) (by omega)
    have : Subsingleton
        (LinearMap.ker (singHomMap (Prod.fst : Sphere 3 × Sphere 1 → Sphere 3) continuous_fst 3)) :=
      (kerProdSphere_ge (Sphere 3) 1 3 (by omega)).toEquiv.subsingleton
    let eS := singHomProdSplit (A := Sphere 3) (B := Sphere 1) (baseSphere 1) 3
    constructor
    · intro x y hxy; apply eS.injective; exact Prod.ext hxy (Subsingleton.elim _ _)
    · intro a; exact ⟨eS.symm (a, 0), congrArg Prod.fst (eS.apply_symm_apply (a, 0))⟩
  let i1 : ↥(C1_E ∩ C2_E) → ↥C1_E := fun x => ⟨x.1, x.2.1⟩
  let i2 : ↥(C1_E ∩ C2_E) → ↥C2_E := fun x => ⟨x.1, x.2.2⟩
  have hi1 : Continuous i1 := continuous_subtype_val.subtype_mk fun x => x.2.1
  have hi2 : Continuous i2 := continuous_subtype_val.subtype_mk fun x => x.2.2
  have hi1_bij : Function.Bijective (singHomMap i1 hi1 3) := by
    have hcomp : (singHomEquivOfHomotopyEquiv heC1 3).toLinearMap.comp (singHomMap i1 hi1 3) =
        (singHomMap Prod.fst continuous_fst 3).comp
          (singHomEquivOfHomotopyEquiv heC12 3).toLinearMap := by
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, singHomEquivOfHomotopyEquiv_apply,
        ← singHomMap_comp_apply]
      rw [singHomMap_congr_eq (heC1.toFun.continuous.comp hi1)
        (continuous_fst.comp heC12.toFun.continuous) 3 (fun _ => rfl)]
    have hbij : Function.Bijective
        ((singHomEquivOfHomotopyEquiv heC1 3).toLinearMap.comp (singHomMap i1 hi1 3)) := by
      rw [hcomp]; exact hfst_bij.comp (singHomEquivOfHomotopyEquiv heC12 3).bijective
    exact ⟨fun x y h => hbij.1 (by simp [h]), fun y => by
      obtain ⟨x, hx⟩ := hbij.2 (singHomEquivOfHomotopyEquiv heC1 3 y)
      exact ⟨x, (singHomEquivOfHomotopyEquiv heC1 3).injective hx⟩⟩
  let s : Sphere 3 → ↥(C1_E ∩ C2_E) := fun a => eC12.symm (s3ToC2 a, ⟨1, one_ne_zero⟩)
  have hs_cont : Continuous s :=
    eC12.symm.continuous.comp (continuous_s3ToC2.prodMk continuous_const)
  have hs_bij : Function.Bijective (singHomMap s hs_cont 3) := by
    have hleft : ∀ a : Sphere 3, heC1.toFun (i1 (s a)) = a := fun a => by
      change c2ToS3 (eC12 (eC12.symm (s3ToC2 a, ⟨1, one_ne_zero⟩))).1 = a
      rw [eC12.apply_symm_apply]; exact c2ToS3_s3ToC2 a
    have hcomp : ((singHomEquivOfHomotopyEquiv heC1 3).toLinearMap.comp
        (singHomMap i1 hi1 3)).comp (singHomMap s hs_cont 3) = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, singHomEquivOfHomotopyEquiv_apply,
        ← singHomMap_comp_apply, LinearMap.id_apply]
      rw [singHomMap_congr_eq (heC1.toFun.continuous.comp (hi1.comp hs_cont))
        continuous_id 3 hleft, singHomMap_id, LinearMap.id_apply]
    have hLbij := (singHomEquivOfHomotopyEquiv heC1 3).bijective.comp hi1_bij
    constructor
    · intro x y h
      have := congrArg ((singHomEquivOfHomotopyEquiv heC1 3).toLinearMap.comp
        (singHomMap i1 hi1 3)) h
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply,
        LinearMap.id_apply] at this
      exact this
    · intro z
      let a := ((singHomEquivOfHomotopyEquiv heC1 3).toLinearMap.comp (singHomMap i1 hi1 3)) z
      refine ⟨a, hLbij.1 ?_⟩
      change (((singHomEquivOfHomotopyEquiv heC1 3).toLinearMap.comp
        (singHomMap i1 hi1 3)).comp (singHomMap s hs_cont 3)) a = a
      rw [hcomp, LinearMap.id_apply]
  let invS3 : Sphere 3 → Sphere 3 := fun a =>
    ⟨![a.1 0, a.1 1, -a.1 2, -a.1 3], by
      have ha := a.2; rw [Fin.sum_univ_four] at ha ⊢; dsimp; simp only [neg_sq]; exact ha⟩
  have hinvS3_cont : Continuous invS3 :=
    Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact (continuous_apply 0).comp continuous_subtype_val
      · dsimp; exact (continuous_apply 1).comp continuous_subtype_val
      · dsimp; exact ((continuous_apply 2).comp continuous_subtype_val).neg
      · dsimp; exact ((continuous_apply 3).comp continuous_subtype_val).neg) _
  have hinvS3_eq : ∀ a : Sphere 3, heC2.toFun (i2 (s a)) = invS3 a := fun a => by
    let u := (s3ToC2 a).1
    have hpt : (i2 (s a)).1.1 = affineEmbed 5 4 ![0, u 0, 1, -u 1, u 1] := by
      let v1 : Fin 5 → ℂ := ![0, u 0, -(1 * u 1), 1, u 1]
      let v2 : Fin 5 → ℂ := ![0, u 0, 1, -u 1, u 1]
      have a0 := insertNth_eq_succAbove (N := 5) 2 0 0 (by decide) v1
      have a1 := insertNth_eq_succAbove (N := 5) 2 1 1 (by decide) v1
      have a2 : (2 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) v1 2 = 1 :=
        Fin.insertNth_apply_same _ _ _
      have a3 := insertNth_eq_succAbove (N := 5) 2 2 3 (by decide) v1
      have a4 := insertNth_eq_succAbove (N := 5) 2 3 4 (by decide) v1
      have a5 := insertNth_eq_succAbove (N := 5) 2 4 5 (by decide) v1
      have b0 := insertNth_eq_succAbove (N := 5) 4 0 0 (by decide) v2
      have b1 := insertNth_eq_succAbove (N := 5) 4 1 1 (by decide) v2
      have b2 := insertNth_eq_succAbove (N := 5) 4 2 2 (by decide) v2
      have b3 := insertNth_eq_succAbove (N := 5) 4 3 3 (by decide) v2
      have b4 : (4 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) v2 4 = 1 :=
        Fin.insertNth_apply_same _ _ _
      have b5 := insertNth_eq_succAbove (N := 5) 4 4 5 (by decide) v2
      show (homeoC1E.symm (s3ToC2 a, 1)).1.1 = affineEmbed 5 4 v2
      rw [homeoC1E_symm_val, affineEmbed_eq_projMk, affineEmbed_eq_projMk]
      refine projMk_congr _ _ (funext fun j => ?_)
      fin_cases j
      · exact a0.trans b0.symm
      · exact a1.trans b1.symm
      · exact a2.trans b2.symm
      · exact a3.trans ((by simp [v1, v2] : v1 2 = v2 3).trans b3.symm)
      · exact a4.trans b4.symm
      · exact a5.trans b5.symm
    have hw : (homeoC2E (i2 (s a))).1.1 = ![u 0, -u 1] := by
      have haff : affineHomeo 5 4 ⟨(i2 (s a)).1.1, (i2 (s a)).2⟩ =
          ![0, u 0, 1, -u 1, u 1] := by
        have : (⟨(i2 (s a)).1.1, (i2 (s a)).2⟩ : ↥(affineOpen 5 4)) =
            (affineHomeo 5 4).symm ![0, u 0, 1, -u 1, u 1] := Subtype.ext hpt
        rw [this, (affineHomeo 5 4).apply_symm_apply]
      rw [homeoC2E_fst, haff]; funext j; fin_cases j <;> rfl
    have hnorm : Complex.normSq ((homeoC2E (i2 (s a))).1.1 0) +
        Complex.normSq ((homeoC2E (i2 (s a))).1.1 1) = 1 := by
      rw [hw]; dsimp; rw [Complex.normSq_neg]; exact s3ToC2_normSq a
    apply Subtype.ext; funext j
    change (c2ToS3 (homeoC2E (i2 (s a))).1).1 j = (invS3 a).1 j
    dsimp only [c2ToS3]; rw [hnorm, Real.sqrt_one, hw]
    fin_cases j <;> simp [invS3, u, s3ToC2]
  have hi2_inj : Function.Injective (singHomMap i2 hi2 3) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := hs_bij.2 x; obtain ⟨b, rfl⟩ := hs_bij.2 y
    congr 1
    have h1 := congrArg (singHomMap heC2.toFun heC2.toFun.continuous 3) hxy
    rw [← singHomMap_comp_apply, ← singHomMap_comp_apply,
      ← singHomMap_comp_apply, ← singHomMap_comp_apply,
      singHomMap_congr_eq ((heC2.toFun.continuous.comp hi2).comp hs_cont)
        hinvS3_cont 3 hinvS3_eq] at h1
    have h2 := congrArg (singHomMap invS3 hinvS3_cont 3) h1
    rw [← singHomMap_comp_apply, ← singHomMap_comp_apply,
      singHomMap_congr_eq (hinvS3_cont.comp hinvS3_cont) continuous_id 3
        (fun p => Subtype.ext (funext fun i => by fin_cases i <;> simp [invS3])),
      singHomMap_id, LinearMap.id_apply, LinearMap.id_apply] at h2
    exact h2
  constructor
  · have hker : LinearMap.ker (mvInc C1_E C2_E 3) = ⊥ := by
      rw [LinearMap.ker_eq_bot]; intro x y hxy; exact hi1_bij.1 (congrArg Prod.fst hxy)
    have hbd : mvBoundary isOpen_C1_E isOpen_C2_E C1_E_union_C2_E 3 = 0 := by
      refine LinearMap.ext fun z => ?_
      have hmem : mvBoundary isOpen_C1_E isOpen_C2_E C1_E_union_C2_E 3 z ∈
          LinearMap.ker (mvInc C1_E C2_E 3) := by
        rw [← mv_exact_at_UV isOpen_C1_E isOpen_C2_E C1_E_union_C2_E 3]; exact ⟨z, rfl⟩
      rw [hker, Submodule.mem_bot] at hmem; rw [LinearMap.zero_apply]; exact hmem
    have hsurj : Function.Surjective (mvSum C1_E C2_E 4) := by
      rw [← LinearMap.range_eq_top, mv_exact_at_Z isOpen_C1_E isOpen_C2_E C1_E_union_C2_E 3, hbd]
      exact LinearMap.ker_zero
    exact ⟨fun a b => by
      obtain ⟨u, rfl⟩ := hsurj a; obtain ⟨v, rfl⟩ := hsurj b; rw [Subsingleton.elim u v]⟩
  · intro x y hxy
    have hmem : (x - y, (0 : SingHom ↥C2_E 3)) ∈ LinearMap.ker (mvSum C1_E C2_E 3) := by
      rw [LinearMap.mem_ker]
      change singHomMap (Subtype.val : ↥C1_E → ↥E12p) _ 3 (x - y) +
        singHomMap (Subtype.val : ↥C2_E → ↥E12p) _ 3 0 = 0
      rw [map_sub, map_zero, add_zero, sub_eq_zero]; exact hxy
    rw [← mv_exact_at_prod isOpen_C1_E isOpen_C2_E C1_E_union_C2_E 3] at hmem
    obtain ⟨w, hw⟩ := hmem
    have hw0 : w = 0 := hi2_inj ((neg_eq_zero.mp (congrArg Prod.snd hw)).trans (map_zero _).symm)
    have hw1 : x - y = 0 := by
      have := congrArg Prod.fst hw; rw [hw0, map_zero] at this; exact this.symm
    exact sub_eq_zero.mp hw1

abbrev A1_E : Set ↥E12p := {x | x.1 ∈ affineOpen 5 3 ∪ affineOpen 5 5}
abbrev A2_E : Set ↥E12p := {x | x.1 ∈ affineOpen 5 1}

lemma isOpen_A1_E : IsOpen A1_E :=
  ((isOpen_affineOpen 5 3).union (isOpen_affineOpen 5 5)).preimage continuous_subtype_val

lemma isOpen_A2_E : IsOpen A2_E := (isOpen_affineOpen 5 1).preimage continuous_subtype_val

lemma A1_E_union_A2_E : A1_E ∪ A2_E = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases x.2.2.2.2 with (h1 | h3) | h5
  · exact Or.inr h1
  · exact Or.inl (Or.inl h3)
  · exact Or.inl (Or.inr h5)

lemma singHom_A2E_incl_zero :
    singHomMap (Subtype.val : ↥A2_E → ↥E12p) continuous_subtype_val 3 = 0 := by
  let toA2 : ↥A2_E → {u : Fin 2 → ℂ // u ≠ 0} × ℂ := fun x =>
    let w := affineHomeo 5 1 ⟨x.1.1, x.2⟩
    let D : ℂ := ((Complex.normSq (w 1) + Complex.normSq (w 3) : ℝ) : ℂ)
    (⟨![w 1, w 3], fun hc => by
      have hw1 : w 1 = 0 := congrFun hc 0; have hw3 : w 3 = 0 := congrFun hc 1
      have h2 := insertNth_eq_succAbove (N := 5) 1 1 2 (by decide) w
      have h4 := insertNth_eq_succAbove (N := 5) 1 3 4 (by decide) w
      have hO := x.1.2.2.2.1
      rw [← affineEmbed_affineHomeo 1 x.2, affineEmbed_eq_projMk] at hO
      simp only [Set.mem_union, mem_affineOpen_projMk] at hO
      rcases hO with ha | hb
      · exact ha (h2.trans hw1)
      · exact hb (h4.trans hw3)⟩,
     (starRingEnd ℂ (w 1) * w 4 - starRingEnd ℂ (w 3) * w 2) / D)
  let invA2 : {u : Fin 2 → ℂ // u ≠ 0} × ℂ → ↥A2_E := fun p =>
    let v : Fin 5 → ℂ := ![0, p.1.1 0, -(p.2 * p.1.1 1), p.1.1 1, p.2 * p.1.1 0]
    have h0 := insertNth_eq_succAbove (N := 5) 1 0 0 (by decide) v
    have h1 : (1 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) v 1 = 1 :=
      Fin.insertNth_apply_same _ _ _
    have h2 := insertNth_eq_succAbove (N := 5) 1 1 2 (by decide) v
    have h3 := insertNth_eq_succAbove (N := 5) 1 2 3 (by decide) v
    have h4 := insertNth_eq_succAbove (N := 5) 1 3 4 (by decide) v
    have h5 := insertNth_eq_succAbove (N := 5) 1 4 5 (by decide) v
    ⟨⟨affineEmbed 5 1 v,
      (mem_Q4_affineEmbed 1 v).mpr (by dsimp only; rw [h0, h1, h2, h3, h4, h5]; dsimp [v]; ring),
      by rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h0]; simp [v],
      by rw [affineEmbed_eq_projMk]; simp only [Set.mem_union, mem_affineOpen_projMk]
         by_contra h; push Not at h
         exact p.1.2 (fin2_eq_zero (h2.symm.trans h.1) (h4.symm.trans h.2)),
      Or.inl (Or.inl (by
        rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h1]; exact one_ne_zero))⟩,
     by change affineEmbed 5 1 v ∈ affineOpen 5 1
        rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h1]; exact one_ne_zero⟩
  have hleftA2 : ∀ x, invA2 (toA2 x) = x := fun x => by
    apply Subtype.ext; apply Subtype.ext
    let w := affineHomeo 5 1 ⟨x.1.1, x.2⟩
    have h0 := insertNth_eq_succAbove (N := 5) 1 0 0 (by decide) w
    have h1 : (1 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w 1 = 1 :=
      Fin.insertNth_apply_same _ _ _
    have h2 := insertNth_eq_succAbove (N := 5) 1 1 2 (by decide) w
    have h3 := insertNth_eq_succAbove (N := 5) 1 2 3 (by decide) w
    have h4 := insertNth_eq_succAbove (N := 5) 1 3 4 (by decide) w
    have h5 := insertNth_eq_succAbove (N := 5) 1 4 5 (by decide) w
    have hw0 : w 0 = 0 := by
      have hx0 := x.1.2.2.1
      rw [← affineEmbed_affineHomeo 1 x.2, affineEmbed_eq_projMk, mem_affineOpen_projMk,
        not_not] at hx0
      exact h0.symm.trans hx0
    have hQ := (mem_Q4_affineEmbed 1 w).mp (by rw [affineEmbed_affineHomeo 1 x.2]; exact x.1.2.1)
    dsimp only at hQ; rw [h0, h1, h2, h3, h4, h5, hw0] at hQ
    have hDne : ((Complex.normSq (w 1) + Complex.normSq (w 3) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq_pair_pos (toA2 x).1.2))
    have hc1 := Complex.mul_conj (w 1); have hc3 := Complex.mul_conj (w 3)
    change affineEmbed 5 1 _ = x.1.1; rw [← affineEmbed_affineHomeo 1 x.2]
    congr 1; funext i; fin_cases i
    · exact hw0.symm
    · rfl
    · change -((starRingEnd ℂ (w 1) * w 4 - starRingEnd ℂ (w 3) * w 2) /
        ((Complex.normSq (w 1) + Complex.normSq (w 3) : ℝ) : ℂ) * w 3) = w 2
      push_cast at hDne ⊢
      rw [div_mul_eq_mul_div, ← neg_div, div_eq_iff hDne]
      linear_combination -(starRingEnd ℂ (w 1)) * hQ + w 2 * hc1 + w 2 * hc3
    · rfl
    · change (starRingEnd ℂ (w 1) * w 4 - starRingEnd ℂ (w 3) * w 2) /
        ((Complex.normSq (w 1) + Complex.normSq (w 3) : ℝ) : ℂ) * w 1 = w 4
      push_cast at hDne ⊢
      rw [div_mul_eq_mul_div, div_eq_iff hDne]
      linear_combination -(starRingEnd ℂ (w 3)) * hQ + w 4 * hc1 + w 4 * hc3
  have hrightA2 : ∀ p, toA2 (invA2 p) = p := fun p => by
    have hval : affineHomeo 5 1 ⟨(invA2 p).1.1, (invA2 p).2⟩ =
        ![0, p.1.1 0, -(p.2 * p.1.1 1), p.1.1 1, p.2 * p.1.1 0] :=
      (affineHomeo 5 1).apply_symm_apply _
    have hDne : ((Complex.normSq (p.1.1 0) + Complex.normSq (p.1.1 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq_pair_pos p.1.2))
    have hc0 := Complex.mul_conj (p.1.1 0); have hc1 := Complex.mul_conj (p.1.1 1)
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
    · change (![affineHomeo 5 1 ⟨(invA2 p).1.1, (invA2 p).2⟩ 1,
        affineHomeo 5 1 ⟨(invA2 p).1.1, (invA2 p).2⟩ 3] : Fin 2 → ℂ) i = p.1.1 i
      rw [hval]; fin_cases i <;> rfl
    · dsimp only [toA2]; rw [hval]; dsimp
      push_cast at hDne ⊢; rw [div_eq_iff hDne]; linear_combination p.2 * hc0 + p.2 * hc1
  have hcont_toA2 : Continuous toA2 := by
    have hw : Continuous (fun x : ↥A2_E => affineHomeo 5 1 ⟨x.1.1, x.2⟩) :=
      (affineHomeo 5 1).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hD : Continuous (fun x : ↥A2_E =>
        ((Complex.normSq (affineHomeo 5 1 ⟨x.1.1, x.2⟩ 1) +
          Complex.normSq (affineHomeo 5 1 ⟨x.1.1, x.2⟩ 3) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((Complex.continuous_normSq.comp ((continuous_apply 1).comp hw)).add
          (Complex.continuous_normSq.comp ((continuous_apply 3).comp hw)))
    have hDne : ∀ x : ↥A2_E,
        ((Complex.normSq (affineHomeo 5 1 ⟨x.1.1, x.2⟩ 1) +
          Complex.normSq (affineHomeo 5 1 ⟨x.1.1, x.2⟩ 3) : ℝ) : ℂ) ≠ 0 :=
      fun x => Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq_pair_pos (toA2 x).1.2))
    refine (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact (continuous_apply 1).comp hw
      · dsimp; exact (continuous_apply 3).comp hw) _).prodMk ?_
    exact (((Complex.continuous_conj.comp ((continuous_apply 1).comp hw)).mul
        ((continuous_apply 4).comp hw)).sub
      ((Complex.continuous_conj.comp ((continuous_apply 3).comp hw)).mul
        ((continuous_apply 2).comp hw))).div hD hDne
  have hcont_invA2 : Continuous invA2 := by
    have hvec : Continuous (fun p : {u : Fin 2 → ℂ // u ≠ 0} × ℂ =>
        ![(0 : ℂ), p.1.1 0, -(p.2 * p.1.1 1), p.1.1 1, p.2 * p.1.1 0]) :=
      continuous_pi fun i => by
        fin_cases i
        · dsimp; exact continuous_const
        · dsimp; exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
        · dsimp; exact (continuous_snd.mul
            ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst))).neg
        · dsimp; exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
        · dsimp; exact continuous_snd.mul
            ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
    exact ((continuous_subtype_val.comp
      ((affineHomeo 5 1).symm.continuous.comp hvec)).subtype_mk _).subtype_mk _
  let eA2 : ↥A2_E ≃ₜ {u : Fin 2 → ℂ // u ≠ 0} × ℂ := {
    toFun := toA2, invFun := invA2, left_inv := hleftA2, right_inv := hrightA2,
    continuous_toFun := hcont_toA2, continuous_invFun := hcont_invA2
  }
  let heA2 : ContinuousMap.HomotopyEquiv ↥A2_E (Sphere 3) :=
    ContinuousMap.HomotopyEquiv.trans eA2.toHomotopyEquiv
      (ContinuousMap.HomotopyEquiv.trans
        (homotopyEquivProdContractible {u : Fin 2 → ℂ // u ≠ 0} ℂ 0) c2HomEquivS3)
  have hslice_A1 : ∀ a : Sphere 3, (invA2 (s3ToC2 a, 1)).1 ∈ A1_E := fun a => by
    change affineEmbed 5 1 _ ∈ affineOpen 5 3 ∪ affineOpen 5 5
    rw [affineEmbed_eq_projMk]; simp only [Set.mem_union, mem_affineOpen_projMk]
    have h3 := insertNth_eq_succAbove (N := 5) 1 2 3 (by decide)
      ![0, (s3ToC2 a).1 0, -(1 * (s3ToC2 a).1 1), (s3ToC2 a).1 1, 1 * (s3ToC2 a).1 0]
    have h5 := insertNth_eq_succAbove (N := 5) 1 4 5 (by decide)
      ![0, (s3ToC2 a).1 0, -(1 * (s3ToC2 a).1 1), (s3ToC2 a).1 1, 1 * (s3ToC2 a).1 0]
    rw [h3, h5]
    by_contra h; push Not at h
    exact (s3ToC2 a).2 (fin2_eq_zero (by simpa using h.2) (by simpa using h.1))
  let sliceA : Sphere 3 → ↥(A1_E ∩ A2_E) := fun a =>
    ⟨(invA2 (s3ToC2 a, 1)).1, hslice_A1 a, (invA2 (s3ToC2 a, 1)).2⟩
  have hsliceA_cont : Continuous sliceA :=
    Continuous.subtype_mk (continuous_subtype_val.comp
      (hcont_invA2.comp (continuous_s3ToC2.prodMk continuous_const))) _
  let i1 : ↥(A1_E ∩ A2_E) → ↥A1_E := fun x => ⟨x.1, x.2.1⟩
  let i2 : ↥(A1_E ∩ A2_E) → ↥A2_E := fun x => ⟨x.1, x.2.2⟩
  have hi1 : Continuous i1 := continuous_subtype_val.subtype_mk fun x => x.2.1
  have hi2 : Continuous i2 := continuous_subtype_val.subtype_mk fun x => x.2.2
  have hi2_surj : Function.Surjective (singHomMap (i2 ∘ sliceA) (hi2.comp hsliceA_cont) 3) := by
    have hleft : ∀ a : Sphere 3, heA2.toFun (i2 (sliceA a)) = a := fun a => by
      change c2ToS3 (toA2 (invA2 (s3ToC2 a, 1))).1 = a
      rw [hrightA2]; exact c2ToS3_s3ToC2 a
    have hcomp : (singHomEquivOfHomotopyEquiv heA2 3).toLinearMap.comp
        (singHomMap (i2 ∘ sliceA) (hi2.comp hsliceA_cont) 3) = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, singHomEquivOfHomotopyEquiv_apply,
        ← singHomMap_comp_apply, LinearMap.id_apply]
      rw [singHomMap_congr_eq (heA2.toFun.continuous.comp (hi2.comp hsliceA_cont))
        continuous_id 3 hleft, singHomMap_id, LinearMap.id_apply]
    intro y
    refine ⟨singHomEquivOfHomotopyEquiv heA2 3 y, (singHomEquivOfHomotopyEquiv heA2 3).injective ?_⟩
    change ((singHomEquivOfHomotopyEquiv heA2 3).toLinearMap.comp
      (singHomMap (i2 ∘ sliceA) (hi2.comp hsliceA_cont) 3))
      (singHomEquivOfHomotopyEquiv heA2 3 y) = singHomEquivOfHomotopyEquiv heA2 3 y
    rw [hcomp, LinearMap.id_apply]
  let fCP1 : ComplexProj 1 → ↥A1_E := fun p =>
    Quotient.liftOn p
      (fun u =>
        let v : Fin 6 → ℂ := ![0, 0, u.1 0, -u.1 1, u.1 1, u.1 0]
        have hne : v ≠ 0 := fun hc => u.2 (fin2_eq_zero (congrFun hc 2) (congrFun hc 4))
        ⟨⟨projMk 5 v hne, (mem_Q4_projMk hne).mpr (by dsimp [v]; ring),
          by rw [mem_affineOpen_projMk]; simp [v],
          by simp only [Set.mem_union, mem_affineOpen_projMk]
             by_contra h; push Not at h; exact u.2 (fin2_eq_zero h.1 h.2),
          by simp only [Set.mem_union, mem_affineOpen_projMk]
             by_contra h; push Not at h; exact u.2 (fin2_eq_zero h.2 (neg_eq_zero.mp h.1.2))⟩,
         by change projMk 5 v hne ∈ affineOpen 5 3 ∪ affineOpen 5 5
            simp only [Set.mem_union, mem_affineOpen_projMk]
            by_contra h; push Not at h; exact u.2 (fin2_eq_zero h.2 (neg_eq_zero.mp h.1))⟩)
      (fun u w ⟨c, hc⟩ => by
        apply Subtype.ext; apply Subtype.ext
        change projMk 5 _ _ = projMk 5 _ _; rw [projMk_eq_iff]
        have huw : ∀ j, (c : ℂ) * w.1 j = u.1 j := fun j => by
          simpa [Units.smul_def, smul_eq_mul] using congrFun hc j
        refine ⟨c, funext fun i => ?_⟩
        fin_cases i
        · change (c : ℂ) * 0 = 0; ring
        · change (c : ℂ) * 0 = 0; ring
        · change (c : ℂ) * w.1 0 = u.1 0; exact huw 0
        · change (c : ℂ) * -w.1 1 = -u.1 1; rw [← huw 1]; ring
        · change (c : ℂ) * w.1 1 = u.1 1; exact huw 1
        · change (c : ℂ) * w.1 0 = u.1 0; exact huw 0)
  have hfCP1_cont : Continuous fCP1 := by
    rw [(isQuotientMap_projMk 1).continuous_iff]
    have hvec : Continuous (fun u : {u : Fin 2 → ℂ // u ≠ 0} =>
        (![(0 : ℂ), (0 : ℂ), u.1 0, -u.1 1, u.1 1, u.1 0] : Fin 6 → ℂ)) :=
      continuous_vec6
        continuous_const
        continuous_const
        ((continuous_apply 0).comp continuous_subtype_val)
        (((continuous_apply 1).comp continuous_subtype_val).neg)
        ((continuous_apply 1).comp continuous_subtype_val)
        ((continuous_apply 0).comp continuous_subtype_val)
    exact Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_projMk 5).comp (hvec.subtype_mk
        (fun u hc => u.2 (fin2_eq_zero (congrFun hc 2) (congrFun hc 4))))) _) _
  let hopfP : Sphere 3 → ComplexProj 1 := fun a => projMk 1 (s3ToC2 a).1 (s3ToC2 a).2
  have hhopfP_cont : Continuous hopfP := (continuous_projMk 1).comp continuous_s3ToC2
  have hA1_zero : singHomMap (i1 ∘ sliceA) (hi1.comp hsliceA_cont) 3 = 0 := by
    have hH : ContinuousMap.Homotopy
        (⟨fCP1 ∘ hopfP, hfCP1_cont.comp hhopfP_cont⟩ : C(Sphere 3, ↥A1_E))
        (⟨i1 ∘ sliceA, hi1.comp hsliceA_cont⟩ : C(Sphere 3, ↥A1_E)) := {
      toFun := fun p =>
        let u := s3ToC2 p.2
        let v : Fin 6 → ℂ := ![0, (p.1.1 : ℂ), u.1 0, -u.1 1, u.1 1, u.1 0]
        have hne : v ≠ 0 := fun hc => u.2 (fin2_eq_zero (congrFun hc 2) (congrFun hc 4))
        ⟨⟨projMk 5 v hne, (mem_Q4_projMk hne).mpr (by dsimp [v]; ring),
          by rw [mem_affineOpen_projMk]; simp [v],
          by simp only [Set.mem_union, mem_affineOpen_projMk]
             by_contra h; push Not at h; exact u.2 (fin2_eq_zero h.1 h.2),
          by simp only [Set.mem_union, mem_affineOpen_projMk]
             by_contra h; push Not at h; exact u.2 (fin2_eq_zero h.2 (neg_eq_zero.mp h.1.2))⟩,
         by change projMk 5 v hne ∈ affineOpen 5 3 ∪ affineOpen 5 5
            simp only [Set.mem_union, mem_affineOpen_projMk]
            by_contra h; push Not at h; exact u.2 (fin2_eq_zero h.2 (neg_eq_zero.mp h.1))⟩
      continuous_toFun := by
        have hu : ∀ j, Continuous (fun p : unitInterval × Sphere 3 => (s3ToC2 p.2).1 j) :=
          fun j => (continuous_apply j).comp
            (continuous_subtype_val.comp (continuous_s3ToC2.comp continuous_snd))
        have hvec : Continuous (fun p : unitInterval × Sphere 3 =>
            (![(0 : ℂ), (p.1.1 : ℂ), (s3ToC2 p.2).1 0, -(s3ToC2 p.2).1 1,
              (s3ToC2 p.2).1 1, (s3ToC2 p.2).1 0] : Fin 6 → ℂ)) :=
          continuous_vec6
            continuous_const
            (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
            (hu 0)
            ((hu 1).neg)
            (hu 1)
            (hu 0)
        exact Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_projMk 5).comp (hvec.subtype_mk
            (fun p hc => (s3ToC2 p.2).2 (fin2_eq_zero (congrFun hc 2) (congrFun hc 4))))) _) _
      map_zero_left := fun _ => by
        apply Subtype.ext; apply Subtype.ext
        exact projMk_congr _ _ (funext fun i => by fin_cases i <;> simp)
      map_one_left := fun a => by
        apply Subtype.ext; apply Subtype.ext
        let u := (s3ToC2 a).1
        let v : Fin 5 → ℂ := ![0, u 0, -(1 * u 1), u 1, 1 * u 0]
        have b0 := insertNth_eq_succAbove (N := 5) 1 0 0 (by decide) v
        have b1 : (1 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) v 1 = 1 :=
          Fin.insertNth_apply_same _ _ _
        have b2 := insertNth_eq_succAbove (N := 5) 1 1 2 (by decide) v
        have b3 := insertNth_eq_succAbove (N := 5) 1 2 3 (by decide) v
        have b4 := insertNth_eq_succAbove (N := 5) 1 3 4 (by decide) v
        have b5 := insertNth_eq_succAbove (N := 5) 1 4 5 (by decide) v
        change projMk 5 _ _ = affineEmbed 5 1 v
        rw [affineEmbed_eq_projMk]
        refine projMk_congr _ _ (funext fun i => ?_)
        fin_cases i
        · exact b0.symm
        · exact (by simp : ((1 : ℝ) : ℂ) = 1).trans b1.symm
        · exact b2.symm
        · exact (by simp [v] : -u 1 = v 2).trans b3.symm
        · exact b4.symm
        · exact (by simp [v] : u 0 = v 4).trans b5.symm
    }
    rw [← singHomMap_eq_of_homotopy _ _ hH 3,
      singHomMap_comp fCP1 hfCP1_cont hopfP hhopfP_cont]
    have : Subsingleton (SingHom (ComplexProj 1) 3) := by
      have := singHomSphereSubsingleton (n := 2) (k := 3) (by omega) (by omega) (by omega)
      exact (singHomEquivOfHomeomorph complexProj1HomeoSphere2 3).toEquiv.subsingleton
    rw [linearMap_eq_zero_of_subsingleton_dom (singHomMap fCP1 hfCP1_cont 3), LinearMap.zero_comp]
  refine LinearMap.ext fun y => ?_
  obtain ⟨c, rfl⟩ := hi2_surj y
  let w := singHomMap sliceA hsliceA_cont 3 c
  have h1 : singHomMap i1 hi1 3 w = 0 := by
    rw [← singHomMap_comp_apply, hA1_zero, LinearMap.zero_apply]
  have hmem : mvInc A1_E A2_E 3 w ∈ LinearMap.ker (mvSum A1_E A2_E 3) := by
    rw [← mv_exact_at_prod isOpen_A1_E isOpen_A2_E A1_E_union_A2_E 3]; exact ⟨w, rfl⟩
  rw [LinearMap.mem_ker] at hmem
  change singHomMap (Subtype.val : ↥A1_E → ↥E12p) _ 3 (singHomMap i1 hi1 3 w) +
    singHomMap (Subtype.val : ↥A2_E → ↥E12p) _ 3 (-singHomMap i2 hi2 3 w) = 0 at hmem
  rw [h1, map_zero, zero_add, map_neg, neg_eq_zero] at hmem
  rw [LinearMap.zero_apply, singHomMap_comp_apply i2 hi2 sliceA hsliceA_cont]; exact hmem

noncomputable def vDef12 (t : ℝ) (v : Fin 6 → ℂ) : Fin 6 → ℂ :=
  let D : ℂ := ((Complex.normSq (v 2) + Complex.normSq (v 4) : ℝ) : ℂ)
  ![(t : ℂ) * v 0, v 1, v 2,
    v 3 + (1 - (t : ℂ)) * (v 0 * v 1 / D) * starRingEnd ℂ (v 2),
    v 4,
    v 5 + (1 - (t : ℂ)) * (v 0 * v 1 / D) * starRingEnd ℂ (v 4)]

lemma vDef12_props (t : ℝ) (v : Fin 6 → ℂ) (hQ : v 0 * v 1 + v 2 * v 3 + v 4 * v 5 = 0)
    (h24 : v 2 ≠ 0 ∨ v 4 ≠ 0) (h135 : v 1 ≠ 0 ∨ v 3 ≠ 0 ∨ v 5 ≠ 0) :
    vDef12 t v ≠ 0 ∧
    vDef12 t v 0 * vDef12 t v 1 + vDef12 t v 2 * vDef12 t v 3 + vDef12 t v 4 * vDef12 t v 5 = 0 ∧
    (vDef12 t v 2 ≠ 0 ∨ vDef12 t v 4 ≠ 0) ∧
    (vDef12 t v 1 ≠ 0 ∨ vDef12 t v 3 ≠ 0 ∨ vDef12 t v 5 ≠ 0) := by
  have hDpos : 0 < Complex.normSq (v 2) + Complex.normSq (v 4) := by
    rcases h24 with h2 | h4
    · linarith [Complex.normSq_pos.mpr h2, Complex.normSq_nonneg (v 4)]
    · linarith [Complex.normSq_nonneg (v 2), Complex.normSq_pos.mpr h4]
  have hDne : ((Complex.normSq (v 2) + Complex.normSq (v 4) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hDpos)
  have hne : vDef12 t v ≠ 0 := fun hc => by
    rcases h24 with h2 | h4
    · exact h2 (congrFun hc 2)
    · exact h4 (congrFun hc 4)
  have hQ' : vDef12 t v 0 * vDef12 t v 1 + vDef12 t v 2 * vDef12 t v 3 +
      vDef12 t v 4 * vDef12 t v 5 = 0 := by
    dsimp [vDef12]
    have hc2 := Complex.mul_conj (v 2); have hc4 := Complex.mul_conj (v 4)
    push_cast at hDne ⊢; field_simp [hDne]
    linear_combination ((Complex.normSq (v 2) : ℂ) + (Complex.normSq (v 4) : ℂ)) * hQ +
      (1 - (t : ℂ)) * v 0 * v 1 * hc2 + (1 - (t : ℂ)) * v 0 * v 1 * hc4
  have h135' : vDef12 t v 1 ≠ 0 ∨ vDef12 t v 3 ≠ 0 ∨ vDef12 t v 5 ≠ 0 := by
    by_cases hv1 : v 1 ≠ 0
    · exact Or.inl hv1
    · push Not at hv1
      rcases h135 with h1 | h3 | h5
      · exact absurd hv1 h1
      · exact Or.inr (Or.inl (by simp [vDef12, hv1, h3]))
      · exact Or.inr (Or.inr (by simp [vDef12, hv1, h5]))
  exact ⟨hne, hQ', h24, h135'⟩

lemma vDef12_scale (t : ℝ) (c : ℂˣ) (v w : Fin 6 → ℂ) (hvw : ∀ j, (c : ℂ) * w j = v j) :
    ∀ i, (c : ℂ) * vDef12 t w i = vDef12 t v i := fun i => by
  have hcns : (Complex.normSq (c : ℂ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr c.ne_zero))
  have hcc := Complex.mul_conj (c : ℂ)
  have hD : ((Complex.normSq (v 2) + Complex.normSq (v 4) : ℝ) : ℂ) =
      (Complex.normSq (c : ℂ) : ℂ) * ((Complex.normSq (w 2) + Complex.normSq (w 4) : ℝ) : ℂ) := by
    rw [← hvw 2, ← hvw 4, Complex.normSq_mul, Complex.normSq_mul]; push_cast; ring
  have hratio : ∀ j : Fin 6,
      (v 0 * v 1 / ((Complex.normSq (v 2) + Complex.normSq (v 4) : ℝ) : ℂ)) * starRingEnd ℂ (v j) =
      (c : ℂ) * ((w 0 * w 1 / ((Complex.normSq (w 2) + Complex.normSq (w 4) : ℝ) : ℂ)) *
        starRingEnd ℂ (w j)) := fun j => by
    rw [hD, ← hvw 0, ← hvw 1, ← hvw j, map_mul]
    have hnum : (c : ℂ) * w 0 * ((c : ℂ) * w 1) * (starRingEnd ℂ (c : ℂ) * starRingEnd ℂ (w j)) =
        (Complex.normSq (c : ℂ) : ℂ) * ((c : ℂ) * (w 0 * w 1 * starRingEnd ℂ (w j))) := by
      linear_combination ((c : ℂ) * w 0 * w 1 * starRingEnd ℂ (w j)) * hcc
    rw [div_mul_eq_mul_div, hnum, mul_div_mul_left _ _ hcns, div_mul_eq_mul_div, mul_div_assoc]
  fin_cases i
  · change (c : ℂ) * ((t : ℂ) * w 0) = (t : ℂ) * v 0; rw [← hvw 0]; ring
  · change (c : ℂ) * w 1 = v 1; exact hvw 1
  · change (c : ℂ) * w 2 = v 2; exact hvw 2
  · change (c : ℂ) * (w 3 + (1 - (t : ℂ)) * (w 0 * w 1 / _) * starRingEnd ℂ (w 2)) =
      v 3 + (1 - (t : ℂ)) * (v 0 * v 1 / _) * starRingEnd ℂ (v 2)
    rw [mul_assoc (1 - (t : ℂ)), mul_assoc (1 - (t : ℂ)), hratio 2, ← hvw 3]; ring
  · change (c : ℂ) * w 4 = v 4; exact hvw 4
  · change (c : ℂ) * (w 5 + (1 - (t : ℂ)) * (w 0 * w 1 / _) * starRingEnd ℂ (w 4)) =
      v 5 + (1 - (t : ℂ)) * (v 0 * v 1 / _) * starRingEnd ℂ (v 4)
    rw [mul_assoc (1 - (t : ℂ)), mul_assoc (1 - (t : ℂ)), hratio 4, ← hvw 5]; ring

abbrev S12_Q : Set (ComplexProj 5) :=
  {p ∈ Q4 | p ∈ affineOpen 5 2 ∪ affineOpen 5 4 ∧
    p ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5}

noncomputable def H12_S (t : unitInterval) : ↥S12_Q → ↥S12_Q :=
  liftProjSub
    (fun v hv hS =>
      have h24 : v 2 ≠ 0 ∨ v 4 ≠ 0 := by
        simpa [Set.mem_union, mem_affineOpen_projMk] using hS.2.1
      have h135 : v 1 ≠ 0 ∨ v 3 ≠ 0 ∨ v 5 ≠ 0 := by
        have hm := hS.2.2; simp only [Set.mem_union, mem_affineOpen_projMk] at hm
        rcases hm with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      let hp := vDef12_props t.1 v ((mem_Q4_projMk hv).mp hS.1) h24 h135
      ⟨projMk 5 (vDef12 t.1 v) hp.1, (mem_Q4_projMk hp.1).mpr hp.2.1,
        by simp only [Set.mem_union, mem_affineOpen_projMk]; exact hp.2.2.1,
        by simp only [Set.mem_union, mem_affineOpen_projMk]
           rcases hp.2.2.2 with h1 | h3 | h5
           · exact Or.inl (Or.inl h1)
           · exact Or.inl (Or.inr h3)
           · exact Or.inr h5⟩)
    (fun v w _ _ _ _ c hvw => by
      apply Subtype.ext; change projMk 5 _ _ = projMk 5 _ _; rw [projMk_eq_iff]
      exact ⟨c, funext fun i => by
        simpa [Units.smul_def, smul_eq_mul] using vDef12_scale t.1 c v w hvw i⟩)

lemma H12_S_projMk_val (t : unitInterval) {v : Fin 6 → ℂ} (hv : v ≠ 0)
    (hS : projMk 5 v hv ∈ S12_Q) (hne : vDef12 t.1 v ≠ 0) :
    (H12_S t ⟨projMk 5 v hv, hS⟩).1 = projMk 5 (vDef12 t.1 v) hne :=
  congrArg Subtype.val (liftProjSub_projMk _ _ hv hS)

lemma continuous_H12_S : Continuous (fun p : unitInterval × ↥S12_Q => H12_S p.1 p.2) := by
  rw [(isQuotientMap_prod_projMkSub unitInterval 5 S12_Q).continuous_iff]
  have h24 : ∀ p : unitInterval × {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S12_Q},
      p.2.1.1 2 ≠ 0 ∨ p.2.1.1 4 ≠ 0 :=
    fun p => by simpa [Set.mem_union, mem_affineOpen_projMk] using p.2.2.2.1
  have h135 : ∀ p : unitInterval × {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S12_Q},
      p.2.1.1 1 ≠ 0 ∨ p.2.1.1 3 ≠ 0 ∨ p.2.1.1 5 ≠ 0 := fun p => by
    have hm := p.2.2.2.2; simp only [Set.mem_union, mem_affineOpen_projMk] at hm
    rcases hm with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hEq : (fun p : unitInterval × {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S12_Q} =>
      (H12_S p.1 (projMkSub 5 S12_Q p.2)).1) =
      fun p => projMk 5 (vDef12 p.1.1 p.2.1.1)
        (vDef12_props p.1.1 p.2.1.1 ((mem_Q4_projMk p.2.1.2).mp p.2.2.1) (h24 p) (h135 p)).1 :=
    funext fun p => H12_S_projMk_val p.1 p.2.1.2 p.2.2 _
  have hval : Continuous (fun p : unitInterval ×
      {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S12_Q} =>
      (H12_S p.1 (projMkSub 5 S12_Q p.2)).1) := by
    rw [hEq]
    have ht : Continuous (fun p : unitInterval ×
        {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S12_Q} => (p.1.1 : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have hv : ∀ j : Fin 6, Continuous (fun p : unitInterval ×
        {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S12_Q} => p.2.1.1 j) :=
      fun j => (continuous_apply j).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hD : Continuous (fun p : unitInterval ×
        {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S12_Q} =>
        ((Complex.normSq (p.2.1.1 2) + Complex.normSq (p.2.1.1 4) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((Complex.continuous_normSq.comp (hv 2)).add (Complex.continuous_normSq.comp (hv 4)))
    have hDne : ∀ p : unitInterval × {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S12_Q},
        ((Complex.normSq (p.2.1.1 2) + Complex.normSq (p.2.1.1 4) : ℝ) : ℂ) ≠ 0 := fun p => by
      refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
      rcases h24 p with h2 | h4
      · linarith [Complex.normSq_pos.mpr h2, Complex.normSq_nonneg (p.2.1.1 4)]
      · linarith [Complex.normSq_nonneg (p.2.1.1 2), Complex.normSq_pos.mpr h4]
    have hvec : Continuous (fun p : unitInterval ×
        {v : {v : Fin 6 → ℂ // v ≠ 0} // projMk 5 v.1 v.2 ∈ S12_Q} => vDef12 p.1.1 p.2.1.1) :=
      continuous_vec6
        (ht.mul (hv 0))
        (hv 1)
        (hv 2)
        ((hv 3).add (((continuous_const.sub ht).mul (((hv 0).mul (hv 1)).div hD hDne)).mul
          (Complex.continuous_conj.comp (hv 2))))
        (hv 4)
        ((hv 5).add (((continuous_const.sub ht).mul (((hv 0).mul (hv 1)).div hD hDne)).mul
          (Complex.continuous_conj.comp (hv 4))))
    exact (continuous_projMk 5).comp (hvec.subtype_mk
      (fun p =>
        (vDef12_props p.1.1 p.2.1.1 ((mem_Q4_projMk p.2.1.2).mp p.2.2.1) (h24 p) (h135 p)).1))
  exact hval.subtype_mk _

abbrev E0_Q : Set ↥(O1_Q ∩ O2_Q) := {x | x.1.1 ∈ affineOpen 5 0}
abbrev E12_Q : Set ↥(O1_Q ∩ O2_Q) := {x | x.1.1 ∈ affineOpen 5 2 ∪ affineOpen 5 4}

lemma isOpen_E0_Q : IsOpen E0_Q :=
  (isOpen_affineOpen 5 0).preimage (continuous_subtype_val.comp continuous_subtype_val)

lemma isOpen_E12_Q : IsOpen E12_Q :=
  ((isOpen_affineOpen 5 2).union (isOpen_affineOpen 5 4)).preimage
    (continuous_subtype_val.comp continuous_subtype_val)

lemma E0_Q_union_E12_Q : E0_Q ∪ E12_Q = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases x.2.2 with (h0 | h2) | h4
  · exact Or.inl h0
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h4)

noncomputable def homeoE0 : ↥E0_Q ≃ₜ {v : Fin 2 → ℂ // v ≠ 0} × (Fin 2 → ℂ) := by
  let toE0 : ↥E0_Q → {v : Fin 2 → ℂ // v ≠ 0} × (Fin 2 → ℂ) := fun x =>
    let w := affineHomeo 5 0 ⟨x.1.1.1, x.2⟩
    (⟨![w 2, w 4], fun hc => by
      have hw2 : w 2 = 0 := congrFun hc 0; have hw4 : w 4 = 0 := congrFun hc 1
      have hQ := (mem_Q4_affineEmbed 0 w).mp (by rw [affineEmbed_affineHomeo 0 x.2]; exact x.1.1.2)
      have h0 : (0 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w 0 = 1 :=
        Fin.insertNth_apply_same _ _ _
      have h1 := insertNth_eq_succAbove (N := 5) 0 0 1 (by decide) w
      have h2 := insertNth_eq_succAbove (N := 5) 0 1 2 (by decide) w
      have h3 := insertNth_eq_succAbove (N := 5) 0 2 3 (by decide) w
      have h4 := insertNth_eq_succAbove (N := 5) 0 3 4 (by decide) w
      have h5 := insertNth_eq_succAbove (N := 5) 0 4 5 (by decide) w
      dsimp only at hQ; rw [h0, h1, h2, h3, h4, h5, hw2, hw4] at hQ
      have hw0 : w 0 = 0 := by linear_combination hQ
      have hO1 : x.1.1.1 ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5 := x.1.2.1
      rw [← affineEmbed_affineHomeo 0 x.2, affineEmbed_eq_projMk] at hO1
      simp only [Set.mem_union, mem_affineOpen_projMk] at hO1
      rcases hO1 with (ha | hb) | hc'
      · exact ha (h1.trans hw0)
      · exact hb (h3.trans hw2)
      · exact hc' (h5.trans hw4)⟩, ![w 1, w 3])
  let invE0 : {v : Fin 2 → ℂ // v ≠ 0} × (Fin 2 → ℂ) → ↥E0_Q := fun p =>
    let w : Fin 5 → ℂ := ![-(p.2 0 * p.1.1 0 + p.2 1 * p.1.1 1), p.2 0, p.1.1 0, p.2 1, p.1.1 1]
    have h0 : (0 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w 0 = 1 :=
      Fin.insertNth_apply_same _ _ _
    have h1 := insertNth_eq_succAbove (N := 5) 0 0 1 (by decide) w
    have h2 := insertNth_eq_succAbove (N := 5) 0 1 2 (by decide) w
    have h3 := insertNth_eq_succAbove (N := 5) 0 2 3 (by decide) w
    have h4 := insertNth_eq_succAbove (N := 5) 0 3 4 (by decide) w
    have h5 := insertNth_eq_succAbove (N := 5) 0 4 5 (by decide) w
    ⟨⟨⟨affineEmbed 5 0 w,
        (mem_Q4_affineEmbed 0 w).mpr (by dsimp only; rw [h0, h1, h2, h3, h4, h5]; dsimp [w]; ring)⟩,
      by change affineEmbed 5 0 w ∈ affineOpen 5 1 ∪ affineOpen 5 3 ∪ affineOpen 5 5
         rw [affineEmbed_eq_projMk]; simp only [Set.mem_union, mem_affineOpen_projMk]
         by_contra h; push Not at h
         exact p.1.2 (fin2_eq_zero (h3.symm.trans h.1.2) (h5.symm.trans h.2)),
      Or.inl (Or.inl (by
        change affineEmbed 5 0 w ∈ affineOpen 5 0
        rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h0]; exact one_ne_zero))⟩,
     by change affineEmbed 5 0 w ∈ affineOpen 5 0
        rw [affineEmbed_eq_projMk, mem_affineOpen_projMk, h0]; exact one_ne_zero⟩
  have hleftE0 : ∀ x, invE0 (toE0 x) = x := fun x => by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    let w := affineHomeo 5 0 ⟨x.1.1.1, x.2⟩
    have h0 : (0 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w 0 = 1 :=
      Fin.insertNth_apply_same _ _ _
    have h1 := insertNth_eq_succAbove (N := 5) 0 0 1 (by decide) w
    have h2 := insertNth_eq_succAbove (N := 5) 0 1 2 (by decide) w
    have h3 := insertNth_eq_succAbove (N := 5) 0 2 3 (by decide) w
    have h4 := insertNth_eq_succAbove (N := 5) 0 3 4 (by decide) w
    have h5 := insertNth_eq_succAbove (N := 5) 0 4 5 (by decide) w
    have hQ := (mem_Q4_affineEmbed 0 w).mp (by rw [affineEmbed_affineHomeo 0 x.2]; exact x.1.1.2)
    dsimp only at hQ; rw [h0, h1, h2, h3, h4, h5] at hQ
    change affineEmbed 5 0 _ = x.1.1.1; rw [← affineEmbed_affineHomeo 0 x.2]
    congr 1; funext i; fin_cases i
    · change -(w 1 * w 2 + w 3 * w 4) = w 0; linear_combination -hQ
    · rfl
    · rfl
    · rfl
    · rfl
  have hrightE0 : ∀ p, toE0 (invE0 p) = p := fun p => by
    have hval : affineHomeo 5 0 ⟨(invE0 p).1.1.1, (invE0 p).2⟩ =
        ![-(p.2 0 * p.1.1 0 + p.2 1 * p.1.1 1), p.2 0, p.1.1 0, p.2 1, p.1.1 1] :=
      (affineHomeo 5 0).apply_symm_apply _
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun i => ?_)
    · change (![affineHomeo 5 0 ⟨(invE0 p).1.1.1, (invE0 p).2⟩ 2,
        affineHomeo 5 0 ⟨(invE0 p).1.1.1, (invE0 p).2⟩ 4] : Fin 2 → ℂ) i = p.1.1 i
      rw [hval]; fin_cases i <;> rfl
    · change (![affineHomeo 5 0 ⟨(invE0 p).1.1.1, (invE0 p).2⟩ 1,
        affineHomeo 5 0 ⟨(invE0 p).1.1.1, (invE0 p).2⟩ 3] : Fin 2 → ℂ) i = p.2 i
      rw [hval]; fin_cases i <;> rfl
  have hcont_toE0 : Continuous toE0 := by
    have hw : Continuous (fun x : ↥E0_Q => affineHomeo 5 0 ⟨x.1.1.1, x.2⟩) :=
      (affineHomeo 5 0).continuous.comp
        ((continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    exact (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact (continuous_apply 2).comp hw
      · dsimp; exact (continuous_apply 4).comp hw) _).prodMk (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact (continuous_apply 1).comp hw
      · dsimp; exact (continuous_apply 3).comp hw)
  have hcont_invE0 : Continuous invE0 := by
    have hvec : Continuous (fun p : {v : Fin 2 → ℂ // v ≠ 0} × (Fin 2 → ℂ) =>
        ![-(p.2 0 * p.1.1 0 + p.2 1 * p.1.1 1), p.2 0, p.1.1 0, p.2 1, p.1.1 1]) :=
      continuous_pi fun i => by
        have hv : ∀ j, Continuous (fun p : {v : Fin 2 → ℂ // v ≠ 0} × (Fin 2 → ℂ) => p.1.1 j) :=
          fun j => (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
        have hu : ∀ j, Continuous (fun p : {v : Fin 2 → ℂ // v ≠ 0} × (Fin 2 → ℂ) => p.2 j) :=
          fun j => (continuous_apply j).comp continuous_snd
        fin_cases i
        · dsimp; exact (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).neg
        · dsimp; exact hu 0
        · dsimp; exact hv 0
        · dsimp; exact hu 1
        · dsimp; exact hv 1
    exact (((continuous_subtype_val.comp
      ((affineHomeo 5 0).symm.continuous.comp hvec)).subtype_mk _).subtype_mk _).subtype_mk _
  exact {
    toFun := toE0, invFun := invE0, left_inv := hleftE0, right_inv := hrightE0,
    continuous_toFun := hcont_toE0, continuous_invFun := hcont_invE0
  }

lemma homeoE0_snd (x : ↥E0_Q) :
    (homeoE0 x).2 = ![affineHomeo 5 0 ⟨x.1.1.1, x.2⟩ 1, affineHomeo 5 0 ⟨x.1.1.1, x.2⟩ 3] := rfl

lemma homeoE0_symm_val (p : {v : Fin 2 → ℂ // v ≠ 0} × (Fin 2 → ℂ)) :
    (homeoE0.symm p).1.1.1 =
      affineEmbed 5 0 ![-(p.2 0 * p.1.1 0 + p.2 1 * p.1.1 1), p.2 0, p.1.1 0, p.2 1, p.1.1 1] := rfl

noncomputable def homeoE012 :
    ↥(E0_Q ∩ E12_Q) ≃ₜ {u : Fin 2 → ℂ // u ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0} := by
  have hE012_ne : ∀ x : ↥(E0_Q ∩ E12_Q), (homeoE0 ⟨x.1, x.2.1⟩).2 ≠ 0 := fun x hc => by
    let w := affineHomeo 5 0 ⟨x.1.1.1, x.2.1⟩
    have h2 := insertNth_eq_succAbove (N := 5) 0 1 2 (by decide) w
    have h4 := insertNth_eq_succAbove (N := 5) 0 3 4 (by decide) w
    have h12 : x.1.1.1 ∈ affineOpen 5 2 ∪ affineOpen 5 4 := x.2.2
    rw [← affineEmbed_affineHomeo 0 x.2.1, affineEmbed_eq_projMk] at h12
    simp only [Set.mem_union, mem_affineOpen_projMk] at h12
    rw [homeoE0_snd] at hc
    rcases h12 with ha | hb
    · exact ha (h2.trans (congrFun hc 0))
    · exact hb (h4.trans (congrFun hc 1))
  have hinv_E12 : ∀ p : {u : Fin 2 → ℂ // u ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0},
      (homeoE0.symm (p.2, p.1.1)).1 ∈ E12_Q := fun p => by
    show (homeoE0.symm (p.2, p.1.1)).1.1.1 ∈ affineOpen 5 2 ∪ affineOpen 5 4
    rw [homeoE0_symm_val, affineEmbed_eq_projMk]; simp only [Set.mem_union, mem_affineOpen_projMk]
    have h2 := insertNth_eq_succAbove (N := 5) 0 1 2 (by decide)
      ![-(p.1.1 0 * p.2.1 0 + p.1.1 1 * p.2.1 1), p.1.1 0, p.2.1 0, p.1.1 1, p.2.1 1]
    have h4 := insertNth_eq_succAbove (N := 5) 0 3 4 (by decide)
      ![-(p.1.1 0 * p.2.1 0 + p.1.1 1 * p.2.1 1), p.1.1 0, p.2.1 0, p.1.1 1, p.2.1 1]
    rw [h2, h4]
    by_contra h; push Not at h; exact p.1.2 (fin2_eq_zero h.1 h.2)
  exact {
    toFun := fun x => (⟨(homeoE0 ⟨x.1, x.2.1⟩).2, hE012_ne x⟩, (homeoE0 ⟨x.1, x.2.1⟩).1)
    invFun := fun p => ⟨(homeoE0.symm (p.2, p.1.1)).1, (homeoE0.symm (p.2, p.1.1)).2, hinv_E12 p⟩
    left_inv := fun x => Subtype.ext (by
      dsimp only; exact congrArg Subtype.val (homeoE0.symm_apply_apply ⟨x.1, x.2.1⟩))
    right_inv := fun p => by
      have h := homeoE0.apply_symm_apply (p.2, p.1.1)
      exact Prod.ext (Subtype.ext (congrArg Prod.snd h)) (congrArg Prod.fst h)
    continuous_toFun :=
      (Continuous.subtype_mk (continuous_snd.comp (homeoE0.continuous.comp
        (continuous_subtype_val.subtype_mk fun x => x.2.1))) _).prodMk
        (continuous_fst.comp (homeoE0.continuous.comp
          (continuous_subtype_val.subtype_mk fun x => x.2.1)))
    continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
      (homeoE0.symm.continuous.comp (continuous_snd.prodMk
        (continuous_subtype_val.comp continuous_fst)))) _
  }

def homeoE12S12 : ↥E12_Q ≃ₜ ↥S12_Q where
  toFun := fun x => ⟨x.1.1.1, x.1.1.2, x.2, x.1.2.1⟩
  invFun := fun y =>
    ⟨⟨⟨y.1, y.2.1⟩, y.2.2.2, by
        rcases y.2.2.1 with h2 | h4
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h4⟩, y.2.2.1⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.subtype_mk fun y => y.2.1).subtype_mk _).subtype_mk _

lemma H12_S_zero_not_affine0 (y : ↥S12_Q) : (H12_S 0 y).1 ∉ affineOpen 5 0 := by
  obtain ⟨v, hv, hveq⟩ := exists_projMk y.1
  have h24 : v 2 ≠ 0 ∨ v 4 ≠ 0 := by
    have := y.2.2.1; rw [← hveq] at this; simpa [Set.mem_union, mem_affineOpen_projMk] using this
  have hne : vDef12 (0 : unitInterval).1 v ≠ 0 := fun hc => by
    rcases h24 with h2 | h4
    · exact h2 (congrFun hc 2)
    · exact h4 (congrFun hc 4)
  have hy : y = ⟨projMk 5 v hv, by rw [hveq]; exact y.2.1, by rw [hveq]; exact y.2.2.1,
      by rw [hveq]; exact y.2.2.2⟩ := Subtype.ext hveq.symm
  rw [hy, H12_S_projMk_val 0 hv _ hne, mem_affineOpen_projMk]; simp [vDef12]

noncomputable def r12_Q (x : ↥E12_Q) : ↥E12p :=
  ⟨(H12_S 0 (homeoE12S12 x)).1, (H12_S 0 (homeoE12S12 x)).2.1,
    H12_S_zero_not_affine0 (homeoE12S12 x), (H12_S 0 (homeoE12S12 x)).2.2.1,
    (H12_S 0 (homeoE12S12 x)).2.2.2⟩

lemma continuous_r12_Q : Continuous r12_Q :=
  (continuous_subtype_val.comp (continuous_H12_S.comp
    (continuous_const.prodMk homeoE12S12.continuous))).subtype_mk _

noncomputable def homotopyEquivE12 : ContinuousMap.HomotopyEquiv ↥E12_Q ↥E12p := by
  let i12 : ↥E12p → ↥E12_Q := fun y => homeoE12S12.symm ⟨y.1, y.2.1, y.2.2.2.1, y.2.2.2.2⟩
  have hi12_cont : Continuous i12 :=
    homeoE12S12.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have heE12_right : ∀ y : ↥E12p, r12_Q (i12 y) = y := fun y => by
    apply Subtype.ext
    obtain ⟨v, hv, hveq⟩ := exists_projMk y.1
    have hy0 : v 0 = 0 := by
      have := y.2.2.1; rw [← hveq, mem_affineOpen_projMk, not_not] at this; exact this
    have hS : homeoE12S12 (i12 y) = ⟨projMk 5 v hv, by rw [hveq]; exact y.2.1,
        by rw [hveq]; exact y.2.2.2.1, by rw [hveq]; exact y.2.2.2.2⟩ := Subtype.ext hveq.symm
    have h24 : v 2 ≠ 0 ∨ v 4 ≠ 0 := by
      have := y.2.2.2.1; rw [← hveq] at this
      simpa [Set.mem_union, mem_affineOpen_projMk] using this
    have hne : vDef12 (0 : unitInterval).1 v ≠ 0 := fun hc => by
      rcases h24 with h2 | h4
      · exact h2 (congrFun hc 2)
      · exact h4 (congrFun hc 4)
    change (H12_S 0 (homeoE12S12 (i12 y))).1 = y.1
    rw [hS, H12_S_projMk_val 0 hv _ hne]
    exact (projMk_congr _ _ (funext fun i => by fin_cases i <;> simp [vDef12, hy0])).trans hveq
  exact {
    toFun := ⟨r12_Q, continuous_r12_Q⟩, invFun := ⟨i12, hi12_cont⟩
    left_inv := ⟨{
      toFun := fun p => homeoE12S12.symm (H12_S p.1 (homeoE12S12 p.2))
      continuous_toFun := homeoE12S12.symm.continuous.comp
        (continuous_H12_S.comp (continuous_fst.prodMk (homeoE12S12.continuous.comp continuous_snd)))
      map_zero_left := fun _ => rfl
      map_one_left := fun x => by
        apply homeoE12S12.injective; rw [homeoE12S12.apply_symm_apply]; apply Subtype.ext
        obtain ⟨v, hv, hveq⟩ := exists_projMk (homeoE12S12 x).1
        have hS : homeoE12S12 x = ⟨projMk 5 v hv, by rw [hveq]; exact (homeoE12S12 x).2.1,
            by rw [hveq]; exact (homeoE12S12 x).2.2.1, by rw [hveq]; exact (homeoE12S12 x).2.2.2⟩ :=
          Subtype.ext hveq.symm
        have h24 : v 2 ≠ 0 ∨ v 4 ≠ 0 := by
          have := (homeoE12S12 x).2.2.1; rw [← hveq] at this
          simpa [Set.mem_union, mem_affineOpen_projMk] using this
        have hne : vDef12 (1 : unitInterval).1 v ≠ 0 := fun hc => by
          rcases h24 with h2 | h4
          · exact h2 (congrFun hc 2)
          · exact h4 (congrFun hc 4)
        change (H12_S 1 (homeoE12S12 x)).1 = (homeoE12S12 x).1
        rw [hS, H12_S_projMk_val 1 hv _ hne]
        exact projMk_congr _ _ (funext fun i => by fin_cases i <;> simp [vDef12])
    }⟩
    right_inv := by
      have : (⟨r12_Q, continuous_r12_Q⟩ : C(↥E12_Q, ↥E12p)).comp ⟨i12, hi12_cont⟩ =
          ContinuousMap.id _ := by
        ext y; exact congrArg Subtype.val (heE12_right y)
      rw [this]
  }

noncomputable def qMapE12 (p : Sphere 3 × Sphere 3) : ↥E12p :=
  let u := s3ToC2 p.1; let w := s3ToC2 p.2
  let v : Fin 6 → ℂ := ![0, w.1 0, u.1 0, -(w.1 1 * u.1 1), u.1 1, w.1 1 * u.1 0]
  have hne : v ≠ 0 := fun hc => u.2 (fin2_eq_zero (congrFun hc 2) (congrFun hc 4))
  ⟨projMk 5 v hne, (mem_Q4_projMk hne).mpr (by dsimp [v]; ring),
    by rw [mem_affineOpen_projMk]; simp [v],
    by simp only [Set.mem_union, mem_affineOpen_projMk]
       by_contra h; push Not at h; exact u.2 (fin2_eq_zero h.1 h.2),
    by simp only [Set.mem_union, mem_affineOpen_projMk]
       by_contra h; push Not at h
       by_cases hw0 : w.1 0 = 0
       · have hw1 : w.1 1 ≠ 0 := fun h1 => w.2 (fin2_eq_zero hw0 h1)
         exact u.2 (fin2_eq_zero ((mul_eq_zero.mp h.2).resolve_left hw1)
           ((mul_eq_zero.mp (neg_eq_zero.mp h.1.2)).resolve_left hw1))
       · exact hw0 h.1.1⟩

lemma continuous_qMapE12 : Continuous qMapE12 := by
  have hu : ∀ j, Continuous (fun p : Sphere 3 × Sphere 3 => (s3ToC2 p.1).1 j) :=
    fun j => (continuous_apply j).comp
      (continuous_subtype_val.comp (continuous_s3ToC2.comp continuous_fst))
  have hw : ∀ j, Continuous (fun p : Sphere 3 × Sphere 3 => (s3ToC2 p.2).1 j) :=
    fun j => (continuous_apply j).comp
      (continuous_subtype_val.comp (continuous_s3ToC2.comp continuous_snd))
  have hvec : Continuous (fun p : Sphere 3 × Sphere 3 =>
      (![(0 : ℂ), (s3ToC2 p.2).1 0, (s3ToC2 p.1).1 0, -((s3ToC2 p.2).1 1 * (s3ToC2 p.1).1 1),
        (s3ToC2 p.1).1 1, (s3ToC2 p.2).1 1 * (s3ToC2 p.1).1 0] : Fin 6 → ℂ)) :=
    continuous_vec6
      continuous_const
      (hw 0)
      (hu 0)
      (((hw 1).mul (hu 1)).neg)
      (hu 1)
      ((hw 1).mul (hu 0))
  exact Continuous.subtype_mk ((continuous_projMk 5).comp (hvec.subtype_mk
    (fun p hc => (s3ToC2 p.1).2 (fin2_eq_zero (congrFun hc 2) (congrFun hc 4))))) _

noncomputable def heE012_Q :
    ContinuousMap.HomotopyEquiv ↥(E0_Q ∩ E12_Q) (Sphere 3 × Sphere 3) :=
  ContinuousMap.HomotopyEquiv.trans homeoE012.toHomotopyEquiv
    (homotopyEquivProdCongr c2HomEquivS3 c2HomEquivS3)

abbrev iE12_Q (x : ↥(E0_Q ∩ E12_Q)) : ↥E12_Q := ⟨x.1, x.2.2⟩
lemma continuous_iE12_Q : Continuous iE12_Q := continuous_subtype_val.subtype_mk fun x => x.2.2

abbrev i1S_S3 (a : Sphere 3) : Sphere 3 × Sphere 3 := (a, baseSphere 3)
lemma continuous_i1S_S3 : Continuous i1S_S3 := continuous_id.prodMk continuous_const

lemma r12_i1_inj_E12 : Function.Injective
    (singHomMap (r12_Q ∘ iE12_Q ∘ heE012_Q.invFun ∘ i1S_S3)
      (continuous_r12_Q.comp (continuous_iE12_Q.comp
        (heE012_Q.invFun.continuous.comp continuous_i1S_S3))) 3) := by
  let tau : Sphere 3 → Sphere 3 := fun a =>
    ⟨![-a.1 0, -a.1 1, -a.1 2, a.1 3], by
      have ha := a.2; rw [Fin.sum_univ_four] at ha ⊢; dsimp; simp only [neg_sq]; exact ha⟩
  have htau_cont : Continuous tau :=
    Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact ((continuous_apply 0).comp continuous_subtype_val).neg
      · dsimp; exact ((continuous_apply 1).comp continuous_subtype_val).neg
      · dsimp; exact ((continuous_apply 2).comp continuous_subtype_val).neg
      · dsimp; exact (continuous_apply 3).comp continuous_subtype_val) _
  let i2S : Sphere 3 → Sphere 3 × Sphere 3 := fun b => (baseSphere 3, b)
  have hi2S : Continuous i2S := continuous_const.prodMk continuous_id
  have hdiag_eq : ∀ a : Sphere 3,
      r12_Q (iE12_Q (heE012_Q.invFun (i1S_S3 a))) = qMapE12 (a, tau a) := fun a => by
    apply Subtype.ext
    let u := s3ToC2 a
    have hb0 := s3ToC2_baseSphere.1; have hb1 := s3ToC2_baseSphere.2
    have htau0 : (s3ToC2 (tau a)).1 0 = -u.1 0 := by apply Complex.ext <;> simp [s3ToC2, tau, u]
    have htau1 : (s3ToC2 (tau a)).1 1 = -starRingEnd ℂ (u.1 1) := by
      apply Complex.ext <;> simp [s3ToC2, tau, u]
    have hpt : (homeoE12S12 (iE12_Q (heE012_Q.invFun (i1S_S3 a)))).1 =
        projMk 5 ![1, -u.1 0, u.1 0, 1, u.1 1, 0] (fun hc => one_ne_zero (congrFun hc 0)) := by
      let w0 : Fin 5 → ℂ :=
        ![-(u.1 0 * (s3ToC2 (baseSphere 3)).1 0 + u.1 1 * (s3ToC2 (baseSphere 3)).1 1),
          u.1 0, (s3ToC2 (baseSphere 3)).1 0, u.1 1, (s3ToC2 (baseSphere 3)).1 1]
      have b0 : (0 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w0 0 = 1 :=
        Fin.insertNth_apply_same _ _ _
      have b1 := insertNth_eq_succAbove (N := 5) 0 0 1 (by decide) w0
      have b2 := insertNth_eq_succAbove (N := 5) 0 1 2 (by decide) w0
      have b3 := insertNth_eq_succAbove (N := 5) 0 2 3 (by decide) w0
      have b4 := insertNth_eq_succAbove (N := 5) 0 3 4 (by decide) w0
      have b5 := insertNth_eq_succAbove (N := 5) 0 4 5 (by decide) w0
      change (homeoE0.symm (s3ToC2 (baseSphere 3), u.1)).1.1.1 = projMk 5 _ _
      rw [homeoE0_symm_val, affineEmbed_eq_projMk]
      refine projMk_congr _ _ (funext fun j => ?_)
      fin_cases j
      · exact b0
      · exact b1.trans (by dsimp [w0]; rw [hb0, hb1]; ring)
      · exact b2
      · exact b3.trans hb0
      · exact b4
      · exact b5.trans hb1
    have hS : homeoE12S12 (iE12_Q (heE012_Q.invFun (i1S_S3 a))) =
        ⟨projMk 5 ![1, -u.1 0, u.1 0, 1, u.1 1, 0] (fun hc => one_ne_zero (congrFun hc 0)),
          by rw [← hpt]; exact (homeoE12S12 _).2.1,
          by rw [← hpt]; exact (homeoE12S12 _).2.2.1,
          by rw [← hpt]; exact (homeoE12S12 _).2.2.2⟩ := Subtype.ext hpt
    have hne0 : vDef12 (0 : unitInterval).1 ![1, -u.1 0, u.1 0, 1, u.1 1, 0] ≠ 0 :=
      fun hc => u.2 (fin2_eq_zero (congrFun hc 2) (congrFun hc 4))
    change (H12_S 0 (homeoE12S12 (iE12_Q (heE012_Q.invFun (i1S_S3 a))))).1 = (qMapE12 (a, tau a)).1
    rw [hS, H12_S_projMk_val 0 _ _ hne0]
    have hns : ((Complex.normSq (u.1 0) + Complex.normSq (u.1 1) : ℝ) : ℂ) = 1 := by
      rw [s3ToC2_normSq a]; simp
    have hc0 := Complex.mul_conj (u.1 0); have hc1 := Complex.mul_conj (u.1 1)
    refine projMk_congr _ _ (funext fun j => ?_)
    fin_cases j
    · simp [vDef12]
    · simp [vDef12, htau0]
    · simp [vDef12, u]
    · dsimp [vDef12]; rw [hns, htau1]
      have h1 : (Complex.normSq (u.1 0) : ℂ) + (Complex.normSq (u.1 1) : ℂ) = 1 := by
        simpa using hns
      linear_combination -h1 - hc0 - hc1
    · simp [vDef12, u]
    · dsimp [vDef12]; rw [hns, htau1]; ring
  have hqi1_zero :
      singHomMap (qMapE12 ∘ i1S_S3) (continuous_qMapE12.comp continuous_i1S_S3) 3 = 0 := by
    have hmem : ∀ a : Sphere 3, qMapE12 (i1S_S3 a) ∈ A2_E := fun a => by
      change (qMapE12 (a, baseSphere 3)).1 ∈ affineOpen 5 1
      dsimp only [qMapE12]
      rw [mem_affineOpen_projMk]; change (s3ToC2 (baseSphere 3)).1 0 ≠ 0
      rw [s3ToC2_baseSphere.1]; exact one_ne_zero
    let liftA2 : Sphere 3 → ↥A2_E := fun a => ⟨qMapE12 (i1S_S3 a), hmem a⟩
    have hlift_cont : Continuous liftA2 :=
      (continuous_qMapE12.comp continuous_i1S_S3).subtype_mk hmem
    rw [singHomMap_congr_eq (continuous_qMapE12.comp continuous_i1S_S3)
      (continuous_subtype_val.comp hlift_cont) 3 (fun _ => rfl),
      singHomMap_comp Subtype.val continuous_subtype_val liftA2 hlift_cont,
      singHom_A2E_incl_zero, LinearMap.zero_comp]
  have hqi2_inj :
      Function.Injective (singHomMap (qMapE12 ∘ i2S) (continuous_qMapE12.comp hi2S) 3) := by
    let liftC1 : Sphere 3 → ↥C1_E := fun b => homeoC1E.symm (s3ToC2 b, 0)
    have hlift_cont : Continuous liftC1 :=
      homeoC1E.symm.continuous.comp (continuous_s3ToC2.prodMk continuous_const)
    have hfac : ∀ b : Sphere 3, qMapE12 (i2S b) = (liftC1 b).1 := fun b => by
      apply Subtype.ext
      let w2 : Fin 5 → ℂ := ![0, (s3ToC2 b).1 0, -((0 : ℂ) * (s3ToC2 b).1 1), 0, (s3ToC2 b).1 1]
      have b0 := insertNth_eq_succAbove (N := 5) 2 0 0 (by decide) w2
      have b1 := insertNth_eq_succAbove (N := 5) 2 1 1 (by decide) w2
      have b2 : (2 : Fin 6).insertNth (α := fun _ => ℂ) (1 : ℂ) w2 2 = 1 :=
        Fin.insertNth_apply_same _ _ _
      have b3 := insertNth_eq_succAbove (N := 5) 2 2 3 (by decide) w2
      have b4 := insertNth_eq_succAbove (N := 5) 2 3 4 (by decide) w2
      have b5 := insertNth_eq_succAbove (N := 5) 2 4 5 (by decide) w2
      change (qMapE12 (baseSphere 3, b)).1 = (homeoC1E.symm (s3ToC2 b, 0)).1.1
      rw [homeoC1E_symm_val, affineEmbed_eq_projMk]
      have hb0 := s3ToC2_baseSphere.1; have hb1 := s3ToC2_baseSphere.2
      refine projMk_congr _ _ (funext fun j => ?_)
      fin_cases j
      · exact b0.symm
      · exact b1.symm
      · exact hb0.trans b2.symm
      · exact (by dsimp [w2]; rw [hb1]; ring :
          -((s3ToC2 b).1 1 * (s3ToC2 (baseSphere 3)).1 1) = w2 2).trans b3.symm
      · exact hb1.trans b4.symm
      · exact (by dsimp [w2]; rw [hb0, mul_one] :
          (s3ToC2 b).1 1 * (s3ToC2 (baseSphere 3)).1 0 = w2 4).trans b5.symm
    rw [singHomMap_congr_eq (continuous_qMapE12.comp hi2S)
        (continuous_subtype_val.comp hlift_cont) 3 hfac,
      singHomMap_comp Subtype.val continuous_subtype_val liftC1 hlift_cont]
    refine singHom_E12p_from_C12.2.comp ?_
    let leftInv : ↥C1_E → Sphere 3 := fun x => c2ToS3 (homeoC1E x).1
    have hleft_cont : Continuous leftInv :=
      continuous_c2ToS3.comp (continuous_fst.comp homeoC1E.continuous)
    intro x y hxy
    have h := congrArg (singHomMap leftInv hleft_cont 3) hxy
    rw [← singHomMap_comp_apply, ← singHomMap_comp_apply,
      singHomMap_congr_eq (hleft_cont.comp hlift_cont) continuous_id 3 (fun b => by
        change c2ToS3 (homeoC1E (homeoC1E.symm (s3ToC2 b, 0))).1 = b
        rw [homeoC1E.apply_symm_apply]; exact c2ToS3_s3ToC2 b),
      singHomMap_id, LinearMap.id_apply, LinearMap.id_apply] at h
    exact h
  let diagTau : Sphere 3 → Sphere 3 × Sphere 3 := fun a => (a, tau a)
  have hdiag_cont : Continuous diagTau := continuous_id.prodMk htau_cont
  have hform : ∀ c : SingHom (Sphere 3) 3,
      singHomMap (r12_Q ∘ iE12_Q ∘ heE012_Q.invFun ∘ i1S_S3)
        (continuous_r12_Q.comp (continuous_iE12_Q.comp
          (heE012_Q.invFun.continuous.comp continuous_i1S_S3))) 3 c =
      singHomMap (qMapE12 ∘ i2S) (continuous_qMapE12.comp hi2S) 3
        (singHomMap tau htau_cont 3 c) := fun c => by
    rw [singHomMap_congr_eq
      (continuous_r12_Q.comp (continuous_iE12_Q.comp
        (heE012_Q.invFun.continuous.comp continuous_i1S_S3)))
      (continuous_qMapE12.comp hdiag_cont) 3 hdiag_eq,
      singHomMap_comp_apply qMapE12 continuous_qMapE12 diagTau hdiag_cont]
    have hd := singHom_prod_sphere3_decomp (singHomMap diagTau hdiag_cont 3 c)
    rw [← singHomMap_comp_apply Prod.fst continuous_fst diagTau hdiag_cont,
      ← singHomMap_comp_apply Prod.snd continuous_snd diagTau hdiag_cont,
      singHomMap_congr_eq (continuous_fst.comp hdiag_cont) continuous_id 3 (fun _ => rfl),
      singHomMap_id, LinearMap.id_apply,
      singHomMap_congr_eq (continuous_snd.comp hdiag_cont) htau_cont 3 (fun _ => rfl)] at hd
    rw [hd, map_add, ← singHomMap_comp_apply, hqi1_zero, LinearMap.zero_apply, zero_add,
      ← singHomMap_comp_apply]
  intro c₁ c₂ hc
  rw [hform c₁, hform c₂] at hc
  have ht := hqi2_inj hc
  have ht2 := congrArg (singHomMap tau htau_cont 3) ht
  rw [← singHomMap_comp_apply, ← singHomMap_comp_apply,
    singHomMap_congr_eq (htau_cont.comp htau_cont) continuous_id 3
      (fun a => Subtype.ext (funext fun i => by fin_cases i <;> simp [tau])),
    singHomMap_id, LinearMap.id_apply, LinearMap.id_apply] at ht2
  exact ht2

lemma subsingleton_singHom_O12_four : Subsingleton (SingHom ↥(O1_Q ∩ O2_Q) 4) := by
  let heE0 : ContinuousMap.HomotopyEquiv ↥E0_Q (Sphere 3) :=
    ContinuousMap.HomotopyEquiv.trans homeoE0.toHomotopyEquiv
      (ContinuousMap.HomotopyEquiv.trans
        (homotopyEquivProdContractible {v : Fin 2 → ℂ // v ≠ 0} (Fin 2 → ℂ) 0) c2HomEquivS3)
  have hsubE0 : Subsingleton (SingHom ↥E0_Q 4) := by
    have := singHomSphereSubsingleton (n := 3) (k := 4) (by omega) (by omega) (by omega)
    exact (singHomEquivOfHomotopyEquiv heE0 4).toEquiv.subsingleton
  have hsubE12 : Subsingleton (SingHom ↥E12_Q 4) := by
    have := singHom_E12p_from_C12.1
    exact (singHomEquivOfHomotopyEquiv homotopyEquivE12 4).toEquiv.subsingleton
  let iE0 : ↥(E0_Q ∩ E12_Q) → ↥E0_Q := fun x => ⟨x.1, x.2.1⟩
  have hiE0 : Continuous iE0 := continuous_subtype_val.subtype_mk fun x => x.2.1
  have hmvInc_inj : Function.Injective (mvInc E0_Q E12_Q 3) := by
    intro z₁ z₂ hz
    let eH := singHomEquivOfHomotopyEquiv heE012_Q 3
    suffices h0 : ∀ z : SingHom ↥(E0_Q ∩ E12_Q) 3, mvInc E0_Q E12_Q 3 z = 0 → z = 0 by
      exact sub_eq_zero.mp (h0 (z₁ - z₂) (by rw [map_sub, hz, sub_self]))
    intro z hz0
    let w := eH z
    have hzw : z = singHomMap heE012_Q.invFun heE012_Q.invFun.continuous 3 w := by
      rw [← singHomEquivOfHomotopyEquiv_symm_apply]; exact (eH.symm_apply_apply z).symm
    have hcompE0 : ∀ p : Sphere 3 × Sphere 3,
        heE0.toFun (iE0 (heE012_Q.invFun p)) = p.2 := fun p => by
      change c2ToS3 (homeoE0 (homeoE0.symm (s3ToC2 p.2, (s3ToC2 p.1).1))).1 = p.2
      rw [homeoE0.apply_symm_apply]; exact c2ToS3_s3ToC2 p.2
    have hc2 : singHomMap Prod.snd continuous_snd 3 w = 0 := by
      have h1 : singHomMap iE0 hiE0 3 z = 0 := congrArg Prod.fst hz0
      have h2 := congrArg (singHomMap heE0.toFun heE0.toFun.continuous 3) h1
      rw [hzw, map_zero, ← singHomMap_comp_apply, ← singHomMap_comp_apply,
        singHomMap_congr_eq ((heE0.toFun.continuous.comp hiE0).comp heE012_Q.invFun.continuous)
          continuous_snd 3 hcompE0] at h2
      exact h2
    have hw_eq : w = singHomMap i1S_S3 continuous_i1S_S3 3
        (singHomMap Prod.fst continuous_fst 3 w) := by
      have hd := singHom_prod_sphere3_decomp w
      rw [hc2, map_zero, add_zero] at hd; exact hd
    have hc1 : singHomMap Prod.fst continuous_fst 3 w = 0 := by
      have h1 : singHomMap iE12_Q continuous_iE12_Q 3 z = 0 :=
        neg_eq_zero.mp (congrArg Prod.snd hz0)
      have h2 := congrArg (singHomMap r12_Q continuous_r12_Q 3) h1
      rw [hzw, hw_eq, map_zero,
        ← singHomMap_comp_apply heE012_Q.invFun heE012_Q.invFun.continuous i1S_S3 continuous_i1S_S3,
        ← singHomMap_comp_apply iE12_Q continuous_iE12_Q _ _,
        ← singHomMap_comp_apply r12_Q continuous_r12_Q _ _] at h2
      exact r12_i1_inj_E12 (h2.trans (map_zero _).symm)
    rw [hzw, hw_eq, hc1, map_zero, map_zero]
  have hker : LinearMap.ker (mvInc E0_Q E12_Q 3) = ⊥ := LinearMap.ker_eq_bot.mpr hmvInc_inj
  have hbd : mvBoundary isOpen_E0_Q isOpen_E12_Q E0_Q_union_E12_Q 3 = 0 := by
    refine LinearMap.ext fun z => ?_
    have hmem : mvBoundary isOpen_E0_Q isOpen_E12_Q E0_Q_union_E12_Q 3 z ∈
        LinearMap.ker (mvInc E0_Q E12_Q 3) := by
      rw [← mv_exact_at_UV isOpen_E0_Q isOpen_E12_Q E0_Q_union_E12_Q 3]; exact ⟨z, rfl⟩
    rw [hker, Submodule.mem_bot] at hmem; rw [LinearMap.zero_apply]; exact hmem
  have hsurj : Function.Surjective (mvSum E0_Q E12_Q 4) := by
    rw [← LinearMap.range_eq_top, mv_exact_at_Z isOpen_E0_Q isOpen_E12_Q E0_Q_union_E12_Q 3, hbd]
    exact LinearMap.ker_zero
  exact ⟨fun a b => by
    obtain ⟨u, rfl⟩ := hsurj a; obtain ⟨v, rfl⟩ := hsurj b
    rw [Prod.ext (hsubE0.elim u.1 v.1) (hsubE12.elim u.2 v.2)]⟩

lemma exists_inj_Q4_four : ∃ ι : ℚ × ℚ →ₗ[ℚ] SingHom ↥Q4 4, Function.Injective ι := by
  have : Subsingleton (SingHom ↥(O1_Q ∩ O2_Q) 4) := subsingleton_singHom_O12_four
  let eO1 : SingHom ↥O1_Q 4 ≃ₗ[ℚ] ℚ :=
    (singHomEquivOfHomotopyEquiv homotopyEquivO1CP2 4).trans singHomComplexProj2Four
  let eO2 : SingHom ↥O2_Q 4 ≃ₗ[ℚ] ℚ :=
    (singHomEquivOfHomeomorph homeoO2O1 4).trans eO1
  have hsum_inj : Function.Injective (mvSum O1_Q O2_Q 4) := by
    rw [← LinearMap.ker_eq_bot, ← mv_exact_at_prod isOpen_O1_Q isOpen_O2_Q O1_Q_union_O2_Q 4,
      linearMap_eq_zero_of_subsingleton_dom (mvInc O1_Q O2_Q 4), LinearMap.range_zero]
  refine ⟨(mvSum O1_Q O2_Q 4).comp (eO1.symm.prodCongr eO2.symm).toLinearMap,
    hsum_inj.comp (eO1.symm.prodCongr eO2.symm).injective⟩

theorem disproof_main :
    ¬ (∀ (N d : ℕ) (X Y : Set (ComplexProj N)),
        IsProjectiveComplexManifold N d X →
        IsIrreducibleHypersurface N d X Y →
        ∀ (M : ℕ) (Ytilde : Set (ComplexProj M)) (f : Ytilde → Y)
          (hf : IsDesingularization N d M Y Ytilde f) (i : ℕ),
          ∃ gysin : SingularCohomology (↥Ytilde) i →ₗ[ℚ] SingularCohomology (↥X) (i + 2),
            LinearMap.range (gysin.comp (cohomPullback f hf.2.1 i)) =
              LinearMap.ker (cohomPullback (openComplIncl X Y)
                (Continuous.subtype_mk continuous_subtype_val (fun x => x.2.1)) (i + 2))) := by
  intro hmain
  obtain ⟨gysin, hexact⟩ := hmain 5 4 Q4 Y4 isProjectiveComplexManifold_Q4
    isIrreducibleHypersurface_Y4 11 Ytilde1 fRes isDesingularization_fRes 2
  have : Subsingleton (SingHom ↥(Q4 \ Y4) 4) := subsingleton_singHom_Q4_diff_Y4
  have : Subsingleton (Module.Dual ℚ (SingHom ↥(Q4 \ Y4) 4)) :=
    ⟨fun φ ψ => linearMap_eq_zero_of_subsingleton_dom φ ▸
      linearMap_eq_zero_of_subsingleton_dom ψ ▸ rfl⟩
  have : Subsingleton (SingularCohomology ↥(Q4 \ Y4) 4) :=
    (uctEquiv ↥(Q4 \ Y4) 4).toEquiv.subsingleton
  let L : SingularCohomology ↥Y4 2 →ₗ[ℚ] SingularCohomology ↥Q4 4 :=
    gysin.comp (cohomPullback fRes isDesingularization_fRes.2.1 2)
  have hL_surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, hexact, eq_top_iff]
    intro β _; rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  obtain ⟨y₀, hy₀⟩ := exists_gen_singHom_Y4_two
  let evalY : SingularCohomology ↥Y4 2 →ₗ[ℚ] ℚ :=
    (dualEval y₀).comp (uctEquiv ↥Y4 2).toLinearMap
  have hevalY_inj : Function.Injective evalY := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα; rw [LinearMap.mem_ker] at hα
    apply (uctEquiv ↥Y4 2).injective; rw [map_zero]
    refine LinearMap.ext fun y => ?_; obtain ⟨c, rfl⟩ := hy₀ y
    rw [map_smul, LinearMap.zero_apply]; change c * evalY α = 0; rw [hα, mul_zero]
  obtain ⟨ι, hι_inj⟩ := exists_inj_Q4_four
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range ι)
  let ret : SingHom ↥Q4 4 →ₗ[ℚ] ℚ × ℚ :=
    LinearMap.linearProjOfIsCompl W ι hι_inj hW
  have hret_ι : ∀ p : ℚ × ℚ, ret (ι p) = p :=
    LinearMap.linearProjOfIsCompl_apply_left W ι hι_inj hW
  let π : SingularCohomology ↥Q4 4 →ₗ[ℚ] ℚ × ℚ :=
    LinearMap.prod
      ((dualEval (ι (1, 0))).comp (uctEquiv ↥Q4 4).toLinearMap)
      ((dualEval (ι (0, 1))).comp (uctEquiv ↥Q4 4).toLinearMap)
  have hπ_surj : Function.Surjective π := by
    intro ⟨a, b⟩
    let φ : Module.Dual ℚ (SingHom ↥Q4 4) :=
      ((a • LinearMap.fst ℚ ℚ ℚ) + (b • LinearMap.snd ℚ ℚ ℚ)).comp ret
    refine ⟨(uctEquiv ↥Q4 4).symm φ, ?_⟩
    apply Prod.ext
    · change uctEquiv ↥Q4 4 ((uctEquiv ↥Q4 4).symm φ) (ι (1, 0)) = a
      rw [(uctEquiv ↥Q4 4).apply_symm_apply]; simp [φ, hret_ι]
    · change uctEquiv ↥Q4 4 ((uctEquiv ↥Q4 4).symm φ) (ι (0, 1)) = b
      rw [(uctEquiv ↥Q4 4).apply_symm_apply]; simp [φ, hret_ι]
  have hcomp_surj : Function.Surjective (π.comp L) := hπ_surj.comp hL_surj
  obtain ⟨α₁, hα₁⟩ := hcomp_surj (1, 0)
  obtain ⟨α₂, hα₂⟩ := hcomp_surj (0, 1)
  let r₁ : ℚ := evalY α₁; let r₂ : ℚ := evalY α₂
  have hlin : r₂ • α₁ - r₁ • α₂ = 0 := hevalY_inj (by
    rw [map_sub, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul]
    change r₂ * r₁ - r₁ * r₂ = 0; ring)
  have hpair : (r₂, -r₁) = ((0 : ℚ), (0 : ℚ)) := by
    have := congrArg (π.comp L) hlin
    rw [map_sub, map_smul, map_smul, map_zero, hα₁, hα₂] at this
    simpa using this
  have hr₁ : r₁ = 0 := neg_eq_zero.mp (congrArg Prod.snd hpair)
  have hα₁_zero : α₁ = 0 := hevalY_inj (hr₁.trans (map_zero evalY).symm)
  rw [hα₁_zero, map_zero] at hα₁
  exact one_ne_zero (congrArg Prod.fst hα₁.symm)

end MO104336Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104336.main) :=
  MO104336Proof.disproof_main
