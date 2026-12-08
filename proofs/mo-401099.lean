import OMAStatements.S_mo_401099
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Affirmative Resolution of MathOverflow 401099

For every field `k` and every rationally contractible presheaf `F : (Sm/k)^op -> Ab`, we prove:
1. `F` embeds into a rationally contractible injective presheaf `I`;
2. `F` admits an injective resolution `0 -> F -> I^0 -> I^1 -> ...` whose terms `I^n` are all
   rationally contractible.

The proof has four self-contained steps:
* **Step 1 (Small skeleton of nonempty smooth finite-type `k`-schemes).** Every `S` in `Sm/k` is
  quasi-compact and locally of finite type over `Spec k`, hence covered by finitely many open
  immersions `Spec (k[x_0, ..., x_{m_i - 1}] / I_i) -> S` over `Spec k`. Recording the induced
  overlap opens and transition morphisms produces a `Type u`-indexed family `rep : Idx -> Sm k` of
  nonempty objects meeting every isomorphism class of nonempty objects of `Sm/k`.
* **Step 2 (Co-Yoneda injectives over nonempty schemes are rationally contractible).** For any
  `S : Sm k` and `D : AddCommGrpCat.{u}`, define `coYoneda S D` by `X |-> ((S -> X) -> D)`. When
  `D` is injective in `Ab`, `coYoneda S D` is injective in `(Sm/k)^op -> Ab` (right adjoint to
  exact evaluation at `S`). When `S` is nonempty, `0 != 1 : S -> A^1_k`, so the global cylinder
  homomorphism `H_X : ((S -> X) -> D) -> ((S -> X x_k A^1_k) -> D)` sending `phi` to
  `g |-> if pr_2 o g = const_1 then phi (pr_1 o g) else 0` is natural in `X` and satisfies
  `i_1^* o H_X = id` and `i_0^* o H_X = 0` after passing to `C(coYoneda S D)(X)` via the top open
  neighborhood `U = X x_k A^1_k`. Moreover `(coYoneda S D)(E) = 0` for every empty `E : Sm k`.
* **Step 3 (Uniform top-open contractions pass to arbitrary small products).** Because every factor
  uses the single open `U = top = X x_k A^1_k`, the pointwise product
  `I = prod_{a : Idx} coYoneda (rep a) (D_a)` over injective `D_a` with `G(rep a) >-> D_a` is
  simultaneously injective, rationally contractible, and zero on empty schemes, and receives a
  monomorphism `G >-> I` for every presheaf `G` that vanishes on empty schemes.
* **Step 4 (Vanishing on empty schemes and inductive resolution).** For an empty `E : Sm k`, the
  sections `i_0, i_1 : E -> U` coincide for every `U : CylNbhd E`, so `i_0^* = i_1^*` at `E` and
  every rationally contractible presheaf `F` satisfies `F(E) = 0`. Since `I(E) = 0` is inherited
  by `cokernel (G >-> I)`, iterating Step 3 produces an injective resolution of `F` in which every
  term `I^n` is rationally contractible.
-/

namespace MO401099Proof

open CategoryTheory AlgebraicGeometry Limits Opposite OMA.S_mo_401099

universe u

noncomputable section

/-! ## Step 1: Small representative family for nonempty objects of `Sm/k` -/

abbrev ModelRing (k : Type u) [Field k] : Type u :=
  Σ m : ℕ, Ideal (MvPolynomial (Fin m) k)

def modelSpec {k : Type u} [Field k] (r : ModelRing k) : Scheme.{u} :=
  Spec (CommRingCat.of (MvPolynomial (Fin r.1) k ⧸ r.2))

def modelHom {k : Type u} [Field k] (r : ModelRing k) : modelSpec r ⟶ baseSpec k :=
  Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin r.1) k ⧸ r.2)))

def RealizesGluing {k : Type u} [Field k] (n : ℕ) (r : Fin n → ModelRing k)
    (V : ∀ i : Fin n, Fin n → (modelSpec (r i)).Opens)
    (t : ∀ i j : Fin n, (V i j : Scheme.{u}) ⟶ (V j i : Scheme.{u}))
    (S : Sm k) : Prop :=
  Nonempty S.obj.left ∧
    ∃ (g : ∀ i : Fin n, modelSpec (r i) ⟶ S.obj.left),
      (∀ i, IsOpenImmersion (g i)) ∧
      (∀ i, g i ≫ S.obj.hom = modelHom (r i)) ∧
      (∀ x : S.obj.left, ∃ i, x ∈ Set.range (g i).base) ∧
      (∀ i j, (V i j : Set (modelSpec (r i))) = (g i).base ⁻¹' Set.range (g j).base) ∧
      (∀ i j, (V i j).ι ≫ g i = t i j ≫ (V j i).ι ≫ g j)

def ModelIdx (k : Type u) [Field k] : Type u :=
  Σ (n : ℕ) (r : Fin n → ModelRing k)
    (V : ∀ i : Fin n, Fin n → (modelSpec (r i)).Opens)
    (t : ∀ i j : Fin n, (V i j : Scheme.{u}) ⟶ (V j i : Scheme.{u})),
    PLift (∃ S : Sm k, RealizesGluing n r V t S)

lemma gluing_iso {k : Type u} [Field k] {n : ℕ} {r : Fin n → ModelRing k}
    {V : ∀ i : Fin n, Fin n → (modelSpec (r i)).Opens}
    {t : ∀ i j : Fin n, (V i j : Scheme.{u}) ⟶ (V j i : Scheme.{u})}
    {S₁ S₂ : Sm k} (h₁ : RealizesGluing n r V t S₁) (h₂ : RealizesGluing n r V t S₂) :
    Nonempty (S₁ ≅ S₂) := by
  classical
  obtain ⟨_, g₁, ho₁, hs₁, hcov₁, hV₁, ht₁⟩ := h₁
  obtain ⟨_, g₂, ho₂, hs₂, hcov₂, hV₂, ht₂⟩ := h₂
  have glue : ∀ (A B : Scheme.{u}) (gA : ∀ i, modelSpec (r i) ⟶ A)
      (gB : ∀ i, modelSpec (r i) ⟶ B),
      (∀ i, IsOpenImmersion (gA i)) →
      (∀ x : A, ∃ i, x ∈ Set.range (gA i).base) →
      (∀ i j, (V i j : Set (modelSpec (r i))) = (gA i).base ⁻¹' Set.range (gA j).base) →
      (∀ i j, (V i j).ι ≫ gA i = t i j ≫ (V j i).ι ≫ gA j) →
      (∀ i j, (V i j).ι ≫ gB i = t i j ≫ (V j i).ι ≫ gB j) →
      ∃ φ : A ⟶ B, ∀ i, gA i ≫ φ = gB i := by
    intro A B gA gB hoA hcovA hVA htA htB
    let cov : A.OpenCover :=
      { I₀ := Fin n
        X := fun i => modelSpec (r i)
        f := gA
        mem₀ := (Scheme.presieve₀_mem_precoverage_iff _).mpr
          ⟨fun x => let ⟨i, hi⟩ := hcovA x; ⟨i, hi⟩, hoA⟩ }
    refine ⟨cov.glueMorphisms gB fun i j => ?_, cov.ι_glueMorphisms gB _⟩
    have hrng : Set.range (pullback.fst (gA i) (gA j)).base ⊆ Set.range (V i j).ι.base := by
      rw [(V i j).range_ι, hVA i j]
      rintro _ ⟨p, rfl⟩
      have hp :=
        congrFun (congrArg (fun m => m.base) (pullback.condition (f := gA i) (g := gA j))) p
      exact ⟨(pullback.snd (gA i) (gA j)).base p, hp.symm⟩
    let l₁ : pullback (gA i) (gA j) ⟶ V i j :=
      IsOpenImmersion.lift (V i j).ι (pullback.fst (gA i) (gA j)) hrng
    have hl₁ : l₁ ≫ (V i j).ι = pullback.fst (gA i) (gA j) :=
      IsOpenImmersion.lift_fac (V i j).ι _ hrng
    have hl₂ : l₁ ≫ t i j ≫ (V j i).ι = pullback.snd (gA i) (gA j) := by
      have := hoA j
      rw [← cancel_mono (gA j), Category.assoc, Category.assoc, ← htA i j,
        ← Category.assoc, hl₁, pullback.condition]
    rw [← hl₁, ← hl₂, Category.assoc, htB i j, Category.assoc, Category.assoc]
  obtain ⟨φ, hφ⟩ := glue S₁.obj.left S₂.obj.left g₁ g₂ ho₁ hcov₁ hV₁ ht₁ ht₂
  obtain ⟨ψ, hψ⟩ := glue S₂.obj.left S₁.obj.left g₂ g₁ ho₂ hcov₂ hV₂ ht₂ ht₁
  let cov₁ : S₁.obj.left.OpenCover :=
    { I₀ := Fin n, X := fun i => modelSpec (r i), f := g₁,
      mem₀ := (Scheme.presieve₀_mem_precoverage_iff _).mpr ⟨hcov₁, ho₁⟩ }
  let cov₂ : S₂.obj.left.OpenCover :=
    { I₀ := Fin n, X := fun i => modelSpec (r i), f := g₂,
      mem₀ := (Scheme.presieve₀_mem_precoverage_iff _).mpr ⟨hcov₂, ho₂⟩ }
  have hφψ : φ ≫ ψ = 𝟙 S₁.obj.left := cov₁.hom_ext _ _ fun i => by
    change g₁ i ≫ φ ≫ ψ = g₁ i ≫ 𝟙 _; rw [← Category.assoc, hφ i, hψ i, Category.comp_id]
  have hψφ : ψ ≫ φ = 𝟙 S₂.obj.left := cov₂.hom_ext _ _ fun i => by
    change g₂ i ≫ ψ ≫ φ = g₂ i ≫ 𝟙 _; rw [← Category.assoc, hψ i, hφ i, Category.comp_id]
  have hw : φ ≫ S₂.obj.hom = S₁.obj.hom := cov₁.hom_ext _ _ fun i => by
    change g₁ i ≫ φ ≫ S₂.obj.hom = g₁ i ≫ S₁.obj.hom
    rw [← Category.assoc, hφ i, hs₂ i, hs₁ i]
  exact ⟨ObjectProperty.isoMk _
    (Over.isoMk { hom := φ, inv := ψ, hom_inv_id := hφψ, inv_hom_id := hψφ } hw)⟩

lemma exists_realizesGluing {k : Type u} [Field k] (S : Sm k) (hS : Nonempty S.obj.left) :
    ∃ (n : ℕ) (r : Fin n → ModelRing k)
      (V : ∀ i : Fin n, Fin n → (modelSpec (r i)).Opens)
      (t : ∀ i j : Fin n, (V i j : Scheme.{u}) ⟶ (V j i : Scheme.{u})),
      RealizesGluing n r V t S := by
  classical
  have hft : LocallyOfFiniteType S.obj.hom := S.property.2.1
  have hqc : QuasiCompact S.obj.hom := S.property.2.2
  have hcomp : IsCompact (Set.univ : Set S.obj.left) := by
    simpa using QuasiCompact.isCompact_preimage (f := S.obj.hom) Set.univ isOpen_univ isCompact_univ
  have haff_cov : ∀ x : S.obj.left, ∃ U : S.obj.left.affineOpens, x ∈ (U.1 : Set S.obj.left) :=
    fun x => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
        S.obj.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact ⟨⟨U, hU⟩, hx⟩
  choose Uof hxU using haff_cov
  obtain ⟨fs, hfs⟩ := hcomp.elim_finite_subcover (fun x => ((Uof x).1 : Set S.obj.left))
    (fun x => (Uof x).1.2) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let n : ℕ := fs.card
  let eFin : Fin n ≃ fs := fs.equivFin.symm
  let U : Fin n → S.obj.left.affineOpens := fun i => Uof (eFin i).1
  let topAff : (baseSpec k).affineOpens := ⟨⊤, isAffineOpen_top (baseSpec k)⟩
  let eSpecK : k ≃+* Γ(baseSpec k, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have hmod : ∀ i : Fin n, ∃ (ri : ModelRing k) (gi : modelSpec ri ⟶ S.obj.left),
      IsOpenImmersion gi ∧ gi ≫ S.obj.hom = modelHom ri ∧
        Set.range gi.base = ((U i).1 : Set S.obj.left) := fun i => by
    let φi := S.obj.hom.appLE topAff.1 (U i).1 le_top
    have hfg : φi.hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) S.obj.hom hft topAff (U i) le_top
    let ψi : k →+* Γ(S.obj.left, (U i).1) := φi.hom.comp eSpecK.toRingHom
    have hψfg : ψi.FiniteType :=
      RingHom.FiniteType.comp hfg (RingHom.FiniteType.of_surjective _ eSpecK.surjective)
    let _ : Algebra k Γ(S.obj.left, (U i).1) := ψi.toAlgebra
    have : Algebra.FiniteType k Γ(S.obj.left, (U i).1) := hψfg
    obtain ⟨m, f, hfsurj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
    let I : Ideal (MvPolynomial (Fin m) k) := RingHom.ker f.toRingHom
    let ri : ModelRing k := ⟨m, I⟩
    let eqv : (MvPolynomial (Fin m) k ⧸ I) ≃ₐ[k] Γ(S.obj.left, (U i).1) :=
      Ideal.quotientKerAlgEquivOfSurjective hfsurj
    let isoR : CommRingCat.of Γ(S.obj.left, (U i).1) ≅
        CommRingCat.of (MvPolynomial (Fin m) k ⧸ I) :=
      eqv.symm.toRingEquiv.toCommRingCatIso
    let isoS : modelSpec ri ≅ (U i).1 :=
      Scheme.Spec.mapIso isoR.op ≪≫ (U i).2.isoSpec.symm
    let gi : modelSpec ri ⟶ S.obj.left := isoS.hom ≫ (U i).1.ι
    have hgi_open : IsOpenImmersion gi := inferInstance
    have hgi_rng : Set.range gi.base = ((U i).1 : Set S.obj.left) := by
      have hsurj : Function.Surjective isoS.hom.base :=
        (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso isoS)).surjective
      change Set.range ((U i).1.ι.base ∘ isoS.hom.base) = _
      rw [Set.range_comp, hsurj.range_eq, Set.image_univ, (U i).1.range_ι]
    have hgi_hom : gi ≫ S.obj.hom = modelHom ri := by
      have hUi : IsAffineOpen (U i).1 := (U i).2
      have htop : IsAffineOpen (⊤ : (baseSpec k).Opens) := isAffineOpen_top (baseSpec k)
      have happ : hUi.fromSpec ≫ S.obj.hom =
          Spec.map φi ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
        rw [← IsAffineOpen.SpecMap_appLE_fromSpec S.obj.hom htop hUi le_top,
          IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
      let sm : modelSpec ri ⟶ Spec Γ(S.obj.left, (U i).1) := Spec.map isoR.hom
      have hgi_eq : gi = sm ≫ hUi.fromSpec := Category.assoc _ _ _
      have h1 : gi ≫ S.obj.hom =
          Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ φi ≫ isoR.hom) := by
        rw [hgi_eq, Category.assoc, happ]
        change Spec.map isoR.hom ≫ _ = _
        rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      have h2 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ φi ≫ isoR.hom) =
          CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k ⧸ I)) := by
        ext x; exact eqv.symm.commutes x
      exact h1.trans (congrArg Spec.map h2)
    exact ⟨ri, gi, hgi_open, hgi_hom, hgi_rng⟩
  choose r g ho hs hrng using hmod
  let V : ∀ i : Fin n, Fin n → (modelSpec (r i)).Opens := fun i j =>
    (TopologicalSpace.Opens.map (g i).base).obj (g j).opensRange
  have ht_ex : ∀ i j : Fin n, ∃ tij : (V i j : Scheme.{u}) ⟶ (V j i : Scheme.{u}),
      (V i j).ι ≫ g i = tij ≫ (V j i).ι ≫ g j := fun i j => by
    have _ : IsOpenImmersion (g j) := ho j
    have _ : IsOpenImmersion ((V j i).ι ≫ g j) := inferInstance
    have hsub : Set.range ((V i j).ι ≫ g i).base ⊆ Set.range ((V j i).ι ≫ g j).base := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨w, hw⟩ : (g i).base z.1 ∈ Set.range (g j).base := z.2
      have hwV : w ∈ V j i := ⟨z.1, hw.symm⟩
      exact ⟨⟨w, hwV⟩, hw⟩
    exact ⟨IsOpenImmersion.lift ((V j i).ι ≫ g j) ((V i j).ι ≫ g i) hsub,
      (IsOpenImmersion.lift_fac ((V j i).ι ≫ g j) ((V i j).ι ≫ g i) hsub).symm⟩
  choose t ht using ht_ex
  refine ⟨n, r, V, t, hS, g, ho, hs, fun x => ?_, fun _ _ => rfl, ht⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hfs (Set.mem_univ x))
  refine ⟨eFin.symm ⟨y, hy⟩, ?_⟩
  rw [hrng]; simpa [U] using hxy

lemma small_nonempty_Sm (k : Type u) [Field k] :
    ∃ (Idx : Type u) (rep : Idx → Sm k),
      (∀ a : Idx, Nonempty (rep a).obj.left) ∧
      (∀ S : Sm k, Nonempty S.obj.left → ∃ a : Idx, Nonempty (rep a ≅ S)) := by
  refine ⟨ModelIdx k, fun a => a.2.2.2.2.down.choose,
    fun a => a.2.2.2.2.down.choose_spec.1, fun S hS => ?_⟩
  obtain ⟨n, r, V, t, hR⟩ := exists_realizesGluing S hS
  let a : ModelIdx k := ⟨n, r, V, t, ⟨⟨S, hR⟩⟩⟩
  exact ⟨a, gluing_iso a.2.2.2.2.down.choose_spec hR⟩

/-! ## Step 2: Uniform top-open cylinder contractions and co-Yoneda injectives -/

abbrev nbhdSec0 {k : Type u} [Field k] (X : Sm k) (U : CylNbhd X) : X ⟶ nbhdObj X U :=
  nbhdSecAux X U 0 U.2.1

abbrev nbhdSec1 {k : Type u} [Field k] (X : Sm k) (U : CylNbhd X) : X ⟶ nbhdObj X U :=
  nbhdSecAux X U 1 U.2.2

def topNbhd {k : Type u} [Field k] (X : Sm k) : CylNbhd X :=
  ⟨⊤, Set.subset_univ _, Set.subset_univ _⟩

structure TopContraction {k : Type u} [Field k] (P : AbPresheaf k) where
  hom : ∀ X : Sm k, P.obj (op X) ⟶ P.obj (op (nbhdObj X (topNbhd X)))
  nat : ∀ {Y X : Sm k} (f : Y ⟶ X),
    P.map f.op ≫ hom Y = hom X ≫ P.map (nbhdMap f (topNbhd X)).op
  sec1 : ∀ X : Sm k, hom X ≫ P.map (nbhdSec1 X (topNbhd X)).op = 𝟙 (P.obj (op X))
  sec0 : ∀ X : Sm k, hom X ≫ P.map (nbhdSec0 X (topNbhd X)).op = 0

lemma isRationallyContractible_of_topContraction {k : Type u} [Field k]
    {P : AbPresheaf k} (H : TopContraction P) : IsRationallyContractible P := by
  let ιT : ∀ X : Sm k,
      P.obj (op (nbhdObj X (topNbhd X))) ⟶ (ratCyl P).obj (op X) :=
    fun X => colimit.ι (cylDiagram P X) (op (topNbhd X))
  refine ⟨{ app := fun X => H.hom X.unop ≫ ιT X.unop
            naturality := fun {X Y} f => by
              let mF : P.obj (op (nbhdObj X.unop (topNbhd X.unop))) ⟶
                  P.obj (op (nbhdObj Y.unop (topNbhd Y.unop))) :=
                P.map (nbhdMap f.unop (topNbhd X.unop)).op
              have hnat : P.map f ≫ H.hom Y.unop = H.hom X.unop ≫ mF := H.nat f.unop
              have hdesc : ιT X.unop ≫ (ratCyl P).map f = mF ≫ ιT Y.unop :=
                colimit.ι_desc _ (op (topNbhd X.unop))
              change P.map f ≫ H.hom Y.unop ≫ ιT Y.unop =
                (H.hom X.unop ≫ ιT X.unop) ≫ (ratCyl P).map f
              rw [Category.assoc (H.hom X.unop), hdesc,
                ← Category.assoc (H.hom X.unop), ← hnat, Category.assoc] }, ?_, ?_⟩
  · refine NatTrans.ext (funext fun X => ?_)
    have hdesc : ιT X.unop ≫ (pull1 P).app X = P.map (nbhdSec1 X.unop (topNbhd X.unop)).op :=
      colimit.ι_desc _ (op (topNbhd X.unop))
    change (H.hom X.unop ≫ ιT X.unop) ≫ (pull1 P).app X = 𝟙 (P.obj X)
    rw [Category.assoc, hdesc]
    exact H.sec1 X.unop
  · refine NatTrans.ext (funext fun X => ?_)
    have hdesc : ιT X.unop ≫ (pull0 P).app X = P.map (nbhdSec0 X.unop (topNbhd X.unop)).op :=
      colimit.ι_desc _ (op (topNbhd X.unop))
    change (H.hom X.unop ≫ ιT X.unop) ≫ (pull0 P).app X = 0
    rw [Category.assoc, hdesc]
    exact H.sec0 X.unop

def coYonedaPsh {k : Type u} [Field k] (S : Sm k) (D : AddCommGrpCat.{u}) : AbPresheaf k where
  obj X := AddCommGrpCat.of ((S ⟶ X.unop) → D)
  map f := AddCommGrpCat.ofHom
    { toFun := fun φ g => φ (g ≫ f.unop)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := AddCommGrpCat.ext fun φ => funext fun g => congrArg φ (Category.comp_id g)
  map_comp f h :=
    AddCommGrpCat.ext fun φ => funext fun g => congrArg φ (Category.assoc g h.unop f.unop).symm

lemma injective_coYonedaPsh {k : Type u} [Field k] (S : Sm k) (D : AddCommGrpCat.{u})
    [Injective D] : Injective (coYonedaPsh S D) where
  factors {A B} α μ hμ := by
    have : Mono (μ.app (op S)) := inferInstance
    let α₀ : A.obj (op S) ⟶ D := AddCommGrpCat.ofHom
      { toFun := fun a => α.app (op S) a (𝟙 S)
        map_zero' := by change (α.app (op S) 0) (𝟙 S) = 0; rw [map_zero]; rfl
        map_add' := fun x y => by change (α.app (op S) (x + y)) (𝟙 S) = _; rw [map_add]; rfl }
    let β₀ : B.obj (op S) ⟶ D := Injective.factorThru α₀ (μ.app (op S))
    have hβ₀ : μ.app (op S) ≫ β₀ = α₀ := Injective.comp_factorThru α₀ (μ.app (op S))
    refine ⟨{ app := fun X => AddCommGrpCat.ofHom
                { toFun := fun b g => β₀ (B.map g.op b)
                  map_zero' := by funext g; simp
                  map_add' := fun x y => by funext g; simp }
              naturality := fun {X Y} f => by
                ext b; funext g
                change β₀ (B.map g.op (B.map f b)) = β₀ (B.map (g ≫ f.unop).op b)
                rw [op_comp, Functor.map_comp]; rfl }, ?_⟩
    ext X a; funext g
    change β₀ (B.map g.op (μ.app X a)) = α.app X a g
    have hnat := ConcreteCategory.congr_hom (μ.naturality g.op) a
    have h1 : B.map g.op (μ.app X a) = μ.app (op S) (A.map g.op a) := hnat.symm
    rw [h1]
    have h2 : β₀ (μ.app (op S) (A.map g.op a)) = α₀ (A.map g.op a) :=
      ConcreteCategory.congr_hom hβ₀ (A.map g.op a)
    rw [h2]
    have h3 := ConcreteCategory.congr_hom (α.naturality g.op) a
    exact (congrFun h3 (𝟙 S)).trans (by change α.app X a (𝟙 S ≫ g) = _; rw [Category.id_comp])

lemma const0_ne_const1 {k : Type u} [Field k] (S : Sm k) (hS : Nonempty S.obj.left) :
    S.obj.hom ≫ affineLinePoint k 0 ≠ S.obj.hom ≫ affineLinePoint k 1 := fun heq => by
  obtain ⟨x⟩ := hS
  have : Nontrivial Γ(S.obj.left, ⊤) := by
    refine ⟨⟨0, 1, fun h01 => (zero_ne_one : (0 : S.obj.left.presheaf.stalk x) ≠ 1) ?_⟩⟩
    have := congrArg (S.obj.left.presheaf.germ ⊤ x trivial) h01
    simpa only [map_zero, map_one] using this
  let tX : Γ(affineLine k, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv (Polynomial.X)
  have hpt : ∀ c : k, (S.obj.hom ≫ affineLinePoint k c).appTop tX =
      S.obj.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := fun c => by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    congr 1
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.evalRingHom c))) Polynomial.X
    exact hnat.symm.trans (congrArg ((Scheme.ΓSpecIso (CommRingCat.of k)).inv) Polynomial.eval_X)
  have h01 := congrArg (fun m : S.obj.left ⟶ affineLine k => m.appTop tX) heq
  rw [hpt 0, hpt 1, map_zero, map_zero, map_one, map_one] at h01
  exact zero_ne_one h01

def topProj1 {k : Type u} [Field k] (X : Sm k) : nbhdObj X (topNbhd X) ⟶ X :=
  ObjectProperty.homMk
    (Over.homMk ((topNbhd X).1.ι ≫ pullback.fst X.obj.hom (affineLineHom k)) rfl)

def topContractionCoYoneda {k : Type u} [Field k] (S : Sm k) (hS : Nonempty S.obj.left)
    (D : AddCommGrpCat.{u}) : TopContraction (coYonedaPsh S D) := by
  classical
  refine
    { hom := fun X => AddCommGrpCat.ofHom
        { toFun := fun φ g =>
            if g.hom.left ≫ (topNbhd X).1.ι ≫ pullback.snd X.obj.hom (affineLineHom k) =
                S.obj.hom ≫ affineLinePoint k 1
            then φ (g ≫ topProj1 X)
            else 0
          map_zero' := by ext g; dsimp; split_ifs <;> rfl
          map_add' := fun φ ψ => by ext g; dsimp; split_ifs <;> simp }
      nat := fun {Y X} f => AddCommGrpCat.ext fun φ => funext fun g => by
        let mf : (nbhdObj Y (topNbhd Y)).obj.left ⟶ (nbhdObj X (topNbhd X)).obj.left :=
          (nbhdMap f (topNbhd X)).hom.left
        let iX : (nbhdObj X (topNbhd X)).obj.left ⟶ cylScheme X := (topNbhd X).1.ι
        let iY : (nbhdObj Y (topNbhd Y)).obj.left ⟶ cylScheme Y := (topNbhd Y).1.ι
        have hfac : mf ≫ iX = iY ≫ cylSchemeMap f :=
          IsOpenImmersion.lift_fac (H := Scheme.Opens.instIsOpenImmersionι (topNbhd X).1)
            (topNbhd X).1.ι _ _
        have hsnd : (g ≫ nbhdMap f (topNbhd X)).hom.left ≫ (topNbhd X).1.ι ≫
              pullback.snd X.obj.hom (affineLineHom k) =
            g.hom.left ≫ (topNbhd Y).1.ι ≫ pullback.snd Y.obj.hom (affineLineHom k) := by
          change (g.hom.left ≫ mf) ≫ iX ≫ pullback.snd X.obj.hom (affineLineHom k) =
            g.hom.left ≫ iY ≫ pullback.snd Y.obj.hom (affineLineHom k)
          rw [Category.assoc, ← Category.assoc mf iX, hfac,
            Category.assoc, cylSchemeMap, pullback.lift_snd]
        have hfst : (g ≫ nbhdMap f (topNbhd X)) ≫ topProj1 X = (g ≫ topProj1 Y) ≫ f := by
          apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext
          change (g.hom.left ≫ mf) ≫ iX ≫ pullback.fst _ _ =
            (g.hom.left ≫ iY ≫ pullback.fst _ _) ≫ f.hom.left
          rw [Category.assoc, ← Category.assoc mf iX, hfac,
            Category.assoc, cylSchemeMap, pullback.lift_fst, Category.assoc, Category.assoc]
        change (if g.hom.left ≫ (topNbhd Y).1.ι ≫ pullback.snd _ _ = _
            then φ ((g ≫ topProj1 Y) ≫ f) else 0) =
          (if (g ≫ nbhdMap f (topNbhd X)).hom.left ≫ (topNbhd X).1.ι ≫ pullback.snd _ _ = _
            then φ ((g ≫ nbhdMap f (topNbhd X)) ≫ topProj1 X) else 0)
        rw [hsnd, hfst]
      sec1 := fun X => AddCommGrpCat.ext fun φ => funext fun u => by
        have hfac : (nbhdSec1 X (topNbhd X)).hom.left ≫ (topNbhd X).1.ι = cylSection X 1 :=
          IsOpenImmersion.lift_fac (H := Scheme.Opens.instIsOpenImmersionι (topNbhd X).1)
            (topNbhd X).1.ι (cylSection X 1) _
        have hsnd : (u ≫ nbhdSec1 X (topNbhd X)).hom.left ≫ (topNbhd X).1.ι ≫
              pullback.snd X.obj.hom (affineLineHom k) =
            S.obj.hom ≫ affineLinePoint k 1 := by
          let s1 := (nbhdSec1 X (topNbhd X)).hom.left
          let iX : (nbhdObj X (topNbhd X)).obj.left ⟶ cylScheme X := (topNbhd X).1.ι
          have hfac' : s1 ≫ iX = cylSection X 1 := hfac
          change (u.hom.left ≫ s1) ≫ iX ≫ pullback.snd X.obj.hom (affineLineHom k) = _
          rw [Category.assoc, ← Category.assoc s1 iX, hfac', cylSection,
            pullback.lift_snd, ← Category.assoc, Over.w u.hom]
        have hfst : (u ≫ nbhdSec1 X (topNbhd X)) ≫ topProj1 X = u := by
          apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext
          let s1 := (nbhdSec1 X (topNbhd X)).hom.left
          let iX : (nbhdObj X (topNbhd X)).obj.left ⟶ cylScheme X := (topNbhd X).1.ι
          have hfac' : s1 ≫ iX = cylSection X 1 := hfac
          change (u.hom.left ≫ s1) ≫ iX ≫ pullback.fst _ _ = u.hom.left
          rw [Category.assoc, ← Category.assoc s1 iX, hfac', cylSection,
            pullback.lift_fst, Category.comp_id]
        change (if (u ≫ nbhdSec1 X (topNbhd X)).hom.left ≫ (topNbhd X).1.ι ≫ pullback.snd _ _ = _
            then φ ((u ≫ nbhdSec1 X (topNbhd X)) ≫ topProj1 X) else 0) = φ u
        rw [if_pos hsnd, hfst]
      sec0 := fun X => AddCommGrpCat.ext fun φ => funext fun u => by
        have hfac : (nbhdSec0 X (topNbhd X)).hom.left ≫ (topNbhd X).1.ι = cylSection X 0 :=
          IsOpenImmersion.lift_fac (H := Scheme.Opens.instIsOpenImmersionι (topNbhd X).1)
            (topNbhd X).1.ι (cylSection X 0) _
        have hsnd : (u ≫ nbhdSec0 X (topNbhd X)).hom.left ≫ (topNbhd X).1.ι ≫
              pullback.snd X.obj.hom (affineLineHom k) =
            S.obj.hom ≫ affineLinePoint k 0 := by
          let s0 := (nbhdSec0 X (topNbhd X)).hom.left
          let iX : (nbhdObj X (topNbhd X)).obj.left ⟶ cylScheme X := (topNbhd X).1.ι
          have hfac' : s0 ≫ iX = cylSection X 0 := hfac
          change (u.hom.left ≫ s0) ≫ iX ≫ pullback.snd X.obj.hom (affineLineHom k) = _
          rw [Category.assoc, ← Category.assoc s0 iX, hfac', cylSection,
            pullback.lift_snd, ← Category.assoc, Over.w u.hom]
        change (if (u ≫ nbhdSec0 X (topNbhd X)).hom.left ≫ (topNbhd X).1.ι ≫ pullback.snd _ _ = _
            then φ ((u ≫ nbhdSec0 X (topNbhd X)) ≫ topProj1 X) else 0) = 0
        rw [hsnd, if_neg (const0_ne_const1 S hS)] }

/-! ## Step 3: Small products and embedding presheaves vanishing on empty schemes -/

def EmptyVanish {k : Type u} [Field k] (G : AbPresheaf k) : Prop :=
  ∀ E : Sm k, IsEmpty E.obj.left → Subsingleton (G.obj (op E))

def prodPsh {k : Type u} [Field k] (Idx : Type u) (P : Idx → AbPresheaf k) : AbPresheaf k where
  obj X := AddCommGrpCat.of (∀ a : Idx, (P a).obj X)
  map f := AddCommGrpCat.ofHom
    { toFun := fun φ a => (P a).map f (φ a)
      map_zero' := by funext a; exact map_zero _
      map_add' := fun x y => by funext a; exact map_add _ _ _ }
  map_id _ := AddCommGrpCat.ext fun φ => funext fun a => by
    change (P a).map (𝟙 _) (φ a) = φ a
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp f g := AddCommGrpCat.ext fun φ => funext fun a => by
    change (P a).map (f ≫ g) (φ a) = (P a).map g ((P a).map f (φ a))
    rw [CategoryTheory.Functor.map_comp]; rfl

lemma injective_prodPsh {k : Type u} [Field k] (Idx : Type u) (P : Idx → AbPresheaf k)
    (hP : ∀ a, Injective (P a)) : Injective (prodPsh Idx P) where
  factors {A B} α μ hμ := by
    let π : ∀ a : Idx, prodPsh Idx P ⟶ P a := fun a =>
      { app := fun X => AddCommGrpCat.ofHom
          { toFun := fun φ => φ a, map_zero' := rfl, map_add' := fun _ _ => rfl }
        naturality := fun {_ _} _ => rfl }
    have hlift : ∀ a : Idx, ∃ βa : B ⟶ P a, μ ≫ βa = α ≫ π a := fun a =>
      letI := hP a; ⟨Injective.factorThru (α ≫ π a) μ, Injective.comp_factorThru _ _⟩
    choose β hβ using hlift
    refine ⟨{ app := fun X => AddCommGrpCat.ofHom
                { toFun := fun b a => (β a).app X b
                  map_zero' := by funext a; exact map_zero _
                  map_add' := fun x y => by funext a; exact map_add _ _ _ }
              naturality := fun {X Y} f => AddCommGrpCat.ext fun b => funext fun a =>
                ConcreteCategory.congr_hom ((β a).naturality f) b }, ?_⟩
    refine NatTrans.ext (funext fun X => AddCommGrpCat.ext fun x => funext fun a => ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hβ a) X) x

def topContractionProd {k : Type u} [Field k] (Idx : Type u) (P : Idx → AbPresheaf k)
    (H : ∀ a, TopContraction (P a)) : TopContraction (prodPsh Idx P) where
  hom X := AddCommGrpCat.ofHom
    { toFun := fun φ a => (H a).hom X (φ a)
      map_zero' := by funext a; exact map_zero _
      map_add' := fun x y => by funext a; exact map_add _ _ _ }
  nat f := AddCommGrpCat.ext fun φ => funext fun a =>
    ConcreteCategory.congr_hom ((H a).nat f) (φ a)
  sec1 X := AddCommGrpCat.ext fun φ => funext fun a =>
    ConcreteCategory.congr_hom ((H a).sec1 X) (φ a)
  sec0 X := AddCommGrpCat.ext fun φ => funext fun a =>
    ConcreteCategory.congr_hom ((H a).sec0 X) (φ a)

lemma embed_emptyVanish {k : Type u} [Field k] (G : AbPresheaf k) (hG : EmptyVanish G) :
    ∃ (I : AbPresheaf k) (ι : G ⟶ I),
      Mono ι ∧ Injective I ∧ IsRationallyContractible I ∧ EmptyVanish I := by
  obtain ⟨Idx, rep, hne, hcov⟩ := small_nonempty_Sm k
  let D : Idx → AddCommGrpCat.{u} := fun a => Injective.under (G.obj (op (rep a)))
  let emb : ∀ a : Idx, G.obj (op (rep a)) ⟶ D a := fun a => Injective.ι (G.obj (op (rep a)))
  let P : Idx → AbPresheaf k := fun a => coYonedaPsh (rep a) (D a)
  let I : AbPresheaf k := prodPsh Idx P
  let ι : G ⟶ I :=
    { app := fun X => AddCommGrpCat.ofHom
        { toFun := fun x a g => emb a (G.map g.op x)
          map_zero' := by funext a g; simp; rfl
          map_add' := fun x y => by funext a g; simp; rfl }
      naturality := fun {X Y} f => AddCommGrpCat.ext fun x => funext fun a => funext fun g => by
        change emb a (G.map g.op (G.map f x)) = emb a (G.map (g ≫ f.unop).op x)
        rw [op_comp, Functor.map_comp]; rfl }
  have hmono : Mono ι := by
    have : ∀ X, Mono (ι.app X) := fun X => by
      rw [AddCommGrpCat.mono_iff_injective]
      intro x y hxy
      by_cases hE : IsEmpty X.unop.obj.left
      · exact @Subsingleton.elim _ (hG X.unop hE) x y
      · obtain ⟨a, ⟨iso⟩⟩ := hcov X.unop (not_isEmpty_iff.mp hE)
        have he : emb a (G.map iso.hom.op x) = emb a (G.map iso.hom.op y) :=
          congrFun (congrFun hxy a) iso.hom
        have hinj : Function.Injective (emb a) :=
          (AddCommGrpCat.mono_iff_injective (emb a)).mp inferInstance
        have h1 : G.map (iso.inv ≫ iso.hom).op x = G.map (iso.inv ≫ iso.hom).op y := by
          rw [op_comp, Functor.map_comp]; exact congrArg (G.map iso.inv.op) (hinj he)
        rw [iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id] at h1
        exact h1
    exact NatTrans.mono_of_mono_app ι
  have hinj : Injective I := injective_prodPsh Idx P fun a => injective_coYonedaPsh (rep a) (D a)
  have hrc : IsRationallyContractible I :=
    isRationallyContractible_of_topContraction
      (topContractionProd Idx P fun a => topContractionCoYoneda (rep a) (hne a) (D a))
  have hev : EmptyVanish I := fun E hE => by
    refine ⟨fun φ ψ => funext fun a => funext fun g => ?_⟩
    exact (hE.false (g.hom.left.base (hne a).some)).elim
  exact ⟨I, ι, hmono, hinj, hrc, hev⟩

/-! ## Step 4: Vanishing on empty schemes and inductive injective resolution -/

lemma emptyVanish_of_ratContractible {k : Type u} [Field k] {F : AbPresheaf k}
    (hF : IsRationallyContractible F) : EmptyVanish F := fun E hE => by
  obtain ⟨h, h1, h0⟩ := hF
  have hsec_eq : ∀ U : CylNbhd E, nbhdSec0 E U = nbhdSec1 E U := fun U =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by
      let covE : E.obj.left.OpenCover :=
        { I₀ := PEmpty.{u + 1}
          X := fun i => i.elim
          f := fun i => i.elim
          mem₀ := (Scheme.presieve₀_mem_precoverage_iff _).mpr
            ⟨fun x => (hE.false x).elim, fun i => i.elim⟩ }
      exact covE.hom_ext _ _ (fun i => i.elim)))
  have hpull_eq : (pull0 F).app (op E) = (pull1 F).app (op E) := by
    apply colimit.hom_ext; intro U
    simp only [pull0, pull1, pullAt, colimit.ι_desc]
    exact congrArg (fun m => F.map m.op) (hsec_eq U.unop)
  have hid0 : 𝟙 (F.obj (op E)) = 0 := by
    calc 𝟙 (F.obj (op E)) = h.app (op E) ≫ (pull1 F).app (op E) :=
          (NatTrans.congr_app h1 (op E)).symm
      _ = h.app (op E) ≫ (pull0 F).app (op E) := by rw [hpull_eq]
      _ = 0 := NatTrans.congr_app h0 (op E)
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := ConcreteCategory.congr_hom hid0 x
  have hy : y = 0 := ConcreteCategory.congr_hom hid0 y
  exact hx.trans hy.symm

lemma emptyVanish_cokernel {k : Type u} [Field k] {A B : AbPresheaf k} (f : A ⟶ B)
    (hB : EmptyVanish B) : EmptyVanish (cokernel f) := fun E hE => by
  have _ : Subsingleton (B.obj (op E)) := hB E hE
  have hepi : Epi ((cokernel.π f).app (op E)) := inferInstance
  have hsurj : Function.Surjective ((cokernel.π f).app (op E)) :=
    (AddCommGrpCat.epi_iff_surjective _).mp hepi
  refine ⟨fun x y => ?_⟩
  obtain ⟨bx, rfl⟩ := hsurj x
  obtain ⟨by', rfl⟩ := hsurj y
  exact congrArg _ (Subsingleton.elim bx by')

structure EmbedStep {k : Type u} [Field k] (G : AbPresheaf k) where
  I : AbPresheaf k
  ι : G ⟶ I
  mono : Mono ι
  inj : Injective I
  rc : IsRationallyContractible I
  ev : EmptyVanish I

def chooseStep {k : Type u} [Field k] (G : AbPresheaf k) (hG : EmptyVanish G) : EmbedStep G :=
  let h := embed_emptyVanish G hG
  let I := h.choose
  let h2 := h.choose_spec
  { I := I
    ι := h2.choose
    mono := h2.choose_spec.1
    inj := h2.choose_spec.2.1
    rc := h2.choose_spec.2.2.1
    ev := h2.choose_spec.2.2.2 }

def syzygy {k : Type u} [Field k] (F : AbPresheaf k) (hF : EmptyVanish F) :
    ℕ → Σ' G : AbPresheaf k, EmbedStep G
  | 0 => ⟨F, chooseStep F hF⟩
  | n + 1 =>
    let prev := syzygy F hF n
    let Q := cokernel prev.2.ι
    ⟨Q, chooseStep Q (emptyVanish_cokernel prev.2.ι prev.2.ev)⟩

lemma exact_comp_mono {C : Type*} [Category* C] [Abelian C] {X Y Z W : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (i : Z ⟶ W) (hi : Mono i) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk f (g ≫ i) (by rw [← Category.assoc, w, zero_comp])).Exact := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero] at h ⊢
  dsimp at h ⊢
  let l := kernel.lift g (kernel.ι (g ≫ i))
    ((@cancel_mono _ _ _ _ _ i hi _ _).mp
      (by rw [Category.assoc, kernel.condition, zero_comp]))
  have hk : kernel.ι (g ≫ i) = l ≫ kernel.ι g := (kernel.lift_ι _ _ _).symm
  calc kernel.ι (g ≫ i) ≫ cokernel.π f
      = l ≫ (kernel.ι g ≫ cokernel.π f) := by rw [hk, ← Category.assoc]
    _ = 0 := by rw [h, comp_zero]

lemma exact_epi_comp {C : Type*} [Category* C] [Abelian C] {W X Y Z : C}
    (p : W ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z) (hp : Epi p) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk (p ≫ f) g (by rw [Category.assoc, w, comp_zero])).Exact := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero] at h ⊢
  dsimp at h ⊢
  let d := cokernel.desc f (cokernel.π (p ≫ f))
    ((@cancel_epi _ _ _ _ _ p hp _ _).mp
      (by rw [← Category.assoc, cokernel.condition, comp_zero]))
  have hc : cokernel.π (p ≫ f) = cokernel.π f ≫ d := (cokernel.π_desc _ _ _).symm
  calc kernel.ι g ≫ cokernel.π (p ≫ f)
      = (kernel.ι g ≫ cokernel.π f) ≫ d := by rw [hc, Category.assoc]
    _ = 0 := by rw [h, zero_comp]

lemma resolution_of_emptyVanish {k : Type u} [Field k] (F : AbPresheaf k) (hF : EmptyVanish F) :
    ∃ R : InjectiveResolution F, ∀ n : ℕ, IsRationallyContractible (R.cocomplex.X n) := by
  let S := syzygy F hF
  let πMap : ∀ n : ℕ, (S n).2.I ⟶ (S (n + 1)).1 := fun n => cokernel.π (S n).2.ι
  let dMap : ∀ n : ℕ, (S n).2.I ⟶ (S (n + 1)).2.I := fun n => πMap n ≫ (S (n + 1)).2.ι
  have hcomp0 : ∀ n : ℕ, (S n).2.ι ≫ dMap n = 0 := fun n => by
    have hπ : (S n).2.ι ≫ πMap n = 0 := cokernel.condition (S n).2.ι
    change (S n).2.ι ≫ πMap n ≫ (S (n + 1)).2.ι = 0
    rw [← Category.assoc, hπ, zero_comp]
  have hdd : ∀ n : ℕ, dMap n ≫ dMap (n + 1) = 0 := fun n => by
    change (πMap n ≫ (S (n + 1)).2.ι) ≫ dMap (n + 1) = 0
    rw [Category.assoc, hcomp0 (n + 1), comp_zero]
  let C : CochainComplex (AbPresheaf k) ℕ :=
    CochainComplex.of (fun n => (S n).2.I) dMap hdd
  have hd : ∀ n : ℕ, C.d n (n + 1) = dMap n := fun n => by simp [C, CochainComplex.of_d]
  have hex_step : ∀ n : ℕ, (ShortComplex.mk (S n).2.ι (dMap n) (hcomp0 n)).Exact := fun n =>
    exact_comp_mono (S n).2.ι (πMap n) (S (n + 1)).2.ι (S (n + 1)).2.mono
      (cokernel.condition (S n).2.ι)
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (S n).2.ι))
  have hex0 : (ShortComplex.mk (S 0).2.ι (C.d 0 1) (by rw [hd 0]; exact hcomp0 0)).Exact := by
    have h0 := hex_step 0
    exact ShortComplex.exact_of_iso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [hd 0])) h0
  have hexC : ∀ n : ℕ, C.ExactAt (n + 1) := fun n => by
    have hprev : (ComplexShape.up ℕ).prev (n + 1) = n :=
      (ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk n (n + 1) rfl)
    have hnext : (ComplexShape.up ℕ).next (n + 1) = n + 2 :=
      (ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk (n + 1) (n + 2) rfl)
    rw [C.exactAt_iff' n (n + 1) (n + 2) hprev hnext]
    let πn : (S n).2.I ⟶ (S (n + 1)).1 := cokernel.π (S n).2.ι
    have hπn : Epi πn := by change Epi (cokernel.π (S n).2.ι); infer_instance
    have h1 := exact_epi_comp πn (S (n + 1)).2.ι (dMap (n + 1)) hπn
      (hcomp0 (n + 1)) (hex_step (n + 1))
    have hw1 : (πn ≫ (S (n + 1)).2.ι) ≫ dMap (n + 1) = 0 := by
      rw [Category.assoc, hcomp0 (n + 1), comp_zero]
    let i1 : ShortComplex.mk (πn ≫ (S (n + 1)).2.ι) (dMap (n + 1)) hw1 ≅
        C.sc' n (n + 1) (n + 2) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
          rw [Category.id_comp, Category.comp_id]; exact hd n)
        (by
          dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
          rw [Category.id_comp, Category.comp_id]; exact hd (n + 1))
    exact ShortComplex.exact_of_iso i1 h1
  let S0 := (CochainComplex.single₀ (AbPresheaf k)).obj F
  let e0 : S0.X 0 ≅ F := HomologicalComplex.singleObjXIsoOfEq (.up ℕ) 0 F 0 rfl
  let ι0 : F ⟶ C.X 0 := (S 0).2.ι
  have hι0d : ι0 ≫ C.d 0 1 = 0 := by change (S 0).2.ι ≫ C.d 0 1 = 0; rw [hd 0]; exact hcomp0 0
  have hex0' : (ShortComplex.mk ι0 (C.d 0 1) hι0d).Exact := hex0
  let ιMap : S0 ⟶ C := (CochainComplex.fromSingle₀Equiv C F).symm ⟨ι0, hι0d⟩
  have hι0 : ιMap.f 0 = e0.hom ≫ ι0 := by
    simp [ιMap, CochainComplex.fromSingle₀Equiv, HomologicalComplex.mkHomFromSingle]
    rfl
  have hw0 : ιMap.f 0 ≫ C.d 0 1 = 0 := by rw [hι0, Category.assoc, hι0d, comp_zero]
  have hsc : (ShortComplex.mk (ιMap.f 0) (C.d 0 1) hw0).Exact :=
    ShortComplex.exact_of_iso
      (ShortComplex.isoMk e0.symm (Iso.refl (C.X 0)) (Iso.refl (C.X 1))
        (by dsimp; rw [hι0, Category.comp_id, e0.inv_hom_id_assoc])
        (by dsimp; rw [Category.id_comp, Category.comp_id])) hex0'
  have hm0 : Mono (ιMap.f 0) := by
    have _ : Mono ι0 := (S 0).2.mono
    rw [hι0]
    exact mono_comp e0.hom ι0
  have hqi : QuasiIso ιMap := by
    rw [quasiIso_iff]
    rintro (_ | n)
    · rw [CochainComplex.quasiIsoAt₀_iff]
      have hz1 : S0.d 0 0 = 0 := S0.shape 0 0 (by simp [ComplexShape.up_Rel])
      have h1z : IsZero (S0.X 1) :=
        HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 F 1 (by omega)
      have hz2 : S0.d 0 1 = 0 := h1z.eq_of_tgt _ _
      have hz3 : C.d 0 0 = 0 := C.shape 0 0 (by simp [ComplexShape.up_Rel])
      rw [ShortComplex.quasiIso_iff_of_zeros _ hz1 hz2 hz3]
      exact ⟨hsc, hm0⟩
    · rw [quasiIsoAt_iff_exactAt' ιMap (n + 1) (hexC n), HomologicalComplex.exactAt_iff]
      exact ShortComplex.exact_of_isZero_X₂ _
        (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 F (n + 1) (by omega))
  exact ⟨{ cocomplex := C
           ι := ιMap
           injective := fun n => (S n).2.inj
           quasiIso := hqi },
         fun n => (S n).2.rc⟩

end

end MO401099Proof

/-- Both questions of MathOverflow 401099 have an affirmative answer: every rationally contractible
presheaf `F : (Sm/k)^op -> Ab` embeds into a rationally contractible injective presheaf and admits
an injective resolution whose terms are all rationally contractible. -/
theorem OMA.solution : type_of% @OMA.S_mo_401099.main := fun k _ F hF => by
  have hev := MO401099Proof.emptyVanish_of_ratContractible hF
  obtain ⟨I, ι, hm, hi, hrc, _⟩ := MO401099Proof.embed_emptyVanish F hev
  exact ⟨⟨I, ι, hm, hi, hrc⟩, MO401099Proof.resolution_of_emptyVanish F hev⟩
