import OMAStatements.S_mo_151031
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Solution to MathOverflow 151031

We prove affirmatively that if `f : X → Y` is a continuous map of connected CW complexes such that
for every finite CW complex `K` the induced map `f_* : [K, X] → [K, Y]` on free (unbased) homotopy
classes of continuous maps is a bijection, then `f` is an abelian homology equivalence: for every
basepoint `x₀ : X`, every left `ℤ[π₁(Y, f x₀)]`-module `L` on which `π₁(Y, f x₀)` acts through an
abelian group, and every `n : ℕ`, the induced map `f_* : H_n(X, f^* L) → H_n(Y, L)` on singular
homology with local coefficients is an isomorphism.

## Proof outline

1. **Path-twisted functoriality and chain injectivity**: For any continuous map `F : C(K, Z)`,
   basepoint path `η : Path z₀ (F k₀)`, and `π₁(K, k₀)`-equivariant additive homomorphism
   `ψ : M₁ →+ M₂` along `γ ↦ [η · (F ∘ γ) · η⁻¹]`, we construct the induced chain and homology
   homomorphisms `genChainMap` and `genHomologyMap`, establishing composition, agreement with
   `localHomologyMap`, and basepoint-path transport `[η₁ · ζ₁⁻¹] • -`. Picking basepoint paths
   compatibly along any injective map `i : C(W, Z)` of path-connected spaces trivializes
   `LocalChain` as `C(Δⁿ, -) →₀ M` and shows `localChainMap i` is injective on chains.
2. **Unbased prism homotopy invariance**: Given a free homotopy `H : F₀.Homotopy F₁` and
   `η₀ : Path z₀ (F₀ k₀)`, the simplicial prism operator `prismOp` exhibits a chain homotopy
   between `genChainMap F₀ η₀ ψ` and `genChainMap F₁ (η₀.trans (H.evalAt k₀)) ψ`; changing the
   endpoint path to any `ζ₁ : Path z₀ (F₁ k₀)` identifies `genHomologyMap F₀ η₀ ψ` with
   `genHomologyMap F₁ ζ₁ ((gactHom μ).comp ψ)` for the monodromy loop
   `μ = [(η₀ · H(-, k₀)) · ζ₁⁻¹] ∈ π₁(Z, z₀)`.
3. **Compact containment in connected finite CW subcomplexes**: Every compact subset of a connected
   CW complex `(Z, z₀)` meets only finitely many open cells, lies in a finite subcomplex, and—after
   adjoining finitely many paths to `z₀` and passing to the cells path-connected to `z₀` in the
   enlarged finite subcomplex—lies in a path-connected finite CW subcomplex `W ⊆ Z` with `z₀ ∈ W`.
4. **Surjectivity and injectivity on `H_n`**: Surjectivity holds for every local system `L` by
   supporting a cycle on a connected finite CW subcomplex `W ⊆ Y`, lifting `i_W` up to free
   homotopy via `[W, X] ↠ [W, Y]`, and untwisting by `μ⁻¹`. For injectivity, if a cycle on a
   connected finite CW subcomplex `A ⊆ X` bounds on a connected finite CW subcomplex `B ⊆ Y`
   containing `f(A)`, lifting `i_B` via `s : C(B, X)` produces a free homotopy `j_A ≃ s ∘ g` via
   injectivity of `[A, X] → [A, Y]`. The resulting monodromy discrepancy `τ = μ₁ * μ₂ ∈ π₁(Y, y₀)`
   commutes with the entire `π₁(Y, y₀)`-action because `L` acts through an abelian group, yielding
   a global local-system endomorphism killing the class in `H_n(X, f^* L)`.
-/

namespace Mo151031

open Topology OMA.S_mo_151031

universe u v

noncomputable section

/-! ### Section 1: Group-ring action, path-twisted functoriality, and chain injectivity -/

/-- Action of a group element `g : G` on a left `ℤ[G]`-module `M` via `single g 1`. -/
def gactHom {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] (g : G) : M →+ M where
  toFun m := (MonoidAlgebra.single g (1 : ℤ)) • m
  map_zero' := smul_zero _
  map_add' := smul_add _

lemma gactHom_apply {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] (g : G) (m : M) :
    gactHom g m = (MonoidAlgebra.single g (1 : ℤ)) • m := rfl

lemma gactHom_one {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] (m : M) :
    gactHom (1 : G) m = m := by
  change (1 : MonoidAlgebra ℤ G) • m = m
  exact one_smul _ m

lemma gactHom_mul {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] (g₁ g₂ : G) (m : M) :
    gactHom (g₁ * g₂) m = gactHom g₁ (gactHom g₂ m) := by
  simp only [gactHom_apply, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

lemma gactHom_inv_cancel {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] (g : G) (m : M) :
    gactHom g (gactHom g⁻¹ m) = m := by
  rw [← gactHom_mul, mul_inv_cancel, gactHom_one]

lemma gactHom_comm_of_abelian {G : Type u} [Group G] {L : Type v} [AddCommGroup L]
    [Module (MonoidAlgebra ℤ G) L] (hAb : ActsThroughAbelianGroup G L)
    (g₁ g₂ : G) (l : L) :
    gactHom g₁ (gactHom g₂ l) = gactHom g₂ (gactHom g₁ l) := by
  rcases hAb with ⟨A, hA, φ, mA, hact⟩
  rw [gactHom_apply, hact, gactHom_apply, hact, gactHom_apply, hact, gactHom_apply, hact]
  have hmul : ∀ (a b : A) (x : L),
      @SMul.smul _ _ mA.toSMul (MonoidAlgebra.single a (1 : ℤ))
        (@SMul.smul _ _ mA.toSMul (MonoidAlgebra.single b (1 : ℤ)) x) =
      @SMul.smul _ _ mA.toSMul (MonoidAlgebra.single (@Mul.mul A hA.toMul a b) (1 : ℤ)) x := by
    intro a b x
    let _ : CommGroup A := hA
    let _ : Module (MonoidAlgebra ℤ A) L := mA
    have h1 : (MonoidAlgebra.single a (1 : ℤ)) • ((MonoidAlgebra.single b (1 : ℤ)) • x) =
        (MonoidAlgebra.single a (1 : ℤ) * MonoidAlgebra.single b (1 : ℤ)) • x :=
      (mul_smul _ _ x).symm
    have h2 : MonoidAlgebra.single a (1 : ℤ) * MonoidAlgebra.single b (1 : ℤ) =
        MonoidAlgebra.single (a * b) (1 : ℤ) := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    exact h1.trans (congrArg (· • x) h2)
  have hcomm : @Mul.mul A hA.toMul (φ g₁) (φ g₂) = @Mul.mul A hA.toMul (φ g₂) (φ g₁) :=
    @CommGroup.mul_comm A hA (φ g₁) (φ g₂)
  rw [hmul, hmul, hcomm]

lemma pullback_gact {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x₀ : X) (L : Type v) [AddCommGroup L]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Y (f x₀))) L]
    (γ : FundamentalGroup X x₀) (l : L) :
    @gactHom (FundamentalGroup X x₀) _ L _ (pullbackModule f x₀ L) γ l =
      gactHom (FundamentalGroup.map f x₀ γ) l := by
  change (MonoidAlgebra.mapDomain (FundamentalGroup.map f x₀)
    (MonoidAlgebra.single γ (1 : ℤ))) • l = gactHom (FundamentalGroup.map f x₀ γ) l
  rw [MonoidAlgebra.mapDomain_single]
  rfl

lemma pathQuot_map_trans {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a b c : X} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c)
    (f : C(X, Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous)

lemma pathQuot_map_symm {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : X} (p : Path.Homotopic.Quotient a b) (f : C(X, Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_symm p f.continuous)

lemma pathQuot_map_refl {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X) (f : C(X, Y)) :
    (Path.Homotopic.Quotient.refl a).map f = Path.Homotopic.Quotient.refl (f a) := rfl

lemma pathQuot_trans_cast_right {Z : Type u} [TopologicalSpace Z] {a b c c' : Z}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) (h : c' = c) :
    (p.trans q).cast rfl h = p.trans (q.cast rfl h) := by
  cases h
  simp

lemma pathQuot_symm_trans {Z : Type u} [TopologicalSpace Z] {a b c : Z}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm p q)

lemma deck_eq {Z : Type u} [TopologicalSpace Z] {z₀ : Z} {M : Type v} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M] {n : ℕ}
    (s : LiftedSimplex Z z₀ n) (γ : FundamentalGroup Z z₀) (m : M) :
    (QuotientAddGroup.mk' (localDeckRel Z z₀ M n))
      (Finsupp.single ⟨s.simplex, γ.toPath.trans s.lift⟩ m) =
    (QuotientAddGroup.mk' (localDeckRel Z z₀ M n))
      (Finsupp.single s (gactHom γ m)) := by
  rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨s, γ, m, rfl⟩

lemma localBoundary_mk_single {Z : Type u} [TopologicalSpace Z] {z₀ : Z} {M : Type v}
    [AddCommGroup M] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M] {n : ℕ}
    (s : LiftedSimplex Z z₀ (n + 1)) (m : M) :
    localBoundary Z z₀ M n
      ((QuotientAddGroup.mk' (localDeckRel Z z₀ M (n + 1))) (Finsupp.single s m)) =
    (QuotientAddGroup.mk' (localDeckRel Z z₀ M n)) (Finsupp.single (liftedFaceZero s) m) +
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ).succ •
        (QuotientAddGroup.mk' (localDeckRel Z z₀ M n))
          (Finsupp.single (liftedFaceSucc s j) m) := by
  change preLocalBoundary Z z₀ M n (Finsupp.single s m) = _
  unfold preLocalBoundary
  rw [Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
    AddMonoidHom.finsetSum_apply, map_add, map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
    (congrArg _ (AddMonoidHom.zsmul_apply _ _ m)).trans (map_zsmul _ _ _))

/-- Induced homomorphism `π₁(K, k₀) →* π₁(Z, z₀)` from `F : C(K, Z)` and `η : Path z₀ (F k₀)`. -/
def pathConjHom {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η : Path z₀ (F k₀)) :
    FundamentalGroup K k₀ →* FundamentalGroup Z z₀ where
  toFun γ :=
    FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk η).trans
        ((γ.toPath.map F).trans (Path.Homotopic.Quotient.mk η).symm))
  map_one' := by
    change FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk η).trans
        (((Path.Homotopic.Quotient.refl k₀).map F).trans
          (Path.Homotopic.Quotient.mk η).symm)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl z₀)
    rw [pathQuot_map_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_symm]
  map_mul' γ₁ γ₂ := by
    change FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk η).trans
        (((γ₂.toPath.trans γ₁.toPath).map F).trans (Path.Homotopic.Quotient.mk η).symm)) =
      FundamentalGroup.fromPath
        (((Path.Homotopic.Quotient.mk η).trans
          ((γ₂.toPath.map F).trans (Path.Homotopic.Quotient.mk η).symm)).trans
          ((Path.Homotopic.Quotient.mk η).trans
            ((γ₁.toPath.map F).trans (Path.Homotopic.Quotient.mk η).symm)))
    simp only [pathQuot_map_trans, Path.Homotopic.Quotient.trans_assoc]
    congr 3
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk η).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

lemma pathConjHom_refl {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) (k₀ : K) (γ : FundamentalGroup K k₀) :
    pathConjHom F (Path.refl (F k₀)) γ = FundamentalGroup.map F k₀ γ := by
  change FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.refl (F k₀)).trans
      ((γ.toPath.map F).trans (Path.Homotopic.Quotient.refl (F k₀)))) = _
  rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  rfl

lemma pathConjHom_comp {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (F₂ : C(B, C)) (F₁ : C(A, B)) {a₀ : A} {b₀ : B} {c₀ : C}
    (η₂ : Path c₀ (F₂ b₀)) (η₁ : Path b₀ (F₁ a₀)) (γ : FundamentalGroup A a₀) :
    pathConjHom F₂ η₂ (pathConjHom F₁ η₁ γ) =
      pathConjHom (F₂.comp F₁) (η₂.trans (η₁.map F₂.continuous)) γ := by
  change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath _
  simp only [pathConjHom, MonoidHom.coe_mk, OneHom.coe_mk, FundamentalGroup.toPath,
    FundamentalGroup.fromPath, FundamentalGroup.toArrow, FundamentalGroup.fromArrow,
    pathQuot_map_trans, pathQuot_map_symm, Path.Homotopic.Quotient.map_comp,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map, pathQuot_symm_trans,
    Path.Homotopic.Quotient.trans_assoc]

lemma pathConjHom_change_path {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η ζ : Path z₀ (F k₀)) (γ : FundamentalGroup K k₀) :
    let μ : FundamentalGroup Z z₀ :=
      FundamentalGroup.fromPath
        ((Path.Homotopic.Quotient.mk η).trans (Path.Homotopic.Quotient.mk ζ).symm)
    μ * pathConjHom F η γ = pathConjHom F ζ γ * μ := by
  intro μ
  change (pathConjHom F η γ).toPath.trans μ.toPath = μ.toPath.trans (pathConjHom F ζ γ).toPath
  simp only [μ, pathConjHom, MonoidHom.coe_mk, OneHom.coe_mk, FundamentalGroup.toPath,
    FundamentalGroup.fromPath, FundamentalGroup.toArrow, FundamentalGroup.fromArrow,
    Path.Homotopic.Quotient.trans_assoc]
  apply congrArg ((Path.Homotopic.Quotient.mk η).trans ·)
  have hL : (γ.toPath.map F).trans
      ((Path.Homotopic.Quotient.mk η).symm.trans
        ((Path.Homotopic.Quotient.mk η).trans (Path.Homotopic.Quotient.mk ζ).symm)) =
      (γ.toPath.map F).trans (Path.Homotopic.Quotient.mk ζ).symm := by
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk η).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hR : (Path.Homotopic.Quotient.mk ζ).symm.trans
      ((Path.Homotopic.Quotient.mk ζ).trans
        ((γ.toPath.map F).trans (Path.Homotopic.Quotient.mk ζ).symm)) =
      (γ.toPath.map F).trans (Path.Homotopic.Quotient.mk ζ).symm := by
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk ζ).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  exact hL.trans hR.symm

/-- Equivariance predicate for a coefficient homomorphism `ψ : M₁ →+ M₂` over `(F, η)`. -/
def IsEquivCoeff {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η : Path z₀ (F k₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    (ψ : M₁ →+ M₂) : Prop :=
  ∀ (γ : FundamentalGroup K k₀) (m : M₁), ψ (gactHom γ m) = gactHom (pathConjHom F η γ) (ψ m)

/-- Path-twisted pushforward of a lifted singular `n`-simplex along `(F, η)`. -/
def liftedSimplexTwist {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η : Path z₀ (F k₀)) {n : ℕ}
    (s : LiftedSimplex K k₀ n) : LiftedSimplex Z z₀ n where
  simplex := F.comp s.simplex
  lift := (Path.Homotopic.Quotient.mk η).trans (s.lift.map F)

lemma liftedSimplexTwist_faceZero {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η : Path z₀ (F k₀)) {n : ℕ}
    (s : LiftedSimplex K k₀ (n + 1)) :
    liftedSimplexTwist F η (liftedFaceZero s) = liftedFaceZero (liftedSimplexTwist F η s) := by
  unfold liftedSimplexTwist liftedFaceZero
  congr 1
  rw [Path.Homotopic.Quotient.map_cast, ← pathQuot_trans_cast_right, pathQuot_map_trans,
    Path.Homotopic.Quotient.trans_assoc]
  rfl

lemma liftedSimplexTwist_faceSucc {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η : Path z₀ (F k₀)) {n : ℕ}
    (s : LiftedSimplex K k₀ (n + 1)) (j : Fin (n + 1)) :
    liftedSimplexTwist F η (liftedFaceSucc s j) =
      liftedFaceSucc (liftedSimplexTwist F η s) j := by
  unfold liftedSimplexTwist liftedFaceSucc
  congr 1
  rw [Path.Homotopic.Quotient.map_cast, ← pathQuot_trans_cast_right]

/-- General path-twisted chain map `C_n(K, M₁) →+ C_n(Z, M₂)` associated to `(F, η, ψ)`. -/
def genChainMap {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η : Path z₀ (F k₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    (ψ : M₁ →+ M₂) (hψ : IsEquivCoeff F η ψ) (n : ℕ) :
    LocalChain K k₀ M₁ n →+ LocalChain Z z₀ M₂ n :=
  QuotientAddGroup.lift (localDeckRel K k₀ M₁ n)
    (Finsupp.liftAddHom fun s =>
      (QuotientAddGroup.mk' (localDeckRel Z z₀ M₂ n)).comp
        ((Finsupp.singleAddHom (liftedSimplexTwist F η s)).comp ψ))
    (by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨s, γ, m, rfl⟩
      change (Finsupp.liftAddHom _) (Finsupp.single _ m - Finsupp.single s _) = 0
      rw [map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
      simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, ← gactHom_apply, hψ γ m]
      have htw : liftedSimplexTwist F η ⟨s.simplex, γ.toPath.trans s.lift⟩ =
          ⟨(liftedSimplexTwist F η s).simplex,
            (pathConjHom F η γ).toPath.trans (liftedSimplexTwist F η s).lift⟩ := by
        simp only [liftedSimplexTwist, pathConjHom, MonoidHom.coe_mk, OneHom.coe_mk,
          FundamentalGroup.toPath, FundamentalGroup.fromPath, FundamentalGroup.toArrow,
          FundamentalGroup.fromArrow, pathQuot_map_trans, Path.Homotopic.Quotient.trans_assoc]
        congr 3
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk η).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      rw [htw, deck_eq (liftedSimplexTwist F η s), sub_self])

lemma genChainMap_mk_single {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η : Path z₀ (F k₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    (ψ : M₁ →+ M₂) (hψ : IsEquivCoeff F η ψ) (n : ℕ)
    (s : LiftedSimplex K k₀ n) (m : M₁) :
    genChainMap F η ψ hψ n
      ((QuotientAddGroup.mk' (localDeckRel K k₀ M₁ n)) (Finsupp.single s m)) =
    (QuotientAddGroup.mk' (localDeckRel Z z₀ M₂ n))
      (Finsupp.single (liftedSimplexTwist F η s) (ψ m)) := by
  exact Finsupp.liftAddHom_apply_single _ s m

lemma genChainMap_boundary {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η : Path z₀ (F k₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    (ψ : M₁ →+ M₂) (hψ : IsEquivCoeff F η ψ) (n : ℕ)
    (c : LocalChain K k₀ M₁ (n + 1)) :
    genChainMap F η ψ hψ n (localBoundary K k₀ M₁ n c) =
      localBoundary Z z₀ M₂ n (genChainMap F η ψ hψ (n + 1) c) := by
  induction c using QuotientAddGroup.induction_on with | H x =>
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
      change genChainMap F η ψ hψ n
          (localBoundary K k₀ M₁ n ((QuotientAddGroup.mk' _) (a + b))) =
        localBoundary Z z₀ M₂ n
          (genChainMap F η ψ hψ (n + 1) ((QuotientAddGroup.mk' _) (a + b)))
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
  | single s m =>
      change genChainMap F η ψ hψ n
          (localBoundary K k₀ M₁ n ((QuotientAddGroup.mk' _) (Finsupp.single s m))) =
        localBoundary Z z₀ M₂ n
          (genChainMap F η ψ hψ (n + 1) ((QuotientAddGroup.mk' _) (Finsupp.single s m)))
      simp only [localBoundary_mk_single, genChainMap_mk_single, map_add, map_sum, map_zsmul,
        liftedSimplexTwist_faceZero, liftedSimplexTwist_faceSucc]

/-- General path-twisted homology map `H_n(K, M₁) →+ H_n(Z, M₂)` associated to `(F, η, ψ)`. -/
def genHomologyMap {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η : Path z₀ (F k₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    (ψ : M₁ →+ M₂) (hψ : IsEquivCoeff F η ψ) (n : ℕ) :
    LocalHomology K k₀ M₁ n →+ LocalHomology Z z₀ M₂ n :=
  have hcyc : ∀ c ∈ localCycles K k₀ M₁ n,
      genChainMap F η ψ hψ n c ∈ localCycles Z z₀ M₂ n := by
    cases n with
    | zero => intro _ _; trivial
    | succ k =>
        intro c hc
        change localBoundary Z z₀ M₂ k (genChainMap F η ψ hψ (k + 1) c) = 0
        rw [← genChainMap_boundary]
        exact (congrArg (genChainMap F η ψ hψ k) hc).trans (map_zero _)
  QuotientAddGroup.map
    ((localBoundaries K k₀ M₁ n).comap (localCycles K k₀ M₁ n).subtype)
    ((localBoundaries Z z₀ M₂ n).comap (localCycles Z z₀ M₂ n).subtype)
    { toFun := fun z => ⟨genChainMap F η ψ hψ n z.1, hcyc z.1 z.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1) }
    (by
      rintro z ⟨b, hb⟩
      exact ⟨genChainMap F η ψ hψ (n + 1) b, (genChainMap_boundary F η ψ hψ n b).symm.trans
        (congrArg (genChainMap F η ψ hψ n) hb)⟩)

lemma genHomologyMap_ext {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F F' : C(K, Z)} {k₀ : K} {z₀ : Z} {η : Path z₀ (F k₀)} {η' : Path z₀ (F' k₀)}
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    {ψ ψ' : M₁ →+ M₂} {hψ : IsEquivCoeff F η ψ} {hψ' : IsEquivCoeff F' η' ψ'} {n : ℕ}
    (h : ∀ c ∈ localCycles K k₀ M₁ n,
      genChainMap F η ψ hψ n c - genChainMap F' η' ψ' hψ' n c ∈
        localBoundaries Z z₀ M₂ n)
    (z : LocalHomology K k₀ M₁ n) :
    genHomologyMap F η ψ hψ n z = genHomologyMap F' η' ψ' hψ' n z := by
  induction z using QuotientAddGroup.induction_on with | H c =>
  rw [← sub_eq_zero]
  change QuotientAddGroup.mk _ - QuotientAddGroup.mk _ = 0
  rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact h c.1 c.2

lemma genHomologyMap_eq_localHomologyMap {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x₀ : X) (L : Type v) [AddCommGroup L]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Y (f x₀))) L] (n : ℕ) :
    let _ : Module (MonoidAlgebra ℤ (FundamentalGroup X x₀)) L := pullbackModule f x₀ L
    have hId : IsEquivCoeff f (Path.refl (f x₀)) (AddMonoidHom.id L) := fun γ m => by
      simp [pullback_gact, pathConjHom_refl]
    ∀ z, genHomologyMap f (Path.refl (f x₀)) (AddMonoidHom.id L) hId n z =
      localHomologyMap f x₀ L n z := by
  intro _ hId z
  have hch : ∀ c, genChainMap f (Path.refl (f x₀)) (AddMonoidHom.id L) hId n c =
      localChainMap f x₀ L n c := by
    intro c
    induction c using QuotientAddGroup.induction_on with | H x =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
        change genChainMap f _ _ hId n ((QuotientAddGroup.mk' _) (a + b)) =
          localChainMap f x₀ L n ((QuotientAddGroup.mk' _) (a + b))
        simp only [map_add]
        exact congrArg₂ (· + ·) ha hb
    | single s m =>
        change genChainMap f _ _ hId n ((QuotientAddGroup.mk' _) (Finsupp.single s m)) =
          localChainMap f x₀ L n ((QuotientAddGroup.mk' _) (Finsupp.single s m))
        rw [genChainMap_mk_single]
        change _ = (QuotientAddGroup.mk' _)
          (Finsupp.mapDomain (liftedSimplexMap f x₀ n) (Finsupp.single s m))
        rw [Finsupp.mapDomain_single]
        congr 2
        simp only [liftedSimplexTwist, liftedSimplexMap, Path.Homotopic.Quotient.mk_refl,
          Path.Homotopic.Quotient.refl_trans]
  induction z using QuotientAddGroup.induction_on with | H c =>
  apply congrArg QuotientAddGroup.mk
  exact Subtype.ext (hch c.1)

lemma genHomologyMap_comp {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (F₂ : C(B, C)) (F₁ : C(A, B)) {a₀ : A} {b₀ : B} {c₀ : C}
    (η₂ : Path c₀ (F₂ b₀)) (η₁ : Path b₀ (F₁ a₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup A a₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup B b₀)) M₂]
    {M₃ : Type v} [AddCommGroup M₃] [Module (MonoidAlgebra ℤ (FundamentalGroup C c₀)) M₃]
    (ψ₂ : M₂ →+ M₃) (hψ₂ : IsEquivCoeff F₂ η₂ ψ₂)
    (ψ₁ : M₁ →+ M₂) (hψ₁ : IsEquivCoeff F₁ η₁ ψ₁) (n : ℕ)
    (z : LocalHomology A a₀ M₁ n) :
    have hψ : IsEquivCoeff (F₂.comp F₁) (η₂.trans (η₁.map F₂.continuous)) (ψ₂.comp ψ₁) :=
      fun γ m => by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hψ₁ γ m, hψ₂, pathConjHom_comp]
    genHomologyMap F₂ η₂ ψ₂ hψ₂ n (genHomologyMap F₁ η₁ ψ₁ hψ₁ n z) =
      genHomologyMap (F₂.comp F₁) (η₂.trans (η₁.map F₂.continuous)) (ψ₂.comp ψ₁) hψ n z := by
  intro hψ
  have hch : ∀ c,
      genChainMap F₂ η₂ ψ₂ hψ₂ n (genChainMap F₁ η₁ ψ₁ hψ₁ n c) =
        genChainMap (F₂.comp F₁) (η₂.trans (η₁.map F₂.continuous)) (ψ₂.comp ψ₁) hψ n c := by
    intro c
    induction c using QuotientAddGroup.induction_on with | H x =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
        change genChainMap F₂ η₂ ψ₂ hψ₂ n
            (genChainMap F₁ η₁ ψ₁ hψ₁ n ((QuotientAddGroup.mk' _) (a + b))) =
          genChainMap _ _ _ hψ n ((QuotientAddGroup.mk' _) (a + b))
        simp only [map_add]
        exact congrArg₂ (· + ·) ha hb
    | single s m =>
        change genChainMap F₂ η₂ ψ₂ hψ₂ n
            (genChainMap F₁ η₁ ψ₁ hψ₁ n ((QuotientAddGroup.mk' _) (Finsupp.single s m))) =
          genChainMap _ _ _ hψ n ((QuotientAddGroup.mk' _) (Finsupp.single s m))
        simp only [genChainMap_mk_single, AddMonoidHom.comp_apply]
        congr 2
        simp only [liftedSimplexTwist, ContinuousMap.comp_assoc, pathQuot_map_trans,
          Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.trans_assoc]
  induction z using QuotientAddGroup.induction_on with | H c =>
  apply congrArg QuotientAddGroup.mk
  exact Subtype.ext (hch c.1)

lemma genHomologyMap_path_eq {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} {η₁ η₂ : Path z₀ (F k₀)}
    (hη : Path.Homotopic.Quotient.mk η₁ = Path.Homotopic.Quotient.mk η₂)
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    {ψ₁ ψ₂ : M₁ →+ M₂} (hψeq : ψ₁ = ψ₂)
    (hψ₁ : IsEquivCoeff F η₁ ψ₁) (hψ₂ : IsEquivCoeff F η₂ ψ₂)
    (n : ℕ) (z : LocalHomology K k₀ M₁ n) :
    genHomologyMap F η₁ ψ₁ hψ₁ n z = genHomologyMap F η₂ ψ₂ hψ₂ n z := by
  refine genHomologyMap_ext (fun c _ => ?_) z
  suffices ∀ d, genChainMap F η₁ ψ₁ hψ₁ n d = genChainMap F η₂ ψ₂ hψ₂ n d by
    rw [this c, sub_self]
    exact zero_mem _
  intro c
  induction c using QuotientAddGroup.induction_on with | H x =>
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
      change genChainMap F η₁ ψ₁ hψ₁ n ((QuotientAddGroup.mk' _) (a + b)) =
        genChainMap F η₂ ψ₂ hψ₂ n ((QuotientAddGroup.mk' _) (a + b))
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
  | single s m =>
      change genChainMap F η₁ ψ₁ hψ₁ n ((QuotientAddGroup.mk' _) (Finsupp.single s m)) =
        genChainMap F η₂ ψ₂ hψ₂ n ((QuotientAddGroup.mk' _) (Finsupp.single s m))
      simp only [genChainMap_mk_single, hψeq]
      congr 2
      unfold liftedSimplexTwist
      rw [hη]

lemma genChainMap_change_path {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    (F : C(K, Z)) {k₀ : K} {z₀ : Z} (η ζ : Path z₀ (F k₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    (ψ : M₁ →+ M₂) (hψ : IsEquivCoeff F η ψ) (n : ℕ) :
    let μ : FundamentalGroup Z z₀ :=
      FundamentalGroup.fromPath
        ((Path.Homotopic.Quotient.mk η).trans (Path.Homotopic.Quotient.mk ζ).symm)
    have hψζ : IsEquivCoeff F ζ ((gactHom μ).comp ψ) := fun γ m => by
      simp only [AddMonoidHom.comp_apply, hψ γ m, ← gactHom_mul]
      rw [pathConjHom_change_path F η ζ γ]
    ∀ c, genChainMap F η ψ hψ n c = genChainMap F ζ ((gactHom μ).comp ψ) hψζ n c := by
  intro μ hψζ c
  induction c using QuotientAddGroup.induction_on with | H x =>
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
      change genChainMap F η ψ hψ n ((QuotientAddGroup.mk' _) (a + b)) =
        genChainMap F ζ _ hψζ n ((QuotientAddGroup.mk' _) (a + b))
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
  | single s m =>
      change genChainMap F η ψ hψ n ((QuotientAddGroup.mk' _) (Finsupp.single s m)) =
        genChainMap F ζ _ hψζ n ((QuotientAddGroup.mk' _) (Finsupp.single s m))
      simp only [genChainMap_mk_single, AddMonoidHom.comp_apply]
      have htw : liftedSimplexTwist F η s =
          ⟨(liftedSimplexTwist F ζ s).simplex,
            μ.toPath.trans (liftedSimplexTwist F ζ s).lift⟩ := by
        simp only [liftedSimplexTwist, μ, FundamentalGroup.toPath, FundamentalGroup.fromPath,
          FundamentalGroup.toArrow, FundamentalGroup.fromArrow,
          Path.Homotopic.Quotient.trans_assoc]
        congr 2
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk ζ).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      rw [htw, deck_eq (liftedSimplexTwist F ζ s)]

/-- Basepoint-path trivialization `C_n(Z, M) →+ (C(Δⁿ, Z) →₀ M)` for a path family `β`. -/
def localChainTriv {Z : Type u} [TopologicalSpace Z] (z₀ : Z)
    (β : ∀ z : Z, Path.Homotopic.Quotient z₀ z)
    (M : Type v) [AddCommGroup M] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M]
    (n : ℕ) : LocalChain Z z₀ M n →+ (C(stdSimplex ℝ (Fin (n + 1)), Z) →₀ M) :=
  QuotientAddGroup.lift (localDeckRel Z z₀ M n)
    (Finsupp.liftAddHom fun s =>
      (Finsupp.singleAddHom s.simplex).comp
        (gactHom (FundamentalGroup.fromPath
          (s.lift.trans (β (s.simplex (stdSimplex.vertex (S := ℝ) 0))).symm))))
    (by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨s, γ, m, rfl⟩
      change (Finsupp.liftAddHom _) (Finsupp.single _ m - Finsupp.single s _) = 0
      rw [map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
      simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply,
        ← gactHom_apply, ← gactHom_mul]
      have hmul : FundamentalGroup.fromPath
          ((γ.toPath.trans s.lift).trans (β (s.simplex (stdSimplex.vertex (S := ℝ) 0))).symm) =
          FundamentalGroup.fromPath
            (s.lift.trans (β (s.simplex (stdSimplex.vertex (S := ℝ) 0))).symm) * γ := by
        change (γ.toPath.trans s.lift).trans _ = γ.toPath.trans (s.lift.trans _)
        exact Path.Homotopic.Quotient.trans_assoc _ _ _
      rw [hmul, sub_self])

/-- For any injective continuous map `i : C(W, Z)` between path-connected spaces, the induced
chain map `i_* : C_n(W, i^* M) →+ C_n(Z, M)` is injective. -/
lemma localChainMap_injective {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    [PathConnectedSpace W] [PathConnectedSpace Z] {i : C(W, Z)} (hi : Function.Injective i)
    (w₀ : W) (M : Type v) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Z (i w₀))) M] (n : ℕ) :
    Function.Injective (localChainMap i w₀ M n) := by
  classical
  let mW : Module (MonoidAlgebra ℤ (FundamentalGroup W w₀)) M := pullbackModule i w₀ M
  let βW : ∀ w : W, Path.Homotopic.Quotient w₀ w :=
    fun w => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath w₀ w)
  let βZ : ∀ z : Z, Path.Homotopic.Quotient (i w₀) z := fun z =>
    if h : ∃ w : W, i w = z then
      ((βW (Classical.choose h)).map i).cast rfl (Classical.choose_spec h).symm
    else
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (i w₀) z)
  have hβZ : ∀ w : W, βZ (i w) = (βW w).map i := by
    intro w
    have hex : ∃ w' : W, i w' = i w := ⟨w, rfl⟩
    simp only [βZ, dif_pos hex]
    have hcast_eq : ∀ (w' : W) (hw' : i w' = i w),
        ((βW w').map i).cast rfl hw'.symm = (βW w).map i := by
      intro w' hw'
      have he : w' = w := hi hw'
      cases he; simp
    exact hcast_eq (Classical.choose hex) (Classical.choose_spec hex)
  let tW := @localChainTriv W _ w₀ βW M _ mW n
  let tZ := localChainTriv (i w₀) βZ M n
  have htW_inj : Function.Injective tW := by
    let invW : (C(stdSimplex ℝ (Fin (n + 1)), W) →₀ M) →+
        @LocalChain W _ w₀ M _ mW n :=
      Finsupp.liftAddHom fun σ =>
        (QuotientAddGroup.mk' (@localDeckRel W _ w₀ M _ mW n)).comp
          (Finsupp.singleAddHom (M := M) ⟨σ, βW (σ (stdSimplex.vertex (S := ℝ) 0))⟩)
    refine Function.LeftInverse.injective (g := invW) fun c => ?_
    induction c using QuotientAddGroup.induction_on with | H x =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
        change invW (tW ((QuotientAddGroup.mk' _) (a + b))) =
          (QuotientAddGroup.mk' _) (a + b)
        simp only [map_add]
        exact congrArg₂ (· + ·) ha hb
    | single s m =>
        change invW (tW ((QuotientAddGroup.mk' _) (Finsupp.single s m))) =
          (QuotientAddGroup.mk' _) (Finsupp.single s m)
        have htWs : tW ((QuotientAddGroup.mk' _) (Finsupp.single s m)) =
            Finsupp.single s.simplex (@gactHom _ _ M _ mW
              (FundamentalGroup.fromPath
                (s.lift.trans (βW (s.simplex (stdSimplex.vertex (S := ℝ) 0))).symm)) m) :=
          Finsupp.liftAddHom_apply_single _ s m
        rw [htWs]
        simp only [invW, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply,
          Finsupp.singleAddHom_apply]
        rw [← @deck_eq W _ w₀ M _ mW n ⟨s.simplex, βW (s.simplex (stdSimplex.vertex (S := ℝ) 0))⟩]
        congr 2
        cases s with | mk σ α =>
        simp only [FundamentalGroup.toPath, FundamentalGroup.fromPath,
          FundamentalGroup.toArrow, FundamentalGroup.fromArrow,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
  let postI : C(stdSimplex ℝ (Fin (n + 1)), W) → C(stdSimplex ℝ (Fin (n + 1)), Z) :=
    fun σ => i.comp σ
  have hpostI : Function.Injective postI := fun σ₁ σ₂ h =>
    ContinuousMap.ext fun t => hi (ContinuousMap.congr_fun h t)
  have hcomm : ∀ c, tZ (localChainMap i w₀ M n c) = Finsupp.mapDomain postI (tW c) := by
    intro c
    induction c using QuotientAddGroup.induction_on with | H x =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
        change tZ (localChainMap i w₀ M n ((QuotientAddGroup.mk' _) (a + b))) =
          Finsupp.mapDomain postI (tW ((QuotientAddGroup.mk' _) (a + b)))
        simp only [map_add, Finsupp.mapDomain_add]
        exact congrArg₂ (· + ·) ha hb
    | single s m =>
        change tZ (localChainMap i w₀ M n ((QuotientAddGroup.mk' _) (Finsupp.single s m))) =
          Finsupp.mapDomain postI (tW ((QuotientAddGroup.mk' _) (Finsupp.single s m)))
        change tZ ((QuotientAddGroup.mk' _)
            (Finsupp.mapDomain (liftedSimplexMap i w₀ n) (Finsupp.single s m))) =
          Finsupp.mapDomain postI (tW ((QuotientAddGroup.mk' _) (Finsupp.single s m)))
        rw [Finsupp.mapDomain_single]
        have htZs : tZ ((QuotientAddGroup.mk' _)
            (Finsupp.single (liftedSimplexMap i w₀ n s) m)) =
            Finsupp.single (i.comp s.simplex)
              (gactHom (FundamentalGroup.fromPath
                ((s.lift.map i).trans
                  (βZ (i (s.simplex (stdSimplex.vertex (S := ℝ) 0)))).symm)) m) :=
          Finsupp.liftAddHom_apply_single _ (liftedSimplexMap i w₀ n s) m
        have htWs : tW ((QuotientAddGroup.mk' _) (Finsupp.single s m)) =
            Finsupp.single s.simplex (@gactHom _ _ M _ mW
              (FundamentalGroup.fromPath
                (s.lift.trans (βW (s.simplex (stdSimplex.vertex (S := ℝ) 0))).symm)) m) :=
          Finsupp.liftAddHom_apply_single _ s m
        rw [htZs, htWs, Finsupp.mapDomain_single, pullback_gact]
        refine congrArg (Finsupp.single (postI s.simplex)) (congrArg (gactHom · m) ?_)
        have hpath : (s.lift.map i).trans
            (βZ (i (s.simplex (stdSimplex.vertex (S := ℝ) 0)))).symm =
            (s.lift.trans (βW (s.simplex (stdSimplex.vertex (S := ℝ) 0))).symm).map i := by
          rw [hβZ, pathQuot_map_trans, pathQuot_map_symm]
        exact hpath
  intro c₁ c₂ heq
  apply htW_inj
  apply Finsupp.mapDomain_injective hpostI
  rw [← hcomm c₁, ← hcomm c₂, heq]

/-- Every chain `c : C_n(Z, M)` has a compact support set `S ⊆ Z` such that `c` lifts to
`C_n(W, i_W^* M)` for every subspace `W ⊆ Z` containing `z₀` and `S`. -/
lemma localChain_compact_support {Z : Type u} [TopologicalSpace Z] (z₀ : Z)
    (M : Type v) [AddCommGroup M] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M]
    {n : ℕ} (c : LocalChain Z z₀ M n) :
    ∃ S : Set Z, IsCompact S ∧
      ∀ (W : Set Z) (hz : z₀ ∈ W), S ⊆ W →
        let iW : C(↥W, Z) := ⟨Subtype.val, continuous_subtype_val⟩
        ∃ cW : @LocalChain ↥W _ ⟨z₀, hz⟩ M _ (pullbackModule iW ⟨z₀, hz⟩ M) n,
          localChainMap iW ⟨z₀, hz⟩ M n cW = c := by
  classical
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (localDeckRel Z z₀ M n) c
  have hpath : ∀ s : LiftedSimplex Z z₀ n,
      ∃ p : Path z₀ (s.simplex (stdSimplex.vertex (S := ℝ) 0)),
        Path.Homotopic.Quotient.mk p = s.lift :=
    fun s => Quotient.exists_rep s.lift
  choose p hp using hpath
  have _ : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex (ι := Fin (n + 1)) ℝ)
  refine ⟨⋃ s ∈ x.support, (Set.range s.simplex ∪ Set.range (p s)),
    x.support.finite_toSet.isCompact_biUnion fun s _ =>
      (isCompact_range s.simplex.continuous).union (isCompact_range (p s).continuous), ?_⟩
  intro W hz hSW iW
  let liftS : ∀ s ∈ x.support, LiftedSimplex ↥W ⟨z₀, hz⟩ n := fun s hs =>
    have hσ : ∀ t, s.simplex t ∈ W := fun t =>
      hSW (Set.mem_biUnion hs (Or.inl ⟨t, rfl⟩))
    have hα : ∀ u, p s u ∈ W := fun u =>
      hSW (Set.mem_biUnion hs (Or.inr ⟨u, rfl⟩))
    let σW : C(stdSimplex ℝ (Fin (n + 1)), ↥W) :=
      ⟨fun t => ⟨s.simplex t, hσ t⟩, s.simplex.continuous.subtype_mk hσ⟩
    let αW : Path (⟨z₀, hz⟩ : ↥W) (σW (stdSimplex.vertex (S := ℝ) 0)) :=
      { toFun := fun u => ⟨p s u, hα u⟩
        continuous_toFun := (p s).continuous.subtype_mk hα
        source' := Subtype.ext (p s).source
        target' := Subtype.ext (p s).target }
    ⟨σW, Path.Homotopic.Quotient.mk αW⟩
  let xW : LiftedSimplex ↥W ⟨z₀, hz⟩ n →₀ M :=
    x.support.attach.sum fun sh => Finsupp.single (liftS sh.1 sh.2) (x sh.1)
  let mW : Module (MonoidAlgebra ℤ (FundamentalGroup ↥W ⟨z₀, hz⟩)) M :=
    pullbackModule iW ⟨z₀, hz⟩ M
  refine ⟨(QuotientAddGroup.mk' (@localDeckRel ↥W _ ⟨z₀, hz⟩ M _ mW n)) xW, ?_⟩
  change (QuotientAddGroup.mk' (localDeckRel Z z₀ M n))
      (Finsupp.mapDomain (liftedSimplexMap iW ⟨z₀, hz⟩ n) xW) =
    (QuotientAddGroup.mk' (localDeckRel Z z₀ M n)) x
  congr 1
  change (Finsupp.mapDomain.addMonoidHom (liftedSimplexMap iW ⟨z₀, hz⟩ n))
      (∑ sh ∈ x.support.attach, Finsupp.single (liftS sh.1 sh.2) (x sh.1)) = x
  rw [map_sum]
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  have hmapS : ∀ sh : {s // s ∈ x.support},
      liftedSimplexMap iW ⟨z₀, hz⟩ n (liftS sh.1 sh.2) = sh.1 := by
    intro sh
    rcases sh with ⟨⟨σ, α⟩, hs⟩
    unfold liftedSimplexMap
    dsimp only [liftS]
    congr 1
    rw [← Path.Homotopic.Quotient.mk_map]
    exact hp ⟨σ, α⟩
  simp_rw [hmapS]
  rw [Finset.sum_attach x.support fun s => Finsupp.single s (x s)]
  exact Finsupp.sum_single x

/-! ### Section 2: Unbased simplicial prism operator and homotopy invariance -/

lemma simplexFace_apply {n : ℕ} (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1)))
    (k : Fin (n + 2)) :
    simplexFace n j t k =
      ∑ i : Fin (n + 1), if j.succAbove i = k then t i else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ j.succAbove t) k = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

lemma simplexFace_succAbove {n : ℕ} (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) :
    simplexFace n j t (j.succAbove i) = t i := by
  rw [simplexFace_apply, Finset.sum_eq_single i]
  · exact if_pos rfl
  · intro i' _ hne
    exact if_neg fun h => hne (Fin.succAbove_right_injective h)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma simplexFace_self {n : ℕ} (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))) :
    simplexFace n j t j = 0 := by
  rw [simplexFace_apply]
  exact Finset.sum_eq_zero fun i _ => if_neg (Fin.succAbove_ne j i)

lemma simplexEdge01_apply {n : ℕ} (u : unitInterval) (k : Fin (n + 2)) :
    simplexEdge01 n u k =
      if k = 0 then 1 - (u : ℝ) else if k = 1 then (u : ℝ) else 0 := by
  let e : Fin 2 → Fin (n + 2) := fun b => if b = 0 then 0 else 1
  change (FunOnFinite.linearMap ℝ ℝ e (stdSimplexHomeomorphUnitInterval.symm u)) k = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
  have h1val : ((1 : Fin (n + 2)) : ℕ) = 1 :=
    (Fin.val_one' (n + 2)).trans (Nat.mod_eq_of_lt (by omega))
  have h01 : (0 : Fin (n + 2)) ≠ 1 := fun h => by
    have hv := congrArg Fin.val h; rw [Fin.val_zero, h1val] at hv; omega
  change (if (0 : Fin (n + 2)) = k then 1 - (u : ℝ) else 0) +
      (if (1 : Fin (n + 2)) = k then (u : ℝ) else 0) = _
  by_cases hk0 : k = 0
  · subst hk0; simp [h01.symm]
  · by_cases hk1 : k = 1
    · subst hk1; simp [h01]
    · simp [hk0, hk1, Ne.symm hk0, Ne.symm hk1]

/-- Time coordinate of the `r`-th prism map `Δⁿ⁺¹ → I × Δⁿ`. -/
def prismTime (n : ℕ) (r : Fin (n + 1)) : C(stdSimplex ℝ (Fin (n + 2)), unitInterval) where
  toFun t :=
    ⟨∑ j : Fin (n + 2), if (r : ℕ) < (j : ℕ) then t j else 0,
      Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact t.2.1 j
        · exact le_rfl,
      by
        rw [← t.2.2]
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact t.2.1 j⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_finsetSum _ fun j _ => by
        by_cases h : (r : ℕ) < (j : ℕ)
        · simp only [h, ↓reduceIte]; exact (continuous_apply j).comp continuous_subtype_val
        · simp only [h, ↓reduceIte]; exact continuous_const) _

/-- Simplex coordinate of the `r`-th prism map `Δⁿ⁺¹ → I × Δⁿ`. -/
def prismSpace (n : ℕ) (r : Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (n + 2)), stdSimplex ℝ (Fin (n + 1))) where
  toFun t :=
    ⟨fun i => (if (i : ℕ) ≤ (r : ℕ) then t i.castSucc else 0) +
        (if (r : ℕ) ≤ (i : ℕ) then t i.succ else 0),
      ⟨fun i => add_nonneg
        (by split_ifs; exacts [t.2.1 _, le_rfl])
        (by split_ifs; exacts [t.2.1 _, le_rfl]),
      by
        rw [Finset.sum_add_distrib, ← stdSimplex.sum_eq_one t]
        have hsplit : (∑ j : Fin (n + 2), t j) =
            (∑ j : Fin (n + 2), if (j : ℕ) ≤ (r : ℕ) then t j else 0) +
            (∑ j : Fin (n + 2), if (r : ℕ) < (j : ℕ) then t j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : (j : ℕ) ≤ (r : ℕ)
          · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
          · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
        rw [hsplit]
        congr 1
        · symm
          rw [Fin.sum_univ_castSucc, Fin.val_last,
            if_neg (by omega : ¬ (n + 1 ≤ (r : ℕ))), add_zero]
          exact Finset.sum_congr rfl fun i _ => rfl
        · symm
          rw [Fin.sum_univ_succ, Fin.val_zero,
            if_neg (Nat.not_lt_zero (r : ℕ)), zero_add]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.val_succ]
          by_cases h : (r : ℕ) ≤ (i : ℕ)
          · rw [if_pos (by omega), if_pos h]
          · rw [if_neg (by omega), if_neg h]⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun i =>
        Continuous.add
          (by
            by_cases h : (i : ℕ) ≤ (r : ℕ)
            · simp only [h, ↓reduceIte]
              exact (continuous_apply i.castSucc).comp continuous_subtype_val
            · simp only [h, ↓reduceIte]; exact continuous_const)
          (by
            by_cases h : (r : ℕ) ≤ (i : ℕ)
            · simp only [h, ↓reduceIte]
              exact (continuous_apply i.succ).comp continuous_subtype_val
            · simp only [h, ↓reduceIte]; exact continuous_const)) _

/-- The `r`-th simplicial prism map `P_r : C(Δⁿ⁺¹, I × Δⁿ)`. -/
def prismMap (n : ℕ) (r : Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (n + 2)), unitInterval × stdSimplex ℝ (Fin (n + 1))) :=
  (prismTime n r).prodMk (prismSpace n r)

lemma prismMap_vertex_zero (n : ℕ) (r : Fin (n + 1)) :
    prismMap n r (stdSimplex.vertex (S := ℝ) 0) =
      (0, stdSimplex.vertex (S := ℝ) 0) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun i => ?_))
  · change (∑ j : Fin (n + 2), if (r : ℕ) < (j : ℕ) then
        (Pi.single (0 : Fin (n + 2)) (1 : ℝ)) j else 0) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · have hj : j ≠ 0 := fun h0 => by rw [h0, Fin.val_zero] at h; omega
      exact @Pi.single_eq_of_ne (Fin (n + 2)) (fun _ => ℝ) _ _ _ _ hj (1 : ℝ)
    · rfl
  · change (if (i : ℕ) ≤ (r : ℕ) then
        (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 2))) i.castSucc else 0) +
      (if (r : ℕ) ≤ (i : ℕ) then
        (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 2))) i.succ else 0) =
      (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))) i
    have hvs : (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 2))) i.succ = 0 := by
      simp [stdSimplex.vertex, Fin.succ_ne_zero i]
    rw [hvs, ite_self, add_zero]
    by_cases hi : i = 0
    · subst hi; simp [stdSimplex.vertex]
    · have hic : i.castSucc ≠ 0 := fun h => hi (Fin.ext (by
        have hv := congrArg Fin.val h; simpa using hv))
      simp [stdSimplex.vertex, hi, hic]

lemma simplexFace_val_of_lt {n : ℕ} (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1)))
    (k : Fin (n + 2)) (hk : (k : ℕ) < (j : ℕ)) :
    simplexFace n j t k = t ⟨k.1, by omega⟩ := by
  let i : Fin (n + 1) := ⟨k.1, by omega⟩
  have hsub : j.succAbove i = k :=
    Fin.succAbove_of_castSucc_lt j i (Fin.lt_def.mpr hk)
  simpa only [hsub] using simplexFace_succAbove j t i

lemma simplexFace_val_of_gt {n : ℕ} (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1)))
    (k : Fin (n + 2)) (hk : (j : ℕ) < (k : ℕ)) :
    simplexFace n j t k = t ⟨k.1 - 1, by omega⟩ := by
  let i : Fin (n + 1) := ⟨k.1 - 1, by omega⟩
  have hji : j ≤ i.castSucc := Fin.le_def.mpr (by change (j : ℕ) ≤ k.1 - 1; omega)
  have hsub : j.succAbove i = k :=
    (Fin.succAbove_of_le_castSucc j i hji).trans (Fin.ext (by change (k.1 - 1) + 1 = k.1; omega))
  simpa only [hsub] using simplexFace_succAbove j t i

lemma simplexFace_val_of_eq {n : ℕ} (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1)))
    (k : Fin (n + 2)) (hk : (k : ℕ) = (j : ℕ)) :
    simplexFace n j t k = 0 := by
  have hkj : k = j := Fin.ext hk
  rw [hkj, simplexFace_self]

lemma prismMap_diag {n : ℕ} (r : Fin n) (t : stdSimplex ℝ (Fin (n + 1))) :
    prismMap n r.castSucc (simplexFace n r.succ.castSucc t) =
      prismMap n r.succ (simplexFace n r.succ.castSucc t) := by
  set u := simplexFace n r.succ.castSucc t
  have hur : u r.succ.castSucc = 0 := simplexFace_self _ t
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun i => ?_))
  · change (∑ j : Fin (n + 2), if (r : ℕ) < (j : ℕ) then u j else 0) =
      ∑ j : Fin (n + 2), if (r : ℕ) + 1 < (j : ℕ) then u j else 0
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) = (r : ℕ) + 1
    · have hje : j = r.succ.castSucc := Fin.ext hj
      rw [hje, hur, ite_self, ite_self]
    · by_cases h1 : (r : ℕ) < (j : ℕ)
      · have h2 : (r : ℕ) + 1 < (j : ℕ) := by omega
        simp [h1, h2]
      · have h2 : ¬ ((r : ℕ) + 1 < (j : ℕ)) := by omega
        simp [h1, h2]
  · change (if (i : ℕ) ≤ (r : ℕ) then u i.castSucc else 0) +
        (if (r : ℕ) ≤ (i : ℕ) then u i.succ else 0) =
      (if (i : ℕ) ≤ (r : ℕ) + 1 then u i.castSucc else 0) +
        (if (r : ℕ) + 1 ≤ (i : ℕ) then u i.succ else 0)
    by_cases h1 : (i : ℕ) = (r : ℕ)
    · have his : i.succ = r.succ.castSucc := Fin.ext (by simp [h1])
      have hnr : ¬ ((r : ℕ) + 1 ≤ (i : ℕ)) := by omega
      rw [if_pos (le_of_eq h1), if_pos (le_of_eq h1.symm),
        if_pos (by omega : (i : ℕ) ≤ (r : ℕ) + 1), if_neg hnr, his, hur]
    · by_cases h2 : (i : ℕ) = (r : ℕ) + 1
      · have hic : i.castSucc = r.succ.castSucc := Fin.ext (by simp [h2])
        have hnr : ¬ ((i : ℕ) ≤ (r : ℕ)) := by omega
        have hr1 : (r : ℕ) ≤ (i : ℕ) := by omega
        rw [if_neg hnr, if_pos (le_of_eq h2), if_pos hr1, if_pos (le_of_eq h2.symm),
          hic, hur]
      · by_cases h3 : (i : ℕ) < (r : ℕ)
        · have a1 : (i : ℕ) ≤ (r : ℕ) := by omega
          have a2 : (i : ℕ) ≤ (r : ℕ) + 1 := by omega
          have a3 : ¬ ((r : ℕ) ≤ (i : ℕ)) := by omega
          have a4 : ¬ ((r : ℕ) + 1 ≤ (i : ℕ)) := by omega
          simp [a1, a2, a3, a4]
        · have a1 : ¬ ((i : ℕ) ≤ (r : ℕ)) := by omega
          have a2 : ¬ ((i : ℕ) ≤ (r : ℕ) + 1) := by omega
          have a3 : (r : ℕ) ≤ (i : ℕ) := by omega
          have a4 : (r : ℕ) + 1 ≤ (i : ℕ) := by omega
          simp [a1, a2, a3, a4]

lemma prismMap_top {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    prismMap n 0 (simplexFace n 0 t) = (1, t) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun i => ?_))
  · change (∑ j : Fin (n + 2), if 0 < (j : ℕ) then simplexFace n 0 t j else 0) = 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ,
      Nat.zero_lt_succ]
    have hsucc : ∀ i : Fin (n + 1), simplexFace n 0 t i.succ = t i :=
      fun i => simplexFace_succAbove 0 t i
    simp_rw [hsucc]
    exact t.2.2
  · change (if (i : ℕ) ≤ 0 then simplexFace n 0 t i.castSucc else 0) +
      (if 0 ≤ (i : ℕ) then simplexFace n 0 t i.succ else 0) = t i
    have h1 : (if (i : ℕ) ≤ 0 then simplexFace n 0 t i.castSucc else 0) = 0 := by
      split_ifs with hi
      · have hi0 : i.castSucc = 0 := Fin.ext (Nat.le_zero.mp hi)
        rw [hi0, simplexFace_self]
      · rfl
    rw [h1, zero_add, if_pos (Nat.zero_le _)]
    exact simplexFace_succAbove 0 t i

lemma prismMap_top_edge {n : ℕ} (u : unitInterval) :
    prismMap n 0 (simplexEdge01 n u) = (u, stdSimplex.vertex (S := ℝ) 0) := by
  have h1val : ((1 : Fin (n + 2)) : ℕ) = 1 :=
    (Fin.val_one' (n + 2)).trans (Nat.mod_eq_of_lt (by omega))
  have h01 : (0 : Fin (n + 2)) ≠ 1 := fun h => by
    have hv := congrArg Fin.val h; rw [Fin.val_zero, h1val] at hv; omega
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun i => ?_))
  · change (∑ j : Fin (n + 2), if 0 < (j : ℕ) then simplexEdge01 n u j else 0) = (u : ℝ)
    rw [Finset.sum_eq_single (1 : Fin (n + 2))]
    · rw [if_pos (by rw [h1val]; omega), simplexEdge01_apply, if_neg h01.symm, if_pos rfl]
    · intro j _ hj1
      split_ifs with hj0
      · have hj0' : j ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero 0 hj0
        rw [simplexEdge01_apply, if_neg hj0', if_neg hj1]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · change (if (i : ℕ) ≤ 0 then simplexEdge01 n u i.castSucc else 0) +
      (if 0 ≤ (i : ℕ) then simplexEdge01 n u i.succ else 0) =
      (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))) i
    rw [if_pos (Nat.zero_le _)]
    by_cases hi : (i : ℕ) = 0
    · have hi' : i = 0 := Fin.ext hi
      subst hi'
      have hs1 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := Fin.ext h1val.symm
      have hc0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
      have hv0 : (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))) 0 = 1 := by
        simp [stdSimplex.vertex]
      rw [if_pos (by simp : ((0 : Fin (n + 1)) : ℕ) ≤ 0), hc0, hs1, hv0,
        simplexEdge01_apply, if_pos rfl,
        simplexEdge01_apply, if_neg h01.symm, if_pos rfl, sub_add_cancel]
    · have hi' : i ≠ 0 := fun h => hi (congrArg Fin.val h)
      have hv0 : (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))) i = 0 := by
        simp [stdSimplex.vertex, hi']
      have hs0 : i.succ ≠ 0 := Fin.succ_ne_zero i
      have hs1 : i.succ ≠ 1 := fun h => by
        have hv := congrArg Fin.val h; rw [Fin.val_succ, h1val] at hv; omega
      rw [if_neg (by omega : ¬ ((i : ℕ) ≤ 0)), zero_add, simplexEdge01_apply,
        if_neg hs0, if_neg hs1, hv0]

lemma prismMap_bot {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    prismMap n (Fin.last n) (simplexFace n (Fin.last (n + 1)) t) = (0, t) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun i => ?_))
  · change (∑ j : Fin (n + 2),
        if n < (j : ℕ) then simplexFace n (Fin.last (n + 1)) t j else 0) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · have hjl : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
      rw [hjl, simplexFace_self]
    · rfl
  · change (if (i : ℕ) ≤ n then simplexFace n (Fin.last (n + 1)) t i.castSucc else 0) +
      (if n ≤ (i : ℕ) then simplexFace n (Fin.last (n + 1)) t i.succ else 0) = t i
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
    have h2 : (if n ≤ (i : ℕ) then simplexFace n (Fin.last (n + 1)) t i.succ else 0) = 0 := by
      split_ifs with hni
      · have his : i.succ = Fin.last (n + 1) := Fin.ext (by simp; omega)
        rw [his, simplexFace_self]
      · rfl
    rw [if_pos hi, h2, add_zero, simplexFace_val_of_lt _ _ _ (by simp; omega)]
    rfl

lemma prismMap_face_lt {m : ℕ} (j : Fin (m + 2)) (r : Fin (m + 1)) (hjr : (j : ℕ) ≤ (r : ℕ))
    (t : stdSimplex ℝ (Fin (m + 2))) :
    prismMap (m + 1) r.succ (simplexFace (m + 1) j.castSucc t) =
      ((prismMap m r t).1, simplexFace m j (prismMap m r t).2) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun i => ?_))
  · change (∑ k : Fin (m + 3),
        if (r : ℕ) + 1 < (k : ℕ) then simplexFace (m + 1) j.castSucc t k else 0) =
      ∑ l : Fin (m + 2), if (r : ℕ) < (l : ℕ) then t l else 0
    rw [Fin.sum_univ_succ]
    have h0 : ¬ ((r : ℕ) + 1 < 0) := by omega
    simp only [Fin.val_zero, h0, ↓reduceIte, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hrl : (r : ℕ) < (l : ℕ)
    · have h1 : (r : ℕ) + 1 < (l : ℕ) + 1 := by omega
      have hgt : (j.castSucc : ℕ) < (l.succ : ℕ) := by simp; omega
      simp [hrl, h1, simplexFace_val_of_gt _ _ _ hgt]
    · have h1 : ¬ ((r : ℕ) + 1 < (l : ℕ) + 1) := by omega
      simp [hrl, h1]
  · change (if (i : ℕ) ≤ (r : ℕ) + 1 then simplexFace (m + 1) j.castSucc t i.castSucc else 0) +
        (if (r : ℕ) + 1 ≤ (i : ℕ) then simplexFace (m + 1) j.castSucc t i.succ else 0) =
      simplexFace m j (prismSpace m r t) i
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
    · rw [simplexFace_val_of_lt _ _ _ hij]
      change _ = (if (i : ℕ) ≤ (r : ℕ) then t ⟨i.1, by omega⟩ else 0) +
        (if (r : ℕ) ≤ (i : ℕ) then t ⟨i.1 + 1, by omega⟩ else 0)
      have a1 : (i : ℕ) ≤ (r : ℕ) + 1 := by omega
      have a2 : ¬ ((r : ℕ) + 1 ≤ (i : ℕ)) := by omega
      have a3 : (i : ℕ) ≤ (r : ℕ) := by omega
      have a4 : ¬ ((r : ℕ) ≤ (i : ℕ)) := by omega
      rw [if_pos a1, if_neg a2, if_pos a3, if_neg a4, add_zero, add_zero,
        simplexFace_val_of_lt _ _ _ (by simp; omega)]
      rfl
    · rw [simplexFace_val_of_eq _ _ _ hij]
      have a1 : (i : ℕ) ≤ (r : ℕ) + 1 := by omega
      have a2 : ¬ ((r : ℕ) + 1 ≤ (i : ℕ)) := by omega
      rw [if_pos a1, if_neg a2, add_zero, simplexFace_val_of_eq _ _ _ (by simp; omega)]
    · rw [simplexFace_val_of_gt _ _ _ hij]
      change _ = (if i.1 - 1 ≤ (r : ℕ) then t ⟨i.1 - 1, by omega⟩ else 0) +
        (if (r : ℕ) ≤ i.1 - 1 then t ⟨i.1 - 1 + 1, by omega⟩ else 0)
      congr 1
      · by_cases h1 : (i : ℕ) ≤ (r : ℕ) + 1
        · have h2 : i.1 - 1 ≤ (r : ℕ) := by omega
          rw [if_pos h1, if_pos h2, simplexFace_val_of_gt _ _ _ (by simp; omega)]
          rfl
        · have h2 : ¬ (i.1 - 1 ≤ (r : ℕ)) := by omega
          rw [if_neg h1, if_neg h2]
      · by_cases h1 : (r : ℕ) + 1 ≤ (i : ℕ)
        · have h2 : (r : ℕ) ≤ i.1 - 1 := by omega
          rw [if_pos h1, if_pos h2, simplexFace_val_of_gt _ _ _ (by simp; omega)]
          congr 1; exact Fin.ext (by simp; omega)
        · have h2 : ¬ ((r : ℕ) ≤ i.1 - 1) := by omega
          rw [if_neg h1, if_neg h2]

lemma prismMap_succ_edge {m : ℕ} (r : Fin (m + 1)) (u : unitInterval) :
    prismMap (m + 1) r.succ (simplexEdge01 (m + 1) u) = (0, simplexEdge01 m u) := by
  have h1v3 : ((1 : Fin (m + 3)) : ℕ) = 1 :=
    (Fin.val_one' (m + 3)).trans (Nat.mod_eq_of_lt (by omega))
  have h1v2 : ((1 : Fin (m + 2)) : ℕ) = 1 :=
    (Fin.val_one' (m + 2)).trans (Nat.mod_eq_of_lt (by omega))
  have h01 : (0 : Fin (m + 3)) ≠ 1 := fun h => by
    have hv := congrArg Fin.val h; rw [Fin.val_zero, h1v3] at hv; omega
  have h01' : (0 : Fin (m + 2)) ≠ 1 := fun h => by
    have hv := congrArg Fin.val h; rw [Fin.val_zero, h1v2] at hv; omega
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun i => ?_))
  · change (∑ k : Fin (m + 3),
        if (r : ℕ) + 1 < (k : ℕ) then simplexEdge01 (m + 1) u k else 0) = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · have hk0 : k ≠ 0 := fun h => by rw [h, Fin.val_zero] at hk; omega
      have hk1 : k ≠ 1 := fun h => by rw [h, h1v3] at hk; omega
      simp [simplexEdge01_apply, hk0, hk1]
    · rfl
  · change (if (i : ℕ) ≤ (r : ℕ) + 1 then simplexEdge01 (m + 1) u i.castSucc else 0) +
        (if (r : ℕ) + 1 ≤ (i : ℕ) then simplexEdge01 (m + 1) u i.succ else 0) =
      simplexEdge01 m u i
    have h2 : (if (r : ℕ) + 1 ≤ (i : ℕ) then simplexEdge01 (m + 1) u i.succ else 0) = 0 := by
      split_ifs with hi
      · have hs0 : i.succ ≠ 0 := Fin.succ_ne_zero i
        have hs1 : i.succ ≠ 1 := fun h => by
          have hv := congrArg Fin.val h; rw [Fin.val_succ, h1v3] at hv; omega
        simp [simplexEdge01_apply, hs0, hs1]
      · rfl
    rw [h2, add_zero]
    by_cases hi0 : i = 0
    · subst hi0
      have hle0 : ((0 : Fin (m + 2)) : ℕ) ≤ (r : ℕ) + 1 := Nat.zero_le _
      have hc0 : (0 : Fin (m + 2)).castSucc = 0 := Fin.ext rfl
      rw [if_pos hle0, hc0]; simp [simplexEdge01_apply]
    · by_cases hi1 : i = 1
      · subst hi1
        have hle : ((1 : Fin (m + 2)) : ℕ) ≤ (r : ℕ) + 1 := by rw [h1v2]; omega
        have hc1 : (1 : Fin (m + 2)).castSucc = (1 : Fin (m + 3)) :=
          Fin.ext (h1v2.trans h1v3.symm)
        rw [if_pos hle, hc1, simplexEdge01_apply, if_neg h01.symm, if_pos rfl,
          simplexEdge01_apply, if_neg h01'.symm, if_pos rfl]
      · have hc0 : i.castSucc ≠ 0 := fun h => hi0 (Fin.ext (by
          have hv := congrArg Fin.val h; simpa using hv))
        have hc1 : i.castSucc ≠ 1 := fun h => hi1 (Fin.ext (by
          have hv := congrArg Fin.val h; rw [Fin.val_castSucc, h1v3] at hv
          exact hv.trans h1v2.symm))
        simp [simplexEdge01_apply, hi0, hi1, hc0, hc1, ite_self]

lemma prismMap_face_gt {m : ℕ} (j : Fin (m + 2)) (r : Fin (m + 1)) (hrj : (r : ℕ) < (j : ℕ))
    (t : stdSimplex ℝ (Fin (m + 2))) :
    prismMap (m + 1) r.castSucc (simplexFace (m + 1) j.succ t) =
      ((prismMap m r t).1, simplexFace m j (prismMap m r t).2) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun i => ?_))
  · change (∑ k : Fin (m + 3),
        if (r : ℕ) < (k : ℕ) then simplexFace (m + 1) j.succ t k else 0) =
      ∑ l : Fin (m + 2), if (r : ℕ) < (l : ℕ) then t l else 0
    have hsplit : ∀ a : Fin (m + 3) → ℝ,
        (∑ k : Fin (m + 3), a k) =
          (∑ k : Fin (m + 3), if (k : ℕ) < (j : ℕ) + 1 then a k else 0) +
          a j.succ +
          (∑ k : Fin (m + 3), if (j : ℕ) + 1 < (k : ℕ) then a k else 0) := by
      intro a
      have hterm : ∀ k : Fin (m + 3),
          a k = ((if (k : ℕ) < (j : ℕ) + 1 then a k else 0) +
            (if k = j.succ then a k else 0)) +
            (if (j : ℕ) + 1 < (k : ℕ) then a k else 0) := fun k => by
        rcases lt_trichotomy (k : ℕ) ((j : ℕ) + 1) with h | h | h
        · have hne : k ≠ j.succ := fun e => by rw [e] at h; simp at h
          have hng : ¬ ((j : ℕ) + 1 < (k : ℕ)) := by omega
          simp [h, hne, hng]
        · have heq : k = j.succ := Fin.ext h
          simp [heq]
        · have hne : k ≠ j.succ := fun e => by rw [e] at h; simp at h
          have hnl : ¬ ((k : ℕ) < (j : ℕ) + 1) := by omega
          simp [h, hne, hnl]
      conv_lhs => rw [Finset.sum_congr rfl fun k _ => hterm k]
      simp [Finset.sum_add_distrib]
    rw [hsplit]
    have hmid : (if (r : ℕ) < (j.succ : ℕ) then
        simplexFace (m + 1) j.succ t j.succ else 0) = 0 := by
      rw [simplexFace_self, ite_self]
    rw [hmid, add_zero]
    have hlow : (∑ k : Fin (m + 3), if (k : ℕ) < (j : ℕ) + 1 then
        (if (r : ℕ) < (k : ℕ) then simplexFace (m + 1) j.succ t k else 0) else 0) =
        ∑ l : Fin (m + 2), if (l : ℕ) < (j : ℕ) + 1 then
          (if (r : ℕ) < (l : ℕ) then t l else 0) else 0 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (m + 2 < (j : ℕ) + 1) := by omega
      simp only [Fin.val_last, hlast, ↓reduceIte, add_zero, Fin.val_castSucc]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h1 h2
      · exact simplexFace_val_of_lt j.succ t l.castSucc
          (by change (l : ℕ) < (j : ℕ) + 1; exact h1)
      · rfl
      · rfl
    have hhigh : (∑ k : Fin (m + 3), if (j : ℕ) + 1 < (k : ℕ) then
        (if (r : ℕ) < (k : ℕ) then simplexFace (m + 1) j.succ t k else 0) else 0) =
        ∑ l : Fin (m + 2), if (j : ℕ) + 1 ≤ (l : ℕ) then
          (if (r : ℕ) < (l : ℕ) then t l else 0) else 0 := by
      rw [Fin.sum_univ_succ]
      have h0 : ¬ ((j : ℕ) + 1 < 0) := by omega
      simp only [Fin.val_zero, h0, ↓reduceIte, zero_add, Fin.val_succ]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hjl : (j : ℕ) + 1 ≤ (l : ℕ)
      · have h1 : (j : ℕ) + 1 < (l : ℕ) + 1 := by omega
        have h2 : (r : ℕ) < (l : ℕ) + 1 := by omega
        have h3 : (r : ℕ) < (l : ℕ) := by omega
        rw [if_pos h1, if_pos h2, if_pos hjl, if_pos h3,
          simplexFace_val_of_gt j.succ t l.succ (by change (j : ℕ) + 1 < (l : ℕ) + 1; exact h1)]
        rfl
      · have h1 : ¬ ((j : ℕ) + 1 < (l : ℕ) + 1) := by omega
        simp [hjl, h1]
    rw [hlow, hhigh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : (l : ℕ) < (j : ℕ) + 1
    · have h' : ¬ ((j : ℕ) + 1 ≤ (l : ℕ)) := by omega
      simp [h, h']
    · have h' : (j : ℕ) + 1 ≤ (l : ℕ) := by omega
      simp [h, h']
  · change (if (i : ℕ) ≤ (r : ℕ) then simplexFace (m + 1) j.succ t i.castSucc else 0) +
        (if (r : ℕ) ≤ (i : ℕ) then simplexFace (m + 1) j.succ t i.succ else 0) =
      simplexFace m j (prismSpace m r t) i
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
    · rw [simplexFace_val_of_lt _ _ _ hij]
      change _ = (if (i : ℕ) ≤ (r : ℕ) then t ⟨i.1, by omega⟩ else 0) +
        (if (r : ℕ) ≤ (i : ℕ) then t ⟨i.1 + 1, by omega⟩ else 0)
      congr 1
      · split_ifs with h1
        · rw [simplexFace_val_of_lt _ _ _ (by simp; omega)]; rfl
        · rfl
      · split_ifs with h1
        · rw [simplexFace_val_of_lt _ _ _ (by simp; omega)]; rfl
        · rfl
    · rw [simplexFace_val_of_eq _ _ _ hij]
      have a1 : ¬ ((i : ℕ) ≤ (r : ℕ)) := by omega
      have a2 : (r : ℕ) ≤ (i : ℕ) := by omega
      rw [if_neg a1, if_pos a2, zero_add, simplexFace_val_of_eq _ _ _ (by simp; omega)]
    · rw [simplexFace_val_of_gt _ _ _ hij]
      change _ = (if i.1 - 1 ≤ (r : ℕ) then t ⟨i.1 - 1, by omega⟩ else 0) +
        (if (r : ℕ) ≤ i.1 - 1 then t ⟨i.1 - 1 + 1, by omega⟩ else 0)
      have a1 : ¬ ((i : ℕ) ≤ (r : ℕ)) := by omega
      have a2 : (r : ℕ) ≤ (i : ℕ) := by omega
      have a3 : ¬ (i.1 - 1 ≤ (r : ℕ)) := by omega
      have a4 : (r : ℕ) ≤ i.1 - 1 := by omega
      rw [if_neg a1, if_pos a2, if_neg a3, if_pos a4, zero_add, zero_add,
        simplexFace_val_of_gt _ _ _ (by simp; omega)]
      congr 1; exact Fin.ext (by simp; omega)

/-- The `r`-th lifted prism `(n + 1)`-simplex associated to `H`, `η₀`, and `s`. -/
def liftedPrismSimplex {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    {n : ℕ} (r : Fin (n + 1)) (s : LiftedSimplex K k₀ n) :
    LiftedSimplex Z z₀ (n + 1) where
  simplex :=
    ⟨fun t => H ((prismMap n r t).1, s.simplex (prismMap n r t).2),
      H.continuous.comp
        (((continuous_fst.comp (prismMap n r).continuous)).prodMk
          (s.simplex.continuous.comp (continuous_snd.comp (prismMap n r).continuous)))⟩
  lift :=
    ((Path.Homotopic.Quotient.mk η₀).trans (s.lift.map F₀)).cast rfl
      (by
        change H ((prismMap n r (stdSimplex.vertex (S := ℝ) 0)).1,
            s.simplex (prismMap n r (stdSimplex.vertex (S := ℝ) 0)).2) =
          F₀ (s.simplex (stdSimplex.vertex (S := ℝ) 0))
        rw [prismMap_vertex_zero]
        exact H.apply_zero _)

lemma liftedSimplex_ext_heq {Z : Type u} [TopologicalSpace Z] {z₀ : Z} {n : ℕ}
    {s₁ s₂ : LiftedSimplex Z z₀ n} (hσ : s₁.simplex = s₂.simplex)
    (hα : HEq s₁.lift s₂.lift) : s₁ = s₂ := by
  cases s₁ with | mk σ₁ α₁ =>
  cases s₂ with | mk σ₂ α₂ =>
  dsimp only at hσ hα
  cases hσ
  exact congrArg (LiftedSimplex.mk σ₁) (eq_of_heq hα)

lemma pathQuot_trans_heq {Z : Type u} [TopologicalSpace Z] {a b b' c c' : Z}
    {p₁ : Path.Homotopic.Quotient a b} {p₂ : Path.Homotopic.Quotient a b'}
    {q₁ : Path.Homotopic.Quotient b c} {q₂ : Path.Homotopic.Quotient b' c'}
    (hb : b = b') (hc : c = c') (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) :
    HEq (p₁.trans q₁) (p₂.trans q₂) := by
  cases hb; cases hc; cases eq_of_heq hp; cases eq_of_heq hq; exact HEq.rfl

/-- Unbased simplicial prism operator `𝒫_n : C_n(K, M₁) →+ C_{n+1}(Z, M₂)`. -/
def prismOp {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    (ψ : M₁ →+ M₂) (hψ : IsEquivCoeff F₀ η₀ ψ) (n : ℕ) :
    LocalChain K k₀ M₁ n →+ LocalChain Z z₀ M₂ (n + 1) :=
  QuotientAddGroup.lift (localDeckRel K k₀ M₁ n)
    (Finsupp.liftAddHom fun s =>
      ∑ r : Fin (n + 1), (-1 : ℤ) ^ (r : ℕ) •
        ((QuotientAddGroup.mk' (localDeckRel Z z₀ M₂ (n + 1))).comp
          ((Finsupp.singleAddHom (liftedPrismSimplex H η₀ r s)).comp ψ)))
    (by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨s, γ, m, rfl⟩
      change (Finsupp.liftAddHom _) (Finsupp.single _ m - Finsupp.single s _) = 0
      rw [map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply, ← Finset.sum_sub_distrib]
      simp only [AddMonoidHom.zsmul_apply, AddMonoidHom.comp_apply,
        Finsupp.singleAddHom_apply, ← gactHom_apply, hψ γ m]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [← zsmul_sub]
      suffices (QuotientAddGroup.mk' (localDeckRel Z z₀ M₂ (n + 1)))
          (Finsupp.single (liftedPrismSimplex H η₀ r ⟨s.simplex, γ.toPath.trans s.lift⟩) (ψ m)) =
        (QuotientAddGroup.mk' (localDeckRel Z z₀ M₂ (n + 1)))
          (Finsupp.single (liftedPrismSimplex H η₀ r s)
            (gactHom (pathConjHom F₀ η₀ γ) (ψ m))) by
        rw [this, sub_self, smul_zero]
      have hpr : liftedPrismSimplex H η₀ r ⟨s.simplex, γ.toPath.trans s.lift⟩ =
          ⟨(liftedPrismSimplex H η₀ r s).simplex,
            (pathConjHom F₀ η₀ γ).toPath.trans (liftedPrismSimplex H η₀ r s).lift⟩ := by
        refine liftedSimplex_ext_heq rfl (heq_of_eq ?_)
        simp only [liftedPrismSimplex, ← pathQuot_trans_cast_right]
        congr 1
        simp only [pathConjHom, MonoidHom.coe_mk, OneHom.coe_mk, FundamentalGroup.toPath,
          FundamentalGroup.fromPath, FundamentalGroup.toArrow, FundamentalGroup.fromArrow,
          pathQuot_map_trans, Path.Homotopic.Quotient.trans_assoc]
        congr 3
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk η₀).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      rw [hpr, deck_eq (liftedPrismSimplex H η₀ r s)])

lemma prismOp_mk_single {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    (ψ : M₁ →+ M₂) (hψ : IsEquivCoeff F₀ η₀ ψ) (n : ℕ)
    (s : LiftedSimplex K k₀ n) (m : M₁) :
    prismOp H η₀ ψ hψ n
      ((QuotientAddGroup.mk' (localDeckRel K k₀ M₁ n)) (Finsupp.single s m)) =
    ∑ r : Fin (n + 1), (-1 : ℤ) ^ (r : ℕ) •
      (QuotientAddGroup.mk' (localDeckRel Z z₀ M₂ (n + 1)))
        (Finsupp.single (liftedPrismSimplex H η₀ r s) (ψ m)) := by
  change Finsupp.liftAddHom _ (Finsupp.single s m) = _
  rw [Finsupp.liftAddHom_apply_single, AddMonoidHom.finsetSum_apply]
  rfl

lemma pathConjHom_homotopy {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    (γ : FundamentalGroup K k₀) :
    pathConjHom F₁ (η₀.trans (H.evalAt k₀)) γ = pathConjHom F₀ η₀ γ := by
  refine Path.Homotopic.Quotient.ind (motive := fun q =>
      FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (η₀.trans (H.evalAt k₀))).trans
        ((q.map F₁).trans (Path.Homotopic.Quotient.mk (η₀.trans (H.evalAt k₀))).symm)) =
      FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk η₀).trans
        ((q.map F₀).trans (Path.Homotopic.Quotient.mk η₀).symm))) (fun p => ?_) γ.toPath
  have hsq : (Path.Homotopic.Quotient.mk (H.evalAt k₀)).trans
      (Path.Homotopic.Quotient.mk (p.map F₁.continuous)) =
    (Path.Homotopic.Quotient.mk (p.map F₀.continuous)).trans
      (Path.Homotopic.Quotient.mk (H.evalAt k₀)) :=
    Quotient.sound (Path.Homotopic.map_trans_evalAt H p).symm
  simp only [Path.Homotopic.Quotient.mk_trans, pathQuot_symm_trans,
    ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (H.evalAt k₀)), hsq,
    Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (H.evalAt k₀)),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

lemma liftedPrism_top_eq {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    {n : ℕ} (s : LiftedSimplex K k₀ n) :
    liftedFaceZero (liftedPrismSimplex H η₀ 0 s) =
      liftedSimplexTwist F₁ (η₀.trans (H.evalAt k₀)) s := by
  refine liftedSimplex_ext_heq ?_ ?_
  · refine ContinuousMap.ext fun t => ?_
    dsimp only [liftedFaceZero, liftedPrismSimplex, liftedSimplexTwist, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
    rw [prismMap_top]
    exact H.apply_one _
  · cases s with | mk σ α =>
    induction α using Path.Homotopic.Quotient.ind with | mk p =>
    dsimp only [liftedFaceZero, liftedPrismSimplex, liftedSimplexTwist]
    refine (Path.Homotopic.Quotient.cast_heq _ _).trans ?_
    have he : HEq
        (Path.Homotopic.Quotient.mk ((simplexEdge01 n).map
          (liftedPrismSimplex H η₀ 0 ⟨σ, Path.Homotopic.Quotient.mk p⟩).simplex.continuous))
        (Path.Homotopic.Quotient.mk (H.evalAt (σ (stdSimplex.vertex (S := ℝ) 0)))) :=
      Path.Homotopic.hpath_hext fun u => by
        change H ((prismMap n 0 (simplexEdge01 n u)).1,
          σ (prismMap n 0 (simplexEdge01 n u)).2) = H (u, σ (stdSimplex.vertex (S := ℝ) 0))
        rw [prismMap_top_edge]
    have h1 : HEq
        ((((Path.Homotopic.Quotient.mk η₀).trans
          ((Path.Homotopic.Quotient.mk p).map F₀)).cast rfl
            (by
              dsimp only [liftedPrismSimplex, ContinuousMap.coe_mk]
              rw [prismMap_vertex_zero]; exact H.apply_zero _)).trans
          (Path.Homotopic.Quotient.mk ((simplexEdge01 n).map
            (liftedPrismSimplex H η₀ 0 ⟨σ, Path.Homotopic.Quotient.mk p⟩).simplex.continuous)))
        (((Path.Homotopic.Quotient.mk η₀).trans
          (Path.Homotopic.Quotient.mk (p.map F₀.continuous))).trans
          (Path.Homotopic.Quotient.mk (H.evalAt (σ (stdSimplex.vertex (S := ℝ) 0))))) :=
      pathQuot_trans_heq
        (by dsimp only [liftedPrismSimplex, ContinuousMap.coe_mk]
            rw [prismMap_vertex_zero]; exact H.apply_zero _)
        (by dsimp only [liftedPrismSimplex, ContinuousMap.coe_mk]
            have h1e := (simplexEdge01 n).target
            rw [← h1e, prismMap_top_edge]; exact H.apply_one _)
        (Path.Homotopic.Quotient.cast_heq _ _) he
    refine h1.trans (heq_of_eq ?_)
    have hsq : (Path.Homotopic.Quotient.mk (p.map F₀.continuous)).trans
        (Path.Homotopic.Quotient.mk (H.evalAt (σ (stdSimplex.vertex (S := ℝ) 0)))) =
        (Path.Homotopic.Quotient.mk (H.evalAt k₀)).trans
          (Path.Homotopic.Quotient.mk (p.map F₁.continuous)) :=
      Quotient.sound (Path.Homotopic.map_trans_evalAt H p)
    rw [Path.Homotopic.Quotient.trans_assoc, hsq,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_map]

lemma liftedPrism_bot_eq {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    {n : ℕ} (s : LiftedSimplex K k₀ n) :
    liftedFaceSucc (liftedPrismSimplex H η₀ (Fin.last n) s) (Fin.last n) =
      liftedSimplexTwist F₀ η₀ s := by
  refine liftedSimplex_ext_heq ?_ ?_
  · refine ContinuousMap.ext fun t => ?_
    dsimp only [liftedFaceSucc, liftedPrismSimplex, liftedSimplexTwist, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
    rw [show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext (by simp), prismMap_bot]
    exact H.apply_zero _
  · dsimp only [liftedFaceSucc, liftedPrismSimplex, liftedSimplexTwist]
    exact (Path.Homotopic.Quotient.cast_heq _ _).trans (Path.Homotopic.Quotient.cast_heq _ _)

lemma liftedPrism_diag_eq {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    {n : ℕ} (r : Fin n) (s : LiftedSimplex K k₀ n) :
    liftedFaceSucc (liftedPrismSimplex H η₀ r.castSucc s) r.castSucc =
      liftedFaceSucc (liftedPrismSimplex H η₀ r.succ s) r.castSucc := by
  refine liftedSimplex_ext_heq ?_ ?_
  · refine ContinuousMap.ext fun t => ?_
    dsimp only [liftedFaceSucc, liftedPrismSimplex, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    have hdiag := prismMap_diag r t
    have hfn : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
    rw [← hfn] at hdiag
    rw [hdiag]
  · dsimp only [liftedFaceSucc, liftedPrismSimplex]
    exact (Path.Homotopic.Quotient.cast_heq _ _).trans
      ((Path.Homotopic.Quotient.cast_heq _ _).trans
        ((Path.Homotopic.Quotient.cast_heq _ _).symm.trans
          (Path.Homotopic.Quotient.cast_heq _ _).symm))

lemma liftedPrism_zero_lt_eq {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    {m : ℕ} (r : Fin (m + 1)) (s : LiftedSimplex K k₀ (m + 1)) :
    liftedFaceZero (liftedPrismSimplex H η₀ r.succ s) =
      liftedPrismSimplex H η₀ r (liftedFaceZero s) := by
  refine liftedSimplex_ext_heq ?_ ?_
  · refine ContinuousMap.ext fun t => ?_
    dsimp only [liftedFaceZero, liftedPrismSimplex, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    have hf0 := prismMap_face_lt (0 : Fin (m + 2)) r (Nat.zero_le _) t
    change prismMap (m + 1) r.succ (simplexFace (m + 1) 0 t) = _ at hf0
    rw [hf0]
  · cases s with | mk σ α =>
    induction α using Path.Homotopic.Quotient.ind with | mk p =>
    dsimp only [liftedFaceZero, liftedPrismSimplex]
    refine (Path.Homotopic.Quotient.cast_heq _ _).trans
      (HEq.trans ?_ (Path.Homotopic.Quotient.cast_heq _ _).symm)
    rw [Path.Homotopic.Quotient.map_cast, ← pathQuot_trans_cast_right]
    refine HEq.trans ?_ (Path.Homotopic.Quotient.cast_heq _ _).symm
    rw [pathQuot_map_trans, ← Path.Homotopic.Quotient.trans_assoc]
    refine pathQuot_trans_heq
      (by dsimp only [liftedPrismSimplex, ContinuousMap.coe_mk]
          rw [prismMap_vertex_zero]; exact H.apply_zero _)
      (by dsimp only [liftedPrismSimplex, ContinuousMap.coe_mk]
          rw [← (simplexEdge01 (m + 1)).target, prismMap_succ_edge, (simplexEdge01 m).target]
          exact H.apply_zero _)
      (Path.Homotopic.Quotient.cast_heq _ _) ?_
    exact Path.Homotopic.hpath_hext fun u => by
      change H ((prismMap (m + 1) r.succ (simplexEdge01 (m + 1) u)).1,
        σ (prismMap (m + 1) r.succ (simplexEdge01 (m + 1) u)).2) = F₀ (σ (simplexEdge01 m u))
      rw [prismMap_succ_edge]
      exact H.apply_zero _

lemma liftedPrism_succ_lt_eq {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    {m : ℕ} (j : Fin (m + 1)) (r : Fin (m + 1)) (hjr : (j : ℕ) + 1 ≤ (r : ℕ))
    (s : LiftedSimplex K k₀ (m + 1)) :
    liftedFaceSucc (liftedPrismSimplex H η₀ r.succ s) j.castSucc =
      liftedPrismSimplex H η₀ r (liftedFaceSucc s j) := by
  refine liftedSimplex_ext_heq ?_ ?_
  · refine ContinuousMap.ext fun t => ?_
    dsimp only [liftedFaceSucc, liftedPrismSimplex, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl,
      prismMap_face_lt j.succ r hjr]
  · dsimp only [liftedFaceSucc, liftedPrismSimplex]
    rw [Path.Homotopic.Quotient.map_cast, ← pathQuot_trans_cast_right]
    exact (Path.Homotopic.Quotient.cast_heq _ _).trans
      ((Path.Homotopic.Quotient.cast_heq _ _).trans
        ((Path.Homotopic.Quotient.cast_heq _ _).symm.trans
          (Path.Homotopic.Quotient.cast_heq _ _).symm))

lemma liftedPrism_succ_gt_eq {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    {m : ℕ} (j : Fin (m + 1)) (r : Fin (m + 1)) (hrj : (r : ℕ) < (j : ℕ) + 1)
    (s : LiftedSimplex K k₀ (m + 1)) :
    liftedFaceSucc (liftedPrismSimplex H η₀ r.castSucc s) j.succ =
      liftedPrismSimplex H η₀ r (liftedFaceSucc s j) := by
  refine liftedSimplex_ext_heq ?_ ?_
  · refine ContinuousMap.ext fun t => ?_
    dsimp only [liftedFaceSucc, liftedPrismSimplex, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [prismMap_face_gt j.succ r hrj]
  · dsimp only [liftedFaceSucc, liftedPrismSimplex]
    rw [Path.Homotopic.Quotient.map_cast, ← pathQuot_trans_cast_right]
    exact (Path.Homotopic.Quotient.cast_heq _ _).trans
      ((Path.Homotopic.Quotient.cast_heq _ _).trans
        ((Path.Homotopic.Quotient.cast_heq _ _).symm.trans
          (Path.Homotopic.Quotient.cast_heq _ _).symm))

/-- Algebraic telescoping of the diagonal and top/bottom terms of `∂(𝒫_n(s))`. -/
lemma diag_telescope {A : Type*} [AddCommGroup A] (n : ℕ)
    (f : Fin (n + 1) → Fin (n + 1) → A)
    (hdiag : ∀ r : Fin n, f r.castSucc r.castSucc = f r.succ r.castSucc) :
    (∑ r : Fin (n + 1), ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ) + 1) • f r j) =
      - f (Fin.last n) (Fin.last n) +
      (∑ r : Fin (n + 1), ∑ j : Fin (n + 1),
        if (j : ℕ) + 2 ≤ (r : ℕ) then (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ) + 1) • f r j else 0) +
      (∑ r : Fin (n + 1), ∑ j : Fin (n + 1),
        if (r : ℕ) < (j : ℕ) then (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ) + 1) • f r j else 0) := by
  let g : Fin (n + 1) → Fin (n + 1) → A :=
    fun r j => (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ) + 1) • f r j
  have hsplit : ∀ r j : Fin (n + 1),
      g r j =
        (((if (j : ℕ) = (r : ℕ) then g r j else 0) +
          (if (j : ℕ) + 1 = (r : ℕ) then g r j else 0)) +
          (if (j : ℕ) + 2 ≤ (r : ℕ) then g r j else 0)) +
          (if (r : ℕ) < (j : ℕ) then g r j else 0) := by
    intro r j
    by_cases h1 : (j : ℕ) = (r : ℕ)
    · rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        add_zero, add_zero, add_zero]
    · by_cases h2 : (j : ℕ) + 1 = (r : ℕ)
      · have b2 : ¬ ((j : ℕ) + 2 ≤ (r : ℕ)) := by omega
        have b3 : ¬ ((r : ℕ) < (j : ℕ)) := by omega
        simp [h1, h2, b2, b3]
      · by_cases h3 : (j : ℕ) + 2 ≤ (r : ℕ)
        · have b3 : ¬ ((r : ℕ) < (j : ℕ)) := by omega
          simp [h1, h2, h3, b3]
        · have b3 : (r : ℕ) < (j : ℕ) := by omega
          simp [h1, h2, h3, b3]
  have hd0 : (∑ r : Fin (n + 1), ∑ j : Fin (n + 1),
      if (j : ℕ) = (r : ℕ) then g r j else 0) =
      (∑ k : Fin n, g k.castSucc k.castSucc) + g (Fin.last n) (Fin.last n) := by
    have hrow : ∀ r : Fin (n + 1),
        (∑ j : Fin (n + 1), if (j : ℕ) = (r : ℕ) then g r j else 0) = g r r := by
      intro r
      rw [Finset.sum_eq_single r]
      · exact if_pos rfl
      · intro j _ hne; exact if_neg fun h => hne (Fin.ext h)
      · intro h; exact absurd (Finset.mem_univ r) h
    simp_rw [hrow]
    exact Fin.sum_univ_castSucc fun r => g r r
  have hd1 : (∑ r : Fin (n + 1), ∑ j : Fin (n + 1),
      if (j : ℕ) + 1 = (r : ℕ) then g r j else 0) =
      ∑ k : Fin n, g k.succ k.castSucc := by
    rw [Fin.sum_univ_succ, Fin.val_zero,
      Finset.sum_eq_zero (fun j _ => if_neg (Nat.succ_ne_zero _)), zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k.castSucc]
    · simp
    · intro j _ hne
      exact if_neg fun h => hne (Fin.ext (by simp at h ⊢; omega))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcancel : (∑ k : Fin n, g k.castSucc k.castSucc) +
      (∑ k : Fin n, g k.succ k.castSucc) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [g, Fin.val_castSucc, Fin.val_succ, hdiag k]
    have hpow : (-1 : ℤ) ^ ((k : ℕ) + 1 + (k : ℕ) + 1) =
        - ((-1 : ℤ) ^ ((k : ℕ) + (k : ℕ) + 1)) := by
      rw [show (k : ℕ) + 1 + (k : ℕ) + 1 = ((k : ℕ) + (k : ℕ) + 1) + 1 by omega,
        pow_succ, mul_neg_one]
    rw [hpow, neg_smul, add_neg_cancel]
  have hlast : g (Fin.last n) (Fin.last n) = - f (Fin.last n) (Fin.last n) := by
    simp only [g, Fin.val_last]
    have hodd : (-1 : ℤ) ^ (n + n + 1) = -1 := by
      exact Odd.neg_one_pow ⟨n, by omega⟩
    rw [hodd, neg_one_smul]
  change (∑ r : Fin (n + 1), ∑ j : Fin (n + 1), g r j) = _
  have hlhs : (∑ r : Fin (n + 1), ∑ j : Fin (n + 1), g r j) =
      (((∑ r : Fin (n + 1), ∑ j : Fin (n + 1), if (j : ℕ) = (r : ℕ) then g r j else 0) +
        (∑ r : Fin (n + 1), ∑ j : Fin (n + 1), if (j : ℕ) + 1 = (r : ℕ) then g r j else 0)) +
        (∑ r : Fin (n + 1), ∑ j : Fin (n + 1), if (j : ℕ) + 2 ≤ (r : ℕ) then g r j else 0)) +
        (∑ r : Fin (n + 1), ∑ j : Fin (n + 1), if (r : ℕ) < (j : ℕ) then g r j else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => hsplit r j
  rw [hlhs, hd0, hd1, hlast]
  rw [add_right_comm (∑ k : Fin n, g k.castSucc k.castSucc), hcancel, zero_add]

lemma prism_cycle_diff_mem_boundaries {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z} (η₀ : Path z₀ (F₀ k₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    (ψ : M₁ →+ M₂) (hψ : IsEquivCoeff F₀ η₀ ψ) (n : ℕ) :
    have hψ₁ : IsEquivCoeff F₁ (η₀.trans (H.evalAt k₀)) ψ := fun γ m => by
      rw [hψ γ m, pathConjHom_homotopy]
    ∀ c ∈ localCycles K k₀ M₁ n,
      genChainMap F₁ (η₀.trans (H.evalAt k₀)) ψ hψ₁ n c -
        genChainMap F₀ η₀ ψ hψ n c ∈ localBoundaries Z z₀ M₂ n := by
  intro hψ₁
  cases n with
  | zero =>
      intro c _
      refine ⟨prismOp H η₀ ψ hψ 0 c, ?_⟩
      induction c using QuotientAddGroup.induction_on with | H x =>
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
          change localBoundary Z z₀ M₂ 0
              (prismOp H η₀ ψ hψ 0 ((QuotientAddGroup.mk' _) (a + b))) =
            genChainMap F₁ _ ψ hψ₁ 0 ((QuotientAddGroup.mk' _) (a + b)) -
              genChainMap F₀ η₀ ψ hψ 0 ((QuotientAddGroup.mk' _) (a + b))
          simp only [map_add]
          exact (congrArg₂ (· + ·) (ha trivial) (hb trivial)).trans (add_sub_add_comm _ _ _ _).symm
      | single s m =>
          change localBoundary Z z₀ M₂ 0
              (prismOp H η₀ ψ hψ 0 ((QuotientAddGroup.mk' _) (Finsupp.single s m))) =
            genChainMap F₁ _ ψ hψ₁ 0 ((QuotientAddGroup.mk' _) (Finsupp.single s m)) -
              genChainMap F₀ η₀ ψ hψ 0 ((QuotientAddGroup.mk' _) (Finsupp.single s m))
          rw [prismOp_mk_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
            localBoundary_mk_single, Fin.sum_univ_one, Fin.val_zero, Nat.succ_eq_add_one,
            zero_add, pow_one, neg_one_smul, genChainMap_mk_single, genChainMap_mk_single]
          have ht := liftedPrism_top_eq H η₀ s
          have hb : liftedFaceSucc (liftedPrismSimplex H η₀ 0 s) 0 =
              liftedSimplexTwist F₀ η₀ s := liftedPrism_bot_eq H η₀ s
          rw [ht, hb, sub_eq_add_neg]
  | succ m =>
      have hrel : ∀ c : LocalChain K k₀ M₁ (m + 1),
          localBoundary Z z₀ M₂ (m + 1) (prismOp H η₀ ψ hψ (m + 1) c) +
            prismOp H η₀ ψ hψ m (localBoundary K k₀ M₁ m c) =
          genChainMap F₁ (η₀.trans (H.evalAt k₀)) ψ hψ₁ (m + 1) c -
            genChainMap F₀ η₀ ψ hψ (m + 1) c := by
        intro c
        induction c using QuotientAddGroup.induction_on with | H x =>
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb =>
            change localBoundary Z z₀ M₂ (m + 1)
                (prismOp H η₀ ψ hψ (m + 1) ((QuotientAddGroup.mk' _) (a + b))) +
              prismOp H η₀ ψ hψ m
                (localBoundary K k₀ M₁ m ((QuotientAddGroup.mk' _) (a + b))) =
              genChainMap F₁ _ ψ hψ₁ (m + 1) ((QuotientAddGroup.mk' _) (a + b)) -
                genChainMap F₀ η₀ ψ hψ (m + 1) ((QuotientAddGroup.mk' _) (a + b))
            simp only [map_add]
            have hab := congrArg₂ (· + ·) ha hb
            rw [add_add_add_comm] at hab
            exact hab.trans (sub_add_sub_comm _ _ _ _)
        | single s x₀ =>
            let mkZ := QuotientAddGroup.mk' (localDeckRel Z z₀ M₂ (m + 1))
            change localBoundary Z z₀ M₂ (m + 1)
                (prismOp H η₀ ψ hψ (m + 1) ((QuotientAddGroup.mk' _) (Finsupp.single s x₀))) +
              prismOp H η₀ ψ hψ m
                (localBoundary K k₀ M₁ m ((QuotientAddGroup.mk' _) (Finsupp.single s x₀))) =
              genChainMap F₁ _ ψ hψ₁ (m + 1) ((QuotientAddGroup.mk' _) (Finsupp.single s x₀)) -
                genChainMap F₀ η₀ ψ hψ (m + 1) ((QuotientAddGroup.mk' _) (Finsupp.single s x₀))
            rw [prismOp_mk_single, map_sum, localBoundary_mk_single, map_add, map_sum,
              genChainMap_mk_single, genChainMap_mk_single]
            have hL1 : (∑ r : Fin (m + 2), localBoundary Z z₀ M₂ (m + 1)
                ((-1 : ℤ) ^ (r : ℕ) •
                  (QuotientAddGroup.mk' (localDeckRel Z z₀ M₂ (m + 2)))
                    (Finsupp.single (liftedPrismSimplex H η₀ r s) (ψ x₀)))) =
                (∑ r : Fin (m + 2), (-1 : ℤ) ^ (r : ℕ) •
                  mkZ (Finsupp.single (liftedFaceZero (liftedPrismSimplex H η₀ r s)) (ψ x₀))) +
                ∑ r : Fin (m + 2), ∑ j : Fin (m + 2),
                  (-1 : ℤ) ^ ((r : ℕ) + ((j : ℕ) + 1)) •
                    mkZ (Finsupp.single
                      (liftedFaceSucc (liftedPrismSimplex H η₀ r s) j) (ψ x₀)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [map_zsmul, localBoundary_mk_single, zsmul_add, Finset.smul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [smul_smul, ← pow_add]
            have hL2 : (∑ j : Fin (m + 1), prismOp H η₀ ψ hψ m
                ((-1 : ℤ) ^ (j : ℕ).succ •
                  (QuotientAddGroup.mk' (localDeckRel K k₀ M₁ m))
                    (Finsupp.single (liftedFaceSucc s j) x₀))) =
                ∑ j : Fin (m + 1), ∑ r : Fin (m + 1),
                  (-1 : ℤ) ^ ((j : ℕ) + 1 + (r : ℕ)) •
                    mkZ (Finsupp.single
                      (liftedPrismSimplex H η₀ r (liftedFaceSucc s j)) (ψ x₀)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_zsmul, prismOp_mk_single, Finset.smul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [smul_smul, ← pow_add]
            rw [hL1, prismOp_mk_single, hL2]
            let f : Fin (m + 2) → Fin (m + 2) → LocalChain Z z₀ M₂ (m + 1) := fun r j =>
              mkZ (Finsupp.single (liftedFaceSucc (liftedPrismSimplex H η₀ r s) j) (ψ x₀))
            have hdiag : ∀ r : Fin (m + 1), f r.castSucc r.castSucc = f r.succ r.castSucc :=
              fun r => by simp only [f, liftedPrism_diag_eq]
            have htel' : (∑ r : Fin (m + 2), ∑ j : Fin (m + 2),
                (-1 : ℤ) ^ ((r : ℕ) + ((j : ℕ) + 1)) •
                  mkZ (Finsupp.single (liftedFaceSucc (liftedPrismSimplex H η₀ r s) j) (ψ x₀))) =
                - f (Fin.last (m + 1)) (Fin.last (m + 1)) +
                (∑ r : Fin (m + 2), ∑ j : Fin (m + 2),
                  if (j : ℕ) + 2 ≤ (r : ℕ) then
                    (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ) + 1) • f r j else 0) +
                (∑ r : Fin (m + 2), ∑ j : Fin (m + 2),
                  if (r : ℕ) < (j : ℕ) then
                    (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ) + 1) • f r j else 0) := by
              refine (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_).trans
                (diag_telescope (m + 1) f hdiag)
              rw [← add_assoc]
            rw [htel']
            have hz0 : (∑ r : Fin (m + 2), (-1 : ℤ) ^ (r : ℕ) •
                mkZ (Finsupp.single (liftedFaceZero (liftedPrismSimplex H η₀ r s)) (ψ x₀))) =
              mkZ (Finsupp.single (liftedSimplexTwist F₁ (η₀.trans (H.evalAt k₀)) s) (ψ x₀)) -
              ∑ r : Fin (m + 1), (-1 : ℤ) ^ (r : ℕ) •
                mkZ (Finsupp.single (liftedPrismSimplex H η₀ r (liftedFaceZero s)) (ψ x₀)) := by
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, pow_zero, one_smul, liftedPrism_top_eq,
                Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
                liftedPrism_zero_lt_eq, sub_eq_add_neg]
            have hbot : f (Fin.last (m + 1)) (Fin.last (m + 1)) =
                mkZ (Finsupp.single (liftedSimplexTwist F₀ η₀ s) (ψ x₀)) := by
              simp only [f, liftedPrism_bot_eq]
            have hlow : (∑ r : Fin (m + 2), ∑ j : Fin (m + 2),
                if (j : ℕ) + 2 ≤ (r : ℕ) then
                  (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ) + 1) • f r j else 0) =
              - ∑ j : Fin (m + 1), ∑ r : Fin (m + 1),
                if (j : ℕ) + 1 ≤ (r : ℕ) then
                  (-1 : ℤ) ^ ((j : ℕ) + 1 + (r : ℕ)) •
                    mkZ (Finsupp.single
                      (liftedPrismSimplex H η₀ r (liftedFaceSucc s j)) (ψ x₀))
                else 0 := by
              rw [Fin.sum_univ_succ, Fin.val_zero,
                Finset.sum_eq_zero (fun j _ => if_neg (by omega)), zero_add]
              have hcols : ∀ r : Fin (m + 1),
                  (∑ j : Fin (m + 2), if (j : ℕ) + 2 ≤ (r.succ : ℕ) then
                    (-1 : ℤ) ^ ((r.succ : ℕ) + (j : ℕ) + 1) • f r.succ j else 0) =
                  ∑ j : Fin (m + 1), if (j : ℕ) + 1 ≤ (r : ℕ) then
                    - ((-1 : ℤ) ^ ((j : ℕ) + 1 + (r : ℕ)) •
                      mkZ (Finsupp.single
                        (liftedPrismSimplex H η₀ r (liftedFaceSucc s j)) (ψ x₀)))
                  else 0 := by
                intro r
                rw [Fin.sum_univ_castSucc, Fin.val_last,
                  if_neg (by simp; omega : ¬ (m + 1 + 2 ≤ (r.succ : ℕ))), add_zero]
                simp only [Fin.val_castSucc, Fin.val_succ]
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hjr : (j : ℕ) + 1 ≤ (r : ℕ)
                · have hjr' : (j : ℕ) + 2 ≤ (r : ℕ) + 1 := by omega
                  rw [if_pos hjr', if_pos hjr]
                  simp only [f, liftedPrism_succ_lt_eq H η₀ j r hjr s]
                  have hp : (-1 : ℤ) ^ ((r : ℕ) + 1 + (j : ℕ) + 1) =
                      - ((-1 : ℤ) ^ ((j : ℕ) + 1 + (r : ℕ))) := by
                    rw [show (r : ℕ) + 1 + (j : ℕ) + 1 = ((j : ℕ) + 1 + (r : ℕ)) + 1 by omega,
                      pow_succ, mul_neg_one]
                  rw [hp, neg_smul]
                · have hjr' : ¬ ((j : ℕ) + 2 ≤ (r : ℕ) + 1) := by omega
                  rw [if_neg hjr', if_neg hjr]
              simp_rw [hcols]
              rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs <;> simp
            have hhigh : (∑ r : Fin (m + 2), ∑ j : Fin (m + 2),
                if (r : ℕ) < (j : ℕ) then
                  (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ) + 1) • f r j else 0) =
              - ∑ j : Fin (m + 1), ∑ r : Fin (m + 1),
                if (r : ℕ) < (j : ℕ) + 1 then
                  (-1 : ℤ) ^ ((j : ℕ) + 1 + (r : ℕ)) •
                    mkZ (Finsupp.single
                      (liftedPrismSimplex H η₀ r (liftedFaceSucc s j)) (ψ x₀))
                else 0 := by
              rw [Fin.sum_univ_castSucc]
              have hrl : (∑ j : Fin (m + 2), if m + 1 < (j : ℕ) then
                  (-1 : ℤ) ^ (m + 1 + (j : ℕ) + 1) • f (Fin.last (m + 1)) j else 0) = 0 :=
                Finset.sum_eq_zero fun j _ => if_neg (by omega)
              rw [Fin.val_last, hrl, add_zero]
              have hcols : ∀ r : Fin (m + 1),
                  (∑ j : Fin (m + 2), if (r.castSucc : ℕ) < (j : ℕ) then
                    (-1 : ℤ) ^ ((r.castSucc : ℕ) + (j : ℕ) + 1) • f r.castSucc j else 0) =
                  ∑ j : Fin (m + 1), if (r : ℕ) < (j : ℕ) + 1 then
                    - ((-1 : ℤ) ^ ((j : ℕ) + 1 + (r : ℕ)) •
                      mkZ (Finsupp.single
                        (liftedPrismSimplex H η₀ r (liftedFaceSucc s j)) (ψ x₀)))
                  else 0 := by
                intro r
                rw [Fin.sum_univ_succ, Fin.val_zero, Fin.val_castSucc,
                  if_neg (Nat.not_lt_zero _), zero_add]
                simp only [Fin.val_succ]
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hrj : (r : ℕ) < (j : ℕ) + 1
                · rw [if_pos hrj, if_pos hrj]
                  simp only [f, liftedPrism_succ_gt_eq H η₀ j r hrj s]
                  have hp : (-1 : ℤ) ^ ((r : ℕ) + ((j : ℕ) + 1) + 1) =
                      - ((-1 : ℤ) ^ ((j : ℕ) + 1 + (r : ℕ))) := by
                    rw [show (r : ℕ) + ((j : ℕ) + 1) + 1 =
                      ((j : ℕ) + 1 + (r : ℕ)) + 1 by omega, pow_succ, mul_neg_one]
                  rw [hp, neg_smul]
                · rw [if_neg hrj, if_neg hrj]
              simp_rw [hcols]
              rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs <;> simp
            have hcomb : (∑ j : Fin (m + 1), ∑ r : Fin (m + 1),
                (-1 : ℤ) ^ ((j : ℕ) + 1 + (r : ℕ)) •
                  mkZ (Finsupp.single
                    (liftedPrismSimplex H η₀ r (liftedFaceSucc s j)) (ψ x₀))) =
              (∑ j : Fin (m + 1), ∑ r : Fin (m + 1),
                if (j : ℕ) + 1 ≤ (r : ℕ) then
                  (-1 : ℤ) ^ ((j : ℕ) + 1 + (r : ℕ)) •
                    mkZ (Finsupp.single
                      (liftedPrismSimplex H η₀ r (liftedFaceSucc s j)) (ψ x₀))
                else 0) +
              (∑ j : Fin (m + 1), ∑ r : Fin (m + 1),
                if (r : ℕ) < (j : ℕ) + 1 then
                  (-1 : ℤ) ^ ((j : ℕ) + 1 + (r : ℕ)) •
                    mkZ (Finsupp.single
                      (liftedPrismSimplex H η₀ r (liftedFaceSucc s j)) (ψ x₀))
                else 0) := by
              simp_rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
              by_cases h : (j : ℕ) + 1 ≤ (r : ℕ)
              · have h' : ¬ ((r : ℕ) < (j : ℕ) + 1) := by omega
                simp [h, h']
              · have h' : (r : ℕ) < (j : ℕ) + 1 := by omega
                simp [h, h']
            rw [hz0, hbot, hlow, hhigh, hcomb]
            abel
      intro c hc
      refine ⟨prismOp H η₀ ψ hψ (m + 1) c, ?_⟩
      have h0 : localBoundary K k₀ M₁ m c = 0 := hc
      have hr := hrel c
      rw [h0, map_zero, add_zero] at hr
      exact hr

/-- Unbased homotopy invariance of homology with local coefficients. -/
lemma genHomologyMap_homotopy {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    {F₀ F₁ : C(K, Z)} (H : F₀.Homotopy F₁) {k₀ : K} {z₀ : Z}
    (η₀ : Path z₀ (F₀ k₀)) (ζ₁ : Path z₀ (F₁ k₀))
    {M₁ : Type v} [AddCommGroup M₁] [Module (MonoidAlgebra ℤ (FundamentalGroup K k₀)) M₁]
    {M₂ : Type v} [AddCommGroup M₂] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M₂]
    (ψ : M₁ →+ M₂) (hψ : IsEquivCoeff F₀ η₀ ψ) (n : ℕ) :
    let η₁ : Path z₀ (F₁ k₀) := η₀.trans (H.evalAt k₀)
    let μ : FundamentalGroup Z z₀ :=
      FundamentalGroup.fromPath
        ((Path.Homotopic.Quotient.mk η₁).trans (Path.Homotopic.Quotient.mk ζ₁).symm)
    have hψζ : IsEquivCoeff F₁ ζ₁ ((gactHom μ).comp ψ) := fun γ m => by
      have hψ₁ : ψ (gactHom γ m) = gactHom (pathConjHom F₁ η₁ γ) (ψ m) := by
        rw [hψ γ m, pathConjHom_homotopy]
      simp only [AddMonoidHom.comp_apply, hψ₁, ← gactHom_mul]
      rw [pathConjHom_change_path F₁ η₁ ζ₁ γ]
    ∀ z : LocalHomology K k₀ M₁ n,
      genHomologyMap F₀ η₀ ψ hψ n z =
        genHomologyMap F₁ ζ₁ ((gactHom μ).comp ψ) hψζ n z := by
  intro η₁ μ hψζ z
  have hψ₁ : IsEquivCoeff F₁ η₁ ψ := fun γ m => by
    rw [hψ γ m, pathConjHom_homotopy]
  have h1 : genHomologyMap F₀ η₀ ψ hψ n z = genHomologyMap F₁ η₁ ψ hψ₁ n z := by
    symm
    exact genHomologyMap_ext (prism_cycle_diff_mem_boundaries H η₀ ψ hψ n) z
  have h2 : genHomologyMap F₁ η₁ ψ hψ₁ n z =
      genHomologyMap F₁ ζ₁ ((gactHom μ).comp ψ) hψζ n z := by
    refine genHomologyMap_ext (fun c _ => ?_) z
    rw [genChainMap_change_path F₁ η₁ ζ₁ ψ hψ₁ n c, sub_self]
    exact zero_mem _
  exact h1.trans h2

/-! ### Section 3: Compact containment in connected finite CW subcomplexes -/

/-- Every closed cell of a CW complex is path-connected. -/
lemma cw_isPathConnected_closedCell {Z : Type u} [TopologicalSpace Z]
    [CWComplex (Set.univ : Set Z)] (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set Z) n) :
    IsPathConnected (RelCWComplex.closedCell (C := (Set.univ : Set Z)) n j) := by
  have hball : IsPathConnected (Metric.closedBall (0 : Fin n → ℝ) 1) := by
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, fun v hv => ?_⟩
    have hmem : ∀ t : unitInterval, (t : ℝ) • v ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
      intro t
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg t.2.1]
      have hvn : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      exact mul_le_one₀ t.2.2 (norm_nonneg v) hvn
    exact ⟨{ toFun := fun t => (t : ℝ) • v
             continuous_toFun := continuous_subtype_val.smul continuous_const
             source' := zero_smul ℝ v
             target' := one_smul ℝ v }, hmem⟩
  exact hball.image' (RelCWComplex.continuousOn (C := (Set.univ : Set Z)) n j)

/-- Every connected (Hausdorff) CW complex is path-connected. -/
lemma cw_pathConnectedSpace {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [CWComplex (Set.univ : Set Z)] [ConnectedSpace Z] : PathConnectedSpace Z := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  let P : Set Z := {z | Joined z₀ z}
  have hcell : ∀ (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set Z) n),
      let D := RelCWComplex.closedCell (C := (Set.univ : Set Z)) n j
      IsClosed (P ∩ D) ∧ IsClosed (Pᶜ ∩ D) := by
    intro n j D
    have hDcl : IsClosed D := RelCWComplex.isClosed_closedCell
    have hDpc : IsPathConnected D := cw_isPathConnected_closedCell n j
    by_cases hne : (P ∩ D).Nonempty
    · rcases hne with ⟨y, hyP, hyD⟩
      have hsub : D ⊆ P := fun z hzD => hyP.trans (hDpc.joinedIn y hyD z hzD).joined
      rw [Set.inter_eq_right.mpr hsub,
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_compl_left_iff_subset.mpr hsub)]
      exact ⟨hDcl, isClosed_empty⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hsub : D ⊆ Pᶜ := fun z hzD hzP => Set.notMem_empty z (hne ▸ ⟨hzP, hzD⟩)
      rw [hne, Set.inter_eq_right.mpr hsub]
      exact ⟨isClosed_empty, hDcl⟩
  have hP_closed : IsClosed P :=
    (CWComplex.closed (Set.univ : Set Z) P (Set.subset_univ P)).mpr fun n j => (hcell n j).1
  have hPc_closed : IsClosed Pᶜ :=
    (CWComplex.closed (Set.univ : Set Z) Pᶜ (Set.subset_univ Pᶜ)).mpr fun n j => (hcell n j).2
  have hP_univ : P = Set.univ :=
    IsClopen.eq_univ ⟨hP_closed, isClosed_compl_iff.mp hPc_closed⟩ ⟨z₀, Joined.refl z₀⟩
  refine ⟨⟨z₀⟩, fun x y => ?_⟩
  have hx : x ∈ P := hP_univ.symm ▸ Set.mem_univ x
  have hy : y ∈ P := hP_univ.symm ▸ Set.mem_univ y
  exact hx.symm.trans hy

/-- Every point of a CW complex lies in some open cell. -/
lemma cw_exists_mem_openCell {Z : Type u} [TopologicalSpace Z]
    [CWComplex (Set.univ : Set Z)] (z : Z) :
    ∃ c : Σ n, RelCWComplex.cell (Set.univ : Set Z) n,
      z ∈ RelCWComplex.openCell (C := (Set.univ : Set Z)) c.1 c.2 := by
  have hz : z ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set Z) n),
      RelCWComplex.closedCell (C := (Set.univ : Set Z)) n j :=
    (CWComplex.union (C := (Set.univ : Set Z))).symm ▸ Set.mem_univ z
  rcases Set.mem_iUnion.mp hz with ⟨n, hz⟩
  rcases Set.mem_iUnion.mp hz with ⟨j, hzj⟩
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hzj
  rcases hzj with hzf | hzo
  · obtain ⟨I, hI⟩ :=
      CWComplex.cellFrontier_subset_finite_openCell (C := (Set.univ : Set Z)) n j
    have hm := hI hzf
    simp only [Set.mem_iUnion] at hm
    rcases hm with ⟨m, _, i, _, hzi⟩
    exact ⟨⟨m, i⟩, hzi⟩
  · exact ⟨⟨n, j⟩, hzo⟩

/-- Every closed cell of a CW complex is contained in a finite union of open cells. -/
lemma cw_closedCell_subset_finite_openCell {Z : Type u} [TopologicalSpace Z]
    [CWComplex (Set.univ : Set Z)] (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set Z) n) :
    ∃ F : Finset (Σ m, RelCWComplex.cell (Set.univ : Set Z) m),
      RelCWComplex.closedCell (C := (Set.univ : Set Z)) n j ⊆
        ⋃ c ∈ F, RelCWComplex.openCell (C := (Set.univ : Set Z)) c.1 c.2 := by
  classical
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (Set.univ : Set Z)) n j
  let Ff : Finset (Σ m, RelCWComplex.cell (Set.univ : Set Z) m) :=
    (Finset.range n).biUnion fun m => (I m).image fun i => ⟨m, i⟩
  refine ⟨insert ⟨n, j⟩ Ff, ?_⟩
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell]
  rintro x (hxf | hxo)
  · have hx := hI hxf
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨m, hmn, i, hiI, hxm⟩
    have hmem : (⟨m, i⟩ : Σ k, RelCWComplex.cell (Set.univ : Set Z) k) ∈ insert ⟨n, j⟩ Ff :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hmn,
        Finset.mem_image.mpr ⟨i, hiI, rfl⟩⟩)
    exact Set.mem_biUnion hmem hxm
  · exact Set.mem_biUnion (Finset.mem_insert_self _ _) hxo

/-- Every compact subset of a (Hausdorff) CW complex meets only finitely many open cells. -/
lemma cw_compact_meets_finite_openCells {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [CWComplex (Set.univ : Set Z)] {S : Set Z} (hS : IsCompact S) :
    ∃ F : Finset (Σ n, RelCWComplex.cell (Set.univ : Set Z) n),
      S ⊆ ⋃ c ∈ F, RelCWComplex.openCell (C := (Set.univ : Set Z)) c.1 c.2 := by
  classical
  let T : Set (Σ n, RelCWComplex.cell (Set.univ : Set Z) n) :=
    {c | (S ∩ RelCWComplex.openCell (C := (Set.univ : Set Z)) c.1 c.2).Nonempty}
  have hTfin : T.Finite := by
    by_contra hTinf
    have hch : ∀ c : ↥T,
        ∃ z : Z, z ∈ S ∧ z ∈ RelCWComplex.openCell (C := (Set.univ : Set Z)) c.1.1 c.1.2 :=
      fun c => c.2
    choose p hpS hpO using hch
    have hpinj : Function.Injective p := by
      intro c₁ c₂ heq
      apply Subtype.ext
      by_contra hne
      exact Set.disjoint_left.mp
        (RelCWComplex.pairwiseDisjoint (C := (Set.univ : Set Z))
          (Set.mem_univ c₁.1) (Set.mem_univ c₂.1) hne)
        (hpO c₁) (heq ▸ hpO c₂)
    have hall_closed : ∀ A : Set Z, A ⊆ Set.range p → IsClosed A := by
      intro A hA
      refine (CWComplex.closed (Set.univ : Set Z) A (Set.subset_univ A)).mpr fun n j => ?_
      obtain ⟨Fc, hFc⟩ := cw_closedCell_subset_finite_openCell n j
      have hAfin : (A ∩ RelCWComplex.closedCell (C := (Set.univ : Set Z)) n j).Finite := by
        refine Set.Finite.subset ?_ (Set.inter_subset_inter hA hFc)
        have hsub : Set.range p ∩
            (⋃ c ∈ Fc, RelCWComplex.openCell (C := (Set.univ : Set Z)) c.1 c.2) ⊆
            ⋃ c ∈ Fc, (Set.range p ∩ RelCWComplex.openCell (C := (Set.univ : Set Z)) c.1 c.2) := by
          intro x ⟨hxp, hxu⟩
          rcases Set.mem_iUnion₂.mp hxu with ⟨c, hcF, hxc⟩
          exact Set.mem_biUnion hcF ⟨hxp, hxc⟩
        refine Set.Finite.subset (Fc.finite_toSet.biUnion fun c _ => ?_) hsub
        refine Set.Subsingleton.finite fun x ⟨⟨c₁, hx₁⟩, hxc⟩ y ⟨⟨c₂, hy₂⟩, hyc⟩ => ?_
        have hc₁ : c₁.1 = c := by
          by_contra hne
          exact Set.disjoint_left.mp
            (RelCWComplex.pairwiseDisjoint (C := (Set.univ : Set Z))
              (Set.mem_univ c₁.1) (Set.mem_univ c) hne) (hpO c₁) (hx₁ ▸ hxc)
        have hc₂ : c₂.1 = c := by
          by_contra hne
          exact Set.disjoint_left.mp
            (RelCWComplex.pairwiseDisjoint (C := (Set.univ : Set Z))
              (Set.mem_univ c₂.1) (Set.mem_univ c) hne) (hpO c₂) (hy₂ ▸ hyc)
        have hc12 : c₁ = c₂ := Subtype.ext (hc₁.trans hc₂.symm)
        rw [← hx₁, ← hy₂, hc12]
      exact hAfin.isClosed
    have hR_compact : IsCompact (Set.range p) :=
      hS.of_isClosed_subset (hall_closed _ Set.Subset.rfl)
        (by rintro _ ⟨c, rfl⟩; exact hpS c)
    obtain ⟨U, hU⟩ := hR_compact.elim_finite_subcover
      (fun x : ↥(Set.range p) => (Set.range p \ {x.1})ᶜ)
      (fun x => isOpen_compl_iff.mpr (hall_closed _ Set.sdiff_subset))
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, fun h => h.2 rfl⟩)
    have hRfin : (Set.range p).Finite := by
      refine (U.finite_toSet.image Subtype.val).subset fun x hx => ?_
      rcases Set.mem_iUnion₂.mp (hU hx) with ⟨y, hyU, hxy⟩
      have heq : x = y.1 := by
        by_contra hne
        exact hxy ⟨hx, hne⟩
      exact heq ▸ ⟨y, hyU, rfl⟩
    have _ : Infinite ↥T := Set.infinite_coe_iff.mpr hTinf
    exact hRfin.not_infinite (Set.infinite_range_of_injective hpinj)
  refine ⟨hTfin.toFinset, fun z hz => ?_⟩
  obtain ⟨c, hzc⟩ := cw_exists_mem_openCell z
  exact Set.mem_biUnion (hTfin.mem_toFinset.mpr ⟨z, hz, hzc⟩) hzc

/-- Closure of any finite set of cells of a CW complex to a finite boundary-closed set of cells. -/
lemma cw_finite_cell_closure {Z : Type u} [TopologicalSpace Z]
    [CWComplex (Set.univ : Set Z)]
    (F : Finset (Σ n, RelCWComplex.cell (Set.univ : Set Z) n)) :
    ∃ G : Finset (Σ n, RelCWComplex.cell (Set.univ : Set Z) n),
      F ⊆ G ∧ ∀ c ∈ G,
        RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2 ⊆
          ⋃ d ∈ G, RelCWComplex.openCell (C := (Set.univ : Set Z)) d.1 d.2 := by
  classical
  have haux : ∀ (N : ℕ) (A : Finset (Σ n, RelCWComplex.cell (Set.univ : Set Z) n)),
      (∀ c ∈ A, c.1 < N) →
      ∃ G : Finset (Σ n, RelCWComplex.cell (Set.univ : Set Z) n),
        A ⊆ G ∧ (∀ c ∈ G, c.1 < N) ∧ ∀ c ∈ G,
          RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2 ⊆
            ⋃ d ∈ G, RelCWComplex.openCell (C := (Set.univ : Set Z)) d.1 d.2 := by
    intro N
    induction N with
    | zero =>
        intro A hA
        refine ⟨∅, fun c hc => absurd (hA c hc) (Nat.not_lt_zero _),
          fun _ hc => absurd hc (Finset.notMem_empty _),
          fun _ hc => absurd hc (Finset.notMem_empty _)⟩
    | succ N ih =>
        intro A hA
        let Atop := A.filter fun c => c.1 = N
        let Alow := A.filter fun c => c.1 < N
        have hfr : ∀ c : Σ n, RelCWComplex.cell (Set.univ : Set Z) n,
            ∃ I : ∀ m, Finset (RelCWComplex.cell (Set.univ : Set Z) m),
              RelCWComplex.cellFrontier (C := (Set.univ : Set Z)) c.1 c.2 ⊆
                ⋃ (m < c.1) (j ∈ I m), RelCWComplex.openCell (C := (Set.univ : Set Z)) m j :=
          fun c => CWComplex.cellFrontier_subset_finite_openCell c.1 c.2
        choose I hI using hfr
        let Abdr : Finset (Σ n, RelCWComplex.cell (Set.univ : Set Z) n) :=
          Atop.biUnion fun c =>
            (Finset.range c.1).biUnion fun m => (I c m).image fun j => ⟨m, j⟩
        have hlow_lt : ∀ c ∈ Alow ∪ Abdr, c.1 < N := by
          intro c hc
          rcases Finset.mem_union.mp hc with hcl | hcb
          · exact (Finset.mem_filter.mp hcl).2
          · rcases Finset.mem_biUnion.mp hcb with ⟨d, hd, hcb⟩
            rcases Finset.mem_biUnion.mp hcb with ⟨m, hm, hcb⟩
            rcases Finset.mem_image.mp hcb with ⟨j, _, rfl⟩
            exact (Finset.mem_filter.mp hd).2 ▸ Finset.mem_range.mp hm
        obtain ⟨Glow, hsub_low, hGlow_lt, hGlow_cl⟩ := ih (Alow ∪ Abdr) hlow_lt
        refine ⟨Atop ∪ Glow, ?_, ?_, ?_⟩
        · intro c hc
          have hlt := hA c hc
          by_cases hcN : c.1 = N
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hcN⟩)
          · exact Finset.mem_union_right _
              (hsub_low (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, by omega⟩)))
        · intro c hc
          rcases Finset.mem_union.mp hc with hct | hcg
          · have hcN := (Finset.mem_filter.mp hct).2; omega
          · have hlt := hGlow_lt c hcg; omega
        · intro c hc
          rcases Finset.mem_union.mp hc with hct | hcg
          · rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell]
            rintro x (hxf | hxo)
            · have hx := hI c hxf
              simp only [Set.mem_iUnion] at hx
              rcases hx with ⟨m, hmc, j, hjI, hxm⟩
              have hmem : (⟨m, j⟩ : Σ k, RelCWComplex.cell (Set.univ : Set Z) k) ∈ Abdr :=
                Finset.mem_biUnion.mpr ⟨c, hct, Finset.mem_biUnion.mpr
                  ⟨m, Finset.mem_range.mpr hmc, Finset.mem_image.mpr ⟨j, hjI, rfl⟩⟩⟩
              exact Set.mem_biUnion
                (Finset.mem_union_right _ (hsub_low (Finset.mem_union_right _ hmem))) hxm
            · exact Set.mem_biUnion (Finset.mem_union_left _ hct) hxo
          · intro x hx
            rcases Set.mem_iUnion₂.mp (hGlow_cl c hcg hx) with ⟨d, hdG, hxd⟩
            exact Set.mem_biUnion (Finset.mem_union_right _ hdG) hxd
  let N : ℕ := (F.sup fun c => c.1) + 1
  have hFN : ∀ c ∈ F, c.1 < N := fun c hc =>
    Nat.lt_succ_of_le
      (Finset.le_sup (f := fun d : Σ n, RelCWComplex.cell (Set.univ : Set Z) n => d.1) hc)
  obtain ⟨G, hFG, _, hGcl⟩ := haux N F hFN
  exact ⟨G, hFG, hGcl⟩

/-- The union `E = ⋃ c ∈ G, closedCell c.1 c.2` of a nonempty finite boundary-closed family `G` of
cells carries a finite CW complex structure on `Set.univ : Set ↥E`. -/
lemma cw_finite_subcomplex_structure {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [CWComplex (Set.univ : Set Z)]
    (G : Finset (Σ n, RelCWComplex.cell (Set.univ : Set Z) n))
    (hG : ∀ c ∈ G, RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2 ⊆
      ⋃ d ∈ G, RelCWComplex.openCell (C := (Set.univ : Set Z)) d.1 d.2)
    (E : Set Z)
    (hE : E = ⋃ c ∈ G, RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2)
    (hEne : E.Nonempty) :
    ∃ (hCW : CWComplex (Set.univ : Set ↥E)),
      @CWComplex.Finite ↥E _ (Set.univ : Set ↥E) _ hCW.instRelCWComplex := by
  classical
  obtain ⟨e₀, he₀⟩ := hEne
  let pt₀ : ↥E := ⟨e₀, he₀⟩
  let cellE : ℕ → Type u := fun n =>
    {j : RelCWComplex.cell (Set.univ : Set Z) n //
      (⟨n, j⟩ : Σ m, RelCWComplex.cell (Set.univ : Set Z) m) ∈ G}
  have hcl_sub : ∀ (n : ℕ) (i : cellE n),
      RelCWComplex.closedCell (C := (Set.univ : Set Z)) n i.1 ⊆ E :=
    fun n i _ hx => hE ▸ Set.mem_biUnion i.2 hx
  have hop_sub : ∀ (n : ℕ) (i : cellE n),
      RelCWComplex.openCell (C := (Set.univ : Set Z)) n i.1 ⊆ E :=
    fun n i => Set.Subset.trans
      (RelCWComplex.openCell_subset_closedCell (C := (Set.univ : Set Z)) n i.1) (hcl_sub n i)
  let mapE : ∀ n : ℕ, cellE n → PartialEquiv (Fin n → ℝ) ↥E := fun n i =>
    let mp := RelCWComplex.map (C := (Set.univ : Set Z)) n i.1
    have hsrc : mp.source = Metric.ball 0 1 :=
      RelCWComplex.source_eq (C := (Set.univ : Set Z)) n i.1
    { toFun := fun v => if hv : mp v ∈ E then ⟨mp v, hv⟩ else pt₀
      invFun := fun y => mp.symm y.1
      source := Metric.ball 0 1
      target := Subtype.val ⁻¹' mp.target
      map_source' := fun v hv => by
        have hmem : mp v ∈ E := hop_sub n i ⟨v, hv, rfl⟩
        simp only [dif_pos hmem, Set.mem_preimage]
        exact mp.map_source (hsrc.symm ▸ hv)
      map_target' := fun y hy => hsrc ▸ mp.map_target hy
      left_inv' := fun v hv => by
        have hmem : mp v ∈ E := hop_sub n i ⟨v, hv, rfl⟩
        simp only [dif_pos hmem]
        exact mp.left_inv (hsrc.symm ▸ hv)
      right_inv' := fun y hy => by
        have hmv : mp (mp.symm y.1) = y.1 := mp.right_inv hy
        have hmem : mp (mp.symm y.1) ∈ E := hmv.symm ▸ y.2
        simp only [dif_pos hmem]
        exact Subtype.ext hmv }
  have hmapE_val : ∀ (n : ℕ) (i : cellE n) {v : Fin n → ℝ},
      v ∈ Metric.closedBall (0 : Fin n → ℝ) 1 →
      ((mapE n i v : ↥E) : Z) = RelCWComplex.map (C := (Set.univ : Set Z)) n i.1 v := by
    intro n i v hv
    have hmem : RelCWComplex.map (C := (Set.univ : Set Z)) n i.1 v ∈ E :=
      hcl_sub n i ⟨v, hv, rfl⟩
    have hdef : mapE n i v =
        (if h : RelCWComplex.map (C := (Set.univ : Set Z)) n i.1 v ∈ E then
          (⟨_, h⟩ : ↥E) else pt₀) := rfl
    rw [hdef, dif_pos hmem]
  have himg_cl : ∀ (n : ℕ) (i : cellE n),
      mapE n i '' Metric.closedBall 0 1 =
        Subtype.val ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set Z)) n i.1 := by
    intro n i
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (hmapE_val n i hv).symm⟩
    · rintro ⟨v, hv, hvy⟩
      exact ⟨v, hv, Subtype.ext ((hmapE_val n i hv).trans hvy)⟩
  let instCW : CWComplex (Set.univ : Set ↥E) :=
    { cell := cellE
      map := mapE
      source_eq := fun _ _ => rfl
      continuousOn := fun n i => by
        intro v hv
        rw [ContinuousWithinAt, tendsto_subtype_rng]
        have hc0 : ContinuousWithinAt (RelCWComplex.map (C := (Set.univ : Set Z)) n i.1)
            (Metric.closedBall 0 1) v :=
          RelCWComplex.continuousOn (C := (Set.univ : Set Z)) n i.1 v hv
        rw [ContinuousWithinAt, ← hmapE_val n i hv] at hc0
        exact hc0.congr' (Filter.eventually_inf_principal.mpr
          (Filter.Eventually.of_forall fun w hw => (hmapE_val n i hw).symm))
      continuousOn_symm := fun n i =>
        (RelCWComplex.continuousOn_symm (C := (Set.univ : Set Z)) n i.1).comp
          continuous_subtype_val.continuousOn (fun _ h => h)
      pairwiseDisjoint' := by
        rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
        refine Set.disjoint_left.mpr fun y ⟨v₁, hv₁, hy₁⟩ ⟨v₂, hv₂, hy₂⟩ => ?_
        have hne' :
            (⟨n₁, i₁.1⟩ : Σ m, RelCWComplex.cell (Set.univ : Set Z) m) ≠ ⟨n₂, i₂.1⟩ := by
          intro h
          apply hne
          have hn : n₁ = n₂ := congrArg Sigma.fst h
          subst hn
          exact congrArg (Sigma.mk n₁) (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))
        have h1 : y.1 ∈ RelCWComplex.openCell (C := (Set.univ : Set Z)) n₁ i₁.1 :=
          ⟨v₁, hv₁, (hmapE_val n₁ i₁ (Metric.ball_subset_closedBall hv₁)).symm.trans
            (congrArg Subtype.val hy₁)⟩
        have h2 : y.1 ∈ RelCWComplex.openCell (C := (Set.univ : Set Z)) n₂ i₂.1 :=
          ⟨v₂, hv₂, (hmapE_val n₂ i₂ (Metric.ball_subset_closedBall hv₂)).symm.trans
            (congrArg Subtype.val hy₂)⟩
        exact Set.disjoint_left.mp
          (RelCWComplex.pairwiseDisjoint (C := (Set.univ : Set Z))
            (Set.mem_univ _) (Set.mem_univ _) hne') h1 h2
      mapsTo' := fun n i => by
        have hfinE : ∀ m : ℕ, Finite (cellE m) := fun m => by
          refine Finite.of_injective
            (fun j : cellE m => (⟨⟨m, j.1⟩, j.2⟩ : ↥G)) fun a b h => ?_
          have hv : (⟨m, a.1⟩ : Σ k, RelCWComplex.cell (Set.univ : Set Z) k) = ⟨m, b.1⟩ :=
            congrArg Subtype.val h
          exact Subtype.ext (eq_of_heq (Sigma.mk.inj hv).2)
        refine ⟨fun m => (@Fintype.ofFinite (cellE m) (hfinE m)).elems, fun v hv => ?_⟩
        obtain ⟨J, hJ⟩ :=
          CWComplex.cellFrontier_subset_finite_openCell (C := (Set.univ : Set Z)) n i.1
        have hvs : v ∈ Metric.closedBall (0 : Fin n → ℝ) 1 :=
          Metric.sphere_subset_closedBall hv
        let y := mapE n i v
        have hy_val : y.1 = RelCWComplex.map (C := (Set.univ : Set Z)) n i.1 v :=
          hmapE_val n i hvs
        have h1 := hJ ⟨v, hv, hy_val.symm⟩
        simp only [Set.mem_iUnion] at h1
        rcases h1 with ⟨m, hmn, j, _, hym⟩
        rcases Set.mem_iUnion₂.mp (hG ⟨n, i.1⟩ i.2 ⟨v, hvs, hy_val.symm⟩) with ⟨d, hdG, hyd⟩
        have heq : (⟨m, j⟩ : Σ k, RelCWComplex.cell (Set.univ : Set Z) k) = d := by
          by_contra hne
          exact Set.disjoint_left.mp
            (RelCWComplex.pairwiseDisjoint (C := (Set.univ : Set Z))
              (Set.mem_univ _) (Set.mem_univ _) hne) hym hyd
        let jE : cellE m := ⟨j, heq ▸ hdG⟩
        simp only [Set.mem_iUnion]
        refine ⟨m, hmn, jE,
          @Fintype.complete (cellE m) (@Fintype.ofFinite _ (hfinE m)) jE, ?_⟩
        have hmem_cl := RelCWComplex.openCell_subset_closedCell (C := (Set.univ : Set Z)) m j hym
        exact (himg_cl m jE).symm ▸ hmem_cl
      closed' := fun A _ hA => by
        have hcover : A = ⋃ c ∈ G.attach,
            A ∩ mapE c.1.1 ⟨c.1.2, c.2⟩ '' Metric.closedBall 0 1 := by
          ext y
          constructor
          · intro hyA
            have hyE : y.1 ∈ ⋃ c ∈ G,
                RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2 := hE ▸ y.2
            rcases Set.mem_iUnion₂.mp hyE with ⟨c, hcG, hyc⟩
            refine Set.mem_biUnion (Finset.mem_attach G ⟨c, hcG⟩) ⟨hyA, ?_⟩
            exact (Set.ext_iff.mp (himg_cl c.1 ⟨c.2, hcG⟩) y).mpr hyc
          · intro hy
            rcases Set.mem_iUnion₂.mp hy with ⟨_, _, hyA, _⟩
            exact hyA
        rw [hcover]
        exact G.attach.finite_toSet.isClosed_biUnion fun c _ => hA c.1.1 ⟨c.1.2, c.2⟩
      union' := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hyE : y.1 ∈ ⋃ c ∈ G,
            RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2 := hE ▸ y.2
        rcases Set.mem_iUnion₂.mp hyE with ⟨⟨m, j⟩, hcG, hyc⟩
        refine ⟨m, ⟨j, hcG⟩, ?_⟩
        exact (Set.ext_iff.mp (himg_cl m ⟨j, hcG⟩) y).mpr hyc }
  refine ⟨instCW, ?_⟩
  have hfinSigma : Finite (Σ n, cellE n) := by
    refine Finite.of_injective
      (fun x : Σ n, cellE n => (⟨⟨x.1, x.2.1⟩, x.2.2⟩ : ↥G)) fun a b h => ?_
    rcases a with ⟨na, ja, ha⟩
    rcases b with ⟨nb, jb, hb⟩
    have hv : (⟨na, ja⟩ : Σ m, RelCWComplex.cell (Set.univ : Set Z) m) = ⟨nb, jb⟩ :=
      congrArg Subtype.val h
    have hn : na = nb := congrArg Sigma.fst hv
    subst hn
    exact congrArg (Sigma.mk na) (Subtype.ext (eq_of_heq (Sigma.mk.inj hv).2))
  exact @RelCWComplex.finite_of_finite_cells ↥E _ (Set.univ : Set ↥E) _
    instCW.instRelCWComplex hfinSigma

/-- Every compact subset `S` of a connected (Hausdorff) CW complex `(Z, z₀)` is contained in a
path-connected finite CW subcomplex `E ⊆ Z` with `z₀ ∈ E`. -/
lemma cw_compact_in_connected_finite {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [CWComplex (Set.univ : Set Z)] [ConnectedSpace Z] (z₀ : Z) {S : Set Z} (hS : IsCompact S) :
    ∃ (E : Set Z) (_ : z₀ ∈ E),
      S ⊆ E ∧ PathConnectedSpace ↥E ∧
      ∃ (hCW : CWComplex (Set.univ : Set ↥E)),
        @CWComplex.Finite ↥E _ (Set.univ : Set ↥E) _ hCW.instRelCWComplex := by
  classical
  have hpcZ : PathConnectedSpace Z := cw_pathConnectedSpace
  obtain ⟨F₁, hF₁⟩ := cw_compact_meets_finite_openCells (hS.union isCompact_singleton)
  obtain ⟨G₁, hF₁G₁, _⟩ := cw_finite_cell_closure F₁
  let E₁ : Set Z := ⋃ c ∈ G₁, RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2
  have hSE₁ : S ∪ {z₀} ⊆ E₁ := fun z hz => by
    rcases Set.mem_iUnion₂.mp (hF₁ hz) with ⟨c, hcF₁, hzc⟩
    exact Set.mem_biUnion (hF₁G₁ hcF₁)
      (RelCWComplex.openCell_subset_closedCell (C := (Set.univ : Set Z)) c.1 c.2 hzc)
  have hpt : ∀ c : Σ n, RelCWComplex.cell (Set.univ : Set Z) n,
      ∃ p : Z, p ∈ RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2 :=
    fun c => RelCWComplex.closedCell_nonempty (C := (Set.univ : Set Z)) c.1 c.2
  choose pt hpt_mem using hpt
  let lam : ∀ c : Σ n, RelCWComplex.cell (Set.univ : Set Z) n, Path z₀ (pt c) :=
    fun c => @PathConnectedSpace.somePath Z _ hpcZ z₀ (pt c)
  let S₂ : Set Z := E₁ ∪ ⋃ c ∈ G₁, Set.range (lam c)
  have hS₂ : IsCompact S₂ :=
    (G₁.finite_toSet.isCompact_biUnion fun _ _ => RelCWComplex.isCompact_closedCell).union
      (G₁.finite_toSet.isCompact_biUnion fun c _ => isCompact_range (lam c).continuous)
  obtain ⟨F₂, hF₂⟩ := cw_compact_meets_finite_openCells hS₂
  obtain ⟨G₂, hF₂G₂, hG₂cl⟩ := cw_finite_cell_closure (G₁ ∪ F₂)
  let E₂ : Set Z := ⋃ c ∈ G₂, RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2
  have hS₂E₂ : S₂ ⊆ E₂ := fun z hz => by
    rcases Set.mem_iUnion₂.mp (hF₂ hz) with ⟨c, hcF₂, hzc⟩
    exact Set.mem_biUnion (hF₂G₂ (Finset.mem_union_right _ hcF₂))
      (RelCWComplex.openCell_subset_closedCell (C := (Set.univ : Set Z)) c.1 c.2 hzc)
  have hz₀E₂ : z₀ ∈ E₂ := hS₂E₂ (Or.inl (hSE₁ (Or.inr rfl)))
  let G₃ : Finset (Σ n, RelCWComplex.cell (Set.univ : Set Z) n) :=
    G₂.filter fun c =>
      ∃ y ∈ RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2, JoinedIn E₂ z₀ y
  have hG₃_all : ∀ c ∈ G₃, ∀ z ∈ RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2,
      JoinedIn E₂ z₀ z := by
    intro c hc z hzc
    obtain ⟨hcG₂, y, hyc, hzy⟩ := Finset.mem_filter.mp hc
    have hpc := cw_isPathConnected_closedCell c.1 c.2
    have hsub : RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2 ⊆ E₂ :=
      fun _ hw => Set.mem_biUnion hcG₂ hw
    exact hzy.trans ((hpc.joinedIn y hyc z hzc).mono hsub)
  have hG₃cl : ∀ c ∈ G₃,
      RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2 ⊆
        ⋃ d ∈ G₃, RelCWComplex.openCell (C := (Set.univ : Set Z)) d.1 d.2 := by
    intro c hc z hzc
    have hjoin : JoinedIn E₂ z₀ z := hG₃_all c hc z hzc
    rcases Set.mem_iUnion₂.mp (hG₂cl c (Finset.mem_filter.mp hc).1 hzc) with ⟨d, hdG₂, hzd⟩
    exact Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨hdG₂, z,
        RelCWComplex.openCell_subset_closedCell (C := (Set.univ : Set Z)) d.1 d.2 hzd, hjoin⟩)
      hzd
  let E₃ : Set Z := ⋃ c ∈ G₃, RelCWComplex.closedCell (C := (Set.univ : Set Z)) c.1 c.2
  have hjoin_mem : ∀ z ∈ E₂, JoinedIn E₂ z₀ z → z ∈ E₃ := by
    intro z hzE₂ hj
    rcases Set.mem_iUnion₂.mp hzE₂ with ⟨d, hdG₂, hzd⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hdG₂, z, hzd, hj⟩) hzd
  have hz₀E₃ : z₀ ∈ E₃ := hjoin_mem z₀ hz₀E₂ (JoinedIn.refl hz₀E₂)
  have hG₁G₃ : G₁ ⊆ G₃ := fun c hcG₁ =>
    Finset.mem_filter.mpr ⟨hF₂G₂ (Finset.mem_union_left _ hcG₁), pt c, hpt_mem c,
      ⟨lam c, fun u => hS₂E₂ (Or.inr (Set.mem_biUnion hcG₁ ⟨u, rfl⟩))⟩⟩
  have hSE₃ : S ⊆ E₃ := fun z hz => by
    rcases Set.mem_iUnion₂.mp (hSE₁ (Or.inl hz)) with ⟨c, hcG₁, hzc⟩
    exact Set.mem_biUnion (hG₁G₃ hcG₁) hzc
  have hpcE₃ : PathConnectedSpace ↥E₃ := by
    have hfrom : ∀ p : ↥E₃, Joined (⟨z₀, hz₀E₃⟩ : ↥E₃) p := by
      rintro ⟨z, hz⟩
      rcases Set.mem_iUnion₂.mp hz with ⟨c, hcG₃, hzc⟩
      obtain ⟨γ, hγ⟩ := hG₃_all c hcG₃ z hzc
      have hγE₃ : ∀ t : unitInterval, γ t ∈ E₃ := fun t =>
        hjoin_mem (γ t) (hγ t)
          ⟨{ toFun := fun s => γ ⟨(s : ℝ) * (t : ℝ), unitInterval.mul_mem s.2 t.2⟩
             continuous_toFun := γ.continuous.comp
               (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
             source' := by simp
             target' := congrArg γ (Subtype.ext (one_mul (t : ℝ))) },
           fun _ => hγ _⟩
      exact ⟨{ toFun := fun t => ⟨γ t, hγE₃ t⟩
               continuous_toFun := γ.continuous.subtype_mk hγE₃
               source' := Subtype.ext γ.source
               target' := Subtype.ext γ.target }⟩
    exact ⟨⟨⟨z₀, hz₀E₃⟩⟩, fun a b => (hfrom a).symm.trans (hfrom b)⟩
  exact ⟨E₃, hz₀E₃, hSE₃, hpcE₃,
    cw_finite_subcomplex_structure G₃ hG₃cl E₃ rfl ⟨z₀, hz₀E₃⟩⟩

/-! ### Section 4: Surjectivity, injectivity, and main theorem -/

lemma localChainMap_boundary_comm {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) (L : Type v) [AddCommGroup L]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Y (f x₀))) L] (k : ℕ)
    (c : @LocalChain X _ x₀ L _ (pullbackModule f x₀ L) (k + 1)) :
    localChainMap f x₀ L k (@localBoundary X _ x₀ L _ (pullbackModule f x₀ L) k c) =
      localBoundary Y (f x₀) L k (localChainMap f x₀ L (k + 1) c) := by
  let _ : Module (MonoidAlgebra ℤ (FundamentalGroup X x₀)) L := pullbackModule f x₀ L
  have hId : IsEquivCoeff f (Path.refl (f x₀)) (AddMonoidHom.id L) := fun γ m => by
    simp [pullback_gact, pathConjHom_refl]
  have heq : ∀ (m : ℕ) (d : LocalChain X x₀ L m),
      localChainMap f x₀ L m d =
        genChainMap f (Path.refl (f x₀)) (AddMonoidHom.id L) hId m d := by
    intro m d
    induction d using QuotientAddGroup.induction_on with | H x =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
        change localChainMap f x₀ L m ((QuotientAddGroup.mk' _) (a + b)) =
          genChainMap f _ _ hId m ((QuotientAddGroup.mk' _) (a + b))
        simp only [map_add]; exact congrArg₂ (· + ·) ha hb
    | single s l =>
        change (QuotientAddGroup.mk' _)
            (Finsupp.mapDomain (liftedSimplexMap f x₀ m) (Finsupp.single s l)) =
          genChainMap f _ _ hId m ((QuotientAddGroup.mk' _) (Finsupp.single s l))
        rw [Finsupp.mapDomain_single, genChainMap_mk_single]
        congr 2
        simp [liftedSimplexMap, liftedSimplexTwist]
  rw [heq k (@localBoundary X _ x₀ L _ (pullbackModule f x₀ L) k c), heq (k + 1) c]
  exact genChainMap_boundary f (Path.refl (f x₀)) (AddMonoidHom.id L) hId k c

/-- Every homology class lifts to a path-connected finite CW subcomplex containing `z₀`. -/
lemma cycle_lift_to_finite_cw {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [CWComplex (Set.univ : Set Z)] [ConnectedSpace Z] (z₀ : Z)
    (M : Type v) [AddCommGroup M] [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M]
    {n : ℕ} (z : LocalHomology Z z₀ M n) :
    ∃ (W : Set Z) (hz : z₀ ∈ W) (_ : PathConnectedSpace ↥W)
      (hCW : CWComplex (Set.univ : Set ↥W))
      (_ : @CWComplex.Finite ↥W _ (Set.univ : Set ↥W) _ hCW.instRelCWComplex),
      let iW : C(↥W, Z) := ⟨Subtype.val, continuous_subtype_val⟩
      ∃ zW : @LocalHomology ↥W _ ⟨z₀, hz⟩ M _ (pullbackModule iW ⟨z₀, hz⟩ M) n,
        localHomologyMap iW ⟨z₀, hz⟩ M n zW = z := by
  have hpcZ : PathConnectedSpace Z := cw_pathConnectedSpace
  obtain ⟨⟨c, hc⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨S, hS, hlift⟩ := localChain_compact_support z₀ M c
  obtain ⟨W, hz, hSW, hpcW, hCW, hFin⟩ := cw_compact_in_connected_finite z₀ hS
  let iW : C(↥W, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨cW, hcW⟩ := hlift W hz hSW
  have hcW_cyc : cW ∈ @localCycles ↥W _ ⟨z₀, hz⟩ M _ (pullbackModule iW ⟨z₀, hz⟩ M) n := by
    cases n with
    | zero => trivial
    | succ k =>
        change @localBoundary ↥W _ ⟨z₀, hz⟩ M _ (pullbackModule iW ⟨z₀, hz⟩ M) k cW = 0
        apply @localChainMap_injective ↥W Z _ _ hpcW hpcZ iW Subtype.val_injective ⟨z₀, hz⟩ M _ _ k
        rw [map_zero, localChainMap_boundary_comm, hcW]
        exact hc
  refine ⟨W, hz, hpcW, hCW, hFin, QuotientAddGroup.mk ⟨cW, hcW_cyc⟩, ?_⟩
  exact congrArg QuotientAddGroup.mk (Subtype.ext hcW)

/-- Every finite CW complex is compact. -/
lemma cw_isCompact_of_finite {K : Type u} [TopologicalSpace K]
    [hCW : CWComplex (Set.univ : Set K)] [hFin : CWComplex.Finite (Set.univ : Set K)] :
    CompactSpace K := by
  have hfinCells : Finite (Σ k, RelCWComplex.cell (Set.univ : Set K) k) :=
    @RelCWComplex.finite_cells_of_finite K _ (Set.univ : Set K) _ hCW.instRelCWComplex hFin
  have huniv : (⋃ c : Σ k, RelCWComplex.cell (Set.univ : Set K) k,
      RelCWComplex.closedCell (C := (Set.univ : Set K)) c.1 c.2) = Set.univ := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Sigma.exists]
    have ha : a ∈ ⋃ (k : ℕ) (i : RelCWComplex.cell (Set.univ : Set K) k),
        RelCWComplex.closedCell (C := (Set.univ : Set K)) k i :=
      (CWComplex.union (C := (Set.univ : Set K))).symm ▸ Set.mem_univ a
    simpa only [Set.mem_iUnion] using ha
  refine isCompact_univ_iff.mp ?_
  rw [← huniv]
  let _ : Finite (Σ k, RelCWComplex.cell (Set.univ : Set K) k) := hfinCells
  exact isCompact_iUnion fun c : Σ k, RelCWComplex.cell (Set.univ : Set K) k =>
    RelCWComplex.isCompact_closedCell (C := (Set.univ : Set K)) (n := c.1) (i := c.2)

/-- Surjectivity of `f_* : H_n(X, f^* L) → H_n(Y, L)` (holds for every local system `L`). -/
lemma localHomologyMap_surjective {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y]
    [CWComplex (Set.univ : Set Y)] [ConnectedSpace Y] (f : C(X, Y))
    (hf : ∀ (K : Type u) [TopologicalSpace K] [T2Space K] [CWComplex (Set.univ : Set K)]
        [CWComplex.Finite (Set.univ : Set K)], Function.Bijective (freeHomotopyMap K f))
    (x₀ : X) (L : Type v) [AddCommGroup L]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Y (f x₀))) L] (n : ℕ) :
    Function.Surjective (localHomologyMap f x₀ L n) := by
  have hpcX : PathConnectedSpace X := cw_pathConnectedSpace
  intro z
  obtain ⟨W, hy₀, _, hCW, hFin, zW, rfl⟩ := cycle_lift_to_finite_cw (f x₀) L z
  let w₀ : ↥W := ⟨f x₀, hy₀⟩
  let iW : C(↥W, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨qs, hqs⟩ := (@hf ↥W _ _ hCW (by exact hFin)).2 (Quot.mk _ iW)
  obtain ⟨s, rfl⟩ := Quot.exists_rep qs
  obtain ⟨H⟩ : (f.comp s).Homotopic iW :=
    (ContinuousMap.Homotopic.equivalence.quot_mk_eq_iff (f.comp s) iW).mp hqs
  let η : Path x₀ (s w₀) := @PathConnectedSpace.somePath X _ hpcX x₀ (s w₀)
  let η₀ : Path (f x₀) ((f.comp s) w₀) := η.map f.continuous
  let η₁ : Path (f x₀) (iW w₀) := η₀.trans (H.evalAt w₀)
  let ζ₁ : Path (f x₀) (iW w₀) := Path.refl (f x₀)
  let μ : FundamentalGroup Y (f x₀) :=
    FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk η₁).trans (Path.Homotopic.Quotient.mk ζ₁).symm)
  let mX : Module (MonoidAlgebra ℤ (FundamentalGroup X x₀)) L := pullbackModule f x₀ L
  let mW : Module (MonoidAlgebra ℤ (FundamentalGroup ↥W w₀)) L := pullbackModule iW w₀ L
  have hEq_s : @IsEquivCoeff ↥W X _ _ s w₀ x₀ η L _ mW L _ mX (gactHom μ⁻¹) := by
    intro γ l
    rw [@pullback_gact ↥W Y _ _ iW w₀ L _ _ γ l,
      @pullback_gact X Y _ _ f x₀ L _ _ (pathConjHom s η γ) (gactHom μ⁻¹ l)]
    have hfs : FundamentalGroup.map f x₀ (pathConjHom s η γ) =
        pathConjHom (f.comp s) η₀ γ := by
      rw [← pathConjHom_refl f x₀, pathConjHom_comp]
      have hp : Path.Homotopic.Quotient.mk ((Path.refl (f x₀)).trans η₀) =
          Path.Homotopic.Quotient.mk η₀ :=
        Path.Homotopic.Quotient.refl_trans (Path.Homotopic.Quotient.mk η₀)
      change FundamentalGroup.fromPath
          ((Path.Homotopic.Quotient.mk ((Path.refl _).trans _)).trans
            ((γ.toPath.map (f.comp s)).trans
              (Path.Homotopic.Quotient.mk ((Path.refl _).trans _)).symm)) = _
      rw [hp]; rfl
    have hhi : pathConjHom (f.comp s) η₀ γ = pathConjHom iW η₁ γ :=
      (pathConjHom_homotopy H η₀ γ).symm
    have hch : μ * pathConjHom iW η₁ γ = pathConjHom iW ζ₁ γ * μ :=
      pathConjHom_change_path iW η₁ ζ₁ γ
    have hζ : pathConjHom iW ζ₁ γ = FundamentalGroup.map iW w₀ γ := pathConjHom_refl iW w₀ γ
    have hinv : μ⁻¹ * FundamentalGroup.map iW w₀ γ = pathConjHom iW η₁ γ * μ⁻¹ := by
      rw [← hζ]
      calc μ⁻¹ * pathConjHom iW ζ₁ γ
          = μ⁻¹ * (pathConjHom iW ζ₁ γ * μ) * μ⁻¹ := by
              simp only [mul_assoc, mul_inv_cancel, mul_one]
        _ = μ⁻¹ * (μ * pathConjHom iW η₁ γ) * μ⁻¹ := by rw [← hch]
        _ = pathConjHom iW η₁ γ * μ⁻¹ := by
              simp only [← mul_assoc, inv_mul_cancel, one_mul]
    rw [hfs, hhi, ← gactHom_mul, ← gactHom_mul, hinv]
  let w : @LocalHomology X _ x₀ L _ mX n :=
    @genHomologyMap ↥W X _ _ s w₀ x₀ η L _ mW L _ mX (gactHom μ⁻¹) hEq_s n zW
  refine ⟨w, ?_⟩
  have hIdf : @IsEquivCoeff X Y _ _ f x₀ (f x₀) (Path.refl (f x₀)) L _ mX L _ _
      (AddMonoidHom.id L) := fun γ l => by
        simp only [AddMonoidHom.id_apply]
        rw [pathConjHom_refl f x₀ γ]
        exact @pullback_gact X Y _ _ f x₀ L _ _ γ l
  have hEq_fs : @IsEquivCoeff ↥W Y _ _ (f.comp s) w₀ (f x₀) η₀ L _ mW L _ _ (gactHom μ⁻¹) := by
    intro γ l
    have h : ((AddMonoidHom.id L).comp (gactHom μ⁻¹)) (@gactHom _ _ L _ mW γ l) =
        gactHom (pathConjHom (f.comp s) ((Path.refl (f x₀)).trans η₀) γ) (gactHom μ⁻¹ l) := by
      rw [AddMonoidHom.comp_apply, hEq_s γ l, hIdf, AddMonoidHom.id_apply, pathConjHom_comp]
    have hp : Path.Homotopic.Quotient.mk ((Path.refl (f x₀)).trans η₀) =
        Path.Homotopic.Quotient.mk η₀ :=
      Path.Homotopic.Quotient.refl_trans (Path.Homotopic.Quotient.mk η₀)
    have hpc : pathConjHom (f.comp s) ((Path.refl (f x₀)).trans η₀) γ =
        pathConjHom (f.comp s) η₀ γ := by
      change FundamentalGroup.fromPath
          ((Path.Homotopic.Quotient.mk ((Path.refl _).trans _)).trans
            ((γ.toPath.map (f.comp s)).trans
              (Path.Homotopic.Quotient.mk ((Path.refl _).trans _)).symm)) = _
      rw [hp]; rfl
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hpc] at h
    exact h
  have hs3 := @genHomologyMap_path_eq ↥W Y _ _ (f.comp s) w₀ (f x₀)
    ((Path.refl (f x₀)).trans η₀) η₀
    (Path.Homotopic.Quotient.refl_trans (Path.Homotopic.Quotient.mk η₀))
    L _ mW L _ _ ((AddMonoidHom.id L).comp (gactHom μ⁻¹)) (gactHom μ⁻¹) rfl
    (fun γ l => by
      rw [AddMonoidHom.comp_apply, hEq_s γ l, hIdf, AddMonoidHom.id_apply,
        AddMonoidHom.comp_apply, AddMonoidHom.id_apply, pathConjHom_comp])
    hEq_fs n zW
  have hs4 := @genHomologyMap_homotopy ↥W Y _ _ (f.comp s) iW H w₀ (f x₀) η₀ ζ₁
    L _ mW L _ _ (gactHom μ⁻¹) hEq_fs n zW
  have hs1 := (genHomologyMap_eq_localHomologyMap f x₀ L n w).symm
  have hs2 := @genHomologyMap_comp ↥W X Y _ _ _ f s w₀ x₀ (f x₀) (Path.refl (f x₀)) η
    L _ mW L _ mX L _ _ (AddMonoidHom.id L) hIdf (gactHom μ⁻¹) hEq_s n zW
  refine hs1.trans (hs2.trans (hs3.trans (hs4.trans ?_)))
  have hcan : (gactHom μ).comp (gactHom μ⁻¹) = AddMonoidHom.id L := by
    ext l; exact gactHom_inv_cancel μ l
  have hIdi : @IsEquivCoeff ↥W Y _ _ iW w₀ (f x₀) ζ₁ L _ mW L _ _ (AddMonoidHom.id L) :=
    fun γ l => by
      simp only [AddMonoidHom.id_apply, ζ₁]
      rw [show pathConjHom iW (Path.refl (f x₀)) γ = FundamentalGroup.map iW w₀ γ from
        pathConjHom_refl iW w₀ γ]
      exact @pullback_gact ↥W Y _ _ iW w₀ L _ _ γ l
  exact (@genHomologyMap_path_eq ↥W Y _ _ iW w₀ (f x₀) ζ₁ ζ₁ rfl L _ mW L _ _
    ((gactHom μ).comp (gactHom μ⁻¹)) (AddMonoidHom.id L) hcan _ hIdi n zW).trans
    (genHomologyMap_eq_localHomologyMap iW w₀ L n zW)

/-- Equivariance of `gactHom μ⁻¹` along a homotopy section `s : C(B, X)` with `f ∘ s ≃ iB`. -/
lemma isEquivCoeff_section {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) (B : Set Y) (hy₀ : f x₀ ∈ B)
    (s : C(↥B, X)) (H : (f.comp s).Homotopy ⟨Subtype.val, continuous_subtype_val⟩)
    (η : Path x₀ (s ⟨f x₀, hy₀⟩)) (L : Type v) [AddCommGroup L]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Y (f x₀))) L] :
    let iB : C(↥B, Y) := ⟨Subtype.val, continuous_subtype_val⟩
    let b₀ : ↥B := ⟨f x₀, hy₀⟩
    let mX := pullbackModule f x₀ L
    let mB := pullbackModule iB b₀ L
    let ηf : Path (f x₀) ((f.comp s) b₀) := η.map f.continuous
    let μ : FundamentalGroup Y (f x₀) :=
      FundamentalGroup.fromPath
        ((Path.Homotopic.Quotient.mk (ηf.trans (H.evalAt b₀))).trans
          (Path.Homotopic.Quotient.mk (Path.refl (f x₀))).symm)
    @IsEquivCoeff ↥B X _ _ s b₀ x₀ η L _ mB L _ mX (gactHom μ⁻¹) := by
  intro iB b₀ mX mB ηf μ γ l
  rw [@pullback_gact ↥B Y _ _ iB b₀ L _ _ γ l,
    @pullback_gact X Y _ _ f x₀ L _ _ (pathConjHom s η γ) (gactHom μ⁻¹ l)]
  have hfs : FundamentalGroup.map f x₀ (pathConjHom s η γ) = pathConjHom (f.comp s) ηf γ := by
    rw [← pathConjHom_refl f x₀, pathConjHom_comp]
    have hp : Path.Homotopic.Quotient.mk ((Path.refl (f x₀)).trans ηf) =
        Path.Homotopic.Quotient.mk ηf :=
      Path.Homotopic.Quotient.refl_trans (Path.Homotopic.Quotient.mk ηf)
    change FundamentalGroup.fromPath
        ((Path.Homotopic.Quotient.mk ((Path.refl _).trans _)).trans
          ((γ.toPath.map (f.comp s)).trans
            (Path.Homotopic.Quotient.mk ((Path.refl _).trans _)).symm)) = _
    rw [hp]; rfl
  have hhi : pathConjHom (f.comp s) ηf γ = pathConjHom iB (ηf.trans (H.evalAt b₀)) γ :=
    (pathConjHom_homotopy H ηf γ).symm
  have hch : μ * pathConjHom iB (ηf.trans (H.evalAt b₀)) γ =
      pathConjHom iB (Path.refl (f x₀)) γ * μ :=
    pathConjHom_change_path iB (ηf.trans (H.evalAt b₀)) (Path.refl (f x₀)) γ
  have hζ : pathConjHom iB (Path.refl (f x₀)) γ = FundamentalGroup.map iB b₀ γ :=
    pathConjHom_refl iB b₀ γ
  have hinv : μ⁻¹ * FundamentalGroup.map iB b₀ γ =
      pathConjHom iB (ηf.trans (H.evalAt b₀)) γ * μ⁻¹ := by
    rw [← hζ]
    calc μ⁻¹ * pathConjHom iB (Path.refl (f x₀)) γ
        = μ⁻¹ * (pathConjHom iB (Path.refl (f x₀)) γ * μ) * μ⁻¹ := by
            simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = μ⁻¹ * (μ * pathConjHom iB (ηf.trans (H.evalAt b₀)) γ) * μ⁻¹ := by rw [← hch]
      _ = pathConjHom iB (ηf.trans (H.evalAt b₀)) γ * μ⁻¹ := by
            simp only [← mul_assoc, inv_mul_cancel, one_mul]
  rw [hfs, hhi, ← gactHom_mul, ← gactHom_mul, hinv]

/-- Equivariance of `gactHom (f_*(δ))` after a free homotopy `G : jA.Homotopy F₁`. -/
lemma isEquivCoeff_homotopy_pullback {X : Type u} [TopologicalSpace X]
    (x₀ : X) (A : Set X) (hx₀ : x₀ ∈ A) (F₁ : C(↥A, X))
    (G : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)).Homotopy F₁)
    (η : Path x₀ (F₁ ⟨x₀, hx₀⟩)) (M : Type v) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ (FundamentalGroup X x₀)) M] (ψ : M →+ M)
    (hψ : ∀ m : M, ψ m = gactHom
      (FundamentalGroup.fromPath
        ((Path.Homotopic.Quotient.mk ((Path.refl x₀).trans (G.evalAt ⟨x₀, hx₀⟩))).trans
          (Path.Homotopic.Quotient.mk η).symm)) m) :
    let jA : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let a₀ : ↥A := ⟨x₀, hx₀⟩
    let mA := pullbackModule jA a₀ M
    @IsEquivCoeff ↥A X _ _ F₁ a₀ x₀ η M _ mA M _ _ ψ := by
  intro jA a₀ mA γ m
  rw [hψ, hψ, @pullback_gact ↥A X _ _ jA a₀ M _ _ γ m,
    ← show pathConjHom jA (Path.refl x₀) γ = FundamentalGroup.map jA a₀ γ from
      pathConjHom_refl jA a₀ γ,
    ← pathConjHom_homotopy G (Path.refl x₀) γ, ← gactHom_mul,
    pathConjHom_change_path F₁ ((Path.refl x₀).trans (G.evalAt a₀)) η γ, gactHom_mul]

/-- Injectivity of `f_* : H_n(X, f^* L) → H_n(Y, L)` when `π₁(Y, f x₀)` acts on `L` through an
abelian group. -/
lemma localHomologyMap_injective {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y]
    [CWComplex (Set.univ : Set Y)] [ConnectedSpace Y] (f : C(X, Y))
    (hf : ∀ (K : Type u) [TopologicalSpace K] [T2Space K] [CWComplex (Set.univ : Set K)]
        [CWComplex.Finite (Set.univ : Set K)], Function.Bijective (freeHomotopyMap K f))
    (x₀ : X) (L : Type v) [AddCommGroup L]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Y (f x₀))) L]
    (hAb : ActsThroughAbelianGroup (FundamentalGroup Y (f x₀)) L) (n : ℕ) :
    Function.Injective (localHomologyMap f x₀ L n) := by
  have hpcX : PathConnectedSpace X := cw_pathConnectedSpace
  have hpcY : PathConnectedSpace Y := cw_pathConnectedSpace
  let y₀ : Y := f x₀
  let mX : Module (MonoidAlgebra ℤ (FundamentalGroup X x₀)) L := pullbackModule f x₀ L
  refine (injective_iff_map_eq_zero (localHomologyMap f x₀ L n)).mpr fun w hw => ?_
  obtain ⟨A, hx₀A, _, hCWA, hFinA, wA, hwA_eq⟩ :=
    @cycle_lift_to_finite_cw X _ _ _ _ x₀ L _ mX n w
  let a₀ : ↥A := ⟨x₀, hx₀A⟩
  let jA : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let mA : Module (MonoidAlgebra ℤ (FundamentalGroup ↥A a₀)) L :=
    @pullbackModule ↥A X _ _ jA a₀ L _ mX
  obtain ⟨⟨cA, hcA⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ wA
  have hboundY : localChainMap f x₀ L n (@localChainMap ↥A X _ _ jA a₀ L _ mX n cA) ∈
      localBoundaries Y y₀ L n := by
    have hwA_eq0 : @localHomologyMap ↥A X _ _ jA a₀ L _ mX n
        (QuotientAddGroup.mk ⟨cA, hcA⟩) = w := hwA_eq
    rw [← hwA_eq0] at hw
    have hq0 : ∀ (z : ↥(localCycles Y y₀ L n)),
        (QuotientAddGroup.mk'
          ((localBoundaries Y y₀ L n).comap (localCycles Y y₀ L n).subtype)) z = 0 →
        z.1 ∈ localBoundaries Y y₀ L n :=
      fun z h => (QuotientAddGroup.eq_zero_iff z).mp h
    exact hq0 _ hw
  rcases hboundY with ⟨bY, hbY⟩
  obtain ⟨Sb, hSb, hliftB⟩ := localChain_compact_support y₀ L bY
  have hAcomp : IsCompact A := by
    have _ : CompactSpace ↥A := @cw_isCompact_of_finite ↥A _ hCWA (by exact hFinA)
    simpa [jA] using isCompact_range jA.continuous
  obtain ⟨B, hy₀B, hSB, hpcB, hCWB, hFinB⟩ :=
    cw_compact_in_connected_finite y₀ (hSb.union (hAcomp.image f.continuous))
  let b₀ : ↥B := ⟨y₀, hy₀B⟩
  let iB : C(↥B, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let mB : Module (MonoidAlgebra ℤ (FundamentalGroup ↥B b₀)) L := pullbackModule iB b₀ L
  have hfAB : ∀ a : ↥A, f a.1 ∈ B := fun a => hSB (Or.inr ⟨a.1, a.2, rfl⟩)
  let g : C(↥A, ↥B) :=
    ⟨fun a => ⟨f a.1, hfAB a⟩, (f.continuous.comp jA.continuous).subtype_mk hfAB⟩
  have hfj_ig : f.comp jA = iB.comp g := rfl
  obtain ⟨bB, hbB⟩ := hliftB B hy₀B (Set.Subset.trans Set.subset_union_left hSB)
  have hId_g : @IsEquivCoeff ↥A ↥B _ _ g a₀ b₀ (Path.refl b₀) L _ mA L _ mB
      (AddMonoidHom.id L) := by
    intro γ l
    simp only [AddMonoidHom.id_apply]
    rw [@pullback_gact ↥A X _ _ jA a₀ L _ mX γ l,
      @pullback_gact X Y _ _ f x₀ L _ _ (FundamentalGroup.map jA a₀ γ) l,
      @pullback_gact ↥B Y _ _ iB b₀ L _ _ (pathConjHom g (Path.refl b₀) γ) l,
      show pathConjHom g (Path.refl b₀) γ = FundamentalGroup.map g a₀ γ from
        pathConjHom_refl g a₀ γ]
    have hfg : FundamentalGroup.map f x₀ (FundamentalGroup.map jA a₀ γ) =
        FundamentalGroup.map iB b₀ (FundamentalGroup.map g a₀ γ) := by
      change FundamentalGroup.fromPath ((γ.toPath.map jA).map f) =
        FundamentalGroup.fromPath ((γ.toPath.map g).map iB)
      exact (Path.Homotopic.Quotient.map_comp (p := γ.toPath) (f := jA) (g := f)).symm.trans
        (Path.Homotopic.Quotient.map_comp (p := γ.toPath) (f := g) (g := iB))
    rw [hfg]
  let wA₀ : @LocalHomology ↥A _ a₀ L _ mA n := QuotientAddGroup.mk ⟨cA, hcA⟩
  have hg_zero : @genHomologyMap ↥A ↥B _ _ g a₀ b₀ (Path.refl b₀) L _ mA L _ mB
      (AddMonoidHom.id L) hId_g n wA₀ = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨bB, ?_⟩
    apply @localChainMap_injective ↥B Y _ _ hpcB hpcY iB Subtype.val_injective b₀ L _ _ n
    refine (localChainMap_boundary_comm iB b₀ L n bB).trans
      ((congrArg _ (hbB : localChainMap iB b₀ L (n + 1) bB = bY)).trans (hbY.trans ?_))
    have hch : ∀ d : @LocalChain ↥A _ a₀ L _ mA n,
        localChainMap iB b₀ L n
          (@genChainMap ↥A ↥B _ _ g a₀ b₀ (Path.refl b₀) L _ mA L _ mB
            (AddMonoidHom.id L) hId_g n d) =
        localChainMap f x₀ L n (@localChainMap ↥A X _ _ jA a₀ L _ mX n d) := by
      intro d
      induction d using QuotientAddGroup.induction_on with | H x =>
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ =>
          change localChainMap iB b₀ L n
              (@genChainMap ↥A ↥B _ _ g a₀ b₀ (Path.refl b₀) L _ mA L _ mB
                (AddMonoidHom.id L) hId_g n ((QuotientAddGroup.mk' _) (u₁ + u₂))) =
            localChainMap f x₀ L n
              (@localChainMap ↥A X _ _ jA a₀ L _ mX n ((QuotientAddGroup.mk' _) (u₁ + u₂)))
          simp only [map_add]; exact congrArg₂ (· + ·) hu₁ hu₂
      | single s l =>
          change localChainMap iB b₀ L n
              (@genChainMap ↥A ↥B _ _ g a₀ b₀ (Path.refl b₀) L _ mA L _ mB
                (AddMonoidHom.id L) hId_g n ((QuotientAddGroup.mk' _) (Finsupp.single s l))) =
            localChainMap f x₀ L n
              (@localChainMap ↥A X _ _ jA a₀ L _ mX n
                ((QuotientAddGroup.mk' _) (Finsupp.single s l)))
          rw [@genChainMap_mk_single ↥A ↥B _ _ g a₀ b₀ (Path.refl b₀) L _ mA L _ mB
            (AddMonoidHom.id L) hId_g n s l]
          change (QuotientAddGroup.mk' _) (Finsupp.mapDomain (liftedSimplexMap iB b₀ n)
              (Finsupp.single _ l)) =
            (QuotientAddGroup.mk' _) (Finsupp.mapDomain (liftedSimplexMap f x₀ n)
              (Finsupp.mapDomain (liftedSimplexMap jA a₀ n) (Finsupp.single s l)))
          rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
          congr 2
          unfold liftedSimplexMap liftedSimplexTwist
          dsimp only [AddMonoidHom.id_apply]
          congr 1
          rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
          exact (Path.Homotopic.Quotient.map_comp (p := s.lift) (f := g) (g := iB)).symm.trans
            (Path.Homotopic.Quotient.map_comp (p := s.lift) (f := jA) (g := f))
    exact (hch cA).symm
  obtain ⟨qs, hqs⟩ := (@hf ↥B _ _ hCWB (by exact hFinB)).2 (Quot.mk _ iB)
  obtain ⟨s, rfl⟩ := Quot.exists_rep qs
  obtain ⟨H⟩ : (f.comp s).Homotopic iB :=
    (ContinuousMap.Homotopic.equivalence.quot_mk_eq_iff (f.comp s) iB).mp hqs
  have hf_sg : (f.comp (s.comp g)).Homotopic (f.comp jA) :=
    ⟨H.comp (ContinuousMap.Homotopy.refl g)⟩
  have hquotA : freeHomotopyMap ↥A f (Quot.mk _ jA) =
      freeHomotopyMap ↥A f (Quot.mk _ (s.comp g)) :=
    Quot.sound hf_sg.symm
  obtain ⟨G⟩ : jA.Homotopic (s.comp g) :=
    (ContinuousMap.Homotopic.equivalence.quot_mk_eq_iff jA (s.comp g)).mp
      ((@hf ↥A _ _ hCWA (by exact hFinA)).1 hquotA)
  let η : Path x₀ (s b₀) := @PathConnectedSpace.somePath X _ hpcX x₀ (s b₀)
  let ηf : Path y₀ ((f.comp s) b₀) := η.map f.continuous
  let μ₂ : FundamentalGroup Y y₀ :=
    FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk (ηf.trans (H.evalAt b₀))).trans
        (Path.Homotopic.Quotient.mk (Path.refl y₀)).symm)
  let δ : FundamentalGroup X x₀ :=
    FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk ((Path.refl x₀).trans (G.evalAt a₀))).trans
        (Path.Homotopic.Quotient.mk η).symm)
  let μ₁ : FundamentalGroup Y y₀ := FundamentalGroup.map f x₀ δ
  let τ : FundamentalGroup Y y₀ := μ₁ * μ₂
  have hId_jA : @IsEquivCoeff ↥A X _ _ jA a₀ x₀ (Path.refl x₀) L _ mA L _ mX
      (AddMonoidHom.id L) := fun γ l => by
    simp only [AddMonoidHom.id_apply]
    rw [show pathConjHom jA (Path.refl x₀) γ = FundamentalGroup.map jA a₀ γ from
      pathConjHom_refl jA a₀ γ]
    exact @pullback_gact ↥A X _ _ jA a₀ L _ mX γ l
  have hδ : (@gactHom (FundamentalGroup X x₀) _ L _ mX δ).comp (AddMonoidHom.id L) =
      gactHom μ₁ :=
    AddMonoidHom.ext fun l' => @pullback_gact X Y _ _ f x₀ L _ _ δ l'
  have hEq_sg1 : @IsEquivCoeff ↥A X _ _ (s.comp g) a₀ x₀ η L _ mA L _ mX (gactHom μ₁) :=
    @isEquivCoeff_homotopy_pullback X _ x₀ A hx₀A (s.comp g) G η L _ mX (gactHom μ₁)
      fun l => (@pullback_gact X Y _ _ f x₀ L _ _ δ l).symm
  have hw_step1 : w =
      @genHomologyMap ↥A X _ _ (s.comp g) a₀ x₀ η L _ mA L _ mX
        (gactHom μ₁) hEq_sg1 n wA₀ := by
    have hwA_eq' : @localHomologyMap ↥A X _ _ jA a₀ L _ mX n wA₀ = w := hwA_eq
    have hloc := @genHomologyMap_eq_localHomologyMap ↥A X _ _ jA a₀ L _ mX n wA₀
    have hhom := @genHomologyMap_homotopy ↥A X _ _ jA (s.comp g) G a₀ x₀ (Path.refl x₀) η
      L _ mA L _ mX (AddMonoidHom.id L) hId_jA n wA₀
    refine hwA_eq'.symm.trans (hloc.symm.trans (hhom.trans ?_))
    exact @genHomologyMap_path_eq ↥A X _ _ (s.comp g) a₀ x₀ η η rfl L _ mA L _ mX
      _ (gactHom μ₁) hδ _ hEq_sg1 n wA₀
  have hEq_s2 : @IsEquivCoeff ↥B X _ _ s b₀ x₀ η L _ mB L _ mX (gactHom μ₂⁻¹) :=
    isEquivCoeff_section f x₀ B hy₀B s H η L
  have hEq_τ : @IsEquivCoeff X X _ _ (ContinuousMap.id X) x₀ x₀ (Path.refl x₀) L _ mX L _ mX
      (gactHom τ) := by
    intro γ l
    rw [show pathConjHom (ContinuousMap.id X) (Path.refl x₀) γ =
      FundamentalGroup.map (ContinuousMap.id X) x₀ γ from
        pathConjHom_refl (ContinuousMap.id X) x₀ γ]
    have hγ : FundamentalGroup.map (ContinuousMap.id X) x₀ γ = γ :=
      Path.Homotopic.Quotient.ind (motive := fun q => q.map (ContinuousMap.id X) = q)
        (fun _ => rfl) γ.toPath
    rw [hγ, @pullback_gact X Y _ _ f x₀ L _ _ γ l,
      @pullback_gact X Y _ _ f x₀ L _ _ γ (gactHom τ l)]
    exact gactHom_comm_of_abelian hAb τ (FundamentalGroup.map f x₀ γ) l
  have hτ_s : @genHomologyMap X X _ _ (ContinuousMap.id X) x₀ x₀ (Path.refl x₀) L _ mX L _ mX
      (gactHom τ) hEq_τ n
      (@genHomologyMap ↥B X _ _ s b₀ x₀ η L _ mB L _ mX (gactHom μ₂⁻¹) hEq_s2 n
        (@genHomologyMap ↥A ↥B _ _ g a₀ b₀ (Path.refl b₀) L _ mA L _ mB
          (AddMonoidHom.id L) hId_g n wA₀)) =
      @genHomologyMap ↥A X _ _ (s.comp g) a₀ x₀ η L _ mA L _ mX
        (gactHom μ₁) hEq_sg1 n wA₀ := by
    have hc1 := @genHomologyMap_comp ↥A ↥B X _ _ _ s g a₀ b₀ x₀ η (Path.refl b₀)
      L _ mA L _ mB L _ mX (gactHom μ₂⁻¹) hEq_s2 (AddMonoidHom.id L) hId_g n wA₀
    have hEq_12 : @IsEquivCoeff ↥A X _ _ (s.comp g) a₀ x₀
        (η.trans ((Path.refl b₀).map s.continuous)) L _ mA L _ mX
        ((gactHom μ₂⁻¹).comp (AddMonoidHom.id L)) := fun γ l => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hId_g γ l, hEq_s2, pathConjHom_comp]
    have hc2 := @genHomologyMap_comp ↥A X X _ _ _ (ContinuousMap.id X) (s.comp g) a₀ x₀ x₀
      (Path.refl x₀) (η.trans ((Path.refl b₀).map s.continuous))
      L _ mA L _ mX L _ mX (gactHom τ) hEq_τ
      ((gactHom μ₂⁻¹).comp (AddMonoidHom.id L)) hEq_12 n wA₀
    refine (congrArg _ hc1).trans (hc2.trans ?_)
    have hpeq : Path.Homotopic.Quotient.mk
        ((Path.refl x₀).trans
          ((η.trans ((Path.refl b₀).map s.continuous)).map (ContinuousMap.id X).continuous)) =
        Path.Homotopic.Quotient.mk η := by
      have hsame : (Path.refl x₀).trans
          ((η.trans ((Path.refl b₀).map s.continuous)).map (ContinuousMap.id X).continuous) =
          (Path.refl x₀).trans (η.trans (Path.refl (s b₀))) := by
        ext; rfl
      exact (congrArg Path.Homotopic.Quotient.mk hsame).trans
        ((Path.Homotopic.Quotient.refl_trans _).trans
          (Path.Homotopic.Quotient.trans_refl (Path.Homotopic.Quotient.mk η)))
    have hcoeff : (gactHom τ).comp ((gactHom μ₂⁻¹).comp (AddMonoidHom.id L)) = gactHom μ₁ := by
      ext l
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, ← gactHom_mul, τ,
        mul_assoc, mul_inv_cancel, mul_one]
    exact @genHomologyMap_path_eq ↥A X _ _ (s.comp g) a₀ x₀ _ η hpeq L _ mA L _ mX
      _ (gactHom μ₁) hcoeff _ hEq_sg1 n wA₀
  rw [hw_step1, ← hτ_s, hg_zero, map_zero, map_zero]

end

end Mo151031

/-- Affirmative solution to MathOverflow 151031: every map of connected CW complexes inducing
bijections on free homotopy classes from all finite CW complexes induces isomorphisms on singular
homology with every abelian local coefficient system in every degree. -/
theorem OMA.solution : type_of% @OMA.S_mo_151031.main := by
  intro X Y _ _ _ _ _ _ _ _ f hf x₀ L _ _ hAb n
  exact ⟨Mo151031.localHomologyMap_injective f hf x₀ L hAb n,
    Mo151031.localHomologyMap_surjective f hf x₀ L n⟩
