import OMAStatements.S_mo_347647
import Mathlib

/-!
# Proof for MO 347647: Tensor Product of Injective and Projective Resolutions

This file proves `OMA.S_mo_347647.main` in two self-contained parts:
1. For injective resolutions `E₁` of `M` over `A` and `E₂` of `N` over `Aᵐᵒᵖ`, each term
   `(tensorCochain E₁ E₂).obj n` is injective over `A ⊗[k] Aᵐᵒᵖ` (via coinduced modules
   `Coind k R V` and the finite `k`-basis isomorphism), and the total cochain complex is exact
   (via explicit `k`-linear contracting homotopies of `E₁` and `E₂`).
2. For projective resolutions `P₁` of `M` over `A` and `P₂` of `N` over `Aᵐᵒᵖ`, each term
   `(tensorChain P₁ P₂).obj n` is projective over `A ⊗[k] Aᵐᵒᵖ` (via `Module.Projective.mk`
   lifting sections along `Finsupp`), and the total chain complex is exact (via explicit
   `k`-linear contracting homotopies of `P₁` and `P₂`).
-/

namespace OMA.P_mo_347647

open scoped TensorProduct
open OMA.S_mo_347647

universe u

private lemma tbExt {k A B X Y : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module A X] [Module B Y]
    [IsScalarTower k A X] [IsScalarTower k B Y]
    {z w : TensorBimod k A B X Y} (h : z.toTensor = w.toTensor) : z = w := by
  cases z; cases w; cases h; rfl

@[local simp]
private lemma tb_toTensor_zero {k A B X Y : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module A X] [Module B Y]
    [IsScalarTower k A X] [IsScalarTower k B Y] :
    (0 : TensorBimod k A B X Y).toTensor = 0 := rfl

@[local simp]
private lemma tb_toTensor_add {k A B X Y : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module A X] [Module B Y]
    [IsScalarTower k A X] [IsScalarTower k B Y] (z w : TensorBimod k A B X Y) :
    (z + w).toTensor = z.toTensor + w.toTensor := rfl

@[local simp]
private lemma tb_toTensor_smul_k {k A B X Y : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module A X] [Module B Y]
    [IsScalarTower k A X] [IsScalarTower k B Y] (c : k) (z : TensorBimod k A B X Y) :
    (c • z).toTensor = c • z.toTensor := rfl

@[local simp]
private lemma tb_mk_add {k A B X Y : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module A X] [Module B Y]
    [IsScalarTower k A X] [IsScalarTower k B Y] (u v : X ⊗[k] Y) :
    (⟨u + v⟩ : TensorBimod k A B X Y) = ⟨u⟩ + ⟨v⟩ := rfl

@[local simp]
private lemma tb_mk_zero {k A B X Y : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module A X] [Module B Y]
    [IsScalarTower k A X] [IsScalarTower k B Y] :
    (⟨0⟩ : TensorBimod k A B X Y) = 0 := rfl

@[local simp]
private lemma tb_smul_tmul {k A B X Y : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module A X] [Module B Y]
    [IsScalarTower k A X] [IsScalarTower k B Y] (a : A) (b : B) (x : X) (y : Y) :
    (a ⊗ₜ[k] b) • (⟨x ⊗ₜ[k] y⟩ : TensorBimod k A B X Y) = ⟨(a • x) ⊗ₜ[k] (b • y)⟩ := by
  apply tbExt
  change bimodActionHom k A B X Y (a ⊗ₜ[k] b) (x ⊗ₜ[k] y) = (a • x) ⊗ₜ[k] (b • y)
  simp [bimodActionHom, leftActionHom, rightActionHom]

@[local simp]
private lemma tb_map_mk_tmul {k A B X Y X' Y' : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
    [Module A X] [Module B Y] [IsScalarTower k A X] [IsScalarTower k B Y]
    [AddCommGroup X'] [AddCommGroup Y'] [Module k X'] [Module k Y']
    [Module A X'] [Module B Y'] [IsScalarTower k A X'] [IsScalarTower k B Y']
    (f : X →ₗ[A] X') (g : Y →ₗ[B] Y') (x : X) (y : Y) :
    TensorBimod.map f g (⟨x ⊗ₜ[k] y⟩ : TensorBimod k A B X Y) = ⟨f x ⊗ₜ[k] g y⟩ := rfl

private lemma totalCochainDiffAmbient_single {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ) (pq : ℕ × ℕ)
    (z : TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)) :
    totalCochainDiffAmbient E₁ E₂ (DFinsupp.single pq z) =
      DFinsupp.single (pq.1 + 1, pq.2) (TensorBimod.map (E₁.d pq.1) LinearMap.id z) +
      ((-1 : ℤ) ^ pq.1) •
        DFinsupp.single (pq.1, pq.2 + 1) (TensorBimod.map LinearMap.id (E₂.d pq.2) z) := by
  simp [totalCochainDiffAmbient]

private lemma totalChainDiffAmbient_single {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ) (pq : ℕ × ℕ)
    (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2)) :
    totalChainDiffAmbient P₁ P₂ (DFinsupp.single pq z) =
      totalChainHorizSingle P₁ P₂ pq z + totalChainVertSingle P₁ P₂ pq z := by
  simp [totalChainDiffAmbient]

section RetractsAndDirectSums

/-- Transfer `Module.Injective` along a linear equivalence. -/
private lemma injective_of_equiv {R : Type u} [Ring R]
    {P Q : Type u} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
    (e : P ≃ₗ[R] Q) (hP : Module.Injective R P) : Module.Injective R Q := by
  refine Module.Injective.mk fun X Y _ _ _ _ f hf g => ?_
  obtain ⟨h, hh⟩ := hP.out f hf (e.symm.toLinearMap.comp g)
  refine ⟨e.toLinearMap.comp h, fun x => ?_⟩
  simp [hh x]

/-- Transfer `Module.Injective` to a direct summand / retract. -/
private lemma injective_of_retract {R : Type u} [Ring R]
    {P Q : Type u} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
    (i : Q →ₗ[R] P) (r : P →ₗ[R] Q) (hri : r.comp i = LinearMap.id)
    (hP : Module.Injective R P) : Module.Injective R Q := by
  refine Module.Injective.mk fun X Y _ _ _ _ f hf g => ?_
  obtain ⟨h, hh⟩ := hP.out f hf (i.comp g)
  refine ⟨r.comp h, fun x => ?_⟩
  have h1 : r (h (f x)) = r (i (g x)) := congrArg r (hh x)
  have h2 : r (i (g x)) = g x := congrArg (fun φ : Q →ₗ[R] Q => φ (g x)) hri
  exact h1.trans h2

/-- Products of injective modules over a `Type` index are injective. -/
private lemma pi_injective {R : Type u} [Ring R] {ι : Type}
    (F : ι → Type u) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (hF : ∀ i, Module.Injective R (F i)) : Module.Injective R (∀ i, F i) := by
  refine Module.Injective.mk fun X Y _ _ _ _ f hf g => ?_
  let comp : ∀ i, X →ₗ[R] F i := fun i =>
    { toFun x := g x i
      map_add' x y := congrFun (map_add g x y) i
      map_smul' r x := congrFun (map_smul g r x) i }
  choose h hh using fun i => (hF i).out f hf (comp i)
  refine ⟨LinearMap.pi h, fun x => funext fun i => ?_⟩
  exact hh i x

private lemma linearCombination_lmapDomain {R : Type u} [Ring R]
    {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
    (r : P →ₗ[R] Q) (t : P →₀ R) :
    Finsupp.linearCombination R id (Finsupp.lmapDomain R R r t) =
      r (Finsupp.linearCombination R id t) := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb =>
    rw [map_add, map_add, map_add, iha, ihb, map_add]
  | single p c =>
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Transfer `Module.Projective` to a retract. -/
private lemma projective_of_retract {R : Type u} [Ring R]
    {P Q : Type u} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
    (i : Q →ₗ[R] P) (r : P →ₗ[R] Q) (hri : r.comp i = LinearMap.id)
    (hP : Module.Projective R P) : Module.Projective R Q := by
  obtain ⟨s, hs⟩ := hP.out
  refine Module.Projective.mk ⟨(Finsupp.lmapDomain R R r).comp (s.comp i), fun q => ?_⟩
  change Finsupp.linearCombination R id (Finsupp.lmapDomain R R r (s (i q))) = q
  rw [linearCombination_lmapDomain, hs (i q)]
  exact congrArg (fun φ : Q →ₗ[R] Q => φ q) hri

/-- Transfer `Module.Projective` along a linear equivalence. -/
private lemma projective_of_equiv {R : Type u} [Ring R]
    {P Q : Type u} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
    (e : P ≃ₗ[R] Q) (hP : Module.Projective R P) : Module.Projective R Q :=
  projective_of_retract e.symm.toLinearMap e.toLinearMap
    (by ext x; simp) hP

/-- Finite direct sums (`Pi`) of projective modules are projective. -/
private lemma pi_projective {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → Type u) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (hF : ∀ i, Module.Projective R (F i)) : Module.Projective R (∀ i, F i) := by
  choose s hs using fun i => (hF i).out
  refine Module.Projective.mk
    ⟨∑ i : ι, (Finsupp.lmapDomain R R (LinearMap.single R F i)).comp ((s i).comp (LinearMap.proj i)),
      fun x => ?_⟩
  change Finsupp.linearCombination R id
    ((∑ i : ι, (Finsupp.lmapDomain R R (LinearMap.single R F i)).comp
      ((s i).comp (LinearMap.proj i))) x) = x
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.proj_apply]
  have hterm : ∀ i : ι,
      Finsupp.linearCombination R id (Finsupp.lmapDomain R R (LinearMap.single R F i) (s i (x i))) =
        LinearMap.single R F i (x i) := fun i => by
    rw [linearCombination_lmapDomain, hs i (x i)]
  simp only [hterm]
  ext j
  simp [Finset.sum_apply, LinearMap.single_apply]

/-- `k`-linear functoriality on `TensorBimod`. -/
private noncomputable def bimodMapK {k A B X Y X' Y' : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
    [Module A X] [Module B Y] [IsScalarTower k A X] [IsScalarTower k B Y]
    [AddCommGroup X'] [AddCommGroup Y'] [Module k X'] [Module k Y']
    [Module A X'] [Module B Y'] [IsScalarTower k A X'] [IsScalarTower k B Y']
    (f : X →ₗ[k] X') (g : Y →ₗ[k] Y') :
    TensorBimod k A B X Y →ₗ[k] TensorBimod k A B X' Y' where
  toFun z := ⟨TensorProduct.map f g z.toTensor⟩
  map_add' _ _ := by apply tbExt; simp
  map_smul' _ _ := by apply tbExt; simp

private lemma bimodMapK_mk_tmul {k A B X Y X' Y' : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
    [Module A X] [Module B Y] [IsScalarTower k A X] [IsScalarTower k B Y]
    [AddCommGroup X'] [AddCommGroup Y'] [Module k X'] [Module k Y']
    [Module A X'] [Module B Y'] [IsScalarTower k A X'] [IsScalarTower k B Y']
    (f : X →ₗ[k] X') (g : Y →ₗ[k] Y') (x : X) (y : Y) :
    bimodMapK f g (⟨x ⊗ₜ[k] y⟩ : TensorBimod k A B X Y) = ⟨f x ⊗ₜ[k] g y⟩ := rfl

end RetractsAndDirectSums

section CoinducedInjectives

/-- Wrapper around `R →ₗ[k] V` equipped with the coinduced left `R`-module structure
`(r • φ) s = φ (s * r)`. -/
private structure Coind (k R V : Type u) [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] where
  toFun : R →ₗ[k] V

namespace Coind

variable {k R V : Type u} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]

private lemma coindExt {f g : Coind k R V} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

instance instZero : Zero (Coind k R V) := ⟨⟨0⟩⟩
instance instAdd : Add (Coind k R V) := ⟨fun f g => ⟨f.toFun + g.toFun⟩⟩
instance instNeg : Neg (Coind k R V) := ⟨fun f => ⟨-f.toFun⟩⟩
instance instSub : Sub (Coind k R V) := ⟨fun f g => ⟨f.toFun - g.toFun⟩⟩
instance instSMulNat : SMul ℕ (Coind k R V) := ⟨fun n f => ⟨n • f.toFun⟩⟩
instance instSMulInt : SMul ℤ (Coind k R V) := ⟨fun n f => ⟨n • f.toFun⟩⟩
instance instSMulK : SMul k (Coind k R V) := ⟨fun c f => ⟨c • f.toFun⟩⟩

instance instSMulR : SMul R (Coind k R V) :=
  ⟨fun r f => ⟨{
    toFun s := f.toFun (s * r)
    map_add' s₁ s₂ := by simp [add_mul, map_add]
    map_smul' c s := by simp [map_smul] }⟩⟩

private lemma toFun_zero : (0 : Coind k R V).toFun = 0 := rfl
private lemma toFun_add (f g : Coind k R V) : (f + g).toFun = f.toFun + g.toFun := rfl
private lemma toFun_smul_k (c : k) (f : Coind k R V) : (c • f).toFun = c • f.toFun := rfl

instance instAddCommGroup : AddCommGroup (Coind k R V) :=
  Function.Injective.addCommGroup Coind.toFun (fun _ _ h => coindExt h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleK : Module k (Coind k R V) :=
  Function.Injective.module k
    { toFun := Coind.toFun, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => coindExt h) (fun _ _ => rfl)

instance instModuleR : Module R (Coind k R V) where
  one_smul f := coindExt (by ext s; simp [HSMul.hSMul, SMul.smul])
  mul_smul r₁ r₂ f := coindExt (by ext s; simp [HSMul.hSMul, SMul.smul, mul_assoc])
  smul_zero r := coindExt (by ext s; simp [HSMul.hSMul, SMul.smul, toFun_zero])
  smul_add r f g := coindExt (by ext s; simp [HSMul.hSMul, SMul.smul, toFun_add])
  add_smul r₁ r₂ f := coindExt (by ext s; simp [HSMul.hSMul, SMul.smul, mul_add, map_add, toFun_add])
  zero_smul f := coindExt (by
    ext s
    change f.toFun (s * 0) = (0 : Coind k R V).toFun s
    simp [toFun_zero])

instance instIsScalarTower : IsScalarTower k R (Coind k R V) where
  smul_assoc c r f := coindExt (by
    ext s
    change f.toFun (s * (c • r)) = c • f.toFun (s * r)
    rw [mul_smul_comm, map_smul])

private lemma toFun_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Coind k R V) :
    (∑ i ∈ s, f i).toFun = ∑ i ∈ s, (f i).toFun := by
  induction s using Finset.induction with
  | empty => simp [toFun_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, toFun_add, ih]

end Coind

/-- Over a field `k`, every injective `k`-linear map `f : X →ₗ[k] Y` admits a `k`-linear left inverse. -/
private lemma exists_k_leftInverse {k : Type u} [Field k]
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
    (f : X →ₗ[k] Y) (hf : Function.Injective f) :
    ∃ q : Y →ₗ[k] X, ∀ x : X, q (f x) = x := by
  let K : Submodule k Y := LinearMap.range f
  obtain ⟨W, hKW⟩ := K.exists_isCompl
  let proj : Y →ₗ[k] K := Submodule.projectionOnto K W hKW
  let e : X ≃ₗ[k] K := LinearEquiv.ofInjective f hf
  refine ⟨e.symm.toLinearMap.comp proj, fun x => ?_⟩
  have hmem : f x ∈ K := ⟨x, rfl⟩
  have hproj : proj (f x) = ⟨f x, hmem⟩ :=
    Submodule.projectionOnto_apply_left hKW ⟨f x, hmem⟩
  change e.symm (proj (f x)) = x
  rw [hproj]
  exact e.symm_apply_apply x

/-- Over a field `k`, `Coind k R V` is an injective `R`-module for any `k`-vector space `V`. -/
private lemma coind_injective {k R V : Type u} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] : Module.Injective R (Coind k R V) := by
  refine Module.Injective.mk fun X Y _ _ _ _ f hf g => ?_
  let : Module k X := Module.compHom X (algebraMap k R)
  let : Module k Y := Module.compHom Y (algebraMap k R)
  have : IsScalarTower k R X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k R Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let fK : X →ₗ[k] Y :=
    { toFun := f
      map_add' := f.map_add
      map_smul' c x := by
        change f (algebraMap k R c • x) = algebraMap k R c • f x
        exact f.map_smul _ _ }
  obtain ⟨q, hq⟩ := exists_k_leftInverse fK hf
  let g₀ : X →ₗ[k] V :=
    { toFun x := (g x).toFun 1
      map_add' x₁ x₂ := by
        rw [map_add, Coind.toFun_add]
        rfl
      map_smul' c x := by
        dsimp
        have h1 : (g (c • x)).toFun 1 = (g (algebraMap k R c • x)).toFun 1 := rfl
        rw [h1, map_smul, algebraMap_smul]
        rfl }
  let h₀ : Y →ₗ[k] V := g₀.comp q
  refine ⟨{
    toFun y := ⟨{
      toFun r := h₀ (r • y)
      map_add' r₁ r₂ := by simp [add_smul, map_add]
      map_smul' c r := by simp [smul_assoc, map_smul] }⟩
    map_add' y₁ y₂ := Coind.coindExt (by
      ext r
      change h₀ (r • (y₁ + y₂)) = h₀ (r • y₁) + h₀ (r • y₂)
      simp [smul_add, map_add])
    map_smul' r₁ y := Coind.coindExt (by
      ext r₂
      change h₀ (r₂ • (r₁ • y)) = h₀ ((r₂ * r₁) • y)
      rw [mul_smul]) }, fun x => Coind.coindExt (by
  ext r
  change h₀ (r • f x) = (g x).toFun r
  rw [← map_smul f r x]
  dsimp [h₀]
  have hqx : q (f (r • x)) = r • x := hq (r • x)
  rw [hqx]
  change (g (r • x)).toFun 1 = (g x).toFun r
  rw [map_smul]
  change (g x).toFun (1 * r) = (g x).toFun r
  rw [one_mul])⟩

/-- Any `R`-module `E` embeds `R`-linearly into `Coind k R E`; hence if `E` is injective,
`E` is an `R`-linear retract of `Coind k R E`. -/
private lemma injective_retract_coind {k R E : Type u} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]
    (hE : Module.Injective R E) :
    ∃ (i : E →ₗ[R] Coind k R E) (r : Coind k R E →ₗ[R] E), r.comp i = LinearMap.id := by
  let i : E →ₗ[R] Coind k R E :=
    { toFun x := ⟨{
        toFun s := s • x
        map_add' s₁ s₂ := add_smul s₁ s₂ x
        map_smul' c s := smul_assoc c s x }⟩
      map_add' x₁ x₂ := Coind.coindExt (by
        ext s
        change s • (x₁ + x₂) = s • x₁ + s • x₂
        simp [smul_add])
      map_smul' a x := Coind.coindExt (by
        ext s
        change s • (a • x) = (s * a) • x
        rw [mul_smul]) }
  have hi : Function.Injective i := fun x₁ x₂ h => by
    have h1 : (i x₁).toFun 1 = (i x₂).toFun 1 := congrArg (fun f => f.toFun 1) h
    simpa [i] using h1
  obtain ⟨r, hr⟩ := hE.out i hi LinearMap.id
  exact ⟨i, r, LinearMap.ext hr⟩

private lemma basis_sum_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {k A : Type u} [Field k]
    [AddCommGroup A] [Module k A] (b : Module.Basis ι k A) (a : A) :
    (∑ i : ι, b.coord i a • b i) = a := by
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ i : ι, (b.repr (b.coord i a • b i)) j = if i = j then b.coord j a else 0 := by
    intro i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp [Module.Basis.coord_apply]
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private noncomputable def coindPsi0 (k A B E₁ E₂ : Type u) [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂] :
    (Coind k A E₁) →ₗ[k] (Coind k B E₂) →ₗ[k] ((A ⊗[k] B) →ₗ[k] (E₁ ⊗[k] E₂)) where
  toFun f :=
    { toFun g := TensorProduct.map f.toFun g.toFun
      map_add' g₁ g₂ := by ext a b; simp [Coind.toFun_add, TensorProduct.tmul_add]
      map_smul' c g := by ext a b; simp [Coind.toFun_smul_k, TensorProduct.tmul_smul] }
  map_add' f₁ f₂ := by ext g a b; simp [Coind.toFun_add, TensorProduct.add_tmul]
  map_smul' c f := by ext g a b; simp [Coind.toFun_smul_k, TensorProduct.smul_tmul']

private noncomputable def coindPsiL (k A B E₁ E₂ : Type u) [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂] :
    (Coind k A E₁ ⊗[k] Coind k B E₂) →ₗ[k] ((A ⊗[k] B) →ₗ[k] (E₁ ⊗[k] E₂)) :=
  TensorProduct.lift (coindPsi0 k A B E₁ E₂)

private lemma coindPsiL_tmul {k A B E₁ E₂ : Type u} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂]
    (f : Coind k A E₁) (g : Coind k B E₂) (a : A) (b : B) :
    coindPsiL k A B E₁ E₂ (f ⊗ₜ[k] g) (a ⊗ₜ[k] b) = f.toFun a ⊗ₜ[k] g.toFun b := by
  simp [coindPsiL, coindPsi0]

private lemma coindPsi_tmul_smul {k A B E₁ E₂ : Type u} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂]
    (a₁ : A) (b₁ : B) (t : Coind k A E₁ ⊗[k] Coind k B E₂) :
    coindPsiL k A B E₁ E₂ ((a₁ ⊗ₜ[k] b₁) • (⟨t⟩ :
      TensorBimod k A B (Coind k A E₁) (Coind k B E₂))).toTensor =
      ((a₁ ⊗ₜ[k] b₁) • (⟨coindPsiL k A B E₁ E₂ t⟩ :
        Coind k (A ⊗[k] B) (E₁ ⊗[k] E₂))).toFun := by
  induction t using TensorProduct.induction_on with
  | zero =>
    change 0 = ((a₁ ⊗ₜ[k] b₁) • (0 : Coind k (A ⊗[k] B) (E₁ ⊗[k] E₂))).toFun
    rw [smul_zero, Coind.toFun_zero]
  | tmul f g =>
    apply TensorProduct.ext'
    intro a₂ b₂
    change coindPsiL k A B E₁ E₂ ((a₁ ⊗ₜ[k] b₁) • (⟨f ⊗ₜ[k] g⟩ :
      TensorBimod k A B (Coind k A E₁) (Coind k B E₂))).toTensor (a₂ ⊗ₜ[k] b₂) =
      coindPsiL k A B E₁ E₂ (f ⊗ₜ[k] g) ((a₂ ⊗ₜ[k] b₂) * (a₁ ⊗ₜ[k] b₁))
    rw [tb_smul_tmul (k := k), Algebra.TensorProduct.tmul_mul_tmul, coindPsiL_tmul,
      coindPsiL_tmul]
    rfl
  | add u v ihu ihv =>
    rw [tb_mk_add, smul_add, tb_toTensor_add, map_add, ihu, ihv,
      ← Coind.toFun_add, ← smul_add, map_add]
    rfl

private noncomputable def coindPsi (k A B E₁ E₂ : Type u) [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂] :
    TensorBimod k A B (Coind k A E₁) (Coind k B E₂) →ₗ[A ⊗[k] B]
      Coind k (A ⊗[k] B) (E₁ ⊗[k] E₂) where
  toFun z := ⟨coindPsiL k A B E₁ E₂ z.toTensor⟩
  map_add' z w := Coind.coindExt (by ext s; simp [Coind.toFun_add])
  map_smul' r z := by
    dsimp
    induction r using TensorProduct.induction_on with
    | zero => apply Coind.coindExt; ext s; simp [Coind.toFun_zero]
    | tmul a₁ b₁ =>
      obtain ⟨t⟩ := z
      exact Coind.coindExt (coindPsi_tmul_smul a₁ b₁ t)
    | add r₁ r₂ ih₁ ih₂ =>
      have hadd : ((r₁ + r₂) • z).toTensor = (r₁ • z).toTensor + (r₂ • z).toTensor := by
        rw [add_smul, tb_toTensor_add]
      have h₁ := congrArg Coind.toFun ih₁
      have h₂ := congrArg Coind.toFun ih₂
      apply Coind.coindExt
      change coindPsiL k A B E₁ E₂ ((r₁ + r₂) • z).toTensor =
        ((r₁ + r₂) • (⟨coindPsiL k A B E₁ E₂ z.toTensor⟩ :
          Coind k (A ⊗[k] B) (E₁ ⊗[k] E₂))).toFun
      rw [hadd, map_add, add_smul, Coind.toFun_add]
      exact congrArg₂ (· + ·) h₁ h₂

private noncomputable def coindElemMap {k A B E₁ E₂ : Type u} [Field k]
    [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂]
    {ι₁ ι₂ : Type} (b₁ : Module.Basis ι₁ k A) (b₂ : Module.Basis ι₂ k B)
    (i : ι₁) (j : ι₂) :
    (E₁ ⊗[k] E₂) →ₗ[k] (Coind k A E₁ ⊗[k] Coind k B E₂) :=
  TensorProduct.lift
    { toFun x :=
        { toFun y :=
            ⟨(b₁.coord i).smulRight x⟩ ⊗ₜ[k] ⟨(b₂.coord j).smulRight y⟩
          map_add' y₁ y₂ := by
            have hlin : (⟨(b₂.coord j).smulRight (y₁ + y₂)⟩ : Coind k B E₂) =
                ⟨(b₂.coord j).smulRight y₁⟩ + ⟨(b₂.coord j).smulRight y₂⟩ := Coind.coindExt (by
              ext b
              change b₂.coord j b • (y₁ + y₂) = b₂.coord j b • y₁ + b₂.coord j b • y₂
              exact smul_add _ _ _)
            rw [hlin, TensorProduct.tmul_add]
          map_smul' c y := by
            have hlin : (⟨(b₂.coord j).smulRight (c • y)⟩ : Coind k B E₂) =
                c • ⟨(b₂.coord j).smulRight y⟩ := Coind.coindExt (by
              ext b
              change b₂.coord j b • (c • y) = c • (b₂.coord j b • y)
              exact smul_comm _ _ _)
            rw [hlin, TensorProduct.tmul_smul]
            rfl }
      map_add' x₁ x₂ := by
        apply LinearMap.ext
        intro y
        dsimp
        have hlin : (⟨(b₁.coord i).smulRight (x₁ + x₂)⟩ : Coind k A E₁) =
            ⟨(b₁.coord i).smulRight x₁⟩ + ⟨(b₁.coord i).smulRight x₂⟩ := Coind.coindExt (by
          ext a
          change b₁.coord i a • (x₁ + x₂) = b₁.coord i a • x₁ + b₁.coord i a • x₂
          exact smul_add _ _ _)
        rw [hlin, TensorProduct.add_tmul]
      map_smul' c x := by
        apply LinearMap.ext
        intro y
        dsimp
        have hlin : (⟨(b₁.coord i).smulRight (c • x)⟩ : Coind k A E₁) =
            c • ⟨(b₁.coord i).smulRight x⟩ := Coind.coindExt (by
          ext a
          change b₁.coord i a • (c • x) = c • (b₁.coord i a • x)
          exact smul_comm _ _ _)
        rw [hlin, TensorProduct.smul_tmul'] }

/-- Finite-dimensionality gives the `(A ⊗[k] B)`-linear equivalence
`TensorBimod k A B (Coind k A E₁) (Coind k B E₂) ≃ₗ[A ⊗[k] B] Coind k (A ⊗[k] B) (E₁ ⊗[k] E₂)`. -/
private noncomputable def tensorCoindEquiv {k A B E₁ E₂ : Type u} [Field k]
    [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    [FiniteDimensional k A] [FiniteDimensional k B]
    [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂] :
    TensorBimod k A B (Coind k A E₁) (Coind k B E₂) ≃ₗ[A ⊗[k] B]
      Coind k (A ⊗[k] B) (E₁ ⊗[k] E₂) := by
  let b₁ := Module.finBasis k A
  let b₂ := Module.finBasis k B
  let Ψ := coindPsi k A B E₁ E₂
  let elemMap := coindElemMap (E₁ := E₁) (E₂ := E₂) b₁ b₂
  let Θ (h : Coind k (A ⊗[k] B) (E₁ ⊗[k] E₂)) :
      TensorBimod k A B (Coind k A E₁) (Coind k B E₂) :=
    ⟨∑ i, ∑ j, elemMap i j (h.toFun (b₁ i ⊗ₜ[k] b₂ j))⟩
  have hleft : ∀ z, Θ (Ψ z) = z := by
    intro z
    obtain ⟨t⟩ := z
    apply tbExt
    change ∑ i, ∑ j, elemMap i j (coindPsiL k A B E₁ E₂ t (b₁ i ⊗ₜ[k] b₂ j)) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      have helem : ∀ i j,
          elemMap i j (coindPsiL k A B E₁ E₂ (f ⊗ₜ[k] g) (b₁ i ⊗ₜ[k] b₂ j)) =
            ⟨(b₁.coord i).smulRight (f.toFun (b₁ i))⟩ ⊗ₜ[k]
              ⟨(b₂.coord j).smulRight (g.toFun (b₂ j))⟩ := fun i j => by
        simp [elemMap, coindElemMap, coindPsiL_tmul]
      simp only [helem, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
      have hf_eq : (∑ i, (⟨(b₁.coord i).smulRight (f.toFun (b₁ i))⟩ : Coind k A E₁)) = f := by
        apply Coind.coindExt
        ext a
        rw [Coind.toFun_sum]
        simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
        have hlin : (∑ i, b₁.coord i a • f.toFun (b₁ i)) =
            f.toFun (∑ i, b₁.coord i a • b₁ i) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => (f.toFun.map_smul (b₁.coord i a) (b₁ i)).symm
        rw [hlin, basis_sum_coord b₁ a]
      have hg_eq : (∑ j, (⟨(b₂.coord j).smulRight (g.toFun (b₂ j))⟩ : Coind k B E₂)) = g := by
        apply Coind.coindExt
        ext b
        rw [Coind.toFun_sum]
        simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
        have hlin : (∑ j, b₂.coord j b • g.toFun (b₂ j)) =
            g.toFun (∑ j, b₂.coord j b • b₂ j) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => (g.toFun.map_smul (b₂.coord j b) (b₂ j)).symm
        rw [hlin, basis_sum_coord b₂ b]
      rw [hf_eq, hg_eq]
    | add u v ihu ihv =>
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      rw [ihu, ihv]
  have hright : ∀ h, Ψ (Θ h) = h := by
    intro h
    have hsingle : ∀ i₀ j₀ i j (w : E₁ ⊗[k] E₂),
        coindPsiL k A B E₁ E₂ (elemMap i j w) (b₁ i₀ ⊗ₜ[k] b₂ j₀) =
          if i = i₀ ∧ j = j₀ then w else 0 := by
      intro i₀ j₀ i j w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        simp only [elemMap, coindElemMap, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, coindPsiL_tmul, LinearMap.smulRight_apply]
        have hi : b₁.coord i (b₁ i₀) = if i = i₀ then 1 else 0 := by
          change b₁.repr (b₁ i₀) i = _
          rw [b₁.repr_self, Finsupp.single_apply]
          by_cases h : i = i₀
          · simp [h]
          · simp [h, Ne.symm h]
        have hj : b₂.coord j (b₂ j₀) = if j = j₀ then 1 else 0 := by
          change b₂.repr (b₂ j₀) j = _
          rw [b₂.repr_self, Finsupp.single_apply]
          by_cases h : j = j₀
          · simp [h]
          · simp [h, Ne.symm h]
        rw [hi, hj]
        split_ifs with h₁ h₂ h₃ <;> simp_all
      | add u v ihu ihv =>
        simp only [map_add, LinearMap.add_apply, ihu, ihv]
        split_ifs <;> simp
    have hbasis : ∀ i₀ j₀, (Ψ (Θ h)).toFun (b₁ i₀ ⊗ₜ[k] b₂ j₀) =
        h.toFun (b₁ i₀ ⊗ₜ[k] b₂ j₀) := by
      intro i₀ j₀
      change coindPsiL k A B E₁ E₂ (∑ i, ∑ j, elemMap i j (h.toFun (b₁ i ⊗ₜ[k] b₂ j)))
        (b₁ i₀ ⊗ₜ[k] b₂ j₀) = h.toFun (b₁ i₀ ⊗ₜ[k] b₂ j₀)
      simp only [map_sum, LinearMap.sum_apply, hsingle]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro hj0; exact False.elim (hj0 (Finset.mem_univ j₀))
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hi]
      · intro hi0; exact False.elim (hi0 (Finset.mem_univ i₀))
    have hl : (Ψ (Θ h)).toFun = h.toFun := by
      apply TensorProduct.ext'
      intro a b
      rw [← basis_sum_coord b₁ a, ← basis_sum_coord b₂ b]
      rw [TensorProduct.sum_tmul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      rw [TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      have hpull : ∀ (c d : k) (x : A) (y : B),
          (c • x) ⊗ₜ[k] (d • y) = c • d • (x ⊗ₜ[k] y) := fun c d x y => by
        calc (c • x) ⊗ₜ[k] (d • y)
            = d • ((c • x) ⊗ₜ[k] y) := by simp [TensorProduct.tmul_smul]
          _ = d • (c • (x ⊗ₜ[k] y)) := congrArg (d • ·) (by simp [TensorProduct.smul_tmul'])
          _ = c • (d • (x ⊗ₜ[k] y)) := smul_comm d c _
      rw [hpull, map_smul, map_smul, map_smul, map_smul, hbasis i₀ j₀]
    exact Coind.coindExt hl
  exact LinearEquiv.ofBijective Ψ
    ⟨fun x y h => by have := congrArg Θ h; rwa [hleft, hleft] at this,
      fun h => ⟨Θ h, hright h⟩⟩

/-- Tensor product of an injective `A`-module and an injective `Aᵐᵒᵖ`-module is injective
over `A ⊗[k] Aᵐᵒᵖ` when `A` is finite-dimensional over `k`. -/
private lemma tensorBimod_injective {k A E₁ E₂ : Type u} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A]
    [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂]
    [Module A E₁] [Module Aᵐᵒᵖ E₂] [IsScalarTower k A E₁] [IsScalarTower k Aᵐᵒᵖ E₂]
    (hE₁ : Module.Injective A E₁) (hE₂ : Module.Injective Aᵐᵒᵖ E₂) :
    Module.Injective (A ⊗[k] Aᵐᵒᵖ) (TensorBimod k A Aᵐᵒᵖ E₁ E₂) := by
  have : FiniteDimensional k Aᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k : A ≃ₗ[k] Aᵐᵒᵖ)
  obtain ⟨i₁, r₁, hr₁⟩ := injective_retract_coind (k := k) hE₁
  obtain ⟨i₂, r₂, hr₂⟩ := injective_retract_coind (k := k) hE₂
  let i : TensorBimod k A Aᵐᵒᵖ E₁ E₂ →ₗ[A ⊗[k] Aᵐᵒᵖ]
      TensorBimod k A Aᵐᵒᵖ (Coind k A E₁) (Coind k Aᵐᵒᵖ E₂) :=
    TensorBimod.map i₁ i₂
  let r : TensorBimod k A Aᵐᵒᵖ (Coind k A E₁) (Coind k Aᵐᵒᵖ E₂) →ₗ[A ⊗[k] Aᵐᵒᵖ]
      TensorBimod k A Aᵐᵒᵖ E₁ E₂ :=
    TensorBimod.map r₁ r₂
  have hri : r.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨t⟩ := z
    apply tbExt
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [i, r, LinearMap.comp_apply, LinearMap.id_apply, tb_map_mk_tmul]
      have h1 : r₁ (i₁ x) = x := congrArg (fun φ : E₁ →ₗ[A] E₁ => φ x) hr₁
      have h2 : r₂ (i₂ y) = y := congrArg (fun φ : E₂ →ₗ[Aᵐᵒᵖ] E₂ => φ y) hr₂
      rw [h1, h2]
    | add u v ihu ihv =>
      rw [tb_mk_add, map_add, map_add, tb_toTensor_add]
      exact congrArg₂ (· + ·) ihu ihv
  have hCoind : Module.Injective (A ⊗[k] Aᵐᵒᵖ)
      (TensorBimod k A Aᵐᵒᵖ (Coind k A E₁) (Coind k Aᵐᵒᵖ E₂)) :=
    injective_of_equiv (tensorCoindEquiv (k := k)).symm (coind_injective (k := k))
  exact injective_of_retract i r hri hCoind

end CoinducedInjectives

section TensorProjectives

private noncomputable def projPhiLeft (k A B P₁ P₂ : Type u) [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module k P₁] [Module k P₂] [Module A P₁] [Module B P₂]
    [IsScalarTower k A P₁] [IsScalarTower k B P₂] (p₁ : P₁) (a : A) :
    (P₂ →₀ B) →ₗ[k] (TensorBimod k A B P₁ P₂ →₀ (A ⊗[k] B)) :=
  Finsupp.lsum ℕ fun p₂ =>
    { toFun b := Finsupp.single ⟨p₁ ⊗ₜ[k] p₂⟩ (a ⊗ₜ[k] b)
      map_add' b₁ b₂ := by simp [TensorProduct.tmul_add, Finsupp.single_add]
      map_smul' c b := by simp [TensorProduct.tmul_smul] }

private lemma projPhiLeft_single {k A B P₁ P₂ : Type u} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module k P₁] [Module k P₂] [Module A P₁] [Module B P₂]
    [IsScalarTower k A P₁] [IsScalarTower k B P₂] (p₁ : P₁) (a : A) (p₂ : P₂) (b : B) :
    projPhiLeft k A B P₁ P₂ p₁ a (Finsupp.single p₂ b) =
      Finsupp.single ⟨p₁ ⊗ₜ[k] p₂⟩ (a ⊗ₜ[k] b) := by
  simp [projPhiLeft]

private lemma projPhiLeft_add_a {k A B P₁ P₂ : Type u} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module k P₁] [Module k P₂] [Module A P₁] [Module B P₂]
    [IsScalarTower k A P₁] [IsScalarTower k B P₂] (p₁ : P₁) (a₁ a₂ : A) (g : P₂ →₀ B) :
    projPhiLeft k A B P₁ P₂ p₁ (a₁ + a₂) g =
      projPhiLeft k A B P₁ P₂ p₁ a₁ g + projPhiLeft k A B P₁ P₂ p₁ a₂ g := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, ih₁, ih₂]
    abel
  | single p₂ b =>
    simp [projPhiLeft_single, TensorProduct.add_tmul, Finsupp.single_add]

private lemma projPhiLeft_smul_a {k A B P₁ P₂ : Type u} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module k P₁] [Module k P₂] [Module A P₁] [Module B P₂]
    [IsScalarTower k A P₁] [IsScalarTower k B P₂] (p₁ : P₁) (c : k) (a : A) (g : P₂ →₀ B) :
    projPhiLeft k A B P₁ P₂ p₁ (c • a) g = c • projPhiLeft k A B P₁ P₂ p₁ a g := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, map_add, smul_add, ih₁, ih₂]
  | single p₂ b =>
    simp [projPhiLeft_single, TensorProduct.smul_tmul']

private noncomputable def projPhiLeftLM (k A B P₁ P₂ : Type u) [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module k P₁] [Module k P₂] [Module A P₁] [Module B P₂]
    [IsScalarTower k A P₁] [IsScalarTower k B P₂] (g : P₂ →₀ B) (p₁ : P₁) :
    A →ₗ[k] (TensorBimod k A B P₁ P₂ →₀ (A ⊗[k] B)) where
  toFun a := projPhiLeft k A B P₁ P₂ p₁ a g
  map_add' a₁ a₂ := projPhiLeft_add_a p₁ a₁ a₂ g
  map_smul' c a := projPhiLeft_smul_a (k := k) p₁ c a g

private noncomputable def projPhiMap (k A B P₁ P₂ : Type u) [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module k P₁] [Module k P₂] [Module A P₁] [Module B P₂]
    [IsScalarTower k A P₁] [IsScalarTower k B P₂] (g : P₂ →₀ B) :
    (P₁ →₀ A) →ₗ[k] (TensorBimod k A B P₁ P₂ →₀ (A ⊗[k] B)) :=
  Finsupp.lsum ℕ (projPhiLeftLM k A B P₁ P₂ g)

private lemma projPhiMap_single (k A B P₁ P₂ : Type u) [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module k P₁] [Module k P₂] [Module A P₁] [Module B P₂]
    [IsScalarTower k A P₁] [IsScalarTower k B P₂] (g : P₂ →₀ B) (p₁ : P₁) (a : A) :
    projPhiMap k A B P₁ P₂ g (Finsupp.single p₁ a) = projPhiLeft k A B P₁ P₂ p₁ a g := by
  have h0 : projPhiLeft k A B P₁ P₂ p₁ 0 g = 0 := by
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | single p₂ b => simp [projPhiLeft_single]
  simp only [projPhiMap, Finsupp.lsum_apply, projPhiLeftLM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_single_index]
  exact h0

private noncomputable def projPhi0 (k A B P₁ P₂ : Type u) [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module k P₁] [Module k P₂] [Module A P₁] [Module B P₂]
    [IsScalarTower k A P₁] [IsScalarTower k B P₂] :
    (P₁ →₀ A) →ₗ[k] (P₂ →₀ B) →ₗ[k] (TensorBimod k A B P₁ P₂ →₀ (A ⊗[k] B)) where
  toFun f :=
    { toFun g := projPhiMap k A B P₁ P₂ g f
      map_add' g₁ g₂ := by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ =>
          rw [map_add, map_add, map_add, ih₁, ih₂]
          abel
        | single p₁ a =>
          rw [projPhiMap_single, projPhiMap_single, projPhiMap_single, map_add]
      map_smul' c g := by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ =>
          rw [map_add, map_add, smul_add, ih₁, ih₂]
        | single p₁ a =>
          rw [projPhiMap_single, projPhiMap_single, map_smul]
          rfl }
  map_add' f₁ f₂ := by
    apply LinearMap.ext
    intro g
    exact map_add (projPhiMap k A B P₁ P₂ g) f₁ f₂
  map_smul' c f := by
    apply LinearMap.ext
    intro g
    exact map_smul (projPhiMap k A B P₁ P₂ g) c f

/-- Tensor product of a projective `A`-module and a projective `B`-module is projective over
`A ⊗[k] B`. -/
private lemma tensorBimod_projective {k A B P₁ P₂ : Type u} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B]
    [AddCommGroup P₁] [AddCommGroup P₂] [Module k P₁] [Module k P₂]
    [Module A P₁] [Module B P₂] [IsScalarTower k A P₁] [IsScalarTower k B P₂]
    (hP₁ : Module.Projective A P₁) (hP₂ : Module.Projective B P₂) :
    Module.Projective (A ⊗[k] B) (TensorBimod k A B P₁ P₂) := by
  obtain ⟨s₁, hs₁⟩ := hP₁.out
  obtain ⟨s₂, hs₂⟩ := hP₂.out
  let Φ : ((P₁ →₀ A) ⊗[k] (P₂ →₀ B)) →ₗ[k] (TensorBimod k A B P₁ P₂ →₀ (A ⊗[k] B)) :=
    TensorProduct.lift (projPhi0 k A B P₁ P₂)
  have hΦ_single : ∀ p₁ a p₂ b,
      Φ ((Finsupp.single p₁ a) ⊗ₜ[k] (Finsupp.single p₂ b)) =
        Finsupp.single ⟨p₁ ⊗ₜ[k] p₂⟩ (a ⊗ₜ[k] b) := fun p₁ a p₂ b => by
    dsimp [Φ, projPhi0]
    rw [projPhiMap_single, projPhiLeft_single]
  have hΦ_smul : ∀ (a : A) (b : B) (f : P₁ →₀ A) (g : P₂ →₀ B),
      Φ ((a • f) ⊗ₜ[k] (b • g)) = (a ⊗ₜ[k] b) • Φ (f ⊗ₜ[k] g) := by
    intro a b f g
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      simp only [smul_add, TensorProduct.add_tmul, map_add, ih₁, ih₂]
    | single p₁ a₁ =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ =>
        simp only [smul_add, TensorProduct.tmul_add, map_add, ih₁, ih₂]
      | single p₂ b₁ =>
        simp only [Finsupp.smul_single, smul_eq_mul, hΦ_single,
          Algebra.TensorProduct.tmul_mul_tmul]
  have hs_tmul : ∀ (a : A) (b : B) (t : P₁ ⊗[k] P₂),
      Φ (TensorProduct.map (s₁.restrictScalars k) (s₂.restrictScalars k)
        ((a ⊗ₜ[k] b) • (⟨t⟩ : TensorBimod k A B P₁ P₂)).toTensor) =
      (a ⊗ₜ[k] b) • Φ (TensorProduct.map (s₁.restrictScalars k) (s₂.restrictScalars k) t) := by
    intro a b t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [tb_mk_zero, smul_zero, tb_toTensor_zero, map_zero, map_zero, smul_zero]
    | tmul x y =>
      rw [tb_smul_tmul (k := k)]
      simp only [TensorProduct.map_tmul, LinearMap.coe_restrictScalars, map_smul,
        hΦ_smul a b (s₁ x) (s₂ y)]
    | add u v ihu ihv =>
      rw [tb_mk_add, smul_add, tb_toTensor_add, map_add, map_add,
        ihu, ihv, ← smul_add, ← map_add, ← map_add]
  let s : TensorBimod k A B P₁ P₂ →ₗ[A ⊗[k] B] (TensorBimod k A B P₁ P₂ →₀ (A ⊗[k] B)) :=
    { toFun z := Φ (TensorProduct.map (s₁.restrictScalars k) (s₂.restrictScalars k) z.toTensor)
      map_add' z w := by simp [tb_toTensor_add, map_add]
      map_smul' r z := by
        dsimp
        induction r using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          obtain ⟨t⟩ := z
          exact hs_tmul a b t
        | add r₁ r₂ ih₁ ih₂ =>
          have hadd : ((r₁ + r₂) • z).toTensor = (r₁ • z).toTensor + (r₂ • z).toTensor := by
            rw [add_smul, tb_toTensor_add]
          change Φ (TensorProduct.map (s₁.restrictScalars k) (s₂.restrictScalars k)
            ((r₁ + r₂) • z).toTensor) =
            (r₁ + r₂) • Φ (TensorProduct.map (s₁.restrictScalars k) (s₂.restrictScalars k) z.toTensor)
          rw [hadd, map_add, map_add, add_smul]
          exact congrArg₂ (· + ·) ih₁ ih₂ }
  have hcomb : ∀ (f : P₁ →₀ A) (g : P₂ →₀ B),
      Finsupp.linearCombination (A ⊗[k] B) id (Φ (f ⊗ₜ[k] g)) =
        ⟨(Finsupp.linearCombination A id f) ⊗ₜ[k] (Finsupp.linearCombination B id g)⟩ := by
    intro f g
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      simp only [TensorProduct.add_tmul, map_add, ih₁, ih₂, tb_mk_add]
    | single p₁ a =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ =>
        simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂, tb_mk_add]
      | single p₂ b =>
        rw [hΦ_single]
        simp [Finsupp.linearCombination_single, tb_smul_tmul]
  refine Module.Projective.mk ⟨s, fun z => ?_⟩
  obtain ⟨t⟩ := z
  change Finsupp.linearCombination (A ⊗[k] B) id
    (Φ (TensorProduct.map (s₁.restrictScalars k) (s₂.restrictScalars k) t)) = ⟨t⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.coe_restrictScalars, hcomb, hs₁ x, hs₂ y]
  | add u v ihu ihv =>
    simp only [map_add, ihu, ihv, tb_mk_add]

end TensorProjectives

section TotalTermEquivs

/-- `(A ⊗[k] Aᵐᵒᵖ)`-linear equivalence between `(tensorCochain E₁ E₂).obj n` and the finite
product over `Fin (n + 1)`. -/
private noncomputable def totalCochainTermEquivPi {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ) (n : ℕ) :
    (tensorCochain E₁ E₂).obj n ≃ₗ[A ⊗[k] Aᵐᵒᵖ]
      (∀ p : Fin (n + 1), TensorBimod k A Aᵐᵒᵖ (E₁.obj p.1) (E₂.obj (n - p.1))) where
  toFun x p := x.1 (p.1, n - p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨∑ p : Fin (n + 1), DFinsupp.single (p.1, n - p.1) (f p), by
      intro pq hpq
      rw [DFinsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun p _ => DFinsupp.single_eq_of_ne fun h => hpq ?_
      subst h
      omega⟩
  left_inv x := by
    apply Subtype.ext
    apply DFinsupp.ext
    intro pq
    rw [DFinsupp.finsetSum_apply]
    by_cases hsum : pq.1 + pq.2 = n
    · have hp : (pq.1 : ℕ) < n + 1 := by omega
      let p₀ : Fin (n + 1) := ⟨pq.1, hp⟩
      have hpair : (p₀.1, n - p₀.1) = pq := by
        ext
        · rfl
        · dsimp [p₀]; omega
      have hcast : ∀ {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
          (h : (p₁, q₁) = (p₂, q₂)),
          (h ▸ x.1 (p₁, q₁)) = x.1 (p₂, q₂) := by
        rintro p₁ q₁ _ _ rfl rfl _; rfl
      rw [Finset.sum_eq_single p₀]
      · rw [DFinsupp.single_apply]
        by_cases h : (p₀.1, n - p₀.1) = pq
        · rw [dif_pos h]
          exact hcast (congrArg Prod.fst h) (congrArg Prod.snd h) h
        · exact False.elim (h hpair)
      · intro p _ hne
        refine DFinsupp.single_eq_of_ne fun h => hne ?_
        exact Fin.ext (congrArg Prod.fst h).symm
      · intro hp₀; exact False.elim (hp₀ (Finset.mem_univ p₀))
    · rw [x.2 pq hsum]
      refine Finset.sum_eq_zero fun p _ => DFinsupp.single_eq_of_ne fun h => hsum ?_
      rw [h]
      omega
  right_inv f := by
    ext p
    dsimp
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single p]
    · rw [DFinsupp.single_eq_same]
    · intro q _ hne
      refine DFinsupp.single_eq_of_ne fun h => hne ?_
      exact Fin.ext (congrArg Prod.fst h).symm
    · intro hp; exact False.elim (hp (Finset.mem_univ p))

/-- `(A ⊗[k] Aᵐᵒᵖ)`-linear equivalence between `(tensorChain P₁ P₂).obj n` and the finite
product over `Fin (n + 1)`. -/
private noncomputable def totalChainTermEquivPi {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ) (n : ℕ) :
    (tensorChain P₁ P₂).obj n ≃ₗ[A ⊗[k] Aᵐᵒᵖ]
      (∀ p : Fin (n + 1), TensorBimod k A Aᵐᵒᵖ (P₁.obj p.1) (P₂.obj (n - p.1))) where
  toFun x p := x.1 (p.1, n - p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨∑ p : Fin (n + 1), DFinsupp.single (p.1, n - p.1) (f p), by
      intro pq hpq
      rw [DFinsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun p _ => DFinsupp.single_eq_of_ne fun h => hpq ?_
      subst h
      omega⟩
  left_inv x := by
    apply Subtype.ext
    apply DFinsupp.ext
    intro pq
    rw [DFinsupp.finsetSum_apply]
    by_cases hsum : pq.1 + pq.2 = n
    · have hp : (pq.1 : ℕ) < n + 1 := by omega
      let p₀ : Fin (n + 1) := ⟨pq.1, hp⟩
      have hpair : (p₀.1, n - p₀.1) = pq := by
        ext
        · rfl
        · dsimp [p₀]; omega
      have hcast : ∀ {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
          (h : (p₁, q₁) = (p₂, q₂)),
          (h ▸ x.1 (p₁, q₁)) = x.1 (p₂, q₂) := by
        rintro p₁ q₁ _ _ rfl rfl _; rfl
      rw [Finset.sum_eq_single p₀]
      · rw [DFinsupp.single_apply]
        by_cases h : (p₀.1, n - p₀.1) = pq
        · rw [dif_pos h]
          exact hcast (congrArg Prod.fst h) (congrArg Prod.snd h) h
        · exact False.elim (h hpair)
      · intro p _ hne
        refine DFinsupp.single_eq_of_ne fun h => hne ?_
        exact Fin.ext (congrArg Prod.fst h).symm
      · intro hp₀; exact False.elim (hp₀ (Finset.mem_univ p₀))
    · rw [x.2 pq hsum]
      refine Finset.sum_eq_zero fun p _ => DFinsupp.single_eq_of_ne fun h => hsum ?_
      rw [h]
      omega
  right_inv f := by
    ext p
    dsimp
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single p]
    · rw [DFinsupp.single_eq_same]
    · intro q _ hne
      refine DFinsupp.single_eq_of_ne fun h => hne ?_
      exact Fin.ext (congrArg Prod.fst h).symm
    · intro hp; exact False.elim (hp (Finset.mem_univ p))

end TotalTermEquivs

section ContractingHomotopy

/-- Over a field `k`, any `k`-linear map `f : A →ₗ[k] B` admits a `k`-linear map `u : B →ₗ[k] A`
acting as a section on `LinearMap.range f`. -/
private lemma exists_k_section_on_range {k : Type u} [Field k]
    {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B]
    (f : A →ₗ[k] B) :
    ∃ u : B →ₗ[k] A, ∀ y ∈ LinearMap.range f, f (u y) = y := by
  let K : Submodule k B := LinearMap.range f
  obtain ⟨W, hKW⟩ := K.exists_isCompl
  let proj : B →ₗ[k] K := Submodule.projectionOnto K W hKW
  let b := Module.Free.chooseBasis k K
  have hsurj : Function.Surjective f.rangeRestrict := LinearMap.surjective_rangeRestrict f
  let σ : K →ₗ[k] A := b.constr k fun i => Classical.choose (hsurj (b i))
  have hσ : ∀ y : K, f.rangeRestrict (σ y) = y := by
    have hcomp : f.rangeRestrict.comp σ = LinearMap.id := by
      refine b.ext fun i => ?_
      change f.rangeRestrict (b.constr k (fun j => Classical.choose (hsurj (b j))) (b i)) = b i
      rw [b.constr_basis]
      exact Classical.choose_spec (hsurj (b i))
    intro y
    exact congrArg (fun φ : K →ₗ[k] K => φ y) hcomp
  refine ⟨σ.comp proj, fun y hy => ?_⟩
  have hproj : proj y = ⟨y, hy⟩ := Submodule.projectionOnto_apply_left hKW ⟨y, hy⟩
  have h1 := congrArg Subtype.val (hσ ⟨y, hy⟩)
  change f (σ (proj y)) = y
  rw [hproj]
  exact h1

/-- Over a field `k`, any exact cochain complex `(E, ε)` splits via a `k`-linear contracting homotopy. -/
private lemma cochain_contracting_homotopy {k R M : Type u} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (E : CochainComplex k R) (ε : M →ₗ[R] E.obj 0)
    (hinj : Function.Injective ε)
    (hex0 : LinearMap.range ε = LinearMap.ker (E.d 0))
    (hex : ∀ n, LinearMap.range (E.d n) = LinearMap.ker (E.d (n + 1))) :
    ∃ (ret : E.obj 0 →ₗ[k] M) (s : ∀ n, E.obj (n + 1) →ₗ[k] E.obj n),
      (∀ m, ret (ε m) = m) ∧
      (∀ x, ε (ret x) + s 0 (E.d 0 x) = x) ∧
      (∀ n y, E.d n (s n y) + s (n + 1) (E.d (n + 1) y) = y) := by
  obtain ⟨r, hr⟩ := exists_k_section_on_range (ε.restrictScalars k)
  let step : ∀ n, Σ' (s : E.obj (n + 1) →ₗ[k] E.obj n),
      ∀ y ∈ LinearMap.range (E.d n), E.d n (s y) = y := by
    intro n
    induction n with
    | zero =>
      let u := Classical.choose (exists_k_section_on_range ((E.d 0).restrictScalars k))
      have hu := Classical.choose_spec (exists_k_section_on_range ((E.d 0).restrictScalars k))
      exact ⟨u, fun y hy => hu y hy⟩
    | succ n ih =>
      let u := Classical.choose (exists_k_section_on_range ((E.d (n + 1)).restrictScalars k))
      have hu := Classical.choose_spec (exists_k_section_on_range ((E.d (n + 1)).restrictScalars k))
      let s' : E.obj (n + 2) →ₗ[k] E.obj (n + 1) :=
        (LinearMap.id - ((E.d n).restrictScalars k).comp ih.1).comp u
      refine ⟨s', fun z hz => ?_⟩
      change E.d (n + 1) (u z - E.d n (ih.1 (u z))) = z
      rw [map_sub, E.d_comp, sub_zero]
      exact hu z hz
  let s : ∀ n, E.obj (n + 1) →ₗ[k] E.obj n := fun n => (step n).1
  let hs : ∀ n y, y ∈ LinearMap.range (E.d n) → E.d n (s n y) = y := fun n => (step n).2
  let ret : E.obj 0 →ₗ[k] M := r.comp (LinearMap.id - (s 0).comp ((E.d 0).restrictScalars k))
  have hret_eps : ∀ m, ret (ε m) = m := by
    intro m
    have hd0 : E.d 0 (ε m) = 0 := by
      have hm : ε m ∈ LinearMap.range ε := ⟨m, rfl⟩
      rw [hex0] at hm
      exact hm
    have hr0 : ret (ε m) = r (ε m) := by
      simp [ret, hd0]
    rw [hr0]
    exact hinj (hr (ε m) ⟨m, rfl⟩)
  have h0 : ∀ x, ε (ret x) + s 0 (E.d 0 x) = x := by
    intro x
    let w : E.obj 0 := x - s 0 (E.d 0 x)
    have hw_ker : w ∈ LinearMap.ker (E.d 0) := by
      change E.d 0 (x - s 0 (E.d 0 x)) = 0
      rw [map_sub, hs 0 (E.d 0 x) ⟨x, rfl⟩, sub_self]
    rw [← hex0] at hw_ker
    have heps : ε (ret x) = w := hr w hw_ker
    rw [heps]
    exact sub_add_cancel x (s 0 (E.d 0 x))
  have hstep : ∀ n y, E.d n (s n y) + s (n + 1) (E.d (n + 1) y) = y := by
    intro n y
    induction n with
    | zero =>
      let u := Classical.choose (exists_k_section_on_range ((E.d 1).restrictScalars k))
      have hu := Classical.choose_spec (exists_k_section_on_range ((E.d 1).restrictScalars k))
      let w := y - u (E.d 1 y)
      have hw_ker : w ∈ LinearMap.ker (E.d 1) := by
        change E.d 1 (y - u (E.d 1 y)) = 0
        rw [map_sub]
        have hu' : E.d 1 (u (E.d 1 y)) = E.d 1 y := hu (E.d 1 y) ⟨y, rfl⟩
        rw [hu', sub_self]
      rw [← hex 0] at hw_ker
      have hds := hs 0 w hw_ker
      change E.d 0 (s 0 y) + (u (E.d 1 y) - E.d 0 (s 0 (u (E.d 1 y)))) = y
      have hds' : E.d 0 (s 0 y) - E.d 0 (s 0 (u (E.d 1 y))) = y - u (E.d 1 y) := by
        simpa [w, map_sub] using hds
      have hre : E.d 0 (s 0 y) + (u (E.d 1 y) - E.d 0 (s 0 (u (E.d 1 y)))) =
          (E.d 0 (s 0 y) - E.d 0 (s 0 (u (E.d 1 y)))) + u (E.d 1 y) := by abel
      rw [hre, hds', sub_add_cancel]
    | succ n _ =>
      let u := Classical.choose (exists_k_section_on_range ((E.d (n + 2)).restrictScalars k))
      have hu := Classical.choose_spec (exists_k_section_on_range ((E.d (n + 2)).restrictScalars k))
      let w := y - u (E.d (n + 2) y)
      have hw_ker : w ∈ LinearMap.ker (E.d (n + 2)) := by
        change E.d (n + 2) (y - u (E.d (n + 2) y)) = 0
        rw [map_sub]
        have hu' : E.d (n + 2) (u (E.d (n + 2) y)) = E.d (n + 2) y := hu (E.d (n + 2) y) ⟨y, rfl⟩
        rw [hu', sub_self]
      rw [← hex (n + 1)] at hw_ker
      have hds := hs (n + 1) w hw_ker
      change E.d (n + 1) (s (n + 1) y) +
        (u (E.d (n + 2) y) - E.d (n + 1) (s (n + 1) (u (E.d (n + 2) y)))) = y
      have hds' : E.d (n + 1) (s (n + 1) y) - E.d (n + 1) (s (n + 1) (u (E.d (n + 2) y))) =
          y - u (E.d (n + 2) y) := by
        simpa [w, map_sub] using hds
      have hre : E.d (n + 1) (s (n + 1) y) +
          (u (E.d (n + 2) y) - E.d (n + 1) (s (n + 1) (u (E.d (n + 2) y)))) =
          (E.d (n + 1) (s (n + 1) y) - E.d (n + 1) (s (n + 1) (u (E.d (n + 2) y)))) +
            u (E.d (n + 2) y) := by abel
      rw [hre, hds', sub_add_cancel]
  exact ⟨ret, s, hret_eps, h0, hstep⟩

/-- Over a field `k`, any exact chain complex `(P, π)` splits via a `k`-linear contracting homotopy. -/
private lemma chain_contracting_homotopy {k R M : Type u} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (P : ChainComplex k R) (π : P.obj 0 →ₗ[R] M)
    (hsurj : Function.Surjective π)
    (hex0 : LinearMap.range (P.d 0) = LinearMap.ker π)
    (hex : ∀ n, LinearMap.range (P.d (n + 1)) = LinearMap.ker (P.d n)) :
    ∃ (σ : M →ₗ[k] P.obj 0) (s : ∀ n, P.obj n →ₗ[k] P.obj (n + 1)),
      (∀ m, π (σ m) = m) ∧
      (∀ x, P.d 0 (s 0 x) + σ (π x) = x) ∧
      (∀ n y, P.d (n + 1) (s (n + 1) y) + s n (P.d n y) = y) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_k_section_on_range (π.restrictScalars k)
  have hσ : ∀ m, π (σ₀ m) = m := fun m => hσ₀ m (hsurj m)
  let step : ∀ n, Σ' (s : P.obj n →ₗ[k] P.obj (n + 1)),
      ∀ y ∈ LinearMap.range (P.d n), P.d n (s y) = y := by
    intro n
    induction n with
    | zero =>
      let u := Classical.choose (exists_k_section_on_range ((P.d 0).restrictScalars k))
      have hu := Classical.choose_spec (exists_k_section_on_range ((P.d 0).restrictScalars k))
      let s₀ : P.obj 0 →ₗ[k] P.obj 1 := u.comp (LinearMap.id - σ₀.comp (π.restrictScalars k))
      refine ⟨s₀, fun y hy => ?_⟩
      have hpy : π y = 0 := by rwa [hex0] at hy
      change P.d 0 (u (y - σ₀ (π y))) = y
      rw [hpy, map_zero, sub_zero]
      exact hu y hy
    | succ n ih =>
      let u := Classical.choose (exists_k_section_on_range ((P.d (n + 1)).restrictScalars k))
      have hu := Classical.choose_spec (exists_k_section_on_range ((P.d (n + 1)).restrictScalars k))
      let s' : P.obj (n + 1) →ₗ[k] P.obj (n + 2) :=
        u.comp (LinearMap.id - ih.1.comp ((P.d n).restrictScalars k))
      refine ⟨s', fun y hy => ?_⟩
      have hdy : P.d n y = 0 := by rwa [hex n] at hy
      change P.d (n + 1) (u (y - ih.1 (P.d n y))) = y
      rw [hdy, map_zero, sub_zero]
      exact hu y hy
  let s : ∀ n, P.obj n →ₗ[k] P.obj (n + 1) := fun n => (step n).1
  let hs : ∀ n y, y ∈ LinearMap.range (P.d n) → P.d n (s n y) = y := fun n => (step n).2
  have h0 : ∀ x, P.d 0 (s 0 x) + σ₀ (π x) = x := by
    intro x
    let u := Classical.choose (exists_k_section_on_range ((P.d 0).restrictScalars k))
    have hu := Classical.choose_spec (exists_k_section_on_range ((P.d 0).restrictScalars k))
    let w := x - σ₀ (π x)
    have hw_ker : w ∈ LinearMap.ker π := by
      change π (x - σ₀ (π x)) = 0
      rw [map_sub, hσ (π x), sub_self]
    rw [← hex0] at hw_ker
    have hdu : P.d 0 (u w) = w := hu w hw_ker
    change P.d 0 (u w) + σ₀ (π x) = x
    rw [hdu]
    exact sub_add_cancel x (σ₀ (π x))
  have hstep : ∀ n y, P.d (n + 1) (s (n + 1) y) + s n (P.d n y) = y := by
    intro n y
    induction n with
    | zero =>
      let u := Classical.choose (exists_k_section_on_range ((P.d 1).restrictScalars k))
      have hu := Classical.choose_spec (exists_k_section_on_range ((P.d 1).restrictScalars k))
      let w := y - s 0 (P.d 0 y)
      have hw_ker : w ∈ LinearMap.ker (P.d 0) := by
        change P.d 0 (y - s 0 (P.d 0 y)) = 0
        rw [map_sub, hs 0 (P.d 0 y) ⟨y, rfl⟩, sub_self]
      rw [← hex 0] at hw_ker
      have hdu : P.d 1 (u w) = w := hu w hw_ker
      change P.d 1 (u w) + s 0 (P.d 0 y) = y
      rw [hdu]
      exact sub_add_cancel y (s 0 (P.d 0 y))
    | succ n _ =>
      let u := Classical.choose (exists_k_section_on_range ((P.d (n + 2)).restrictScalars k))
      have hu := Classical.choose_spec (exists_k_section_on_range ((P.d (n + 2)).restrictScalars k))
      let w := y - s (n + 1) (P.d (n + 1) y)
      have hw_ker : w ∈ LinearMap.ker (P.d (n + 1)) := by
        change P.d (n + 1) (y - s (n + 1) (P.d (n + 1) y)) = 0
        rw [map_sub, hs (n + 1) (P.d (n + 1) y) ⟨y, rfl⟩, sub_self]
      rw [← hex (n + 1)] at hw_ker
      have hdu : P.d (n + 2) (u w) = w := hu w hw_ker
      change P.d (n + 2) (u w) + s (n + 1) (P.d (n + 1) y) = y
      rw [hdu]
      exact sub_add_cancel y (s (n + 1) (P.d (n + 1) y))
  exact ⟨σ₀, s, hσ, h0, hstep⟩

end ContractingHomotopy

section ExactnessTotalCochain

private noncomputable def cochainRetAmb {k A M N : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ)
    (ret₁ : E₁.obj 0 →ₗ[k] M) (ret₂ : E₂.obj 0 →ₗ[k] N) :
    CochainAmbient E₁ E₂ →ₗ[k] TensorBimod k A Aᵐᵒᵖ M N where
  toFun x := bimodMapK ret₁ ret₂ (x (0, 0))
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

private noncomputable def cochainAugAmb {k A M N : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ)
    (ε₁ : M →ₗ[A] E₁.obj 0) (ε₂ : N →ₗ[Aᵐᵒᵖ] E₂.obj 0) :
    TensorBimod k A Aᵐᵒᵖ M N →ₗ[k] CochainAmbient E₁ E₂ :=
  (DFinsupp.lsingle (0, 0)).comp ((TensorBimod.map ε₁ ε₂).restrictScalars k)

private noncomputable def cochainHSingle {k A M : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ)
    (ε₁ : M →ₗ[A] E₁.obj 0) (ret₁ : E₁.obj 0 →ₗ[k] M)
    (s₁ : ∀ n, E₁.obj (n + 1) →ₗ[k] E₁.obj n) (s₂ : ∀ n, E₂.obj (n + 1) →ₗ[k] E₂.obj n) :
    ∀ pq : ℕ × ℕ, TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2) →ₗ[k] CochainAmbient E₁ E₂
  | (0, 0) => 0
  | (0, q + 1) =>
    (DFinsupp.lsingle (0, q)).comp (bimodMapK ((ε₁.restrictScalars k).comp ret₁) (s₂ q))
  | (p + 1, q) =>
    (DFinsupp.lsingle (p, q)).comp (bimodMapK (s₁ p) LinearMap.id)

private noncomputable def cochainH {k A M : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ)
    (ε₁ : M →ₗ[A] E₁.obj 0) (ret₁ : E₁.obj 0 →ₗ[k] M)
    (s₁ : ∀ n, E₁.obj (n + 1) →ₗ[k] E₁.obj n) (s₂ : ∀ n, E₂.obj (n + 1) →ₗ[k] E₂.obj n) :
    CochainAmbient E₁ E₂ →ₗ[k] CochainAmbient E₁ E₂ :=
  DFinsupp.lsum ℕ (cochainHSingle E₁ E₂ ε₁ ret₁ s₁ s₂)

private lemma cochainH_single {k A M : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ)
    (ε₁ : M →ₗ[A] E₁.obj 0) (ret₁ : E₁.obj 0 →ₗ[k] M)
    (s₁ : ∀ n, E₁.obj (n + 1) →ₗ[k] E₁.obj n) (s₂ : ∀ n, E₂.obj (n + 1) →ₗ[k] E₂.obj n)
    (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)) :
    cochainH E₁ E₂ ε₁ ret₁ s₁ s₂ (DFinsupp.single pq z) =
      cochainHSingle E₁ E₂ ε₁ ret₁ s₁ s₂ pq z := by
  simp [cochainH]

private lemma tensorCochain_exact {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (E₁ : CochainComplex k A) (ε₁ : M →ₗ[A] E₁.obj 0)
    (E₂ : CochainComplex k Aᵐᵒᵖ) (ε₂ : N →ₗ[Aᵐᵒᵖ] E₂.obj 0)
    (h1 : IsInjectiveResolution E₁ ε₁) (h2 : IsInjectiveResolution E₂ ε₂) :
    Function.Injective (tensorCochainAug E₁ E₂ ε₁ ε₂) ∧
    LinearMap.range (tensorCochainAug E₁ E₂ ε₁ ε₂) = LinearMap.ker ((tensorCochain E₁ E₂).d 0) ∧
    (∀ n, LinearMap.range ((tensorCochain E₁ E₂).d n) =
      LinearMap.ker ((tensorCochain E₁ E₂).d (n + 1))) := by
  obtain ⟨_, hinj₁, hex0₁, hex₁⟩ := h1
  obtain ⟨_, hinj₂, hex0₂, hex₂⟩ := h2
  have hd_eps₁ : ∀ m, E₁.d 0 (ε₁ m) = 0 := fun m => by
    have hm : ε₁ m ∈ LinearMap.range ε₁ := ⟨m, rfl⟩
    rwa [hex0₁] at hm
  have hd_eps₂ : ∀ n, E₂.d 0 (ε₂ n) = 0 := fun n => by
    have hn : ε₂ n ∈ LinearMap.range ε₂ := ⟨n, rfl⟩
    rwa [hex0₂] at hn
  obtain ⟨ret₁, s₁, hret₁, h0₁, hs₁⟩ := cochain_contracting_homotopy E₁ ε₁ hinj₁ hex0₁ hex₁
  obtain ⟨ret₂, s₂, hret₂, h0₂, hs₂⟩ := cochain_contracting_homotopy E₂ ε₂ hinj₂ hex0₂ hex₂
  let D := totalCochainDiffAmbient E₁ E₂
  let retAmb := cochainRetAmb E₁ E₂ ret₁ ret₂
  let augAmb := cochainAugAmb E₁ E₂ ε₁ ε₂
  let H := cochainH E₁ E₂ ε₁ ret₁ s₁ s₂
  have hhom_single : ∀ p q u v,
      D (H (DFinsupp.single (p, q) (⟨u ⊗ₜ[k] v⟩ :
          TensorBimod k A Aᵐᵒᵖ (E₁.obj p) (E₂.obj q)))) +
      H (D (DFinsupp.single (p, q) ⟨u ⊗ₜ[k] v⟩)) +
      augAmb (retAmb (DFinsupp.single (p, q) ⟨u ⊗ₜ[k] v⟩)) =
        DFinsupp.single (p, q) ⟨u ⊗ₜ[k] v⟩ := by
    intro p q u v
    rcases p with _ | p <;> rcases q with _ | q
    · rw [cochainH_single]
      simp only [cochainHSingle, LinearMap.zero_apply, map_zero, zero_add]
      dsimp [D, H]
      rw [totalCochainDiffAmbient_single, map_add, map_zsmul]
      simp only [tb_map_mk_tmul, LinearMap.id_apply, pow_zero, one_zsmul, cochainH_single,
        cochainHSingle, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
        bimodMapK_mk_tmul, augAmb, retAmb, cochainAugAmb, cochainRetAmb,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_restrictScalars, DFinsupp.single_eq_same]
      simp only [← DFinsupp.single_add, ← tb_mk_add]
      congr 1
      apply tbExt
      have ht :
          s₁ 0 (E₁.d 0 u) ⊗ₜ[k] v +
          ε₁ (ret₁ u) ⊗ₜ[k] s₂ 0 (E₂.d 0 v) +
          ε₁ (ret₁ u) ⊗ₜ[k] ε₂ (ret₂ v) =
          u ⊗ₜ[k] v := by
        rw [add_assoc, ← TensorProduct.tmul_add, add_comm (s₂ 0 (E₂.d 0 v)) (ε₂ (ret₂ v)), h0₂ v]
        rw [← TensorProduct.add_tmul, add_comm (s₁ 0 (E₁.d 0 u)) (ε₁ (ret₁ u)), h0₁ u]
      exact ht
    · have hret0 : retAmb (DFinsupp.single (0, q + 1) ⟨u ⊗ₜ[k] v⟩) = 0 := by
        simp [retAmb, cochainRetAmb]
      rw [hret0, map_zero, add_zero, cochainH_single]
      simp only [cochainHSingle, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
        bimodMapK_mk_tmul, LinearMap.coe_restrictScalars]
      dsimp [D, H]
      rw [totalCochainDiffAmbient_single, totalCochainDiffAmbient_single, map_add, map_zsmul]
      simp only [tb_map_mk_tmul, LinearMap.id_apply, hd_eps₁ (ret₁ u),
        TensorProduct.zero_tmul, tb_mk_zero, DFinsupp.single_zero, pow_zero, one_zsmul,
        zero_add, cochainH_single, cochainHSingle, LinearMap.coe_comp, Function.comp_apply,
        DFinsupp.lsingle_apply, bimodMapK_mk_tmul, LinearMap.coe_restrictScalars]
      simp only [← DFinsupp.single_add, ← tb_mk_add]
      congr 1
      apply tbExt
      have ht :
          ε₁ (ret₁ u) ⊗ₜ[k] E₂.d q (s₂ q v) +
          (s₁ 0 (E₁.d 0 u) ⊗ₜ[k] v +
          ε₁ (ret₁ u) ⊗ₜ[k] s₂ (q + 1) (E₂.d (q + 1) v)) =
          u ⊗ₜ[k] v := by
        rw [← add_assoc, add_right_comm, ← TensorProduct.tmul_add, hs₂ q v,
          ← TensorProduct.add_tmul, h0₁ u]
      exact ht
    · have hret0 : retAmb (DFinsupp.single (p + 1, 0) ⟨u ⊗ₜ[k] v⟩) = 0 := by
        simp [retAmb, cochainRetAmb]
      rw [hret0, map_zero, add_zero, cochainH_single]
      simp only [cochainHSingle, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
        bimodMapK_mk_tmul]
      dsimp [D, H]
      rw [totalCochainDiffAmbient_single, totalCochainDiffAmbient_single, map_add, map_zsmul]
      simp only [tb_map_mk_tmul, LinearMap.id_apply, cochainH_single, cochainHSingle,
        LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, bimodMapK_mk_tmul]
      have hcancel :
          ((-1 : ℤ) ^ p •
            (DFinsupp.single (p, 1) (⟨s₁ p u ⊗ₜ[k] E₂.d 0 v⟩ :
              TensorBimod k A Aᵐᵒᵖ (E₁.obj p) (E₂.obj 1)) : CochainAmbient E₁ E₂)) +
          ((-1 : ℤ) ^ (p + 1) •
            (DFinsupp.single (p, 1) (⟨s₁ p u ⊗ₜ[k] E₂.d 0 v⟩ :
              TensorBimod k A Aᵐᵒᵖ (E₁.obj p) (E₂.obj 1)) : CochainAmbient E₁ E₂)) = 0 := by
        rw [← add_zsmul]
        have hsign : (-1 : ℤ) ^ p + (-1 : ℤ) ^ (p + 1) = 0 := by rw [pow_succ]; ring
        rw [hsign, zero_zsmul]
      have hrearr : ∀ a b c d : CochainAmbient E₁ E₂,
          (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by abel
      rw [hrearr, hcancel, add_zero, ← DFinsupp.single_add, ← tb_mk_add]
      congr 1
      apply tbExt
      simp [← TensorProduct.add_tmul, hs₁ p u]
    · have hret0 : retAmb (DFinsupp.single (p + 1, q + 1) ⟨u ⊗ₜ[k] v⟩) = 0 := by
        simp [retAmb, cochainRetAmb]
      rw [hret0, map_zero, add_zero, cochainH_single]
      simp only [cochainHSingle, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
        bimodMapK_mk_tmul]
      dsimp [D, H]
      rw [totalCochainDiffAmbient_single, totalCochainDiffAmbient_single, map_add, map_zsmul]
      simp only [tb_map_mk_tmul, LinearMap.id_apply, cochainH_single, cochainHSingle,
        LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, bimodMapK_mk_tmul]
      have hcancel :
          ((-1 : ℤ) ^ p •
            (DFinsupp.single (p, q + 2) (⟨s₁ p u ⊗ₜ[k] E₂.d (q + 1) v⟩ :
              TensorBimod k A Aᵐᵒᵖ (E₁.obj p) (E₂.obj (q + 2))) : CochainAmbient E₁ E₂)) +
          ((-1 : ℤ) ^ (p + 1) •
            (DFinsupp.single (p, q + 2) (⟨s₁ p u ⊗ₜ[k] E₂.d (q + 1) v⟩ :
              TensorBimod k A Aᵐᵒᵖ (E₁.obj p) (E₂.obj (q + 2))) : CochainAmbient E₁ E₂)) = 0 := by
        rw [← add_zsmul]
        have hsign : (-1 : ℤ) ^ p + (-1 : ℤ) ^ (p + 1) = 0 := by rw [pow_succ]; ring
        rw [hsign, zero_zsmul]
      have hrearr : ∀ a b c d : CochainAmbient E₁ E₂,
          (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by abel
      rw [hrearr, hcancel, add_zero, ← DFinsupp.single_add, ← tb_mk_add]
      congr 1
      apply tbExt
      simp [← TensorProduct.add_tmul, hs₁ p u]
  have hhom_z : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)),
      D (H (DFinsupp.single pq z)) + H (D (DFinsupp.single pq z)) +
        augAmb (retAmb (DFinsupp.single pq z)) = DFinsupp.single pq z := by
    rintro ⟨p, q⟩ ⟨t⟩
    induction t using TensorProduct.induction_on with
    | zero => simp [tb_mk_zero]
    | tmul u v => exact hhom_single p q u v
    | add a b iha ihb =>
      rw [tb_mk_add, DFinsupp.single_add, map_add, map_add, map_add, map_add,
        map_add, map_add]
      have hcomb :
          (D (H (DFinsupp.single (p, q) ⟨a⟩)) + D (H (DFinsupp.single (p, q) ⟨b⟩))) +
            (H (D (DFinsupp.single (p, q) ⟨a⟩)) + H (D (DFinsupp.single (p, q) ⟨b⟩))) +
            (augAmb (retAmb (DFinsupp.single (p, q) ⟨a⟩)) +
              augAmb (retAmb (DFinsupp.single (p, q) ⟨b⟩))) =
          (D (H (DFinsupp.single (p, q) ⟨a⟩)) + H (D (DFinsupp.single (p, q) ⟨a⟩)) +
            augAmb (retAmb (DFinsupp.single (p, q) ⟨a⟩))) +
          (D (H (DFinsupp.single (p, q) ⟨b⟩)) + H (D (DFinsupp.single (p, q) ⟨b⟩)) +
            augAmb (retAmb (DFinsupp.single (p, q) ⟨b⟩))) := by abel
      rw [hcomb, iha, ihb]
  have hhom : ∀ x : CochainAmbient E₁ E₂, D (H x) + H (D x) + augAmb (retAmb x) = x := by
    intro x
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha pq z x₀ _ _ ih =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add]
      have hcombine :
          (D (H (DFinsupp.single pq z)) + D (H x₀)) +
            (H (D (DFinsupp.single pq z)) + H (D x₀)) +
            (augAmb (retAmb (DFinsupp.single pq z)) + augAmb (retAmb x₀)) =
          (D (H (DFinsupp.single pq z)) + H (D (DFinsupp.single pq z)) +
            augAmb (retAmb (DFinsupp.single pq z))) +
          (D (H x₀) + H (D x₀) + augAmb (retAmb x₀)) := by abel
      rw [hcombine, ih, hhom_z pq z]
  have hH_zero : ∀ x : CochainAmbient E₁ E₂, x ∈ totalCochainTerm E₁ E₂ 0 → H x = 0 := by
    intro x hx
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha pq z x₀ hne hzero ih =>
      rcases pq with ⟨p, q⟩
      have hpq : p = 0 ∧ q = 0 := by
        by_contra hne0
        have hsum : p + q ≠ 0 := by omega
        have h0 := hx (p, q) hsum
        simp [hne] at h0
        exact hzero h0
      have hx₀ : x₀ ∈ totalCochainTerm E₁ E₂ 0 := by
        intro pq' hpq'
        have hval := hx pq' hpq'
        by_cases heq : pq' = (p, q)
        · subst heq; exact hne
        · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
          exact hval
      rcases hpq with ⟨rfl, rfl⟩
      rw [map_add, cochainH_single]
      simp [cochainHSingle, ih hx₀]
  have hH_mem : ∀ {n : ℕ} {x : CochainAmbient E₁ E₂},
      x ∈ totalCochainTerm E₁ E₂ (n + 1) → H x ∈ totalCochainTerm E₁ E₂ n := by
    intro n x hx
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha pq z x₀ hne hzero ih =>
      rcases pq with ⟨p, q⟩
      have hsum : p + q = n + 1 := by
        by_contra hne_sum
        have h0 := hx (p, q) hne_sum
        simp [hne] at h0
        exact hzero h0
      have hx₀ : x₀ ∈ totalCochainTerm E₁ E₂ (n + 1) := by
        intro pq' hpq'
        have hval := hx pq' hpq'
        by_cases heq : pq' = (p, q)
        · subst heq; exact hne
        · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
          exact hval
      rw [map_add]
      refine Submodule.add_mem _ ?_ (ih hx₀)
      rw [cochainH_single]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q =>
          intro pq' hpq'
          simp only [cochainHSingle, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply]
          rw [DFinsupp.single_apply]
          split_ifs with heq
          · subst heq; omega
          · rfl
      | succ p =>
        intro pq' hpq'
        simp only [cochainHSingle, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply]
        rw [DFinsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
  have hret_aug : ∀ w : TensorBimod k A Aᵐᵒᵖ M N,
      retAmb ((tensorCochainAug E₁ E₂ ε₁ ε₂ w).1) = w := by
    intro w
    obtain ⟨t⟩ := w
    apply tbExt
    change (bimodMapK ret₁ ret₂ (TensorBimod.map ε₁ ε₂ ⟨t⟩)).toTensor = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      simp only [tb_map_mk_tmul, bimodMapK_mk_tmul, hret₁ m, hret₂ n]
    | add u v ihu ihv =>
      rw [tb_mk_add, map_add, map_add, tb_toTensor_add]
      exact congrArg₂ (· + ·) ihu ihv
  have hinj_aug : Function.Injective (tensorCochainAug E₁ E₂ ε₁ ε₂) := by
    intro w₁ w₂ h
    have := congrArg (fun y : (tensorCochain E₁ E₂).obj 0 => retAmb y.1) h
    simpa [hret_aug] using this
  have hcomp0 : ∀ w : TensorBimod k A Aᵐᵒᵖ M N,
      (tensorCochain E₁ E₂).d 0 (tensorCochainAug E₁ E₂ ε₁ ε₂ w) = 0 := by
    intro w
    apply Subtype.ext
    change totalCochainDiffAmbient E₁ E₂ (DFinsupp.single (0, 0) (TensorBimod.map ε₁ ε₂ w)) = 0
    obtain ⟨t⟩ := w
    induction t using TensorProduct.induction_on with
    | zero => simp [tb_mk_zero]
    | tmul m n =>
      rw [tb_map_mk_tmul, totalCochainDiffAmbient_single]
      simp [hd_eps₁ m, hd_eps₂ n]
    | add u v ihu ihv =>
      rw [tb_mk_add, map_add, DFinsupp.single_add, map_add, ihu, ihv, add_zero]
  have hex_aug : LinearMap.range (tensorCochainAug E₁ E₂ ε₁ ε₂) =
      LinearMap.ker ((tensorCochain E₁ E₂).d 0) := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact hcomp0 w
    · intro hx
      have hDx : D x.1 = 0 := congrArg Subtype.val hx
      have hHx : H x.1 = 0 := hH_zero x.1 x.2
      have heq := hhom x.1
      rw [hHx, map_zero, zero_add, hDx, map_zero, zero_add] at heq
      refine ⟨retAmb x.1, Subtype.ext ?_⟩
      exact heq
  have hex_deg : ∀ n, LinearMap.range ((tensorCochain E₁ E₂).d n) =
      LinearMap.ker ((tensorCochain E₁ E₂).d (n + 1)) := by
    intro n
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (tensorCochain E₁ E₂).d_comp n y
    · intro hx
      have hDx : D x.1 = 0 := congrArg Subtype.val hx
      have h00 : x.1 (0, 0) = 0 := x.2 (0, 0) (by omega)
      have hret0 : retAmb x.1 = 0 := by
        simp [retAmb, cochainRetAmb, h00]
      have heq := hhom x.1
      rw [hDx, map_zero, add_zero, hret0, map_zero, add_zero] at heq
      refine ⟨⟨H x.1, hH_mem x.2⟩, Subtype.ext ?_⟩
      exact heq
  exact ⟨hinj_aug, hex_aug, hex_deg⟩

end ExactnessTotalCochain

section ExactnessTotalChain

private noncomputable def chainAugAmb {k A M N : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (π₁ : P₁.obj 0 →ₗ[A] M) (π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N) :
    ChainAmbient P₁ P₂ →ₗ[k] TensorBimod k A Aᵐᵒᵖ M N where
  toFun x := TensorBimod.map π₁ π₂ (x (0, 0))
  map_add' x y := by simp [map_add]
  map_smul' c x := by
    dsimp
    rw [← algebraMap_smul (A ⊗[k] Aᵐᵒᵖ) c (x (0, 0)), map_smul, algebraMap_smul]

private noncomputable def chainSecAmb {k A M N : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (σ₁ : M →ₗ[k] P₁.obj 0) (σ₂ : N →ₗ[k] P₂.obj 0) :
    TensorBimod k A Aᵐᵒᵖ M N →ₗ[k] ChainAmbient P₁ P₂ :=
  (DFinsupp.lsingle (0, 0)).comp (bimodMapK σ₁ σ₂)

private noncomputable def chainHSingle {k A M : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (π₁ : P₁.obj 0 →ₗ[A] M) (σ₁ : M →ₗ[k] P₁.obj 0)
    (s₁ : ∀ n, P₁.obj n →ₗ[k] P₁.obj (n + 1)) (s₂ : ∀ n, P₂.obj n →ₗ[k] P₂.obj (n + 1)) :
    ∀ pq : ℕ × ℕ, TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2) →ₗ[k] ChainAmbient P₁ P₂
  | (0, q) =>
    (DFinsupp.lsingle (1, q)).comp (bimodMapK (s₁ 0) LinearMap.id) +
    (DFinsupp.lsingle (0, q + 1)).comp (bimodMapK (σ₁.comp (π₁.restrictScalars k)) (s₂ q))
  | (p + 1, q) =>
    (DFinsupp.lsingle (p + 2, q)).comp (bimodMapK (s₁ (p + 1)) LinearMap.id)

private noncomputable def chainH {k A M : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (π₁ : P₁.obj 0 →ₗ[A] M) (σ₁ : M →ₗ[k] P₁.obj 0)
    (s₁ : ∀ n, P₁.obj n →ₗ[k] P₁.obj (n + 1)) (s₂ : ∀ n, P₂.obj n →ₗ[k] P₂.obj (n + 1)) :
    ChainAmbient P₁ P₂ →ₗ[k] ChainAmbient P₁ P₂ :=
  DFinsupp.lsum ℕ (chainHSingle P₁ P₂ π₁ σ₁ s₁ s₂)

private lemma chainH_single {k A M : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (π₁ : P₁.obj 0 →ₗ[A] M) (σ₁ : M →ₗ[k] P₁.obj 0)
    (s₁ : ∀ n, P₁.obj n →ₗ[k] P₁.obj (n + 1)) (s₂ : ∀ n, P₂.obj n →ₗ[k] P₂.obj (n + 1))
    (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2)) :
    chainH P₁ P₂ π₁ σ₁ s₁ s₂ (DFinsupp.single pq z) =
      chainHSingle P₁ P₂ π₁ σ₁ s₁ s₂ pq z := by
  simp [chainH]

private lemma chain_hom_00 {k A M N : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (π₁ : P₁.obj 0 →ₗ[A] M) (π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N)
    (σ₁ : M →ₗ[k] P₁.obj 0) (σ₂ : N →ₗ[k] P₂.obj 0)
    (s₁ : ∀ n, P₁.obj n →ₗ[k] P₁.obj (n + 1)) (s₂ : ∀ n, P₂.obj n →ₗ[k] P₂.obj (n + 1))
    (h0₁ : ∀ x, P₁.d 0 (s₁ 0 x) + σ₁ (π₁ x) = x)
    (h0₂ : ∀ y, P₂.d 0 (s₂ 0 y) + σ₂ (π₂ y) = y)
    (u : P₁.obj 0) (v : P₂.obj 0) :
    totalChainDiffAmbient P₁ P₂
        (chainH P₁ P₂ π₁ σ₁ s₁ s₂ (DFinsupp.single (0, 0) ⟨u ⊗ₜ[k] v⟩)) +
      chainH P₁ P₂ π₁ σ₁ s₁ s₂
        (totalChainDiffAmbient P₁ P₂ (DFinsupp.single (0, 0) ⟨u ⊗ₜ[k] v⟩)) +
      chainSecAmb P₁ P₂ σ₁ σ₂
        (chainAugAmb P₁ P₂ π₁ π₂ (DFinsupp.single (0, 0) ⟨u ⊗ₜ[k] v⟩)) =
      DFinsupp.single (0, 0) ⟨u ⊗ₜ[k] v⟩ := by
  rw [chainH_single]
  dsimp [chainHSingle]
  rw [map_add, totalChainDiffAmbient_single, totalChainDiffAmbient_single,
    totalChainDiffAmbient_single]
  simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.zero_apply,
    LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, bimodMapK_mk_tmul,
    LinearMap.id_apply, tb_map_mk_tmul, pow_zero, one_smul, add_zero, zero_add,
    map_zero, LinearMap.coe_restrictScalars, chainAugAmb, chainSecAmb,
    LinearMap.coe_mk, AddHom.coe_mk, DFinsupp.single_eq_same]
  simp only [← DFinsupp.single_add, ← tb_mk_add]
  congr 1
  apply tbExt
  rw [add_assoc, ← TensorProduct.tmul_add, h0₂ v, ← TensorProduct.add_tmul, h0₁ u]

private lemma chain_hom_0s {k A M N : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (π₁ : P₁.obj 0 →ₗ[A] M) (π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N)
    (σ₁ : M →ₗ[k] P₁.obj 0) (σ₂ : N →ₗ[k] P₂.obj 0)
    (s₁ : ∀ n, P₁.obj n →ₗ[k] P₁.obj (n + 1)) (s₂ : ∀ n, P₂.obj n →ₗ[k] P₂.obj (n + 1))
    (h0₁ : ∀ x, P₁.d 0 (s₁ 0 x) + σ₁ (π₁ x) = x)
    (hs₂ : ∀ n y, P₂.d (n + 1) (s₂ (n + 1) y) + s₂ n (P₂.d n y) = y)
    (q : ℕ) (u : P₁.obj 0) (v : P₂.obj (q + 1)) :
    totalChainDiffAmbient P₁ P₂
        (chainH P₁ P₂ π₁ σ₁ s₁ s₂ (DFinsupp.single (0, q + 1) ⟨u ⊗ₜ[k] v⟩)) +
      chainH P₁ P₂ π₁ σ₁ s₁ s₂
        (totalChainDiffAmbient P₁ P₂ (DFinsupp.single (0, q + 1) ⟨u ⊗ₜ[k] v⟩)) +
      chainSecAmb P₁ P₂ σ₁ σ₂
        (chainAugAmb P₁ P₂ π₁ π₂ (DFinsupp.single (0, q + 1) ⟨u ⊗ₜ[k] v⟩)) =
      DFinsupp.single (0, q + 1) ⟨u ⊗ₜ[k] v⟩ := by
  have haug0 : chainAugAmb P₁ P₂ π₁ π₂ (DFinsupp.single (0, q + 1) ⟨u ⊗ₜ[k] v⟩) = 0 := by
    simp [chainAugAmb]
  rw [haug0, map_zero, add_zero, chainH_single]
  dsimp [chainHSingle]
  rw [map_add, totalChainDiffAmbient_single, totalChainDiffAmbient_single,
    totalChainDiffAmbient_single]
  simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.zero_apply,
    LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, bimodMapK_mk_tmul,
    LinearMap.id_apply, tb_map_mk_tmul, LinearMap.smul_apply, pow_one, pow_zero,
    one_smul, zero_add, chainH_single, chainHSingle, LinearMap.add_apply,
    LinearMap.coe_restrictScalars]
  have hcancel :
      ((-1 : ℤ) •
        (DFinsupp.single (1, q) (⟨s₁ 0 u ⊗ₜ[k] P₂.d q v⟩ :
          TensorBimod k A Aᵐᵒᵖ (P₁.obj 1) (P₂.obj q)) : ChainAmbient P₁ P₂)) +
      (DFinsupp.single (1, q) (⟨s₁ 0 u ⊗ₜ[k] P₂.d q v⟩ :
        TensorBimod k A Aᵐᵒᵖ (P₁.obj 1) (P₂.obj q)) : ChainAmbient P₁ P₂) = 0 := by
    rw [neg_one_zsmul, neg_add_cancel]
  have hrearr : ∀ a b c d e : ChainAmbient P₁ P₂,
      ((a + b) + c) + (d + e) = (a + c + e) + (b + d) := fun a b c d e => by abel
  rw [hrearr, hcancel, add_zero, ← DFinsupp.single_add, ← DFinsupp.single_add,
    ← tb_mk_add, ← tb_mk_add]
  congr 1
  apply tbExt
  rw [add_assoc, ← TensorProduct.tmul_add, hs₂ q v, ← TensorProduct.add_tmul, h0₁ u]

private lemma chain_hom_s0 {k A M N : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (π₁ : P₁.obj 0 →ₗ[A] M) (π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N)
    (σ₁ : M →ₗ[k] P₁.obj 0) (σ₂ : N →ₗ[k] P₂.obj 0)
    (s₁ : ∀ n, P₁.obj n →ₗ[k] P₁.obj (n + 1)) (s₂ : ∀ n, P₂.obj n →ₗ[k] P₂.obj (n + 1))
    (hpi_d₁ : ∀ x, π₁ (P₁.d 0 x) = 0)
    (hs₁ : ∀ n y, P₁.d (n + 1) (s₁ (n + 1) y) + s₁ n (P₁.d n y) = y)
    (p : ℕ) (u : P₁.obj (p + 1)) (v : P₂.obj 0) :
    totalChainDiffAmbient P₁ P₂
        (chainH P₁ P₂ π₁ σ₁ s₁ s₂ (DFinsupp.single (p + 1, 0) ⟨u ⊗ₜ[k] v⟩)) +
      chainH P₁ P₂ π₁ σ₁ s₁ s₂
        (totalChainDiffAmbient P₁ P₂ (DFinsupp.single (p + 1, 0) ⟨u ⊗ₜ[k] v⟩)) +
      chainSecAmb P₁ P₂ σ₁ σ₂
        (chainAugAmb P₁ P₂ π₁ π₂ (DFinsupp.single (p + 1, 0) ⟨u ⊗ₜ[k] v⟩)) =
      DFinsupp.single (p + 1, 0) ⟨u ⊗ₜ[k] v⟩ := by
  have haug0 : chainAugAmb P₁ P₂ π₁ π₂ (DFinsupp.single (p + 1, 0) ⟨u ⊗ₜ[k] v⟩) = 0 := by
    simp [chainAugAmb]
  rw [haug0, map_zero, add_zero, chainH_single]
  dsimp [chainHSingle]
  rw [totalChainDiffAmbient_single, totalChainDiffAmbient_single]
  simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.zero_apply,
    LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, bimodMapK_mk_tmul,
    LinearMap.id_apply, tb_map_mk_tmul, add_zero, chainH_single]
  have hpterm : chainHSingle P₁ P₂ π₁ σ₁ s₁ s₂ (p, 0) ⟨P₁.d p u ⊗ₜ[k] v⟩ =
      DFinsupp.single (p + 1, 0) ⟨s₁ p (P₁.d p u) ⊗ₜ[k] v⟩ := by
    cases p with
    | zero =>
      simp [chainHSingle, LinearMap.coe_restrictScalars, bimodMapK_mk_tmul, hpi_d₁ u]
    | succ p =>
      simp [chainHSingle, bimodMapK_mk_tmul]
  rw [hpterm, ← DFinsupp.single_add, ← tb_mk_add]
  congr 1
  apply tbExt
  simp [← TensorProduct.add_tmul, hs₁ p u]

private lemma chain_hom_ss {k A M N : Type u} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (π₁ : P₁.obj 0 →ₗ[A] M) (π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N)
    (σ₁ : M →ₗ[k] P₁.obj 0) (σ₂ : N →ₗ[k] P₂.obj 0)
    (s₁ : ∀ n, P₁.obj n →ₗ[k] P₁.obj (n + 1)) (s₂ : ∀ n, P₂.obj n →ₗ[k] P₂.obj (n + 1))
    (hpi_d₁ : ∀ x, π₁ (P₁.d 0 x) = 0)
    (hs₁ : ∀ n y, P₁.d (n + 1) (s₁ (n + 1) y) + s₁ n (P₁.d n y) = y)
    (p q : ℕ) (u : P₁.obj (p + 1)) (v : P₂.obj (q + 1)) :
    totalChainDiffAmbient P₁ P₂
        (chainH P₁ P₂ π₁ σ₁ s₁ s₂ (DFinsupp.single (p + 1, q + 1) ⟨u ⊗ₜ[k] v⟩)) +
      chainH P₁ P₂ π₁ σ₁ s₁ s₂
        (totalChainDiffAmbient P₁ P₂ (DFinsupp.single (p + 1, q + 1) ⟨u ⊗ₜ[k] v⟩)) +
      chainSecAmb P₁ P₂ σ₁ σ₂
        (chainAugAmb P₁ P₂ π₁ π₂ (DFinsupp.single (p + 1, q + 1) ⟨u ⊗ₜ[k] v⟩)) =
      DFinsupp.single (p + 1, q + 1) ⟨u ⊗ₜ[k] v⟩ := by
  have haug0 : chainAugAmb P₁ P₂ π₁ π₂ (DFinsupp.single (p + 1, q + 1) ⟨u ⊗ₜ[k] v⟩) = 0 := by
    simp [chainAugAmb]
  rw [haug0, map_zero, add_zero, chainH_single]
  dsimp [chainHSingle]
  rw [totalChainDiffAmbient_single, totalChainDiffAmbient_single]
  simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.coe_comp,
    Function.comp_apply, DFinsupp.lsingle_apply, bimodMapK_mk_tmul, LinearMap.id_apply,
    tb_map_mk_tmul, LinearMap.smul_apply, map_add, map_zsmul, chainH_single]
  have hpterm1 : chainHSingle P₁ P₂ π₁ σ₁ s₁ s₂ (p, q + 1) ⟨P₁.d p u ⊗ₜ[k] v⟩ =
      DFinsupp.single (p + 1, q + 1) ⟨s₁ p (P₁.d p u) ⊗ₜ[k] v⟩ := by
    cases p with
    | zero =>
      simp [chainHSingle, LinearMap.coe_restrictScalars, bimodMapK_mk_tmul, hpi_d₁ u]
    | succ p =>
      simp [chainHSingle, bimodMapK_mk_tmul]
  have hpterm2 : chainHSingle P₁ P₂ π₁ σ₁ s₁ s₂ (p + 1, q) ⟨u ⊗ₜ[k] P₂.d q v⟩ =
      DFinsupp.single (p + 2, q) ⟨s₁ (p + 1) u ⊗ₜ[k] P₂.d q v⟩ := by
    simp [chainHSingle, bimodMapK_mk_tmul]
  rw [hpterm1, hpterm2]
  have hcancel :
      ((-1 : ℤ) ^ (p + 2) •
        (DFinsupp.single (p + 2, q) (⟨s₁ (p + 1) u ⊗ₜ[k] P₂.d q v⟩ :
          TensorBimod k A Aᵐᵒᵖ (P₁.obj (p + 2)) (P₂.obj q)) : ChainAmbient P₁ P₂)) +
      ((-1 : ℤ) ^ (p + 1) •
        (DFinsupp.single (p + 2, q) (⟨s₁ (p + 1) u ⊗ₜ[k] P₂.d q v⟩ :
          TensorBimod k A Aᵐᵒᵖ (P₁.obj (p + 2)) (P₂.obj q)) : ChainAmbient P₁ P₂)) = 0 := by
        rw [← add_zsmul]
        have hsign : (-1 : ℤ) ^ (p + 2) + (-1 : ℤ) ^ (p + 1) = 0 := by rw [pow_succ]; ring
        rw [hsign, zero_zsmul]
  have hrearr : ∀ a b c d : ChainAmbient P₁ P₂,
      (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by abel
  rw [hrearr, hcancel, add_zero, ← DFinsupp.single_add, ← tb_mk_add]
  congr 1
  apply tbExt
  simp [← TensorProduct.add_tmul, hs₁ p u]

private lemma tensorChain_exact {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (P₁ : ChainComplex k A) (π₁ : P₁.obj 0 →ₗ[A] M)
    (P₂ : ChainComplex k Aᵐᵒᵖ) (π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N)
    (h1 : IsProjectiveResolution P₁ π₁) (h2 : IsProjectiveResolution P₂ π₂) :
    Function.Surjective (tensorChainAug P₁ P₂ π₁ π₂) ∧
    LinearMap.range ((tensorChain P₁ P₂).d 0) = LinearMap.ker (tensorChainAug P₁ P₂ π₁ π₂) ∧
    (∀ n, LinearMap.range ((tensorChain P₁ P₂).d (n + 1)) =
      LinearMap.ker ((tensorChain P₁ P₂).d n)) := by
  obtain ⟨_, hsurj₁, hex0₁, hex₁⟩ := h1
  obtain ⟨_, hsurj₂, hex0₂, hex₂⟩ := h2
  have hpi_d₁ : ∀ x, π₁ (P₁.d 0 x) = 0 := fun x => by
    have hx : P₁.d 0 x ∈ LinearMap.range (P₁.d 0) := ⟨x, rfl⟩
    rwa [hex0₁] at hx
  have hpi_d₂ : ∀ y, π₂ (P₂.d 0 y) = 0 := fun y => by
    have hy : P₂.d 0 y ∈ LinearMap.range (P₂.d 0) := ⟨y, rfl⟩
    rwa [hex0₂] at hy
  obtain ⟨σ₁, s₁, hσ₁, h0₁, hs₁⟩ := chain_contracting_homotopy P₁ π₁ hsurj₁ hex0₁ hex₁
  obtain ⟨σ₂, s₂, hσ₂, h0₂, hs₂⟩ := chain_contracting_homotopy P₂ π₂ hsurj₂ hex0₂ hex₂
  let D := totalChainDiffAmbient P₁ P₂
  let augAmb := chainAugAmb P₁ P₂ π₁ π₂
  let secAmb := chainSecAmb P₁ P₂ σ₁ σ₂
  let H := chainH P₁ P₂ π₁ σ₁ s₁ s₂
  have hhom_z : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2)),
      D (H (DFinsupp.single pq z)) + H (D (DFinsupp.single pq z)) +
        secAmb (augAmb (DFinsupp.single pq z)) = DFinsupp.single pq z := by
    rintro ⟨p, q⟩ ⟨t⟩
    induction t using TensorProduct.induction_on with
    | zero => simp [tb_mk_zero]
    | tmul u v =>
      rcases p with _ | p <;> rcases q with _ | q
      · exact chain_hom_00 P₁ P₂ π₁ π₂ σ₁ σ₂ s₁ s₂ h0₁ h0₂ u v
      · exact chain_hom_0s P₁ P₂ π₁ π₂ σ₁ σ₂ s₁ s₂ h0₁ hs₂ q u v
      · exact chain_hom_s0 P₁ P₂ π₁ π₂ σ₁ σ₂ s₁ s₂ hpi_d₁ hs₁ p u v
      · exact chain_hom_ss P₁ P₂ π₁ π₂ σ₁ σ₂ s₁ s₂ hpi_d₁ hs₁ p q u v
    | add a b iha ihb =>
      rw [tb_mk_add, DFinsupp.single_add, map_add, map_add, map_add, map_add,
        map_add, map_add]
      have hcomb :
          (D (H (DFinsupp.single (p, q) ⟨a⟩)) + D (H (DFinsupp.single (p, q) ⟨b⟩))) +
            (H (D (DFinsupp.single (p, q) ⟨a⟩)) + H (D (DFinsupp.single (p, q) ⟨b⟩))) +
            (secAmb (augAmb (DFinsupp.single (p, q) ⟨a⟩)) +
              secAmb (augAmb (DFinsupp.single (p, q) ⟨b⟩))) =
          (D (H (DFinsupp.single (p, q) ⟨a⟩)) + H (D (DFinsupp.single (p, q) ⟨a⟩)) +
            secAmb (augAmb (DFinsupp.single (p, q) ⟨a⟩))) +
          (D (H (DFinsupp.single (p, q) ⟨b⟩)) + H (D (DFinsupp.single (p, q) ⟨b⟩)) +
            secAmb (augAmb (DFinsupp.single (p, q) ⟨b⟩))) := by abel
      rw [hcomb, iha, ihb]
  have hhom : ∀ x : ChainAmbient P₁ P₂, D (H x) + H (D x) + secAmb (augAmb x) = x := by
    intro x
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha pq z x₀ _ _ ih =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add]
      have hcombine :
          (D (H (DFinsupp.single pq z)) + D (H x₀)) +
            (H (D (DFinsupp.single pq z)) + H (D x₀)) +
            (secAmb (augAmb (DFinsupp.single pq z)) + secAmb (augAmb x₀)) =
          (D (H (DFinsupp.single pq z)) + H (D (DFinsupp.single pq z)) +
            secAmb (augAmb (DFinsupp.single pq z))) +
          (D (H x₀) + H (D x₀) + secAmb (augAmb x₀)) := by abel
      rw [hcombine, ih, hhom_z pq z]
  have hD_zero : ∀ x : ChainAmbient P₁ P₂, x ∈ totalChainTerm P₁ P₂ 0 → D x = 0 := by
    intro x hx
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha pq z x₀ hne hzero ih =>
      rcases pq with ⟨p, q⟩
      have hpq : p = 0 ∧ q = 0 := by
        by_contra hne0
        have hsum : p + q ≠ 0 := by omega
        have h0 := hx (p, q) hsum
        simp [hne] at h0
        exact hzero h0
      have hx₀ : x₀ ∈ totalChainTerm P₁ P₂ 0 := by
        intro pq' hpq'
        have hval := hx pq' hpq'
        by_cases heq : pq' = (p, q)
        · subst heq; exact hne
        · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
          exact hval
      rcases hpq with ⟨rfl, rfl⟩
      change totalChainDiffAmbient P₁ P₂ (DFinsupp.single (0, 0) z + x₀) = 0
      rw [map_add, totalChainDiffAmbient_single, ih hx₀]
      simp [totalChainHorizSingle, totalChainVertSingle]
  have hH_mem : ∀ {n : ℕ} {x : ChainAmbient P₁ P₂},
      x ∈ totalChainTerm P₁ P₂ n → H x ∈ totalChainTerm P₁ P₂ (n + 1) := by
    intro n x hx
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha pq z x₀ hne hzero ih =>
      rcases pq with ⟨p, q⟩
      have hsum : p + q = n := by
        by_contra hne_sum
        have h0 := hx (p, q) hne_sum
        simp [hne] at h0
        exact hzero h0
      have hx₀ : x₀ ∈ totalChainTerm P₁ P₂ n := by
        intro pq' hpq'
        have hval := hx pq' hpq'
        by_cases heq : pq' = (p, q)
        · subst heq; exact hne
        · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
          exact hval
      rw [map_add]
      refine Submodule.add_mem _ ?_ (ih hx₀)
      rw [chainH_single]
      cases p with
      | zero =>
        dsimp [chainHSingle]
        refine Submodule.add_mem _ ?_ ?_
        · intro pq' hpq'
          rw [DFinsupp.single_apply]
          split_ifs with heq
          · subst heq; omega
          · rfl
        · intro pq' hpq'
          rw [DFinsupp.single_apply]
          split_ifs with heq
          · subst heq; omega
          · rfl
      | succ p =>
        intro pq' hpq'
        simp only [chainHSingle, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply]
        rw [DFinsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
  have hsec_mem : ∀ w : TensorBimod k A Aᵐᵒᵖ M N, secAmb w ∈ totalChainTerm P₁ P₂ 0 := by
    intro w pq hpq
    simp only [secAmb, chainSecAmb, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply]
    exact DFinsupp.single_eq_of_ne fun h => hpq (by subst h; rfl)
  have haug_sec : ∀ w : TensorBimod k A Aᵐᵒᵖ M N, augAmb (secAmb w) = w := by
    intro w
    obtain ⟨t⟩ := w
    apply tbExt
    simp only [augAmb, secAmb, chainAugAmb, chainSecAmb, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, DFinsupp.single_eq_same]
    change (TensorBimod.map π₁ π₂ (bimodMapK σ₁ σ₂ ⟨t⟩)).toTensor = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      simp only [bimodMapK_mk_tmul, tb_map_mk_tmul, hσ₁ m, hσ₂ n]
    | add u v ihu ihv =>
      rw [tb_mk_add, map_add, map_add, tb_toTensor_add]
      exact congrArg₂ (· + ·) ihu ihv
  have hsurj_aug : Function.Surjective (tensorChainAug P₁ P₂ π₁ π₂) := by
    intro w
    refine ⟨⟨secAmb w, hsec_mem w⟩, ?_⟩
    exact haug_sec w
  have hcomp0_single : ∀ (p q : ℕ) (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj p) (P₂.obj q)),
      p + q = 1 → augAmb (totalChainDiffAmbient P₁ P₂ (DFinsupp.single (p, q) z)) = 0 := by
    rintro p q ⟨t⟩ hpq
    induction t using TensorProduct.induction_on with
    | zero => simp [tb_mk_zero]
    | tmul u v =>
      rw [totalChainDiffAmbient_single]
      have hpq_cases : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
      rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [augAmb, chainAugAmb, totalChainHorizSingle, totalChainVertSingle, hpi_d₁ u]
      · simp [augAmb, chainAugAmb, totalChainHorizSingle, totalChainVertSingle, hpi_d₂ v]
    | add a b iha ihb =>
      rw [tb_mk_add, DFinsupp.single_add, map_add, map_add, iha, ihb, add_zero]
  have hcomp0_aux : ∀ w : ChainAmbient P₁ P₂,
      w ∈ totalChainTerm P₁ P₂ 1 → augAmb (totalChainDiffAmbient P₁ P₂ w) = 0 := by
    intro w hw
    induction w using DFinsupp.induction with
    | h0 => simp
    | ha pq z x₀ hne hzero ih =>
      rcases pq with ⟨p, q⟩
      have hsum : p + q = 1 := by
        by_contra hne_sum
        have h0 := hw (p, q) hne_sum
        simp [hne] at h0
        exact hzero h0
      have hx₀ : x₀ ∈ totalChainTerm P₁ P₂ 1 := by
        intro pq' hpq'
        have hval := hw pq' hpq'
        by_cases heq : pq' = (p, q)
        · subst heq; exact hne
        · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
          exact hval
      rw [map_add, map_add, ih hx₀, add_zero]
      exact hcomp0_single p q z hsum
  have hcomp0 : ∀ y : (tensorChain P₁ P₂).obj 1,
      tensorChainAug P₁ P₂ π₁ π₂ ((tensorChain P₁ P₂).d 0 y) = 0 := fun y =>
    hcomp0_aux y.1 y.2
  have hex_aug : LinearMap.range ((tensorChain P₁ P₂).d 0) =
      LinearMap.ker (tensorChainAug P₁ P₂ π₁ π₂) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact hcomp0 y
    · intro hx
      have haug0 : augAmb x.1 = 0 := hx
      have hDx : D x.1 = 0 := hD_zero x.1 x.2
      have heq := hhom x.1
      rw [hDx, map_zero, add_zero, haug0, map_zero, add_zero] at heq
      refine ⟨⟨H x.1, hH_mem x.2⟩, Subtype.ext ?_⟩
      exact heq
  have hex_deg : ∀ n, LinearMap.range ((tensorChain P₁ P₂).d (n + 1)) =
      LinearMap.ker ((tensorChain P₁ P₂).d n) := by
    intro n
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (tensorChain P₁ P₂).d_comp n y
    · intro hx
      have hDx : D x.1 = 0 := congrArg Subtype.val hx
      have h00 : x.1 (0, 0) = 0 := x.2 (0, 0) (by omega)
      have haug0 : augAmb x.1 = 0 := by
        simp [augAmb, chainAugAmb, h00]
      have heq := hhom x.1
      rw [hDx, map_zero, add_zero, haug0, map_zero, add_zero] at heq
      refine ⟨⟨H x.1, hH_mem x.2⟩, Subtype.ext ?_⟩
      exact heq
  exact ⟨hsurj_aug, hex_aug, hex_deg⟩

end ExactnessTotalChain

/-- Proof of `OMA.S_mo_347647.main`. -/
private theorem main_proof : type_of% @OMA.S_mo_347647.main := by
  intro k _ A _ _ _ M _ _ _ _ N _ _ _ _
  refine ⟨?_, ?_⟩
  · intro E₁ ε₁ E₂ ε₂ h1 h2
    have hInj : ∀ n, Module.Injective (A ⊗[k] Aᵐᵒᵖ) ((tensorCochain E₁ E₂).obj n) := by
      intro n
      refine injective_of_equiv (totalCochainTermEquivPi E₁ E₂ n).symm ?_
      refine pi_injective _ fun p => ?_
      exact tensorBimod_injective (h1.1 p.1) (h2.1 (n - p.1))
    obtain ⟨hinj, hex0, hex⟩ := tensorCochain_exact E₁ ε₁ E₂ ε₂ h1 h2
    exact ⟨hInj, hinj, hex0, hex⟩
  · intro P₁ π₁ P₂ π₂ h1 h2
    have hProj : ∀ n, Module.Projective (A ⊗[k] Aᵐᵒᵖ) ((tensorChain P₁ P₂).obj n) := by
      intro n
      refine projective_of_equiv (totalChainTermEquivPi P₁ P₂ n).symm ?_
      refine pi_projective _ fun p => ?_
      exact tensorBimod_projective (h1.1 p.1) (h2.1 (n - p.1))
    obtain ⟨hsurj, hex0, hex⟩ := tensorChain_exact P₁ π₁ P₂ π₂ h1 h2
    exact ⟨hProj, hsurj, hex0, hex⟩

end OMA.P_mo_347647

/-- Final OMA solution theorem matching `OMA.S_mo_347647.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_347647.main :=
  OMA.P_mo_347647.main_proof
