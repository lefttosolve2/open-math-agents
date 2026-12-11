import OMAStatements.S_mo_416397
import Mathlib

/-!
# Disproof of MathOverflow 416397

We disprove both readings of the question:
- Reading (A) (`ReadingUnderivedHom`): Grothendieck duality with underived Hom fails already
  for the closed immersion `Spec Q -> Spec Q[x]` (`phi0 : Q[x] -> Q`, `x |-> 0`), with
  `A = Q`, `A' = Q[x]`, and `B = f^!(Q[x][0]) = Q[-1]`: the LHS has `H^1 = Q != 0` while the
  RHS is concentrated in degree `0`.
- Reading (B) (`ReadingH0RHom`): Grothendieck duality with `H^0(RHom)` (placed in degree 0)
  fails for `f : P^1_Q -> Spec Q` with `A = O_{P^1}[0]` and `A' = Q[0]`: we construct an
  explicit right adjoint `GFun` to the Cech functor `cechFunctor` on cochain complexes, prove
  both preserve quasi-isomorphisms so `Rf_0 -| f^!_0` exists by localization, show
  `H^0(f^!_0(Q[0])) = 0` via explicit surjectivity of the Cech mate `rhoPair` on all three
  charts of `P^1_Q`, hence `LHS = 0`, whereas `H^0(RHom_Q(Rf_*(O_{P^1}[0]), Q[0])) != 0`.
-/

namespace OMA_mo_416397_Shared

open CategoryTheory Category Limits Opposite Pretriangulated
open OMA.S_mo_416397

section SharedHelpers

variable {C : Type 1} [Category.{0} C] [Abelian C] [HasDerivedCategory.{1} C]

lemma quasiIso_iff_isIso_Q {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    QuasiIso f ↔ IsIso (DerivedCategory.Q.map f) := by
  rw [DerivedCategory.isIso_iff]
  constructor
  · intro hf n
    change IsIso ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C n).map f)
    rw [NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors C n) f]
    exact (quasiIsoAt_iff_isIso_homologyMap f n).mp ((quasiIso_iff f).mp hf n)
  · intro h
    rw [quasiIso_iff]
    intro n
    have hn : IsIso ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C n).map f) := h n
    rw [NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors C n) f] at hn
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact hn

lemma quasiIso_of_ses_middle
    {S₁ S₂ : ShortComplex (CochainComplex C ℤ)}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (f : S₁ ⟶ S₂) [QuasiIso f.τ₁] [QuasiIso f.τ₃] :
    QuasiIso f.τ₂ := by
  rw [quasiIso_iff_isIso_Q]
  let φ : DerivedCategory.triangleOfSES h₁ ⟶ DerivedCategory.triangleOfSES h₂ :=
    { hom₁ := DerivedCategory.Q.map f.τ₁
      hom₂ := DerivedCategory.Q.map f.τ₂
      hom₃ := DerivedCategory.Q.map f.τ₃
      comm₁ := by
        change DerivedCategory.Q.map S₁.f ≫ DerivedCategory.Q.map f.τ₂ =
          DerivedCategory.Q.map f.τ₁ ≫ DerivedCategory.Q.map S₂.f
        rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, f.comm₁₂]
      comm₂ := by
        change DerivedCategory.Q.map S₁.g ≫ DerivedCategory.Q.map f.τ₃ =
          DerivedCategory.Q.map f.τ₂ ≫ DerivedCategory.Q.map S₂.g
        rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, f.comm₂₃]
      comm₃ := DerivedCategory.triangleOfSESδ_naturality h₁ h₂ f }
  have h1 : IsIso φ.hom₁ := (quasiIso_iff_isIso_Q f.τ₁).mp inferInstance
  have h3 : IsIso φ.hom₃ := (quasiIso_iff_isIso_Q f.τ₃).mp inferInstance
  exact isIso₂_of_isIso₁₃ φ
    (DerivedCategory.triangleOfSES_distinguished h₁)
    (DerivedCategory.triangleOfSES_distinguished h₂) h1 h3

end SharedHelpers

/-! ## Section 2: Disproof of Reading (A) (`ReadingUnderivedHom`) -/

end OMA_mo_416397_Shared

namespace OMA_mo_416397_ProofA

open CategoryTheory Category Limits Opposite Pretriangulated
open OMA.S_mo_416397 OMA_mo_416397_Shared

section ReadingA

open scoped TensorProduct

private abbrev R0 := Polynomial ℚ
private noncomputable abbrev phi0 : R0 →+* ℚ := Polynomial.evalRingHom (0 : ℚ)
private noncomputable abbrev inclC : ℚ →+* R0 := Polynomial.C
private noncomputable abbrev U0 : ModuleCat.{0} R0 ⥤ ModuleCat.{0} ℚ :=
  ModuleCat.restrictScalars inclC

/-- Direct tensor-product extension of scalars `V |-> Q[X] ⊗_Q V`. -/
private noncomputable def E0 : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} R0 where
  obj V := ModuleCat.of R0 (R0 ⊗[ℚ] V)
  map {V W} f := ModuleCat.ofHom (LinearMap.baseChange R0 f.hom)
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · exact map_zero _
    · intro r v; rfl
    · intro x₁ x₂ hx₁ hx₂
      change (LinearMap.baseChange R0 (LinearMap.id : V →ₗ[ℚ] V)) (x₁ + x₂) = x₁ + x₂
      rw [map_add]
      exact congrArg₂ (· + ·) hx₁ hx₂
  map_comp {V W Z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · simp
    · intro r v; rfl
    · intro x₁ x₂ hx₁ hx₂
      change (LinearMap.baseChange R0 (f ≫ g).hom) (x₁ + x₂) =
        (LinearMap.baseChange R0 g.hom) ((LinearMap.baseChange R0 f.hom) (x₁ + x₂))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hx₁ hx₂

private lemma E0_map_tmul {V W : ModuleCat.{0} ℚ} (f : V ⟶ W) (r : R0) (v : V) :
    E0.map f (r ⊗ₜ[ℚ] v) = r ⊗ₜ[ℚ] f v := rfl

private lemma E0_map_zero {V W : ModuleCat.{0} ℚ} : E0.map (0 : V ⟶ W) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · exact map_zero _
  · intro r v
    change r ⊗ₜ[ℚ] (0 : W) = 0
    exact TensorProduct.tmul_zero _ _
  · intro x₁ x₂ hx₁ hx₂
    change (LinearMap.baseChange R0 (0 : V →ₗ[ℚ] W)) (x₁ + x₂) = 0
    rw [map_add]
    exact (congrArg₂ (· + ·) hx₁ hx₂).trans (add_zero 0)

/-- `R0`-linear action map `R0 ⊗_Q U0(M) -> M`, `r ⊗ m |-> r • m`. -/
private noncomputable def actionMap (M : ModuleCat.{0} R0) :
    ModuleCat.of R0 (R0 ⊗[ℚ] U0.obj M) ⟶ M :=
  let _ : Module ℚ M := (U0.obj M).isModule
  let b : R0 →ₗ[ℚ] U0.obj M →ₗ[ℚ] M :=
    { toFun := fun r =>
        { toFun := fun m => r • m
          map_add' := fun x y => smul_add r x y
          map_smul' := fun q m => by
            change r • (Polynomial.C q • m) = Polynomial.C q • (r • m)
            rw [smul_smul, smul_smul, mul_comm] }
      map_add' := fun r₁ r₂ => LinearMap.ext fun m => add_smul r₁ r₂ m
      map_smul' := fun q r => LinearMap.ext fun m => by
        change (q • r) • m = Polynomial.C q • (r • m)
        rw [Polynomial.smul_eq_C_mul, mul_smul] }
  let fQ : (R0 ⊗[ℚ] U0.obj M) →ₗ[ℚ] M := TensorProduct.lift b
  ModuleCat.ofHom (X := ModuleCat.of R0 (R0 ⊗[ℚ] U0.obj M)) (Y := M)
    { toFun := fQ
      map_add' := fQ.map_add
      map_smul' := fun p x => by
        dsimp
        refine TensorProduct.induction_on x ?_ ?_ ?_
        · rw [smul_zero, map_zero, smul_zero]
        · intro r m
          change fQ ((p * r) ⊗ₜ[ℚ] m) = p • fQ (r ⊗ₜ[ℚ] m)
          dsimp [fQ, b]
          exact mul_smul p r m
        · intro x₁ x₂ hx₁ hx₂
          rw [smul_add, fQ.map_add, fQ.map_add, smul_add]
          exact congrArg₂ (· + ·) hx₁ hx₂ }

private lemma actionMap_tmul (M : ModuleCat.{0} R0) (r : R0) (m : U0.obj M) :
    actionMap M (r ⊗ₜ[ℚ] m) = r • (m : M) := rfl

/-- Explicit Koszul resolution functor `LFun : K(Q) -> K(Q[X])`. -/
private noncomputable def LObj (A : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    CochainComplex (ModuleCat.{0} R0) ℤ where
  X n := ModuleCat.of R0 ((R0 ⊗[ℚ] A.X n) × (R0 ⊗[ℚ] A.X (n + 1)))
  d i j :=
    if h : i + 1 = j then
      ModuleCat.ofHom
        { toFun := fun p =>
            (LinearMap.baseChange R0 (A.d i j).hom p.1 +
              (Polynomial.X : R0) • (h ▸ p.2),
             -(LinearMap.baseChange R0 (A.d (i + 1) (j + 1)).hom p.2))
          map_add' := fun p q => by
            cases h
            refine Prod.ext ?_ ?_ <;> dsimp
            · rw [map_add, smul_add]; abel
            · rw [map_add, neg_add]
          map_smul' := fun r p => by
            cases h
            refine Prod.ext ?_ ?_ <;> dsimp
            · rw [map_smul, smul_add, smul_smul, smul_smul, mul_comm r Polynomial.X]
            · rw [map_smul, smul_neg] }
    else 0
  shape i j hij := dif_neg hij
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    subst hij hjk
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    dsimp
    rw [dif_pos rfl, dif_pos rfl]
    refine Prod.ext ?_ ?_ <;> dsimp
    · rw [map_add, map_smul, smul_neg]
      have h1 : LinearMap.baseChange R0 (A.d (i + 1) (i + 1 + 1)).hom
          (LinearMap.baseChange R0 (A.d i (i + 1)).hom p.1) = 0 := by
        have : (E0.map (A.d i (i + 1)) ≫ E0.map (A.d (i + 1) (i + 1 + 1))) p.1 = 0 := by
          rw [← E0.map_comp, A.d_comp_d, E0_map_zero]; rfl
        exact this
      rw [h1, zero_add, add_neg_cancel]
    · rw [map_neg, neg_neg]
      have : (E0.map (A.d (i + 1) (i + 1 + 1)) ≫
          E0.map (A.d (i + 1 + 1) (i + 1 + 1 + 1))) p.2 = 0 := by
        rw [← E0.map_comp, A.d_comp_d, E0_map_zero]; rfl
      exact this

private lemma LObj_d_succ (A : CochainComplex (ModuleCat.{0} ℚ) ℤ) (i : ℤ)
    (p : (LObj A).X i) :
    (LObj A).d i (i + 1) p =
      ((LinearMap.baseChange R0 (A.d i (i + 1)).hom p.1 + (Polynomial.X : R0) • p.2,
       -(LinearMap.baseChange R0 (A.d (i + 1) (i + 1 + 1)).hom p.2)) : (LObj A).X (i + 1)) := by
  dsimp [LObj]
  rw [dif_pos rfl]
  rfl

private noncomputable def LFun :
    CochainComplex (ModuleCat.{0} ℚ) ℤ ⥤ CochainComplex (ModuleCat.{0} R0) ℤ where
  obj := LObj
  map {A B} f :=
    { f := fun n => ModuleCat.ofHom
        (LinearMap.prodMap (R := R0) (LinearMap.baseChange R0 (f.f n).hom)
          (LinearMap.baseChange R0 (f.f (n + 1)).hom))
      comm' := fun i j hij => by
        change i + 1 = j at hij
        subst hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro p
        change (LObj B).d i (i + 1)
            ((LinearMap.prodMap (R := R0) (LinearMap.baseChange R0 (f.f i).hom)
              (LinearMap.baseChange R0 (f.f (i + 1)).hom)) p) =
          (LinearMap.prodMap (R := R0) (LinearMap.baseChange R0 (f.f (i + 1)).hom)
            (LinearMap.baseChange R0 (f.f (i + 1 + 1)).hom)) ((LObj A).d i (i + 1) p)
        erw [LObj_d_succ, LObj_d_succ]
        refine Prod.ext ?_ ?_ <;> dsimp
        · rw [map_add, map_smul]
          congr 1
          have : (E0.map (f.f i) ≫ E0.map (B.d i (i + 1))) p.1 =
              (E0.map (A.d i (i + 1)) ≫ E0.map (f.f (i + 1))) p.1 := by
            rw [← E0.map_comp, ← E0.map_comp, f.comm]
          exact this
        · rw [map_neg]
          congr 1
          have : (E0.map (f.f (i + 1)) ≫ E0.map (B.d (i + 1) (i + 1 + 1))) p.2 =
              (E0.map (A.d (i + 1) (i + 1 + 1)) ≫ E0.map (f.f (i + 1 + 1))) p.2 := by
            rw [← E0.map_comp, ← E0.map_comp, f.comm]
          exact this }
  map_id A := by
    ext n p
    refine Prod.ext ?_ ?_
    · exact congrArg (fun g : E0.obj (A.X n) ⟶ E0.obj (A.X n) => g p.1) (E0.map_id (A.X n))
    · exact congrArg (fun g : E0.obj (A.X (n + 1)) ⟶ E0.obj (A.X (n + 1)) => g p.2)
        (E0.map_id (A.X (n + 1)))
  map_comp f g := by
    ext n p
    refine Prod.ext ?_ ?_
    · exact congrArg (fun h : E0.obj _ ⟶ E0.obj _ => h p.1) (E0.map_comp (f.f n) (g.f n))
    · exact congrArg (fun h : E0.obj _ ⟶ E0.obj _ => h p.2)
        (E0.map_comp (f.f (n + 1)) (g.f (n + 1)))

/-- Helper transport along an integer equality on `U0.obj (M.X k)`. -/
private noncomputable def uCast (M : CochainComplex (ModuleCat.{0} R0) ℤ) {a b : ℤ} (h : a = b) :
    U0.obj (M.X a) ⟶ U0.obj (M.X b) :=
  eqToHom (congrArg (fun k => U0.obj (M.X k)) h)

private lemma uCast_refl (M : CochainComplex (ModuleCat.{0} R0) ℤ) (a : ℤ) (x : U0.obj (M.X a)) :
    uCast M (rfl : a = a) x = x := rfl

private lemma uCast_d (M : CochainComplex (ModuleCat.{0} R0) ℤ) {a b c d : ℤ}
    (h1 : a = c) (h2 : b = d) (x : U0.obj (M.X a)) :
    uCast M h2 (U0.map (M.d a b) x) = U0.map (M.d c d) (uCast M h1 x) := by
  subst h1 h2; rfl

/-- Explicit right adjoint functor `FFun : K(Q[X]) -> K(Q)`. -/
private noncomputable def FObj (M : CochainComplex (ModuleCat.{0} R0) ℤ) :
    CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X n := ModuleCat.of ℚ (U0.obj (M.X n) × U0.obj (M.X (n - 1)))
  d i j :=
    if h : i + 1 = j then
      let _ : Module ℚ (U0.obj (M.X i)) := (U0.obj (M.X i)).isModule
      let _ : Module ℚ (U0.obj (M.X j)) := (U0.obj (M.X j)).isModule
      let _ : Module ℚ (U0.obj (M.X (i - 1))) := (U0.obj (M.X (i - 1))).isModule
      let _ : Module ℚ (U0.obj (M.X (j - 1))) := (U0.obj (M.X (j - 1))).isModule
      ModuleCat.ofHom
        { toFun := fun p =>
            (U0.map (M.d i j) p.1,
             uCast M (by omega : i = j - 1) ((Polynomial.X : R0) • (p.1 : M.X i)) -
               U0.map (M.d (i - 1) (j - 1)) p.2)
          map_add' := fun p q => by
            refine Prod.ext ?_ ?_ <;> dsimp
            · exact (U0.map (M.d i j)).hom.map_add p.1 q.1
            · have hadd : (U0.map (M.d (i - 1) (j - 1))).hom (p.2 + q.2) =
                  (U0.map (M.d (i - 1) (j - 1))).hom p.2 + (U0.map (M.d (i - 1) (j - 1))).hom q.2 :=
                (U0.map (M.d (i - 1) (j - 1))).hom.map_add p.2 q.2
              change (uCast M (by omega : i = j - 1)).hom
                  ((Polynomial.X : R0) • ((p.1 : M.X i) + (q.1 : M.X i))) -
                  (U0.map (M.d (i - 1) (j - 1))).hom (p.2 + q.2) =
                ((uCast M (by omega : i = j - 1)).hom ((Polynomial.X : R0) • (p.1 : M.X i)) -
                  (U0.map (M.d (i - 1) (j - 1))).hom p.2) +
                ((uCast M (by omega : i = j - 1)).hom ((Polynomial.X : R0) • (q.1 : M.X i)) -
                  (U0.map (M.d (i - 1) (j - 1))).hom q.2)
              rw [smul_add, (uCast M (by omega : i = j - 1)).hom.map_add, hadd]
              abel
          map_smul' := fun r p => by
            refine Prod.ext ?_ ?_ <;> dsimp
            · exact (U0.map (M.d i j)).hom.map_smul r p.1
            · have hx : (Polynomial.X : R0) • (Polynomial.C r • (p.1 : M.X i)) =
                  Polynomial.C r • ((Polynomial.X : R0) • (p.1 : M.X i)) := by
                rw [smul_smul, smul_smul, mul_comm]
              have huc : (uCast M (by omega : i = j - 1)).hom
                  (Polynomial.C r • ((Polynomial.X : R0) • (p.1 : M.X i))) =
                  r • (uCast M (by omega : i = j - 1)).hom ((Polynomial.X : R0) • (p.1 : M.X i)) :=
                (uCast M (by omega : i = j - 1)).hom.map_smul r
                  ((Polynomial.X : R0) • (p.1 : M.X i))
              change (uCast M (by omega : i = j - 1)).hom
                  ((Polynomial.X : R0) • (Polynomial.C r • (p.1 : M.X i))) -
                  (U0.map (M.d (i - 1) (j - 1))).hom (r • p.2) =
                r • ((uCast M (by omega : i = j - 1)).hom ((Polynomial.X : R0) • (p.1 : M.X i)) -
                  (U0.map (M.d (i - 1) (j - 1))).hom p.2)
              rw [hx, huc, (U0.map (M.d (i - 1) (j - 1))).hom.map_smul r, smul_sub] }
    else 0
  shape i j hij := dif_neg hij
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    subst hij hjk
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    dsimp
    rw [dif_pos rfl, dif_pos rfl]
    refine Prod.ext ?_ ?_ <;> dsimp
    · change (U0.map (M.d (i + 1) (i + 1 + 1))) (U0.map (M.d i (i + 1)) p.1) = 0
      rw [← ModuleCat.comp_apply, ← U0.map_comp, M.d_comp_d, U0.map_zero]; rfl
    · have h1 : i = i + 1 - 1 := by omega
      have h2 : i + 1 = i + 1 + 1 - 1 := by omega
      have hdd : U0.map (M.d (i + 1 - 1) (i + 1 + 1 - 1))
          (U0.map (M.d (i - 1) (i + 1 - 1)) p.2) = 0 := by
        rw [← ModuleCat.comp_apply, ← U0.map_comp, M.d_comp_d, U0.map_zero]; rfl
      change uCast M h2 ((Polynomial.X : R0) • (M.d i (i + 1) p.1)) -
          U0.map (M.d (i + 1 - 1) (i + 1 + 1 - 1))
            (uCast M h1 ((Polynomial.X : R0) • (p.1 : M.X i)) -
              U0.map (M.d (i - 1) (i + 1 - 1)) p.2) = 0
      rw [(U0.map (M.d (i + 1 - 1) (i + 1 + 1 - 1))).hom.map_sub, hdd, sub_zero]
      have hnat : ∀ (a : M.X i),
          uCast M h2 ((Polynomial.X : R0) • (M.d i (i + 1) a)) =
          U0.map (M.d (i + 1 - 1) (i + 1 + 1 - 1)) (uCast M h1 ((Polynomial.X : R0) • a)) := by
        intro a
        have hstep : U0.map (M.d (i + 1 - 1) (i + 1 + 1 - 1))
            (uCast M h1 ((Polynomial.X : R0) • a)) =
            uCast M h2 (U0.map (M.d i (i + 1)) ((Polynomial.X : R0) • a)) :=
          (uCast_d M h1 h2 ((Polynomial.X : R0) • a)).symm
        rw [hstep]
        exact congrArg (uCast M h2) ((M.d i (i + 1)).hom.map_smul Polynomial.X a).symm
      erw [hnat, sub_self]

private lemma FObj_d_succ (M : CochainComplex (ModuleCat.{0} R0) ℤ) (i : ℤ)
    (p : (FObj M).X i) :
    (FObj M).d i (i + 1) p =
      ((U0.map (M.d i (i + 1)) p.1,
       uCast M (by omega : i = i + 1 - 1) ((Polynomial.X : R0) • (p.1 : M.X i)) -
         U0.map (M.d (i - 1) (i + 1 - 1)) p.2) : (FObj M).X (i + 1)) := by
  dsimp [FObj]
  rw [dif_pos rfl]
  rfl

private noncomputable def FFun :
    CochainComplex (ModuleCat.{0} R0) ℤ ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ where
  obj := FObj
  map {M N} f :=
    { f := fun n => ModuleCat.ofHom
        (LinearMap.prodMap (R := ℚ) (U0.map (f.f n)).hom (U0.map (f.f (n - 1))).hom)
      comm' := fun i j hij => by
        change i + 1 = j at hij
        subst hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro p
        change (FObj N).d i (i + 1)
            ((LinearMap.prodMap (R := ℚ) (U0.map (f.f i)).hom (U0.map (f.f (i - 1))).hom) p) =
          (LinearMap.prodMap (R := ℚ) (U0.map (f.f (i + 1))).hom (U0.map (f.f (i + 1 - 1))).hom)
            ((FObj M).d i (i + 1) p)
        erw [FObj_d_succ, FObj_d_succ]
        refine Prod.ext ?_ ?_ <;> dsimp
        · exact congrArg (fun g : M.X i ⟶ N.X (i + 1) => g (p.1 : M.X i)) (f.comm i (i + 1))
        · erw [(U0.map (f.f (i + 1 - 1))).hom.map_sub]
          congr 1
          · have hnat : ∀ {a b : ℤ} (h : a = b) (x : M.X a),
                uCast N h ((Polynomial.X : R0) • (f.f a x)) =
                U0.map (f.f b) (uCast M h ((Polynomial.X : R0) • x)) := by
              intro a b h x; subst h
              exact ((f.f a).hom.map_smul Polynomial.X x).symm
            exact hnat (by omega : i = i + 1 - 1) p.1
          · exact congrArg (fun g : M.X (i - 1) ⟶ N.X (i + 1 - 1) => g (p.2 : M.X (i - 1)))
              (f.comm (i - 1) (i + 1 - 1)) }
  map_id M := by ext n p; rfl
  map_comp f g := by ext n p; rfl

/-- Helper transport along an integer equality on `R0 ⊗[ℚ] A.X k`. -/
private noncomputable def tCast (A : CochainComplex (ModuleCat.{0} ℚ) ℤ) {a b : ℤ} (h : a = b) :
    (R0 ⊗[ℚ] A.X a) →ₗ[R0] (R0 ⊗[ℚ] A.X b) :=
  (eqToHom (congrArg (fun k => ModuleCat.of R0 (R0 ⊗[ℚ] A.X k)) h) :
    ModuleCat.of R0 (R0 ⊗[ℚ] A.X a) ⟶ ModuleCat.of R0 (R0 ⊗[ℚ] A.X b)).hom

private lemma tCast_tmul (A : CochainComplex (ModuleCat.{0} ℚ) ℤ) {a b : ℤ} (h : a = b)
    (r : R0) (x : A.X a) :
    tCast A h (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] (h ▸ x) := by
  subst h; rfl

/-- Unit of `LFun ⊣ FFun`: `a |-> ((1 ⊗ a, 0), (0, 1 ⊗ a))`. -/
private noncomputable def unitLF : 𝟭 _ ⟶ LFun ⋙ FFun where
  app A :=
    { f := fun n => ModuleCat.ofHom
        { toFun := fun a =>
            (((1 : R0) ⊗ₜ[ℚ] a, 0),
             (0, tCast A (by omega : n = n - 1 + 1) ((1 : R0) ⊗ₜ[ℚ] a)))
          map_add' := fun x y => by
            refine Prod.ext (Prod.ext (TensorProduct.tmul_add _ _ _) (add_zero 0).symm)
              (Prod.ext (add_zero 0).symm ?_)
            change tCast A (by omega : n = n - 1 + 1) ((1 : R0) ⊗ₜ[ℚ] (x + y)) =
              tCast A (by omega : n = n - 1 + 1) ((1 : R0) ⊗ₜ[ℚ] x) +
              tCast A (by omega : n = n - 1 + 1) ((1 : R0) ⊗ₜ[ℚ] y)
            rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun r a => by
            have h1 : (1 : R0) ⊗ₜ[ℚ] (r • a) = Polynomial.C r • ((1 : R0) ⊗ₜ[ℚ] a) := by
              rw [← TensorProduct.smul_tmul, Polynomial.smul_eq_C_mul, mul_one,
                TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            refine Prod.ext (Prod.ext h1 (smul_zero _).symm) (Prod.ext (smul_zero _).symm ?_)
            change tCast A (by omega : n = n - 1 + 1) ((1 : R0) ⊗ₜ[ℚ] (r • a)) =
              Polynomial.C r • tCast A (by omega : n = n - 1 + 1) ((1 : R0) ⊗ₜ[ℚ] a)
            rw [h1, map_smul] }
      comm' := fun i j hij => by
        change i + 1 = j at hij
        subst hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        change (FObj (LObj A)).d i (i + 1)
            ((((1 : R0) ⊗ₜ[ℚ] a, 0),
              (0, tCast A (by omega : i = i - 1 + 1) ((1 : R0) ⊗ₜ[ℚ] a))) : (FObj (LObj A)).X i) =
          ((((1 : R0) ⊗ₜ[ℚ] A.d i (i + 1) a, 0),
            (0, tCast A (by omega : i + 1 = i + 1 - 1 + 1) ((1 : R0) ⊗ₜ[ℚ] A.d i (i + 1) a))) :
            (FObj (LObj A)).X (i + 1))
        erw [FObj_d_succ, LObj_d_succ]
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change (1 : R0) ⊗ₜ[ℚ] A.d i (i + 1) a + (Polynomial.X : R0) • 0 =
            (1 : R0) ⊗ₜ[ℚ] A.d i (i + 1) a
          rw [smul_zero, add_zero]
        · exact (by simp : -(0 : R0 ⊗[ℚ] A.X (i + 1 + 1)) = 0)
        · have hstep : ∀ {k m : ℤ} (hk : i = k) (hm : k = m + 1),
              uCast (LObj A) hk
                ((Polynomial.X : R0) • ((1 : R0) ⊗ₜ[ℚ] a, (0 : R0 ⊗[ℚ] A.X (i + 1)))) -
              U0.map ((LObj A).d m k) (0, tCast A (by omega : i = m + 1) ((1 : R0) ⊗ₜ[ℚ] a)) =
              ((0 : R0 ⊗[ℚ] A.X k),
                tCast A (by omega : i + 1 = k + 1) ((1 : R0) ⊗ₜ[ℚ] A.d i (i + 1) a)) := by
            intro k m hk hm
            subst hk
            have hm' : m + 1 = i := hm.symm
            dsimp [uCast, tCast, LObj]
            rw [dif_pos hm']
            subst hm'
            let a' : A.X (m + 1) := a
            refine Prod.ext ?_ ?_ <;> dsimp
            · change (Polynomial.X : R0) • ((1 : R0) ⊗ₜ[ℚ] a') -
                (LinearMap.baseChange R0 (A.d m (m + 1)).hom 0 +
                  (Polynomial.X : R0) • ((1 : R0) ⊗ₜ[ℚ] a')) = 0
              rw [map_zero, zero_add, sub_self]
            · change (Polynomial.X : R0) • (0 : R0 ⊗[ℚ] A.X (m + 1 + 1)) -
                -(LinearMap.baseChange R0 (A.d (m + 1) (m + 1 + 1)).hom ((1 : R0) ⊗ₜ[ℚ] a')) =
                (1 : R0) ⊗ₜ[ℚ] A.d (m + 1) (m + 1 + 1) a'
              rw [smul_zero, zero_sub, neg_neg]; rfl
          exact hstep (by omega : i = i + 1 - 1) (by omega : i + 1 - 1 = (i - 1) + 1) }
  naturality A B f := by
    ext n a
    refine Prod.ext
      (Prod.ext rfl (by
        change (0 : R0 ⊗[ℚ] B.X (n + 1)) = LinearMap.baseChange R0 (f.f (n + 1)).hom 0
        rw [map_zero]))
      (Prod.ext (by
        change (0 : R0 ⊗[ℚ] B.X (n - 1)) = LinearMap.baseChange R0 (f.f (n - 1)).hom 0
        rw [map_zero]) ?_)
    have hnat : ∀ {k : ℤ} (hk : n = k),
        tCast B hk ((1 : R0) ⊗ₜ[ℚ] f.f n a) =
        LinearMap.baseChange R0 (f.f k).hom (tCast A hk ((1 : R0) ⊗ₜ[ℚ] a)) := by
      intro k hk; subst hk; rfl
    exact hnat (by omega : n = n - 1 + 1)

/-- Counit of `LFun ⊣ FFun`: `(r ⊗ (a, b), s ⊗ (c, e)) |-> r • a + s • e`. -/
private noncomputable def counitF (M : CochainComplex (ModuleCat.{0} R0) ℤ) (n : ℤ) :
    (LObj (FObj M)).X n →ₗ[R0] M.X n :=
  let _ : Module ℚ (U0.obj (M.X n)) := (U0.obj (M.X n)).isModule
  let _ : Module ℚ (U0.obj (M.X (n - 1))) := (U0.obj (M.X (n - 1))).isModule
  let _ : Module ℚ (U0.obj (M.X (n + 1))) := (U0.obj (M.X (n + 1))).isModule
  let _ : Module ℚ (U0.obj (M.X (n + 1 - 1))) := (U0.obj (M.X (n + 1 - 1))).isModule
  let p1 : (R0 ⊗[ℚ] (FObj M).X n) →ₗ[R0] M.X n :=
    (actionMap (M.X n)).hom.comp
      (LinearMap.baseChange R0 (LinearMap.fst ℚ (U0.obj (M.X n)) (U0.obj (M.X (n - 1)))))
  let p2 : (R0 ⊗[ℚ] (FObj M).X (n + 1)) →ₗ[R0] M.X n :=
    (actionMap (M.X n)).hom.comp
      (LinearMap.baseChange R0
        ((uCast M (by omega : n + 1 - 1 = n)).hom.comp
          (LinearMap.snd ℚ (U0.obj (M.X (n + 1))) (U0.obj (M.X (n + 1 - 1))))))
  p1.coprod p2

private lemma counitF_tmul_inl (M : CochainComplex (ModuleCat.{0} R0) ℤ) (n : ℤ)
    (r : R0) (ab : (FObj M).X n) :
    counitF M n ((r ⊗ₜ[ℚ] ab, 0) : (LObj (FObj M)).X n) = r • (ab.1 : M.X n) := by
  dsimp only [counitF]
  erw [LinearMap.coprod_apply, LinearMap.map_zero, add_zero]
  rfl

private lemma counitF_tmul_inr (M : CochainComplex (ModuleCat.{0} R0) ℤ) (n : ℤ)
    (s : R0) (ce : (FObj M).X (n + 1)) :
    counitF M n ((0, s ⊗ₜ[ℚ] ce) : (LObj (FObj M)).X n) =
      s • (uCast M (by omega : n + 1 - 1 = n) ce.2 : M.X n) := by
  dsimp only [counitF]
  erw [LinearMap.coprod_apply, LinearMap.map_zero, zero_add]
  rfl

private noncomputable def counitLF : FFun ⋙ LFun ⟶ 𝟭 _ where
  app M :=
    { f := fun n => ModuleCat.ofHom (counitF M n)
      comm' := fun i j hij => by
        change i + 1 = j at hij
        subst hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro p
        have hfst : ∀ u : R0 ⊗[ℚ] (FObj M).X i,
            M.d i (i + 1) (counitF M i ((u, 0) : (LObj (FObj M)).X i)) =
            counitF M (i + 1) ((LObj (FObj M)).d i (i + 1) ((u, 0) : (LObj (FObj M)).X i)) := by
          intro u
          refine TensorProduct.induction_on u ?_ ?_ ?_
          · change M.d i (i + 1) (counitF M i 0) = counitF M (i + 1) ((LObj (FObj M)).d i (i + 1) 0)
            erw [(counitF M i).map_zero, (M.d i (i + 1)).hom.map_zero,
              ((LObj (FObj M)).d i (i + 1)).hom.map_zero, (counitF M (i + 1)).map_zero]
          · intro r ab
            erw [LObj_d_succ]
            have h0 : (((LinearMap.baseChange R0 ((FObj M).d i (i + 1)).hom) (r ⊗ₜ[ℚ] ab) +
                (Polynomial.X : R0) • 0,
                -(LinearMap.baseChange R0 ((FObj M).d (i + 1) (i + 1 + 1)).hom) 0) :
                  (LObj (FObj M)).X (i + 1)) =
                ((r ⊗ₜ[ℚ] (FObj M).d i (i + 1) ab, 0) : (LObj (FObj M)).X (i + 1)) := by
              refine Prod.ext ?_ ?_
              · rw [smul_zero, add_zero]; rfl
              · rw [map_zero, neg_zero]
            erw [h0, counitF_tmul_inl, counitF_tmul_inl, FObj_d_succ]
            exact (M.d i (i + 1)).hom.map_smul r ab.1
          · intro u₁ u₂ hu₁ hu₂
            have hsp : ((u₁ + u₂, (0 : R0 ⊗[ℚ] (FObj M).X (i + 1))) : (LObj (FObj M)).X i) =
                ((u₁, 0) : (LObj (FObj M)).X i) + ((u₂, 0) : (LObj (FObj M)).X i) :=
              Prod.ext rfl (add_zero 0).symm
            erw [hsp, (counitF M i).map_add, (M.d i (i + 1)).hom.map_add,
              ((LObj (FObj M)).d i (i + 1)).hom.map_add, (counitF M (i + 1)).map_add]
            exact congrArg₂ (· + ·) hu₁ hu₂
        have hsnd : ∀ v : R0 ⊗[ℚ] (FObj M).X (i + 1),
            M.d i (i + 1) (counitF M i ((0, v) : (LObj (FObj M)).X i)) =
            counitF M (i + 1) ((LObj (FObj M)).d i (i + 1) ((0, v) : (LObj (FObj M)).X i)) := by
          intro v
          refine TensorProduct.induction_on v ?_ ?_ ?_
          · change M.d i (i + 1) (counitF M i 0) = counitF M (i + 1) ((LObj (FObj M)).d i (i + 1) 0)
            erw [(counitF M i).map_zero, (M.d i (i + 1)).hom.map_zero,
              ((LObj (FObj M)).d i (i + 1)).hom.map_zero, (counitF M (i + 1)).map_zero]
          · intro s ce
            erw [LObj_d_succ]
            have hsp : ((LinearMap.baseChange R0 ((FObj M).d i (i + 1)).hom 0 +
                (Polynomial.X : R0) • (s ⊗ₜ[ℚ] ce),
                -(LinearMap.baseChange R0 ((FObj M).d (i + 1) (i + 1 + 1)).hom (s ⊗ₜ[ℚ] ce))) :
                  (LObj (FObj M)).X (i + 1)) =
                (((Polynomial.X * s) ⊗ₜ[ℚ] ce, 0) : (LObj (FObj M)).X (i + 1)) +
                ((0, (-s) ⊗ₜ[ℚ] (FObj M).d (i + 1) (i + 1 + 1) ce) :
                  (LObj (FObj M)).X (i + 1)) := by
              refine Prod.ext ?_ ?_ <;> dsimp
              · rw [map_zero, zero_add, add_zero, TensorProduct.smul_tmul', smul_eq_mul]
              · rw [zero_add, TensorProduct.neg_tmul]
            erw [hsp, (counitF M (i + 1)).map_add, counitF_tmul_inl, counitF_tmul_inr,
              counitF_tmul_inr, FObj_d_succ]
            have hcast : ∀ {a b : ℤ} (h1 : a = i) (h2 : i + 1 = b)
                (y : M.X (i + 1)) (x : U0.obj (M.X a)),
                (uCast M h2.symm (uCast M h2 y - U0.map (M.d a b) x) : M.X (i + 1)) =
                y - M.d i (i + 1) (uCast M h1 x) := by
              intro a b h1 h2 y x
              subst h1 h2
              rfl
            let ce1 : M.X (i + 1) := ce.1
            let ce2i : M.X i := uCast M (by omega : i + 1 - 1 = i) ce.2
            erw [hcast (by omega : i + 1 - 1 = i) (by omega : i + 1 = i + 1 + 1 - 1)
              ((Polynomial.X : R0) • ce1) ce.2]
            change M.d i (i + 1) (s • ce2i) =
              (Polynomial.X * s) • ce1 + (-s) • ((Polynomial.X : R0) • ce1 - M.d i (i + 1) ce2i)
            have hmul : (Polynomial.X * s) • ce1 = s • (Polynomial.X : R0) • ce1 := by
              rw [mul_comm, mul_smul]
            erw [neg_smul, smul_sub, (M.d i (i + 1)).hom.map_smul, hmul]
            abel
          · intro v₁ v₂ hv₁ hv₂
            have hsp : (((0 : R0 ⊗[ℚ] (FObj M).X i), v₁ + v₂) : (LObj (FObj M)).X i) =
                ((0, v₁) : (LObj (FObj M)).X i) + ((0, v₂) : (LObj (FObj M)).X i) :=
              Prod.ext (add_zero 0).symm rfl
            erw [hsp, (counitF M i).map_add, (M.d i (i + 1)).hom.map_add,
              ((LObj (FObj M)).d i (i + 1)).hom.map_add, (counitF M (i + 1)).map_add]
            exact congrArg₂ (· + ·) hv₁ hv₂
        have hp : p = ((p.1, 0) : (LObj (FObj M)).X i) + ((0, p.2) : (LObj (FObj M)).X i) :=
          Prod.ext (add_zero _).symm (zero_add _).symm
        change M.d i (i + 1) (counitF M i p) = counitF M (i + 1) ((LObj (FObj M)).d i (i + 1) p)
        erw [hp, (counitF M i).map_add, (M.d i (i + 1)).hom.map_add,
          ((LObj (FObj M)).d i (i + 1)).hom.map_add, (counitF M (i + 1)).map_add]
        exact congrArg₂ (· + ·) (hfst p.1) (hsnd p.2) }
  naturality M N f := by
    ext n p
    have h1 : ∀ u : R0 ⊗[ℚ] (FObj M).X n,
        counitF N n ((LFun.map (FFun.map f)).f n ((u, 0) : (LObj (FObj M)).X n)) =
        f.f n (counitF M n ((u, 0) : (LObj (FObj M)).X n)) := by
      intro u
      refine TensorProduct.induction_on u ?_ ?_ ?_
      · change counitF N n ((LFun.map (FFun.map f)).f n 0) = f.f n (counitF M n 0)
        erw [((LFun.map (FFun.map f)).f n).hom.map_zero, (counitF N n).map_zero,
          (counitF M n).map_zero, (f.f n).hom.map_zero]
      · intro r ab
        have h0 : (LFun.map (FFun.map f)).f n ((r ⊗ₜ[ℚ] ab, 0) : (LObj (FObj M)).X n) =
            ((r ⊗ₜ[ℚ] (FFun.map f).f n ab, 0) : (LObj (FObj N)).X n) :=
          Prod.ext rfl (LinearMap.baseChange R0 ((FFun.map f).f (n + 1)).hom).map_zero
        erw [h0, counitF_tmul_inl, counitF_tmul_inl]
        exact ((f.f n).hom.map_smul r ab.1).symm
      · intro u₁ u₂ hu₁ hu₂
        have hsp : ((u₁ + u₂, (0 : R0 ⊗[ℚ] (FObj M).X (n + 1))) : (LObj (FObj M)).X n) =
            ((u₁, 0) : (LObj (FObj M)).X n) + ((u₂, 0) : (LObj (FObj M)).X n) :=
          Prod.ext rfl (add_zero 0).symm
        erw [hsp, ((LFun.map (FFun.map f)).f n).hom.map_add, (counitF N n).map_add,
          (counitF M n).map_add, (f.f n).hom.map_add]
        exact congrArg₂ (· + ·) hu₁ hu₂
    have h2 : ∀ v : R0 ⊗[ℚ] (FObj M).X (n + 1),
        counitF N n ((LFun.map (FFun.map f)).f n ((0, v) : (LObj (FObj M)).X n)) =
        f.f n (counitF M n ((0, v) : (LObj (FObj M)).X n)) := by
      intro v
      refine TensorProduct.induction_on v ?_ ?_ ?_
      · change counitF N n ((LFun.map (FFun.map f)).f n 0) = f.f n (counitF M n 0)
        erw [((LFun.map (FFun.map f)).f n).hom.map_zero, (counitF N n).map_zero,
          (counitF M n).map_zero, (f.f n).hom.map_zero]
      · intro s ce
        have h0 : (LFun.map (FFun.map f)).f n ((0, s ⊗ₜ[ℚ] ce) : (LObj (FObj M)).X n) =
            ((0, s ⊗ₜ[ℚ] (FFun.map f).f (n + 1) ce) : (LObj (FObj N)).X n) :=
          Prod.ext (LinearMap.baseChange R0 ((FFun.map f).f n).hom).map_zero rfl
        erw [h0, counitF_tmul_inr, counitF_tmul_inr]
        have hcast : ∀ {a : ℤ} (h : a = n) (x : U0.obj (M.X a)),
            uCast N h (U0.map (f.f a) x) = f.f n (uCast M h x) := by
          intro a h x; subst h; rfl
        change s • (uCast N (by omega : n + 1 - 1 = n) (U0.map (f.f (n + 1 - 1)) ce.2) : N.X n) = _
        erw [hcast (by omega : n + 1 - 1 = n) ce.2]
        exact ((f.f n).hom.map_smul s _).symm
      · intro v₁ v₂ hv₁ hv₂
        have hsp : (((0 : R0 ⊗[ℚ] (FObj M).X n), v₁ + v₂) : (LObj (FObj M)).X n) =
            ((0, v₁) : (LObj (FObj M)).X n) + ((0, v₂) : (LObj (FObj M)).X n) :=
          Prod.ext (add_zero 0).symm rfl
        erw [hsp, ((LFun.map (FFun.map f)).f n).hom.map_add, (counitF N n).map_add,
          (counitF M n).map_add, (f.f n).hom.map_add]
        exact congrArg₂ (· + ·) hv₁ hv₂
    have hp : (p : (LObj (FObj M)).X n) =
        ((p.1, 0) : (LObj (FObj M)).X n) + ((0, p.2) : (LObj (FObj M)).X n) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    change counitF N n ((LFun.map (FFun.map f)).f n p) = f.f n (counitF M n p)
    erw [hp, ((LFun.map (FFun.map f)).f n).hom.map_add, (counitF N n).map_add,
      (counitF M n).map_add, (f.f n).hom.map_add]
    exact congrArg₂ (· + ·) (h1 p.1) (h2 p.2)

/-- Strict exact adjunction `LFun ⊣ FFun` via unit and counit. -/
private noncomputable def adjLF : LFun ⊣ FFun :=
  Adjunction.mkOfUnitCounit
    { unit := unitLF
      counit := counitLF
      left_triangle := by
        ext A n p
        have h1 : ∀ u : R0 ⊗[ℚ] A.X n,
            counitF (LObj A) n ((LFun.map (unitLF.app A)).f n ((u, 0) : (LObj A).X n)) =
            ((u, 0) : (LObj A).X n) := by
          intro u
          refine TensorProduct.induction_on u ?_ ?_ ?_
          · change counitF (LObj A) n ((LFun.map (unitLF.app A)).f n 0) = 0
            erw [((LFun.map (unitLF.app A)).f n).hom.map_zero, (counitF (LObj A) n).map_zero]
          · intro r a
            have h0 : (LFun.map (unitLF.app A)).f n ((r ⊗ₜ[ℚ] a, 0) : (LObj A).X n) =
                ((r ⊗ₜ[ℚ] (unitLF.app A).f n a, 0) : (LObj (FObj (LObj A))).X n) :=
              Prod.ext rfl (LinearMap.baseChange R0 ((unitLF.app A).f (n + 1)).hom).map_zero
            erw [h0, counitF_tmul_inl]
            refine Prod.ext ?_ (smul_zero r)
            change r • ((1 : R0) ⊗ₜ[ℚ] a) = r ⊗ₜ[ℚ] a
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          · intro u₁ u₂ hu₁ hu₂
            have hsp : ((u₁ + u₂, (0 : R0 ⊗[ℚ] A.X (n + 1))) : (LObj A).X n) =
                ((u₁, 0) : (LObj A).X n) + ((u₂, 0) : (LObj A).X n) :=
              Prod.ext rfl (add_zero 0).symm
            erw [hsp, ((LFun.map (unitLF.app A)).f n).hom.map_add, (counitF (LObj A) n).map_add]
            exact congrArg₂ (· + ·) hu₁ hu₂
        have h2 : ∀ v : R0 ⊗[ℚ] A.X (n + 1),
            counitF (LObj A) n ((LFun.map (unitLF.app A)).f n ((0, v) : (LObj A).X n)) =
            ((0, v) : (LObj A).X n) := by
          intro v
          refine TensorProduct.induction_on v ?_ ?_ ?_
          · change counitF (LObj A) n ((LFun.map (unitLF.app A)).f n 0) = 0
            erw [((LFun.map (unitLF.app A)).f n).hom.map_zero, (counitF (LObj A) n).map_zero]
          · intro s b
            have h0 : (LFun.map (unitLF.app A)).f n ((0, s ⊗ₜ[ℚ] b) : (LObj A).X n) =
                ((0, s ⊗ₜ[ℚ] (unitLF.app A).f (n + 1) b) : (LObj (FObj (LObj A))).X n) :=
              Prod.ext (LinearMap.baseChange R0 ((unitLF.app A).f n).hom).map_zero rfl
            erw [h0, counitF_tmul_inr]
            have hcast : ∀ {k : ℤ} (hk : k = n),
                uCast (LObj A) hk ((0 : R0 ⊗[ℚ] A.X k),
                  tCast A (by omega : n + 1 = k + 1) ((1 : R0) ⊗ₜ[ℚ] b)) =
                (0, (1 : R0) ⊗ₜ[ℚ] b) := by
              intro k hk; subst hk; rfl
            change s • uCast (LObj A) (by omega : n + 1 - 1 = n) _ = (0, s ⊗ₜ[ℚ] b)
            erw [hcast (by omega : n + 1 - 1 = n)]
            refine Prod.ext (smul_zero s) ?_
            change s • ((1 : R0) ⊗ₜ[ℚ] b) = s ⊗ₜ[ℚ] b
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          · intro v₁ v₂ hv₁ hv₂
            have hsp : (((0 : R0 ⊗[ℚ] A.X n), v₁ + v₂) : (LObj A).X n) =
                ((0, v₁) : (LObj A).X n) + ((0, v₂) : (LObj A).X n) :=
              Prod.ext (add_zero 0).symm rfl
            erw [hsp, ((LFun.map (unitLF.app A)).f n).hom.map_add, (counitF (LObj A) n).map_add]
            exact congrArg₂ (· + ·) hv₁ hv₂
        have hp : (p : (LObj A).X n) = ((p.1, 0) : (LObj A).X n) + ((0, p.2) : (LObj A).X n) :=
          Prod.ext (add_zero _).symm (zero_add _).symm
        change counitF (LObj A) n ((LFun.map (unitLF.app A)).f n p) = p
        erw [hp, ((LFun.map (unitLF.app A)).f n).hom.map_add, (counitF (LObj A) n).map_add]
        exact congrArg₂ (· + ·) (h1 p.1) (h2 p.2)
      right_triangle := by
        ext M n ab
        refine Prod.ext ?_ ?_
        · change counitF M n (((1 : R0) ⊗ₜ[ℚ] ab, 0) : (LObj (FObj M)).X n) = ab.1
          erw [counitF_tmul_inl, one_smul]
        · have hcast : ∀ {k : ℤ} (hk : n = k + 1),
              counitF M k ((0, tCast (FObj M) hk ((1 : R0) ⊗ₜ[ℚ] ab)) : (LObj (FObj M)).X k) =
              uCast M (by omega : n - 1 = k) ab.2 := by
            intro k hk
            subst hk
            dsimp [tCast]
            erw [counitF_tmul_inr, one_smul]
          exact hcast (by omega : n = n - 1 + 1) }

/-- Evaluation-at-0 map `R0 ⊗_Q V -> (restrictScalars phi0)(V)`. -/
private noncomputable def evalZeroMap (V : ModuleCat.{0} ℚ) :
    ModuleCat.of R0 (R0 ⊗[ℚ] V) ⟶ (ModuleCat.restrictScalars phi0).obj V :=
  let b : R0 →ₗ[ℚ] V →ₗ[ℚ] V :=
    { toFun := fun r => r.eval 0 • (LinearMap.id : V →ₗ[ℚ] V)
      map_add' := fun r₁ r₂ => LinearMap.ext fun v => by
        dsimp; rw [Polynomial.eval_add, add_smul]
      map_smul' := fun q r => LinearMap.ext fun v => by
        dsimp; rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_smul] }
  let fQ : (R0 ⊗[ℚ] V) →ₗ[ℚ] V := TensorProduct.lift b
  ModuleCat.ofHom (X := ModuleCat.of R0 (R0 ⊗[ℚ] V)) (Y := (ModuleCat.restrictScalars phi0).obj V)
    { toFun := fQ
      map_add' := fQ.map_add
      map_smul' := fun p x => by
        dsimp
        refine TensorProduct.induction_on x ?_ ?_ ?_
        · rw [smul_zero, fQ.map_zero]
          exact (smul_zero (A := (ModuleCat.restrictScalars phi0).obj V) p).symm
        · intro r v
          change fQ ((p * r) ⊗ₜ[ℚ] v) = p.eval 0 • fQ (r ⊗ₜ[ℚ] v)
          dsimp [fQ, b]
          rw [Polynomial.eval_mul, mul_smul]
        · intro x₁ x₂ hx₁ hx₂
          rw [smul_add, fQ.map_add, fQ.map_add]
          change fQ (p • x₁) + fQ (p • x₂) = p.eval 0 • (fQ x₁ + fQ x₂)
          rw [smul_add]
          exact congrArg₂ (· + ·) hx₁ hx₂ }

private lemma evalZeroMap_tmul (V : ModuleCat.{0} ℚ) (r : R0) (v : V) :
    evalZeroMap V (r ⊗ₜ[ℚ] v) = r.eval 0 • v := rfl

private noncomputable def eps0App (A : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    LFun.obj A ⟶
      ((ModuleCat.restrictScalars phi0).mapHomologicalComplex (ComplexShape.up ℤ)).obj A where
  f n :=
    let _ : Module R0 ((ModuleCat.restrictScalars phi0).obj (A.X n)) :=
      ((ModuleCat.restrictScalars phi0).obj (A.X n)).isModule
    ModuleCat.ofHom (X := (LObj A).X n) (Y := (ModuleCat.restrictScalars phi0).obj (A.X n))
      ((evalZeroMap (A.X n)).hom.comp
        (LinearMap.fst R0 (R0 ⊗[ℚ] A.X n) (R0 ⊗[ℚ] A.X (n + 1))))
  comm' i j hij := by
    change i + 1 = j at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change A.d i (i + 1) (evalZeroMap (A.X i) p.1) =
      evalZeroMap (A.X (i + 1)) ((LObj A).d i (i + 1) p).1
    erw [LObj_d_succ]
    dsimp
    rw [(evalZeroMap (A.X (i + 1))).hom.map_add]
    have h1 : ∀ u : R0 ⊗[ℚ] A.X i,
        evalZeroMap (A.X (i + 1)) (LinearMap.baseChange R0 (A.d i (i + 1)).hom u) =
        A.d i (i + 1) (evalZeroMap (A.X i) u) := by
      intro u
      refine TensorProduct.induction_on u ?_ ?_ ?_
      · rw [map_zero, (evalZeroMap (A.X (i + 1))).hom.map_zero, (evalZeroMap (A.X i)).hom.map_zero]
        exact ((A.d i (i + 1)).hom.map_zero).symm
      · intro r a
        change evalZeroMap (A.X (i + 1)) (r ⊗ₜ[ℚ] A.d i (i + 1) a) =
          A.d i (i + 1) (evalZeroMap (A.X i) (r ⊗ₜ[ℚ] a))
        rw [evalZeroMap_tmul, evalZeroMap_tmul, map_smul]
      · intro u₁ u₂ hu₁ hu₂
        erw [map_add, (evalZeroMap (A.X (i + 1))).hom.map_add,
          (evalZeroMap (A.X i)).hom.map_add, (A.d i (i + 1)).hom.map_add]
        exact congrArg₂ (· + ·) hu₁ hu₂
    have h2 : ∀ v : R0 ⊗[ℚ] A.X (i + 1),
        evalZeroMap (A.X (i + 1)) ((Polynomial.X : R0) • v) = 0 := by
      intro v
      change (evalZeroMap (A.X (i + 1))).hom ((Polynomial.X : R0) • v) = 0
      rw [(evalZeroMap (A.X (i + 1))).hom.map_smul]
      change Polynomial.eval 0 (Polynomial.X : R0) • evalZeroMap (A.X (i + 1)) v = 0
      rw [Polynomial.eval_X, zero_smul]
    erw [h1, h2, add_zero]

private noncomputable def eps0 :
    LFun ⟶ (ModuleCat.restrictScalars phi0).mapHomologicalComplex (ComplexShape.up ℤ) where
  app := eps0App
  naturality A B f := by
    ext n p
    change evalZeroMap (B.X n) (LinearMap.baseChange R0 (f.f n).hom p.1) =
      f.f n (evalZeroMap (A.X n) p.1)
    refine TensorProduct.induction_on p.1 ?_ ?_ ?_
    · rw [map_zero, (evalZeroMap (B.X n)).hom.map_zero, (evalZeroMap (A.X n)).hom.map_zero]
      exact ((f.f n).hom.map_zero).symm
    · intro r a
      change evalZeroMap (B.X n) (r ⊗ₜ[ℚ] f.f n a) = f.f n (evalZeroMap (A.X n) (r ⊗ₜ[ℚ] a))
      rw [evalZeroMap_tmul, evalZeroMap_tmul, (f.f n).hom.map_smul]
    · intro u₁ u₂ hu₁ hu₂
      erw [map_add, (evalZeroMap (B.X n)).hom.map_add, (evalZeroMap (A.X n)).hom.map_add,
        (f.f n).hom.map_add]
      exact congrArg₂ (· + ·) hu₁ hu₂

/-- Polynomial shift-quotient `divX` as a `Q`-linear map. -/
private noncomputable def divXLin : R0 →ₗ[ℚ] R0 where
  toFun r := Polynomial.divX r
  map_add' _ _ := Polynomial.divX_add
  map_smul' c r := by
    dsimp
    rw [Polynomial.smul_eq_C_mul, Polynomial.divX_C_mul, Polynomial.smul_eq_C_mul]

private lemma X_mul_divX (r : R0) :
    (Polynomial.X : R0) * divXLin r = r - Polynomial.C (r.eval 0) := by
  have h := Polynomial.X_mul_divX_add r
  change Polynomial.X * Polynomial.divX r + Polynomial.C (r.coeff 0) = r at h
  rw [Polynomial.coeff_zero_eq_eval_zero] at h
  exact eq_sub_of_add_eq h

private lemma divX_X_mul (s : R0) : divXLin ((Polynomial.X : R0) * s) = s := by
  change Polynomial.divX (Polynomial.X * s) = s
  ext n
  rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

/-- Every component `eps0.app A` is a quasi-isomorphism via an explicit `Q`-linear homotopy. -/
private lemma quasiIso_eps0 (A : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    QuasiIso (eps0.app A) := by
  let LU := (U0.mapHomologicalComplex (ComplexShape.up ℤ)).obj (LFun.obj A)
  let RU := (U0.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((ModuleCat.restrictScalars phi0).mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
  let εU : LU ⟶ RU := (U0.mapHomologicalComplex (ComplexShape.up ℤ)).map (eps0.app A)
  let σU : RU ⟶ LU :=
    { f := fun n =>
        let _ : Module ℚ (RU.X n) := (RU.X n).isModule
        let _ : Module ℚ (LU.X n) := (LU.X n).isModule
        let toA (a : RU.X n) : A.X n := a
        ModuleCat.ofHom (X := RU.X n) (Y := LU.X n)
          { toFun := fun a => ((1 : R0) ⊗ₜ[ℚ] toA a, 0)
            map_add' := fun x y => Prod.ext (TensorProduct.tmul_add _ _ _) (add_zero 0).symm
            map_smul' := fun r a => by
              refine Prod.ext ?_ (smul_zero _).symm
              have ha : toA (r • a) = r • toA a := by
                change Polynomial.eval 0 (Polynomial.C r) • toA a = r • toA a
                rw [Polynomial.eval_C]
              have h1 : (1 : R0) ⊗ₜ[ℚ] (r • toA a) = Polynomial.C r • ((1 : R0) ⊗ₜ[ℚ] toA a) := by
                rw [← TensorProduct.smul_tmul, Polynomial.smul_eq_C_mul, mul_one,
                  TensorProduct.smul_tmul', smul_eq_mul, mul_one]
              change (1 : R0) ⊗ₜ[ℚ] toA (r • a) = Polynomial.C r • ((1 : R0) ⊗ₜ[ℚ] toA a)
              rw [ha, h1] }
      comm' := fun i j hij => by
        change i + 1 = j at hij
        subst hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        let a' : A.X i := a
        change (LObj A).d i (i + 1) ((1 : R0) ⊗ₜ[ℚ] a', 0) =
          ((1 : R0) ⊗ₜ[ℚ] A.d i (i + 1) a', 0)
        erw [LObj_d_succ]
        refine Prod.ext ?_ ?_ <;> simp }
  let divXE (V : ModuleCat.{0} ℚ) : (R0 ⊗[ℚ] V) →ₗ[ℚ] (R0 ⊗[ℚ] V) :=
    TensorProduct.map divXLin (LinearMap.id : V →ₗ[ℚ] V)
  let hMap : ∀ (i j : ℤ), LU.X i ⟶ LU.X j :=
    fun i j =>
      if h : j + 1 = i then
        let _ : Module ℚ (LU.X i) := (LU.X i).isModule
        let _ : Module ℚ (LU.X j) := (LU.X j).isModule
        ModuleCat.ofHom (X := LU.X i) (Y := LU.X j)
          { toFun := fun p => (0, tCast A h.symm (-(divXE (A.X i) p.1)))
            map_add' := fun p q => by
              refine Prod.ext (add_zero 0).symm ?_
              change tCast A h.symm (-(divXE (A.X i) (p.1 + q.1))) =
                tCast A h.symm (-(divXE (A.X i) p.1)) + tCast A h.symm (-(divXE (A.X i) q.1))
              rw [map_add, neg_add, map_add]
            map_smul' := fun r p => by
              refine Prod.ext (smul_zero _).symm ?_
              change tCast A h.symm (-(divXE (A.X i) (Polynomial.C r • p.1))) =
                Polynomial.C r • tCast A h.symm (-(divXE (A.X i) p.1))
              have hC : ∀ u : R0 ⊗[ℚ] A.X i, Polynomial.C r • u = r • u := fun u => by
                refine TensorProduct.induction_on u ?_ ?_ ?_
                · simp
                · intro s v
                  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul',
                    smul_eq_mul, Polynomial.smul_eq_C_mul]
                · intro u₁ u₂ hu₁ hu₂; rw [smul_add, smul_add, hu₁, hu₂]
              rw [hC, map_smul]
              have hneg : -(r • divXE (A.X i) p.1) = r • -(divXE (A.X i) p.1) := (smul_neg r _).symm
              rw [hneg, ← hC]
              exact (tCast A h.symm).map_smul (Polynomial.C r) (-(divXE (A.X i) p.1)) }
      else 0
  let pairL (m : ℤ) (u : R0 ⊗[ℚ] A.X m) (v : R0 ⊗[ℚ] A.X (m + 1)) : LU.X m := (u, v)
  have hMap_pos : ∀ {i j : ℤ} (h : j + 1 = i) (p : LU.X i),
      hMap i j p = pairL j 0 (tCast A h.symm (-(divXE (A.X i) p.1))) := fun {i j} h p => by
    have hd : hMap i j =
        let _ : Module ℚ (LU.X i) := (LU.X i).isModule
        let _ : Module ℚ (LU.X j) := (LU.X j).isModule
        ModuleCat.ofHom (X := LU.X i) (Y := LU.X j)
          { toFun := fun p => (0, tCast A h.symm (-(divXE (A.X i) p.1)))
            map_add' := fun p q => by
              refine Prod.ext (add_zero 0).symm ?_
              change tCast A h.symm (-(divXE (A.X i) (p.1 + q.1))) =
                tCast A h.symm (-(divXE (A.X i) p.1)) + tCast A h.symm (-(divXE (A.X i) q.1))
              rw [map_add, neg_add, map_add]
            map_smul' := fun r p => by
              refine Prod.ext (smul_zero _).symm ?_
              change tCast A h.symm (-(divXE (A.X i) (Polynomial.C r • p.1))) =
                Polynomial.C r • tCast A h.symm (-(divXE (A.X i) p.1))
              have hC : ∀ u : R0 ⊗[ℚ] A.X i, Polynomial.C r • u = r • u := fun u => by
                refine TensorProduct.induction_on u ?_ ?_ ?_
                · simp
                · intro s v
                  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul',
                    smul_eq_mul, Polynomial.smul_eq_C_mul]
                · intro u₁ u₂ hu₁ hu₂; rw [smul_add, smul_add, hu₁, hu₂]
              rw [hC, map_smul]
              have hneg : -(r • divXE (A.X i) p.1) = r • -(divXE (A.X i) p.1) := (smul_neg r _).symm
              rw [hneg, ← hC]
              exact (tCast A h.symm).map_smul (Polynomial.C r) (-(divXE (A.X i) p.1)) } :=
      dif_pos h
    rw [hd]; rfl
  have hcomp1 : σU ≫ εU = 𝟙 _ := by
    ext n a
    change evalZeroMap (A.X n) ((1 : R0) ⊗ₜ[ℚ] (a : A.X n)) = a
    erw [evalZeroMap_tmul, Polynomial.eval_one, one_smul]
  have hhom : Homotopy (εU ≫ σU) (𝟙 LU) :=
    { hom := hMap
      zero := fun i j hij => dif_neg hij
      comm := fun n => by
        rw [dNext_eq hMap (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
          prevD_eq hMap (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro p
        have h1 : ∀ (u : R0 ⊗[ℚ] A.X n),
            (εU ≫ σU).f n (pairL n u 0) =
              hMap (n + 1) n (LU.d n (n + 1) (pairL n u 0)) +
              LU.d (n - 1) n (hMap n (n - 1) (pairL n u 0)) + pairL n u 0 := by
          intro u
          refine TensorProduct.induction_on u ?_ ?_ ?_
          · change (εU ≫ σU).f n (0 : LU.X n) = hMap (n + 1) n (LU.d n (n + 1) (0 : LU.X n)) +
              LU.d (n - 1) n (hMap n (n - 1) (0 : LU.X n)) + (0 : LU.X n)
            erw [((εU ≫ σU).f n).hom.map_zero, (LU.d n (n + 1)).hom.map_zero,
              (hMap (n + 1) n).hom.map_zero, (hMap n (n - 1)).hom.map_zero,
              (LU.d (n - 1) n).hom.map_zero, add_zero, add_zero]
          · intro r a
            have hL : (εU ≫ σU).f n (pairL n (r ⊗ₜ[ℚ] a) 0) =
                pairL n ((1 : R0) ⊗ₜ[ℚ] (r.eval 0 • a)) 0 := by
              change ((1 : R0) ⊗ₜ[ℚ] (evalZeroMap (A.X n) (r ⊗ₜ[ℚ] a)), 0) = _
              rw [evalZeroMap_tmul]
              rfl
            have hA : hMap (n + 1) n (LU.d n (n + 1) (pairL n (r ⊗ₜ[ℚ] a) 0)) =
                pairL n 0 (-(divXLin r ⊗ₜ[ℚ] (A.d n (n + 1) a))) := by
              rw [hMap_pos rfl]
              refine Prod.ext rfl ?_
              change tCast A rfl (-(divXE (A.X (n + 1))
                ((LObj A).d n (n + 1) ((r ⊗ₜ[ℚ] a, 0) : (LObj A).X n)).1)) =
                -(divXLin r ⊗ₜ[ℚ] (A.d n (n + 1) a))
              erw [LObj_d_succ]
              change -(TensorProduct.map divXLin LinearMap.id
                  (LinearMap.baseChange R0 (A.d n (n + 1)).hom (r ⊗ₜ[ℚ] a) +
                    (Polynomial.X : R0) • (0 : R0 ⊗[ℚ] A.X (n + 1)))) =
                -(divXLin r ⊗ₜ[ℚ] (A.d n (n + 1) a))
              rw [smul_zero, add_zero]; rfl
            have hB : LU.d (n - 1) n (hMap n (n - 1) (pairL n (r ⊗ₜ[ℚ] a) 0)) =
                pairL n (-((Polynomial.X * divXLin r) ⊗ₜ[ℚ] a))
                  (divXLin r ⊗ₜ[ℚ] (A.d n (n + 1) a)) := by
              have hstep : ∀ {m : ℤ} (hm : m + 1 = n),
                  LU.d m n (hMap n m (pairL n (r ⊗ₜ[ℚ] a) 0)) =
                  pairL n (-((Polynomial.X * divXLin r) ⊗ₜ[ℚ] a))
                    (divXLin r ⊗ₜ[ℚ] (A.d n (n + 1) a)) := by
                intro m hm
                subst hm
                rw [hMap_pos rfl]
                change (LObj A).d m (m + 1) ((0, -(divXLin r ⊗ₜ[ℚ] a)) : (LObj A).X m) = _
                erw [LObj_d_succ]
                refine Prod.ext ?_ ?_
                · rw [map_zero, zero_add, smul_neg, TensorProduct.smul_tmul', smul_eq_mul]
                · rw [map_neg, neg_neg]; rfl
              exact hstep (by omega : (n - 1) + 1 = n)
            rw [hL, hA, hB]
            refine Prod.ext ?_ ?_
            · change (1 : R0) ⊗ₜ[ℚ] (r.eval 0 • a) =
                0 + -((Polynomial.X * divXLin r) ⊗ₜ[ℚ] a) + r ⊗ₜ[ℚ] a
              rw [zero_add, X_mul_divX, TensorProduct.sub_tmul, neg_sub, sub_add_cancel]
              rw [← TensorProduct.smul_tmul (r.eval 0) (1 : R0) a,
                Polynomial.smul_eq_C_mul, mul_one]
            · change (0 : R0 ⊗[ℚ] A.X (n + 1)) =
                -(divXLin r ⊗ₜ[ℚ] A.d n (n + 1) a) + divXLin r ⊗ₜ[ℚ] A.d n (n + 1) a + 0
              abel
          · intro u₁ u₂ hu₁ hu₂
            have hsp : pairL n (u₁ + u₂) 0 = pairL n u₁ 0 + pairL n u₂ 0 :=
              Prod.ext rfl (add_zero 0).symm
            erw [hsp, ((εU ≫ σU).f n).hom.map_add, (LU.d n (n + 1)).hom.map_add,
              (hMap (n + 1) n).hom.map_add, (hMap n (n - 1)).hom.map_add,
              (LU.d (n - 1) n).hom.map_add]
            rw [hu₁, hu₂]
            abel
        have h2 : ∀ (v : R0 ⊗[ℚ] A.X (n + 1)),
            (εU ≫ σU).f n (pairL n 0 v) =
              hMap (n + 1) n (LU.d n (n + 1) (pairL n 0 v)) +
              LU.d (n - 1) n (hMap n (n - 1) (pairL n 0 v)) + pairL n 0 v := by
          intro v
          refine TensorProduct.induction_on v ?_ ?_ ?_
          · change (εU ≫ σU).f n (0 : LU.X n) = hMap (n + 1) n (LU.d n (n + 1) (0 : LU.X n)) +
              LU.d (n - 1) n (hMap n (n - 1) (0 : LU.X n)) + (0 : LU.X n)
            erw [((εU ≫ σU).f n).hom.map_zero, (LU.d n (n + 1)).hom.map_zero,
              (hMap (n + 1) n).hom.map_zero, (hMap n (n - 1)).hom.map_zero,
              (LU.d (n - 1) n).hom.map_zero, add_zero, add_zero]
          · intro s b
            have hL : (εU ≫ σU).f n (pairL n 0 (s ⊗ₜ[ℚ] b)) = 0 := by
              change ((1 : R0) ⊗ₜ[ℚ] (evalZeroMap (A.X n) 0), 0) = 0
              rw [(evalZeroMap (A.X n)).hom.map_zero, TensorProduct.tmul_zero]; rfl
            have hA : hMap (n + 1) n (LU.d n (n + 1) (pairL n 0 (s ⊗ₜ[ℚ] b))) =
                pairL n 0 (-(s ⊗ₜ[ℚ] b)) := by
              rw [hMap_pos rfl]
              refine Prod.ext rfl ?_
              change tCast A rfl (-(divXE (A.X (n + 1))
                ((LObj A).d n (n + 1) ((0, s ⊗ₜ[ℚ] b) : (LObj A).X n)).1)) =
                -(s ⊗ₜ[ℚ] b)
              erw [LObj_d_succ]
              change -(TensorProduct.map divXLin LinearMap.id
                  (LinearMap.baseChange R0 (A.d n (n + 1)).hom 0 +
                    (Polynomial.X : R0) • (s ⊗ₜ[ℚ] b))) = -(s ⊗ₜ[ℚ] b)
              rw [map_zero, zero_add, TensorProduct.smul_tmul', smul_eq_mul,
                TensorProduct.map_tmul, divX_X_mul, LinearMap.id_apply]
            have hB : LU.d (n - 1) n (hMap n (n - 1) (pairL n 0 (s ⊗ₜ[ℚ] b))) = 0 := by
              have hstep : ∀ {m : ℤ} (hm : m + 1 = n),
                  LU.d m n (hMap n m (pairL n 0 (s ⊗ₜ[ℚ] b))) = 0 := by
                intro m hm
                rw [hMap_pos hm]
                have hz : pairL m 0 (tCast A hm.symm (-(divXE (A.X n) 0))) = 0 := by
                  refine Prod.ext rfl ?_; simp; rfl
                change LU.d m n (pairL m 0 (tCast A hm.symm (-(divXE (A.X n) 0)))) = 0
                rw [hz, (LU.d m n).hom.map_zero]
              exact hstep (by omega : (n - 1) + 1 = n)
            rw [hL, hA, hB]
            refine Prod.ext ?_ ?_
            · change (0 : R0 ⊗[ℚ] A.X n) = 0 + 0 + 0; simp
            · change (0 : R0 ⊗[ℚ] A.X (n + 1)) = -(s ⊗ₜ[ℚ] b) + 0 + s ⊗ₜ[ℚ] b; abel
          · intro v₁ v₂ hv₁ hv₂
            have hsp : pairL n 0 (v₁ + v₂) = pairL n 0 v₁ + pairL n 0 v₂ :=
              Prod.ext (add_zero 0).symm rfl
            erw [hsp, ((εU ≫ σU).f n).hom.map_add, (LU.d n (n + 1)).hom.map_add,
              (hMap (n + 1) n).hom.map_add, (hMap n (n - 1)).hom.map_add,
              (LU.d (n - 1) n).hom.map_add]
            rw [hv₁, hv₂]
            abel
        have hp : p = pairL n p.1 0 + pairL n 0 p.2 :=
          Prod.ext (add_zero _).symm (zero_add _).symm
        change (εU ≫ σU).f n p =
          hMap (n + 1) n (LU.d n (n + 1) p) + LU.d (n - 1) n (hMap n (n - 1) p) + p
        erw [hp, ((εU ≫ σU).f n).hom.map_add, (LU.d n (n + 1)).hom.map_add,
          (hMap (n + 1) n).hom.map_add, (hMap n (n - 1)).hom.map_add,
          (LU.d (n - 1) n).hom.map_add]
        rw [h1 p.1, h2 p.2]
        abel }
  let heq : HomotopyEquiv LU RU :=
    { hom := εU
      inv := σU
      homotopyHomInvId := hhom
      homotopyInvHomId := Homotopy.ofEq hcomp1 }
  have hqiU : QuasiIso εU := heq.quasiIso_hom
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hIsoU : IsIso (HomologicalComplex.homologyMap εU n) :=
    (quasiIsoAt_iff_isIso_homologyMap εU n).mp ((quasiIso_iff εU).mp hqiU n)
  let S₁ := (LFun.obj A).sc n
  let S₂ :=
    (((ModuleCat.restrictScalars phi0).mapHomologicalComplex (ComplexShape.up ℤ)).obj A).sc n
  let φsc : S₁ ⟶ S₂ :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} R0) _ n).map (eps0.app A)
  have hnat := ShortComplex.mapHomologyIso_hom_naturality φsc U0
  have hIsoMap : IsIso (ShortComplex.homologyMap (U0.mapShortComplex.map φsc)) := hIsoU
  have hComp : IsIso ((S₁.mapHomologyIso U0).hom ≫ U0.map (ShortComplex.homologyMap φsc)) := by
    rw [← hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIsoMap _
  have hU : IsIso (U0.map (ShortComplex.homologyMap φsc)) :=
    IsIso.of_isIso_comp_left (S₁.mapHomologyIso U0).hom _
  have _ : IsIso (U0.map (HomologicalComplex.homologyMap (eps0.app A) n)) := hU
  exact isIso_of_reflects_iso (HomologicalComplex.homologyMap (eps0.app A) n) U0

/-- `FFun` preserves quasi-isomorphisms via the short exact sequence
`0 -> (U0 M)[-1] -> FFun(M) -> U0 M -> 0`. -/
private lemma quasiIso_FFun_map {M N : CochainComplex (ModuleCat.{0} R0) ℤ} (f : M ⟶ N)
    [QuasiIso f] : QuasiIso (FFun.map f) := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
  let ses : ∀ (K : CochainComplex (ModuleCat.{0} R0) ℤ),
      ShortComplex (CochainComplex (ModuleCat.{0} ℚ) ℤ) := fun K =>
    ShortComplex.mk
      (f :=
        ({ f := fun n =>
            let _ : Module ℚ (U0.obj (K.X (n + -1))) := (U0.obj (K.X (n + -1))).isModule
            ModuleCat.ofHom (X := U0.obj (K.X (n + -1))) (Y := (FObj K).X n)
              { toFun := fun b => (0, uCast K (by omega : n + -1 = n - 1) b)
                map_add' := fun x y => Prod.ext (add_zero 0).symm ((uCast K _).hom.map_add x y)
                map_smul' := fun r x => Prod.ext (smul_zero r).symm ((uCast K _).hom.map_smul r x) }
           comm' := fun i j hij => by
            change i + 1 = j at hij
            subst hij
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro b
            change (FObj K).d i (i + 1) (0, uCast K (by omega : i + -1 = i - 1) b) =
              (0, uCast K (by omega : i + 1 + -1 = i + 1 - 1)
                (((-1 : ℤ).negOnePow • U0.map (K.d (i + -1) (i + 1 + -1))) b))
            erw [FObj_d_succ]
            refine Prod.ext (U0.map (K.d i (i + 1))).hom.map_zero ?_
            have hstep : ∀ {a c : ℤ} (h1 : a = i - 1) (h2 : c = i + 1 - 1) (x : U0.obj (K.X a)),
                uCast K (by omega : i = i + 1 - 1) ((Polynomial.X : R0) • (0 : K.X i)) -
                  U0.map (K.d (i - 1) (i + 1 - 1)) (uCast K h1 x) =
                uCast K h2 (((-1 : ℤ).negOnePow • U0.map (K.d a c)) x) := by
              intro a c h1 h2 x
              subst h1 h2
              erw [smul_zero, (uCast K (by omega : i = i + 1 - 1)).hom.map_zero, zero_sub]
              change -U0.map (K.d (i - 1) (i + 1 - 1)) x =
                ((-1 : ℤ).negOnePow • U0.map (K.d (i - 1) (i + 1 - 1))) x
              simp [Int.negOnePow_neg, Int.negOnePow_one]
            exact hstep (by omega : i + -1 = i - 1) (by omega : i + 1 + -1 = i + 1 - 1) b } :
          (shiftFunctor (CochainComplex (ModuleCat.{0} ℚ) ℤ) (-1 : ℤ)).obj
            ((U0.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶ FObj K))
      (g :=
        ({ f := fun n =>
            let _ : Module ℚ (U0.obj (K.X n)) := (U0.obj (K.X n)).isModule
            let _ : Module ℚ (U0.obj (K.X (n - 1))) := (U0.obj (K.X (n - 1))).isModule
            ModuleCat.ofHom (Y := U0.obj (K.X n))
              (LinearMap.fst ℚ (U0.obj (K.X n)) (U0.obj (K.X (n - 1))))
           comm' := fun i j hij => by
            change i + 1 = j at hij
            subst hij
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro p
            change U0.map (K.d i (i + 1)) p.1 = ((FObj K).d i (i + 1) p).1
            rw [FObj_d_succ] } :
          FObj K ⟶ (U0.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
      (by ext n b; rfl)
  have hses : ∀ (K : CochainComplex (ModuleCat.{0} R0) ℤ), (ses K).ShortExact := by
    intro K
    rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
    intro n
    have hsplit : ((ses K).map (HomologicalComplex.eval _ _ n)).Splitting :=
      { r :=
          let _ : Module ℚ (U0.obj (K.X (n + -1))) := (U0.obj (K.X (n + -1))).isModule
          ModuleCat.ofHom (X := (FObj K).X n) (Y := U0.obj (K.X (n + -1)))
            { toFun := fun p => uCast K (by omega : n - 1 = n + -1) p.2
              map_add' := fun x y => (uCast K _).hom.map_add x.2 y.2
              map_smul' := fun r x => (uCast K _).hom.map_smul r x.2 }
        s :=
          let _ : Module ℚ (U0.obj (K.X n)) := (U0.obj (K.X n)).isModule
          ModuleCat.ofHom (X := U0.obj (K.X n)) (Y := (FObj K).X n)
            (LinearMap.inl ℚ (U0.obj (K.X n)) (U0.obj (K.X (n - 1))))
        f_r := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro b
          change uCast K (by omega : n - 1 = n + -1) (uCast K (by omega : n + -1 = n - 1) b) = b
          have : ∀ {a c : ℤ} (h : a = c) (x : U0.obj (K.X a)),
              uCast K h.symm (uCast K h x) = x := by
            intro a c h x; subst h; rfl
          exact this (by omega : n + -1 = n - 1) b
        s_g := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl
        id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
          refine Prod.ext (zero_add p.1) ?_
          change uCast K (by omega : n + -1 = n - 1)
            (uCast K (by omega : n - 1 = n + -1) p.2) + 0 = p.2
          rw [add_zero]
          have : ∀ {a c : ℤ} (h : a = c) (x : U0.obj (K.X a)),
              uCast K h.symm (uCast K h x) = x := by
            intro a c h x; subst h; rfl
          exact this (by omega : n - 1 = n + -1) p.2 }
    exact hsplit.shortExact
  let φ : ses M ⟶ ses N :=
    { τ₁ := (shiftFunctor _ (-1 : ℤ)).map ((U0.mapHomologicalComplex _).map f)
      τ₂ := FFun.map f
      τ₃ := (U0.mapHomologicalComplex _).map f
      comm₁₂ := by
        ext n b
        refine Prod.ext ((U0.map (f.f n)).hom.map_zero).symm ?_
        have hnat : ∀ {a c : ℤ} (h : a = c) (x : U0.obj (M.X a)),
            uCast N h (U0.map (f.f a) x) = U0.map (f.f c) (uCast M h x) := by
          intro a c h x; subst h; rfl
        exact hnat (by omega : n + -1 = n - 1) b
      comm₂₃ := by ext n p; rfl }
  have hqi3 : QuasiIso φ.τ₃ := by dsimp [φ]; infer_instance
  have hqi1 : QuasiIso φ.τ₁ := by
    dsimp [φ]
    rw [quasiIso_iff_isIso_Q]
    have hIsoR : IsIso ((shiftFunctor (DerivedCategory (ModuleCat.{0} ℚ)) (-1 : ℤ)).map
        (DerivedCategory.Q.map ((U0.mapHomologicalComplex _).map f))) := inferInstance
    change IsIso ((shiftFunctor _ (-1 : ℤ) ⋙ DerivedCategory.Q).map
      ((U0.mapHomologicalComplex _).map f))
    rw [NatIso.isIso_map_iff (DerivedCategory.Q.commShiftIso (-1 : ℤ))
      ((U0.mapHomologicalComplex _).map f)]
    exact hIsoR
  exact quasiIso_of_ses_middle (hses M) (hses N) φ

/-- `internalHomComplex ℚ (single 0 ℚ) B ≅ B`. -/
private noncomputable def internalHomFromSingleQ
    (B : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    internalHomComplex ℚ ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj
      (ModuleCat.of ℚ ℚ)) B ≅ B :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      let e1 : CochainComplex.HomComplex.Cochain
          ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) B n ≃ₗ[ℚ]
          (ModuleCat.of ℚ ℚ ⟶ B.X n) :=
        { toFun := fun α =>
            (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)) α
          invFun := fun f =>
            (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)).symm f
          map_add' := map_add _
          map_smul' := fun r α => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro q; rfl
          left_inv := (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)).left_inv
          right_inv := (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)).right_inv }
      let e2 : (ModuleCat.of ℚ ℚ ⟶ B.X n) ≃ₗ[ℚ] B.X n :=
        { toFun := fun f => f (1 : ℚ)
          invFun := fun b => ModuleCat.ofHom
            { toFun := fun q => q • b
              map_add' := fun x y => add_smul x y b
              map_smul' := fun r q => by dsimp; rw [mul_smul] }
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun f => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro q
            change q • f (1 : ℚ) = f q
            rw [← f.hom.map_smul, smul_eq_mul, mul_one]
          right_inv := fun b => one_smul ℚ b }
      (e1.trans e2).toModuleIso)
    (fun i j hij => by
      change i + 1 = j at hij
      subst hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change B.d i (i + 1)
          (((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add i)) z) (1 : ℚ)) =
        ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add (i + 1)))
          (CochainComplex.HomComplex.δ i (i + 1) z)) (1 : ℚ)
      have hfrom : z = CochainComplex.HomComplex.Cochain.fromSingleMk
          ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add i)) z) (zero_add i) :=
        ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add i)).symm_apply_apply z).symm
      rw [hfrom, CochainComplex.HomComplex.Cochain.δ_fromSingleMk _ (zero_add i) (i + 1) (i + 1)
        (zero_add (i + 1))]
      have hback : CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add (i + 1))
          (CochainComplex.HomComplex.Cochain.fromSingleMk
            ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add i)) z ≫ B.d i (i + 1))
            (zero_add (i + 1))) =
          (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add i)) z ≫ B.d i (i + 1) :=
        (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add (i + 1))).apply_symm_apply _
      rw [hback, ← hfrom]
      rfl)

/-- `H^1(FFun (single 0 Q[X]))` is nonzero (it surjects onto `Q` via evaluation at 0). -/
private lemma not_isZero_homology1_B :
    let B := FFun.obj ((CochainComplex.singleFunctor (ModuleCat.{0} R0) 0).obj
      (ModuleCat.of R0 R0))
    ¬ IsZero (B.homology 1) := by
  intro B hZ
  let K0 := (CochainComplex.singleFunctor (ModuleCat.{0} R0) 0).obj (ModuleCat.of R0 R0)
  have hX2 : IsZero (B.X 2) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    have h2 : IsZero (K0.X 2) := HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)
    have h1 : IsZero (K0.X (2 - 1)) := HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)
    refine Prod.ext ?_ ?_
    · exact congrArg (fun g => g p.1) (h2.eq_of_src (𝟙 _) 0)
    · exact congrArg (fun g => g p.2) (h1.eq_of_src (𝟙 _) 0)
  let e0 : K0.X 0 ≅ ModuleCat.of R0 R0 :=
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R0 R0)
  let ev : B.X 1 ⟶ ModuleCat.of ℚ ℚ :=
    ModuleCat.ofHom
      { toFun := fun p => Polynomial.eval (0 : ℚ) (e0.hom (p.2 : K0.X 0))
        map_add' := fun x y => by
          have hadd : e0.hom.hom ((x.2 : K0.X 0) + (y.2 : K0.X 0)) =
              e0.hom.hom (x.2 : K0.X 0) + e0.hom.hom (y.2 : K0.X 0) :=
            e0.hom.hom.map_add (x.2 : K0.X 0) (y.2 : K0.X 0)
          change Polynomial.eval 0 (e0.hom.hom ((x.2 : K0.X 0) + (y.2 : K0.X 0))) = _
          rw [hadd, Polynomial.eval_add]
        map_smul' := fun r x => by
          have hsmul : e0.hom.hom (Polynomial.C r • (x.2 : K0.X 0)) =
              Polynomial.C r * e0.hom.hom (x.2 : K0.X 0) :=
            e0.hom.hom.map_smul (Polynomial.C r) (x.2 : K0.X 0)
          change Polynomial.eval 0 (e0.hom.hom (Polynomial.C r • (x.2 : K0.X 0))) =
            r * Polynomial.eval 0 (e0.hom.hom (x.2 : K0.X 0))
          rw [hsmul, Polynomial.eval_mul, Polynomial.eval_C] }
  have hcomp : B.d 0 1 ≫ ev = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change ev ((FObj K0).d 0 (0 + 1) (p : (FObj K0).X 0)) = 0
    erw [FObj_d_succ]
    have hXneg1 : IsZero (K0.X (0 - 1)) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)
    have hp2 : (p.2 : K0.X (0 - 1)) = 0 := congrArg (fun g => g p.2) (hXneg1.eq_of_src (𝟙 _) 0)
    let p1 : K0.X 0 := p.1
    let p2 : K0.X (0 - 1) := p.2
    have hp2' : p2 = 0 := hp2
    let x1 : K0.X 0 := (Polynomial.X : R0) • p1
    let x2 : K0.X 0 := K0.d (0 - 1) 0 p2
    change Polynomial.eval 0 (e0.hom.hom (x1 - x2)) = 0
    have hx2 : x2 = 0 := by dsimp [x2]; rw [hp2']; exact (K0.d (-1) 0).hom.map_zero
    rw [hx2, sub_zero]
    dsimp [x1]
    rw [e0.hom.hom.map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
  let sc := B.sc' 0 1 2
  have hZ_sc : IsZero sc.homology := hZ.of_iso (B.homologyIsoSc' 0 1 2 (by simp) (by simp)).symm
  let evSc : sc.X₂ ⟶ ModuleCat.of ℚ ℚ := ev
  have hcompSc : sc.f ≫ evSc = 0 := hcomp
  let descHom : sc.homology ⟶ ModuleCat.of ℚ ℚ :=
    sc.descHomology (sc.iCycles ≫ evSc) (by
      rw [← Category.assoc, ShortComplex.toCycles_i, hcompSc])
  have hzero : sc.iCycles ≫ evSc = 0 := by
    have : sc.homologyπ ≫ descHom = sc.iCycles ≫ evSc := sc.π_descHomology _ _
    rw [← this, hZ_sc.eq_of_src descHom 0, comp_zero]
  have hsc_g : sc.g = 0 := hX2.eq_of_tgt _ _
  have hIsoI : IsIso sc.iCycles := sc.isIso_iCycles hsc_g
  have hev_zero : evSc = 0 := by
    rw [← cancel_epi sc.iCycles, hzero, comp_zero]
  have h1 : ev (0, e0.inv (1 : R0)) = 0 :=
    congrArg (fun g : B.X 1 ⟶ ModuleCat.of ℚ ℚ => g (0, e0.inv (1 : R0))) hev_zero
  have h1' : e0.hom (e0.inv (1 : R0)) = (1 : R0) := by
    rw [← ModuleCat.comp_apply, e0.inv_hom_id]; rfl
  change Polynomial.eval (0 : ℚ) (e0.hom (e0.inv (1 : R0))) = 0 at h1
  rw [h1', Polynomial.eval_one] at h1
  exact one_ne_zero h1

/-- Complete disproof of Reading (A): `¬ ReadingUnderivedHom`. -/
theorem not_readingUnderivedHom : ¬ ReadingUnderivedHom := by
  intro hRead
  let _ : Algebra R0 ℚ := phi0.toAlgebra
  have hfin : Module.Finite R0 ℚ := by
    refine ⟨?_⟩
    rw [Submodule.fg_def]
    refine ⟨{(1 : ℚ)}, Set.finite_singleton _, ?_⟩
    rw [Submodule.eq_top_iff']
    intro q
    rw [Submodule.mem_span_singleton]
    exact ⟨Polynomial.C q, by
      change Polynomial.eval 0 (Polynomial.C q) * 1 = q
      rw [Polynomial.eval_C, mul_one]⟩
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} R0) := HasDerivedCategory.standard _
  let Rf : DerivedCategory (ModuleCat.{0} ℚ) ⥤ DerivedCategory (ModuleCat.{0} R0) :=
    (ModuleCat.restrictScalars phi0).mapDerivedCategory
  have hF_inv : (HomologicalComplex.quasiIso (ModuleCat.{0} R0) (ComplexShape.up ℤ)).IsInvertedBy
      (FFun ⋙ DerivedCategory.Q) := fun _ _ f hf => by
    have : QuasiIso f := hf
    have : QuasiIso (FFun.map f) := quasiIso_FFun_map f
    dsimp
    infer_instance
  let fShriek : DerivedCategory (ModuleCat.{0} R0) ⥤ DerivedCategory (ModuleCat.{0} ℚ) :=
    Localization.lift (FFun ⋙ DerivedCategory.Q) hF_inv DerivedCategory.Q
  have hCommF : CatCommSq FFun DerivedCategory.Q DerivedCategory.Q fShriek :=
    ⟨(Localization.fac (FFun ⋙ DerivedCategory.Q) hF_inv DerivedCategory.Q).symm⟩
  have hIsoEpsApp : ∀ A : CochainComplex (ModuleCat.{0} ℚ) ℤ,
      IsIso ((Functor.whiskerRight eps0 (DerivedCategory.Q (C := ModuleCat.{0} R0))).app A) := by
    intro A
    have : QuasiIso (eps0.app A) := quasiIso_eps0 A
    dsimp
    infer_instance
  have hIsoEps : IsIso (Functor.whiskerRight eps0 (DerivedCategory.Q (C := ModuleCat.{0} R0))) :=
    NatIso.isIso_of_isIso_app _
  have hCommL : CatCommSq LFun DerivedCategory.Q DerivedCategory.Q Rf :=
    ⟨asIso (Functor.whiskerRight eps0 DerivedCategory.Q) ≪≫
      (ModuleCat.restrictScalars phi0).mapDerivedCategoryFactors.symm⟩
  let adjDerived : Rf ⊣ fShriek :=
    adjLF.localization DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
      DerivedCategory.Q (HomologicalComplex.quasiIso _ _) Rf fShriek
  let A : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let A' : ModuleCat.{0} R0 := ModuleCat.of R0 R0
  let B : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
    FFun.obj ((CochainComplex.singleFunctor (ModuleCat.{0} R0) 0).obj A')
  have hB : DerivedCategory.Q.obj B ≅
      fShriek.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj A')) :=
    (CatCommSq.iso FFun DerivedCategory.Q DerivedCategory.Q fShriek).app _
  obtain ⟨e⟩ := hRead R0 ℚ phi0 rfl Rf
    ⟨(ModuleCat.restrictScalars phi0).mapDerivedCategoryFactors⟩
    fShriek ⟨adjDerived⟩ A A' B ⟨hB⟩
  let eH1 := (DerivedCategory.homologyFunctor (ModuleCat.{0} R0) 1).mapIso e
  let RHS := internalHomComplex R0
    ((CochainComplex.singleFunctor _ 0).obj ((ModuleCat.restrictScalars phi0).obj A))
    ((CochainComplex.singleFunctor _ 0).obj A')
  have hRHS_X1 : IsZero (RHS.X 1) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    by_cases hp : p = 0
    · subst hp
      have hq : q ≠ 0 := by omega
      have hZq : IsZero (((CochainComplex.singleFunctor (ModuleCat.{0} R0) 0).obj A').X q) :=
        HomologicalComplex.isZero_single_obj_X _ _ _ _ hq
      exact hZq.eq_of_tgt _ _
    · have hZp : IsZero (((CochainComplex.singleFunctor (ModuleCat.{0} R0) 0).obj
          ((ModuleCat.restrictScalars phi0).obj A)).X p) :=
        HomologicalComplex.isZero_single_obj_X _ _ _ _ hp
      exact hZp.eq_of_src _ _
  have hRHS_H1 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} R0) 1).obj
      (DerivedCategory.Q.obj RHS)) := by
    refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R0) 1).app RHS)
    exact (ShortComplex.isZero_homology_of_isZero_X₂ (RHS.sc' 0 1 2) hRHS_X1).of_iso
      (RHS.homologyIsoSc' 0 1 2 (by simp) (by simp))
  have hLHS_H1 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} R0) 1).obj
      (Rf.obj (DerivedCategory.Q.obj
        (internalHomComplex ℚ ((CochainComplex.singleFunctor _ 0).obj A) B)))) :=
    hRHS_H1.of_iso eH1
  let KQ := internalHomComplex ℚ ((CochainComplex.singleFunctor _ 0).obj A) B
  let eLHS1 : (DerivedCategory.homologyFunctor (ModuleCat.{0} R0) 1).obj
      (Rf.obj (DerivedCategory.Q.obj KQ)) ≅
      (ModuleCat.restrictScalars phi0).obj (B.homology 1) :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} R0) 1).mapIso
      ((ModuleCat.restrictScalars phi0).mapDerivedCategoryFactors.app KQ)) ≪≫
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R0) 1).app _) ≪≫
    ((KQ.sc 1).mapHomologyIso (ModuleCat.restrictScalars phi0)) ≪≫
    (ModuleCat.restrictScalars phi0).mapIso
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 1).mapIso
        (internalHomFromSingleQ B))
  have hB_zero_R0 : IsZero ((ModuleCat.restrictScalars phi0).obj (B.homology 1)) :=
    hLHS_H1.of_iso eLHS1.symm
  have hB_zero : IsZero (B.homology 1) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    have := hB_zero_R0.eq_of_src (𝟙 _) 0
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun g : (ModuleCat.restrictScalars phi0).obj (B.homology 1) ⟶ _ => g x) this
  exact not_isZero_homology1_B hB_zero

end ReadingA

end OMA_mo_416397_ProofA

namespace OMA_mo_416397_ProofB

open CategoryTheory Category Limits ZeroObject Opposite Pretriangulated
open OMA.S_mo_416397 OMA_mo_416397_Shared

section ReadingB

private abbrev PolyQ := Polynomial ℚ
private abbrev LaurQ := LaurentPolynomial ℚ
private noncomputable abbrev SX : Submonoid PolyQ := Submonoid.powers (Polynomial.X : PolyQ)

-- Bridge instances between `p1RingPresheaf.obj (op .u0/.u1/.u01)` and `PolyQ`/`LaurQ`.
private noncomputable local instance (M : PresheafOfModules.{0} p1RingPresheaf) :
    Module PolyQ (M.obj (op Cover3.u0)) := (M.obj (op Cover3.u0)).isModule
private noncomputable local instance (M : PresheafOfModules.{0} p1RingPresheaf) :
    Module PolyQ (M.obj (op Cover3.u1)) := (M.obj (op Cover3.u1)).isModule
private noncomputable local instance (M : PresheafOfModules.{0} p1RingPresheaf) :
    Module LaurQ (M.obj (op Cover3.u01)) := (M.obj (op Cover3.u01)).isModule
private noncomputable local instance (M : PresheafOfModules.{0} p1RingPresheaf) :
    Module PolyQ
      ((ModuleCat.restrictScalars (p1RingPresheaf.map p1Hom0).hom).obj (M.obj (op Cover3.u01))) :=
  ((ModuleCat.restrictScalars (p1RingPresheaf.map p1Hom0).hom).obj (M.obj (op Cover3.u01))).isModule
private noncomputable local instance (M : PresheafOfModules.{0} p1RingPresheaf) :
    Module PolyQ
      ((ModuleCat.restrictScalars (p1RingPresheaf.map p1Hom1).hom).obj (M.obj (op Cover3.u01))) :=
  ((ModuleCat.restrictScalars (p1RingPresheaf.map p1Hom1).hom).obj (M.obj (op Cover3.u01))).isModule
private noncomputable local instance (N : ModuleCat.{0} LaurQ) :
    Module (p1RingPresheaf.obj (op Cover3.u0)) ((ModuleCat.restrictScalars p1Chart0Hom).obj N) :=
  ((ModuleCat.restrictScalars p1Chart0Hom).obj N).isModule
private noncomputable local instance (N : ModuleCat.{0} LaurQ) :
    Module (p1RingPresheaf.obj (op Cover3.u1)) ((ModuleCat.restrictScalars p1Chart1Hom).obj N) :=
  ((ModuleCat.restrictScalars p1Chart1Hom).obj N).isModule
private noncomputable local instance (M : PresheafOfModules.{0} p1RingPresheaf) :
    Module (p1RingPresheaf.obj (op Cover3.u0))
      ((ModuleCat.restrictScalars p1Chart0Hom).obj (M.obj (op Cover3.u01))) :=
  ((ModuleCat.restrictScalars p1Chart0Hom).obj (M.obj (op Cover3.u01))).isModule
private noncomputable local instance (M : PresheafOfModules.{0} p1RingPresheaf) :
    Module (p1RingPresheaf.obj (op Cover3.u1))
      ((ModuleCat.restrictScalars p1Chart1Hom).obj (M.obj (op Cover3.u01))) :=
  ((ModuleCat.restrictScalars p1Chart1Hom).obj (M.obj (op Cover3.u01))).isModule

private lemma p1Chart0Hom_X : p1Chart0Hom Polynomial.X = LaurentPolynomial.T 1 :=
  Polynomial.toLaurent_X

private lemma p1Chart1Hom_X : p1Chart1Hom Polynomial.X = LaurentPolynomial.T (-1 : ℤ) :=
  Polynomial.aeval_X _

private lemma p1Chart1Hom_C (r : ℚ) : p1Chart1Hom (Polynomial.C r) = LaurentPolynomial.C r :=
  Polynomial.aeval_C _ r

private lemma p1Chart1Hom_eq_invert_comp :
    p1Chart1Hom = LaurentPolynomial.invert.toRingHom.comp p1Chart0Hom := by
  refine Polynomial.ringHom_ext' (RingHom.ext fun r => ?_) ?_
  · change p1Chart1Hom (Polynomial.C r) =
      LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C r))
    rw [p1Chart1Hom_C, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
  · change p1Chart1Hom Polynomial.X = LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X)
    rw [p1Chart1Hom_X, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]

private lemma invert_p1Chart1Hom (p : PolyQ) :
    LaurentPolynomial.invert (p1Chart1Hom p) = p1Chart0Hom p := by
  rw [p1Chart1Hom_eq_invert_comp]
  exact LaurentPolynomial.involutive_invert (p1Chart0Hom p)

private lemma p1Chart0Hom_isUnit_X : IsUnit (p1Chart0Hom Polynomial.X) := by
  rw [p1Chart0Hom_X]; exact LaurentPolynomial.isUnit_T 1

private lemma p1Chart1Hom_isUnit_X : IsUnit (p1Chart1Hom Polynomial.X) := by
  rw [p1Chart1Hom_X]; exact LaurentPolynomial.isUnit_T (-1)

private lemma map_units_laurent (φ : PolyQ →+* LaurQ) (hX : IsUnit (φ Polynomial.X))
    (N : ModuleCat.{0} LaurQ) (s : SX) :
    let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj N) :=
      ((ModuleCat.restrictScalars φ).obj N).isModule
    IsUnit (algebraMap PolyQ (Module.End PolyQ ((ModuleCat.restrictScalars φ).obj N)) s) := by
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj N) :=
    ((ModuleCat.restrictScalars φ).obj N).isModule
  obtain ⟨k, hk⟩ := s.2
  have hu : IsUnit (φ s) := by rw [← hk, map_pow]; exact hX.pow k
  let u := hu.unit
  let invMap : ((ModuleCat.restrictScalars φ).obj N) →ₗ[PolyQ]
      ((ModuleCat.restrictScalars φ).obj N) :=
    { toFun := fun x => ((u⁻¹ : LaurQˣ) : LaurQ) • (x : N)
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun r x => by
        change ((u⁻¹ : LaurQˣ) : LaurQ) • (φ r • (x : N)) =
          φ r • (((u⁻¹ : LaurQˣ) : LaurQ) • (x : N))
        rw [smul_smul, smul_smul, mul_comm] }
  refine ⟨⟨algebraMap PolyQ _ s, invMap, ?_, ?_⟩, rfl⟩
  · ext x
    change φ s • (((u⁻¹ : LaurQˣ) : LaurQ) • (x : N)) = (x : N)
    rw [smul_smul, show φ s = (u : LaurQ) from hu.unit_spec.symm, Units.mul_inv, one_smul]
  · ext x
    change ((u⁻¹ : LaurQˣ) : LaurQ) • (φ s • (x : N)) = (x : N)
    rw [smul_smul, show φ s = (u : LaurQ) from hu.unit_spec.symm, Units.inv_mul, one_smul]

/-- Any `Q[t]`-linear (via `p1Chart0Hom`) map between Laurent modules is Laurent-linear. -/
private lemma laurentLinear_of_chart0 {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module LaurQ M] [Module LaurQ N] (g : M →+ N)
    (hpoly : ∀ (p : PolyQ) (x : M), g (p1Chart0Hom p • x) = p1Chart0Hom p • g x)
    (f : LaurQ) (x : M) : g (f • x) = f • g x := by
  have hTpos : ∀ (n : ℕ) (y : M), g ((LaurentPolynomial.T (n : ℤ) : LaurQ) • y) =
      (LaurentPolynomial.T (n : ℤ) : LaurQ) • g y := fun n y => by
    have := hpoly ((Polynomial.X : PolyQ) ^ n) y
    simpa only [p1Chart0Hom, Polynomial.toLaurent_X_pow] using this
  have hTneg : ∀ (n : ℕ) (y : M), g ((LaurentPolynomial.T (-(n : ℤ)) : LaurQ) • y) =
      (LaurentPolynomial.T (-(n : ℤ)) : LaurQ) • g y := fun n y => by
    have hmul := hTpos n ((LaurentPolynomial.T (-(n : ℤ)) : LaurQ) • y)
    rw [smul_smul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      one_smul] at hmul
    calc g ((LaurentPolynomial.T (-(n : ℤ)) : LaurQ) • y)
        = ((LaurentPolynomial.T (-(n : ℤ)) : LaurQ) * (LaurentPolynomial.T (n : ℤ) : LaurQ)) •
            g ((LaurentPolynomial.T (-(n : ℤ)) : LaurQ) • y) := by
          rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_smul]
      _ = (LaurentPolynomial.T (-(n : ℤ)) : LaurQ) •
            ((LaurentPolynomial.T (n : ℤ) : LaurQ) •
              g ((LaurentPolynomial.T (-(n : ℤ)) : LaurQ) • y)) :=
          mul_smul _ _ _
      _ = (LaurentPolynomial.T (-(n : ℤ)) : LaurQ) • g y := by rw [← hmul]
  have hC : ∀ (r : ℚ) (y : M), g ((LaurentPolynomial.C r : LaurQ) • y) =
      (LaurentPolynomial.C r : LaurQ) • g y := fun r y => by
    have := hpoly (Polynomial.C r : PolyQ) y
    simpa only [p1Chart0Hom, Polynomial.toLaurent_C] using this
  induction f using LaurentPolynomial.induction_on with
  | h_C r => exact hC r x
  | h_add hp hq => rw [add_smul, add_smul, g.map_add, hp, hq]
  | h_C_mul_T n r _ =>
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega, mul_smul, mul_smul, hC, hTpos (n + 1)]
  | h_C_mul_T_Z n r _ =>
    rw [show (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) by omega, mul_smul, mul_smul, hC, hTneg (n + 1)]

/-- Any `Q[u]`-linear (via `p1Chart1Hom`) map between Laurent modules is Laurent-linear. -/
private lemma laurentLinear_of_chart1 {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module LaurQ M] [Module LaurQ N] (g : M →+ N)
    (hpoly : ∀ (p : PolyQ) (x : M), g (p1Chart1Hom p • x) = p1Chart1Hom p • g x)
    (f : LaurQ) (x : M) : g (f • x) = f • g x := by
  have hTneg : ∀ (n : ℕ) (y : M), g ((LaurentPolynomial.T (-(n : ℤ)) : LaurQ) • y) =
      (LaurentPolynomial.T (-(n : ℤ)) : LaurQ) • g y := fun n y => by
    have := hpoly ((Polynomial.X : PolyQ) ^ n) y
    have hpow : p1Chart1Hom ((Polynomial.X : PolyQ) ^ n) = LaurentPolynomial.T (-(n : ℤ)) := by
      rw [map_pow, p1Chart1Hom_X, LaurentPolynomial.T_pow, mul_neg, mul_one]
    simpa only [hpow] using this
  have hTpos : ∀ (n : ℕ) (y : M), g ((LaurentPolynomial.T (n : ℤ) : LaurQ) • y) =
      (LaurentPolynomial.T (n : ℤ) : LaurQ) • g y := fun n y => by
    have hmul := hTneg n ((LaurentPolynomial.T (n : ℤ) : LaurQ) • y)
    rw [smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      one_smul] at hmul
    calc g ((LaurentPolynomial.T (n : ℤ) : LaurQ) • y)
        = ((LaurentPolynomial.T (n : ℤ) : LaurQ) * (LaurentPolynomial.T (-(n : ℤ)) : LaurQ)) •
            g ((LaurentPolynomial.T (n : ℤ) : LaurQ) • y) := by
          rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_smul]
      _ = (LaurentPolynomial.T (n : ℤ) : LaurQ) •
            ((LaurentPolynomial.T (-(n : ℤ)) : LaurQ) •
              g ((LaurentPolynomial.T (n : ℤ) : LaurQ) • y)) :=
          mul_smul _ _ _
      _ = (LaurentPolynomial.T (n : ℤ) : LaurQ) • g y := by rw [← hmul]
  have hC : ∀ (r : ℚ) (y : M), g ((LaurentPolynomial.C r : LaurQ) • y) =
      (LaurentPolynomial.C r : LaurQ) • g y := fun r y => by
    have := hpoly (Polynomial.C r : PolyQ) y
    simpa only [p1Chart1Hom_C] using this
  induction f using LaurentPolynomial.induction_on with
  | h_C r => exact hC r x
  | h_add hp hq => rw [add_smul, add_smul, g.map_add, hp, hq]
  | h_C_mul_T n r _ =>
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega, mul_smul, mul_smul, hC, hTpos (n + 1)]
  | h_C_mul_T_Z n r _ =>
    rw [show (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) by omega, mul_smul, mul_smul, hC, hTneg (n + 1)]

/-! ### Step B1: The four closure instances for `isQCohP1` + `hO` -/

private lemma isLocalizedModule_of_iso {φ : PolyQ →+* LaurQ} (hX : IsUnit (φ Polynomial.X))
    {M0 N0 : ModuleCat.{0} PolyQ} {M01 N01 : ModuleCat.{0} LaurQ}
    (e0 : M0 ≅ N0) (e01 : M01 ≅ N01)
    (rM : M0 ⟶ (ModuleCat.restrictScalars φ).obj M01)
    (rN : N0 ⟶ (ModuleCat.restrictScalars φ).obj N01)
    (hcomm : e0.hom ≫ rN = rM ≫ (ModuleCat.restrictScalars φ).map e01.hom)
    (hM : IsLocalizedModule SX rM.hom) :
    IsLocalizedModule SX rN.hom := by
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj M01) :=
    ((ModuleCat.restrictScalars φ).obj M01).isModule
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj N01) :=
    ((ModuleCat.restrictScalars φ).obj N01).isModule
  have hcomm_inv : rN = e0.inv ≫ rM ≫ (ModuleCat.restrictScalars φ).map e01.hom := by
    rw [← hcomm, Iso.inv_hom_id_assoc]
  refine
    { map_units := map_units_laurent φ hX N01
      surj := fun y => by
        let y' : (ModuleCat.restrictScalars φ).obj M01 := e01.inv y
        obtain ⟨⟨m, s⟩, hm⟩ := hM.surj y'
        refine ⟨⟨e0.hom m, s⟩, ?_⟩
        have h1 : rN (e0.hom m) = e01.hom (rM m) := congrArg (fun f : M0 ⟶ _ => f m) hcomm
        rw [h1, ← hm]
        change (s : PolyQ) • y = ((ModuleCat.restrictScalars φ).map e01.hom) ((s : PolyQ) • y')
        rw [((ModuleCat.restrictScalars φ).map e01.hom).hom.map_smul]
        let y2 : (ModuleCat.restrictScalars φ).obj N01 := (e01.inv ≫ e01.hom) y
        change (s : PolyQ) • y = (s : PolyQ) • y2
        have hy2 : y2 = y := by
          change (e01.inv ≫ e01.hom) y = y; rw [e01.inv_hom_id]; rfl
        rw [hy2]
      exists_of_eq := fun {x₁ x₂} h => by
        have h1 : e01.hom (rM (e0.inv x₁)) = e01.hom (rM (e0.inv x₂)) := by
          change (e0.inv ≫ rM ≫ (ModuleCat.restrictScalars φ).map e01.hom) x₁ =
            (e0.inv ≫ rM ≫ (ModuleCat.restrictScalars φ).map e01.hom) x₂
          rw [← hcomm_inv]; exact h
        have h2 : rM (e0.inv x₁) = rM (e0.inv x₂) := by
          have := congrArg e01.inv h1
          change (e01.hom ≫ e01.inv) (rM (e0.inv x₁)) = (e01.hom ≫ e01.inv) (rM (e0.inv x₂)) at this
          rw [e01.hom_inv_id] at this
          exact this
        obtain ⟨c, hc⟩ := hM.exists_of_eq h2
        refine ⟨c, ?_⟩
        have h3 := congrArg e0.hom hc
        change e0.hom ((c : PolyQ) • e0.inv x₁) = e0.hom ((c : PolyQ) • e0.inv x₂) at h3
        rw [e0.hom.hom.map_smul, e0.hom.hom.map_smul] at h3
        change (c : PolyQ) • ((e0.inv ≫ e0.hom) x₁) = (c : PolyQ) • ((e0.inv ≫ e0.hom) x₂) at h3
        rw [e0.inv_hom_id] at h3
        exact h3 }

private instance instIsClosedUnderIsoQCohP1 : isQCohP1.IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    refine ⟨isLocalizedModule_of_iso p1Chart0Hom_isUnit_X
        ((PresheafOfModules.evaluation p1RingPresheaf (op .u0)).mapIso e)
        ((PresheafOfModules.evaluation p1RingPresheaf (op .u01)).mapIso e)
        (M.map p1Hom0) (N.map p1Hom0) (e.hom.naturality p1Hom0).symm hM.1,
      isLocalizedModule_of_iso p1Chart1Hom_isUnit_X
        ((PresheafOfModules.evaluation p1RingPresheaf (op .u1)).mapIso e)
        ((PresheafOfModules.evaluation p1RingPresheaf (op .u01)).mapIso e)
        (M.map p1Hom1) (N.map p1Hom1) (e.hom.naturality p1Hom1).symm hM.2⟩

private lemma isZero_module_eq_zero {R : Type} [Ring R] {M : ModuleCat.{0} R} (hM : IsZero M)
    (x : M) : x = 0 := by
  have hid : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  exact congrArg (fun f : M ⟶ M => f x) hid

private instance instContainsZeroQCohP1 : isQCohP1.ContainsZero where
  exists_zero := by
    refine ⟨0, isZero_zero _, ?_, ?_⟩
    · refine ⟨map_units_laurent p1Chart0Hom p1Chart0Hom_isUnit_X _, fun y => ⟨⟨0, 1⟩, ?_⟩,
        fun _ => ⟨1, ?_⟩⟩
      · have h01 : IsZero ((0 : PresheafOfModules.{0} p1RingPresheaf).obj (op .u01)) :=
          (PresheafOfModules.evaluation p1RingPresheaf (op .u01)).map_isZero (isZero_zero _)
        exact (isZero_module_eq_zero h01 _).trans (isZero_module_eq_zero h01 _).symm
      · have h0 : IsZero ((0 : PresheafOfModules.{0} p1RingPresheaf).obj (op .u0)) :=
          (PresheafOfModules.evaluation p1RingPresheaf (op .u0)).map_isZero (isZero_zero _)
        exact (isZero_module_eq_zero h0 _).trans (isZero_module_eq_zero h0 _).symm
    · refine ⟨map_units_laurent p1Chart1Hom p1Chart1Hom_isUnit_X _, fun y => ⟨⟨0, 1⟩, ?_⟩,
        fun _ => ⟨1, ?_⟩⟩
      · have h01 : IsZero ((0 : PresheafOfModules.{0} p1RingPresheaf).obj (op .u01)) :=
          (PresheafOfModules.evaluation p1RingPresheaf (op .u01)).map_isZero (isZero_zero _)
        exact (isZero_module_eq_zero h01 _).trans (isZero_module_eq_zero h01 _).symm
      · have h1 : IsZero ((0 : PresheafOfModules.{0} p1RingPresheaf).obj (op .u1)) :=
          (PresheafOfModules.evaluation p1RingPresheaf (op .u1)).map_isZero (isZero_zero _)
        exact (isZero_module_eq_zero h1 _).trans (isZero_module_eq_zero h1 _).symm

private lemma kernelFork_inj_and_mem {R : Type} [CommRing R] {X Y : ModuleCat.{0} R}
    {g : X ⟶ Y} {c : KernelFork g} (hc : IsLimit c) :
    Function.Injective c.ι.hom ∧ ∀ x : X, g x = 0 → ∃ z : c.pt, c.ι z = x := by
  refine ⟨(ModuleCat.mono_iff_injective c.ι).mp (Fork.IsLimit.mono hc), fun x hx => ?_⟩
  let φ : ModuleCat.of R R ⟶ X := ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)
  have hφ : φ ≫ g = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
    change g (r • x) = 0
    rw [g.hom.map_smul, hx, smul_zero]
  let ψ : ModuleCat.of R R ⟶ c.pt := Fork.IsLimit.lift hc φ hφ
  refine ⟨ψ (1 : R), ?_⟩
  have hfac : ψ ≫ c.ι = φ := Fork.IsLimit.lift_ι hc
  have := congrArg (fun f : ModuleCat.of R R ⟶ X => f (1 : R)) hfac
  simpa only [ConcreteCategory.comp_apply, φ, ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply, one_smul] using this

private lemma isLocalizedModule_kernel {φ : PolyQ →+* LaurQ} (hX : IsUnit (φ Polynomial.X))
    {M0 N0 : ModuleCat.{0} PolyQ} {M01 N01 : ModuleCat.{0} LaurQ}
    {f0 : M0 ⟶ N0} {f01 : M01 ⟶ N01}
    {c0 : KernelFork f0} (hc0 : IsLimit c0)
    {c01 : KernelFork f01} (hc01 : IsLimit c01)
    (rM : M0 ⟶ (ModuleCat.restrictScalars φ).obj M01)
    (rN : N0 ⟶ (ModuleCat.restrictScalars φ).obj N01)
    (rK : c0.pt ⟶ (ModuleCat.restrictScalars φ).obj c01.pt)
    (hf : f0 ≫ rN = rM ≫ (ModuleCat.restrictScalars φ).map f01)
    (hι : c0.ι ≫ rM = rK ≫ (ModuleCat.restrictScalars φ).map c01.ι)
    (hM : IsLocalizedModule SX rM.hom) (hN : IsLocalizedModule SX rN.hom) :
    IsLocalizedModule SX rK.hom := by
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj M01) :=
    ((ModuleCat.restrictScalars φ).obj M01).isModule
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj N01) :=
    ((ModuleCat.restrictScalars φ).obj N01).isModule
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj c01.pt) :=
    ((ModuleCat.restrictScalars φ).obj c01.pt).isModule
  obtain ⟨hinj0, hmem0⟩ := kernelFork_inj_and_mem hc0
  obtain ⟨hinj01, _⟩ := kernelFork_inj_and_mem hc01
  have hι_app : ∀ z : c0.pt, c01.ι (rK z) = rM (c0.ι z) := fun z =>
    (congrArg (fun u : c0.pt ⟶ _ => u z) hι).symm
  have hf_app : ∀ m : M0, f01 (rM m) = rN (f0 m) := fun m =>
    (congrArg (fun u : M0 ⟶ _ => u m) hf).symm
  refine
    { map_units := map_units_laurent φ hX c01.pt
      surj := fun w => by
        let w01 : (ModuleCat.restrictScalars φ).obj M01 := c01.ι w
        obtain ⟨⟨m, s⟩, hm⟩ := hM.surj w01
        have hrf : rN (f0 m) = rN 0 := by
          rw [rN.hom.map_zero, ← hf_app m, ← hm]
          change ((ModuleCat.restrictScalars φ).map f01) ((s : PolyQ) • w01) = 0
          rw [((ModuleCat.restrictScalars φ).map f01).hom.map_smul]
          have hw0 : (f01 (c01.ι w) : (ModuleCat.restrictScalars φ).obj N01) = 0 :=
            congrArg (fun u : c01.pt ⟶ N01 => u w) c01.condition
          let fw : (ModuleCat.restrictScalars φ).obj N01 := f01 (c01.ι w)
          change (s : PolyQ) • fw = 0
          rw [show fw = 0 from hw0, smul_zero]
        obtain ⟨c, hc⟩ := hN.exists_of_eq hrf
        have hfm0 : f0 ((c : PolyQ) • m) = 0 := by
          rw [f0.hom.map_smul]
          change (c : SX) • f0 m = 0
          rw [hc]; exact smul_zero _
        obtain ⟨z, hz⟩ := hmem0 ((c : PolyQ) • m) hfm0
        refine ⟨⟨z, c * s⟩, ?_⟩
        apply hinj01
        change ((ModuleCat.restrictScalars φ).map c01.ι) (((c * s : SX) : PolyQ) • w) = c01.ι (rK z)
        rw [((ModuleCat.restrictScalars φ).map c01.ι).hom.map_smul, hι_app z, hz, rM.hom.map_smul,
          ← hm]
        exact mul_smul (c : PolyQ) (s : PolyQ) w01
      exists_of_eq := fun {z₁ z₂} h => by
        have h1 : rM (c0.ι z₁) = rM (c0.ι z₂) := by
          rw [← hι_app z₁, ← hι_app z₂, h]
        obtain ⟨c, hc⟩ := hM.exists_of_eq h1
        refine ⟨c, hinj0 ?_⟩
        change c0.ι ((c : PolyQ) • z₁) = c0.ι ((c : PolyQ) • z₂)
        rw [c0.ι.hom.map_smul, c0.ι.hom.map_smul]
        exact hc }

private instance instIsClosedUnderKernelsQCohP1 : isQCohP1.IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, c, hc, ⟨hM, hN⟩⟩
    have hc0 := KernelFork.mapIsLimit c hc (PresheafOfModules.evaluation p1RingPresheaf (op .u0))
    have hc1 := KernelFork.mapIsLimit c hc (PresheafOfModules.evaluation p1RingPresheaf (op .u1))
    have hc01 := KernelFork.mapIsLimit c hc (PresheafOfModules.evaluation p1RingPresheaf (op .u01))
    exact ⟨isLocalizedModule_kernel p1Chart0Hom_isUnit_X hc0 hc01 _ _ _
        (f.naturality p1Hom0).symm (c.ι.naturality p1Hom0).symm hM.1 hN.1,
      isLocalizedModule_kernel p1Chart1Hom_isUnit_X hc1 hc01 _ _ _
        (f.naturality p1Hom1).symm (c.ι.naturality p1Hom1).symm hM.2 hN.2⟩

private lemma cokernelCofork_surj_and_ker {R : Type} [CommRing R] {X Y : ModuleCat.{0} R}
    {g : X ⟶ Y} {c : CokernelCofork g} (hc : IsColimit c) :
    Function.Surjective c.π.hom ∧ ∀ y : Y, c.π y = 0 → ∃ x : X, g x = y := by
  refine ⟨(ModuleCat.epi_iff_surjective c.π).mp (Cofork.IsColimit.epi hc), fun y hy => ?_⟩
  let e : c.pt ≅ ModuleCat.of R (Y ⧸ LinearMap.range g.hom) :=
    IsColimit.coconePointUniqueUpToIso hc (ModuleCat.cokernelIsColimit g)
  have hfac : c.π ≫ e.hom = ModuleCat.ofHom (LinearMap.range g.hom).mkQ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc (ModuleCat.cokernelIsColimit g)
      WalkingParallelPair.one
  have hq : (LinearMap.range g.hom).mkQ y = 0 := by
    have h1 := congrArg (fun u : Y ⟶ _ => u y) hfac
    change e.hom (c.π y) = (LinearMap.range g.hom).mkQ y at h1
    rw [← h1, hy, e.hom.hom.map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mp hq

private lemma isLocalizedModule_cokernel {φ : PolyQ →+* LaurQ} (hX : IsUnit (φ Polynomial.X))
    {M0 N0 : ModuleCat.{0} PolyQ} {M01 N01 : ModuleCat.{0} LaurQ}
    {f0 : M0 ⟶ N0} {f01 : M01 ⟶ N01}
    {c0 : CokernelCofork f0} (hc0 : IsColimit c0)
    {c01 : CokernelCofork f01} (hc01 : IsColimit c01)
    (rM : M0 ⟶ (ModuleCat.restrictScalars φ).obj M01)
    (rN : N0 ⟶ (ModuleCat.restrictScalars φ).obj N01)
    (rQ : c0.pt ⟶ (ModuleCat.restrictScalars φ).obj c01.pt)
    (hf : f0 ≫ rN = rM ≫ (ModuleCat.restrictScalars φ).map f01)
    (hπ : c0.π ≫ rQ = rN ≫ (ModuleCat.restrictScalars φ).map c01.π)
    (hM : IsLocalizedModule SX rM.hom) (hN : IsLocalizedModule SX rN.hom) :
    IsLocalizedModule SX rQ.hom := by
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj M01) :=
    ((ModuleCat.restrictScalars φ).obj M01).isModule
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj N01) :=
    ((ModuleCat.restrictScalars φ).obj N01).isModule
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj c01.pt) :=
    ((ModuleCat.restrictScalars φ).obj c01.pt).isModule
  obtain ⟨hsurj0, _⟩ := cokernelCofork_surj_and_ker hc0
  obtain ⟨hsurj01, hker01⟩ := cokernelCofork_surj_and_ker hc01
  have hπ_app : ∀ n : N0, rQ (c0.π n) = c01.π (rN n) := fun n =>
    congrArg (fun u : N0 ⟶ _ => u n) hπ
  have hf_app : ∀ m : M0, rN (f0 m) = f01 (rM m) := fun m =>
    congrArg (fun u : M0 ⟶ _ => u m) hf
  refine
    { map_units := map_units_laurent φ hX c01.pt
      surj := fun w => by
        obtain ⟨n01, rfl⟩ := hsurj01 w
        obtain ⟨⟨n0, s⟩, hn⟩ := hN.surj n01
        refine ⟨⟨c0.π n0, s⟩, ?_⟩
        rw [hπ_app n0, ← hn]
        exact (((ModuleCat.restrictScalars φ).map c01.π).hom.map_smul (s : PolyQ) n01).symm
      exists_of_eq := fun {q₁ q₂} h => by
        obtain ⟨n₁, rfl⟩ := hsurj0 q₁
        obtain ⟨n₂, rfl⟩ := hsurj0 q₂
        have h01 : c01.π (rN (n₁ - n₂)) = 0 := by
          erw [rN.hom.map_sub, c01.π.hom.map_sub, ← hπ_app n₁, ← hπ_app n₂, h, sub_self]
        obtain ⟨m01, hm01⟩ := hker01 _ h01
        obtain ⟨⟨m0, s⟩, hs⟩ := hM.surj m01
        have heq : rN ((s : PolyQ) • (n₁ - n₂)) = rN (f0 m0) := by
          rw [rN.hom.map_smul, hf_app m0, ← hs, ← hm01]
          exact (((ModuleCat.restrictScalars φ).map f01).hom.map_smul (s : PolyQ) m01).symm
        obtain ⟨c, hc⟩ := hN.exists_of_eq heq
        refine ⟨c * s, ?_⟩
        have hsub : ((c * s : SX) : PolyQ) • (c0.π n₁ - c0.π n₂) = 0 := by
          rw [← c0.π.hom.map_sub, ← c0.π.hom.map_smul, Submonoid.coe_mul, mul_smul]
          rw [show (c : PolyQ) • ((s : PolyQ) • (n₁ - n₂)) = (c : PolyQ) • f0 m0 from hc,
            ← f0.hom.map_smul]
          have := congrArg (fun u : M0 ⟶ c0.pt => u ((c : PolyQ) • m0)) c0.condition
          simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply] using this
        rw [smul_sub, sub_eq_zero] at hsub
        exact hsub }

private instance instIsClosedUnderCokernelsQCohP1 : isQCohP1.IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, c, hc, ⟨hM, hN⟩⟩
    have hc0 := CokernelCofork.mapIsColimit c hc
      (PresheafOfModules.evaluation p1RingPresheaf (op .u0))
    have hc1 := CokernelCofork.mapIsColimit c hc
      (PresheafOfModules.evaluation p1RingPresheaf (op .u1))
    have hc01 := CokernelCofork.mapIsColimit c hc
      (PresheafOfModules.evaluation p1RingPresheaf (op .u01))
    exact ⟨isLocalizedModule_cokernel p1Chart0Hom_isUnit_X hc0 hc01 _ _ _
        (f.naturality p1Hom0).symm (c.π.naturality p1Hom0).symm hM.1 hN.1,
      isLocalizedModule_cokernel p1Chart1Hom_isUnit_X hc1 hc01 _ _ _
        (f.naturality p1Hom1).symm (c.π.naturality p1Hom1).symm hM.2 hN.2⟩

private lemma pairCone_inj_and_surj {R : Type} [CommRing R]
    {D : Discrete WalkingPair ⥤ ModuleCat.{0} R} {c : Cone D} (hc : IsLimit c) :
    (∀ b₁ b₂ : c.pt, c.π.app ⟨.left⟩ b₁ = c.π.app ⟨.left⟩ b₂ →
      c.π.app ⟨.right⟩ b₁ = c.π.app ⟨.right⟩ b₂ → b₁ = b₂) ∧
    (∀ (x : D.obj ⟨.left⟩) (y : D.obj ⟨.right⟩),
      ∃ b : c.pt, c.π.app ⟨.left⟩ b = x ∧ c.π.app ⟨.right⟩ b = y) := by
  constructor
  · intro b₁ b₂ hl hr
    let φ₁ : ModuleCat.of R R ⟶ c.pt := ModuleCat.ofHom (LinearMap.toSpanSingleton R c.pt b₁)
    let φ₂ : ModuleCat.of R R ⟶ c.pt := ModuleCat.ofHom (LinearMap.toSpanSingleton R c.pt b₂)
    have heq : φ₁ = φ₂ := hc.hom_ext fun ⟨j⟩ => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
      cases j
      · change c.π.app ⟨.left⟩ (r • b₁) = c.π.app ⟨.left⟩ (r • b₂)
        rw [(c.π.app ⟨.left⟩).hom.map_smul, (c.π.app ⟨.left⟩).hom.map_smul, hl]
      · change c.π.app ⟨.right⟩ (r • b₁) = c.π.app ⟨.right⟩ (r • b₂)
        rw [(c.π.app ⟨.right⟩).hom.map_smul, (c.π.app ⟨.right⟩).hom.map_smul, hr]
    have := congrArg (fun f : ModuleCat.of R R ⟶ c.pt => f (1 : R)) heq
    simpa only [φ₁, φ₂, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] using this
  · intro x y
    let s : Cone D :=
      { pt := ModuleCat.of R R
        π :=
          { app := fun ⟨j⟩ => match j with
              | .left => ModuleCat.ofHom (LinearMap.toSpanSingleton R (D.obj ⟨.left⟩) x)
              | .right => ModuleCat.ofHom (LinearMap.toSpanSingleton R (D.obj ⟨.right⟩) y)
            naturality := fun ⟨j₁⟩ ⟨j₂⟩ f => by
              cases j₁ <;> cases j₂
              · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
              · exact False.elim (WalkingPair.noConfusion f.down.down)
              · exact False.elim (WalkingPair.noConfusion f.down.down)
              · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp } }
    refine ⟨hc.lift s (1 : R), ?_, ?_⟩
    · have := congrArg (fun u : ModuleCat.of R R ⟶ _ => u (1 : R)) (hc.fac s ⟨.left⟩)
      simpa only [ConcreteCategory.comp_apply, s, ModuleCat.hom_ofHom,
        LinearMap.toSpanSingleton_apply, one_smul] using this
    · have := congrArg (fun u : ModuleCat.of R R ⟶ _ => u (1 : R)) (hc.fac s ⟨.right⟩)
      simpa only [ConcreteCategory.comp_apply, s, ModuleCat.hom_ofHom,
        LinearMap.toSpanSingleton_apply, one_smul] using this

private lemma isLocalizedModule_pair_chart {φ : PolyQ →+* LaurQ} (hX : IsUnit (φ Polynomial.X))
    {D0 : Discrete WalkingPair ⥤ ModuleCat.{0} PolyQ}
    {D01 : Discrete WalkingPair ⥤ ModuleCat.{0} LaurQ}
    {c0 : Cone D0} (hc0 : IsLimit c0)
    {c01 : Cone D01} (hc01 : IsLimit c01)
    (rL : D0.obj ⟨.left⟩ ⟶ (ModuleCat.restrictScalars φ).obj (D01.obj ⟨.left⟩))
    (rR : D0.obj ⟨.right⟩ ⟶ (ModuleCat.restrictScalars φ).obj (D01.obj ⟨.right⟩))
    (rB : c0.pt ⟶ (ModuleCat.restrictScalars φ).obj c01.pt)
    (hLcomm : c0.π.app ⟨.left⟩ ≫ rL = rB ≫ (ModuleCat.restrictScalars φ).map (c01.π.app ⟨.left⟩))
    (hRcomm : c0.π.app ⟨.right⟩ ≫ rR = rB ≫ (ModuleCat.restrictScalars φ).map (c01.π.app ⟨.right⟩))
    (hL : IsLocalizedModule SX rL.hom) (hR : IsLocalizedModule SX rR.hom) :
    IsLocalizedModule SX rB.hom := by
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj (D01.obj ⟨.left⟩)) :=
    ((ModuleCat.restrictScalars φ).obj (D01.obj ⟨.left⟩)).isModule
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj (D01.obj ⟨.right⟩)) :=
    ((ModuleCat.restrictScalars φ).obj (D01.obj ⟨.right⟩)).isModule
  let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj c01.pt) :=
    ((ModuleCat.restrictScalars φ).obj c01.pt).isModule
  obtain ⟨hinj0, hsurj0⟩ := pairCone_inj_and_surj hc0
  obtain ⟨hinj01, _⟩ := pairCone_inj_and_surj hc01
  have hL_app : ∀ b : c0.pt, c01.π.app ⟨.left⟩ (rB b) = rL (c0.π.app ⟨.left⟩ b) := fun b =>
    (congrArg (fun u : c0.pt ⟶ _ => u b) hLcomm).symm
  have hR_app : ∀ b : c0.pt, c01.π.app ⟨.right⟩ (rB b) = rR (c0.π.app ⟨.right⟩ b) := fun b =>
    (congrArg (fun u : c0.pt ⟶ _ => u b) hRcomm).symm
  refine
    { map_units := map_units_laurent φ hX c01.pt
      surj := fun w => by
        let wL : (ModuleCat.restrictScalars φ).obj (D01.obj ⟨.left⟩) := c01.π.app ⟨.left⟩ w
        let wR : (ModuleCat.restrictScalars φ).obj (D01.obj ⟨.right⟩) := c01.π.app ⟨.right⟩ w
        obtain ⟨⟨x, s₁⟩, hx⟩ := hL.surj wL
        obtain ⟨⟨y, s₂⟩, hy⟩ := hR.surj wR
        obtain ⟨b, hbL, hbR⟩ := hsurj0 ((s₂ : PolyQ) • x) ((s₁ : PolyQ) • y)
        refine ⟨⟨b, s₁ * s₂⟩, ?_⟩
        apply hinj01
        · change ((ModuleCat.restrictScalars φ).map (c01.π.app ⟨.left⟩))
            (((s₁ * s₂ : SX) : PolyQ) • w) =
            c01.π.app ⟨.left⟩ (rB b)
          erw [((ModuleCat.restrictScalars φ).map (c01.π.app ⟨.left⟩)).hom.map_smul,
            hL_app b, hbL, rL.hom.map_smul, ← hx]
          change ((s₁ : PolyQ) * (s₂ : PolyQ)) • wL = (s₂ : PolyQ) • ((s₁ : PolyQ) • wL)
          rw [mul_comm, mul_smul]
        · change ((ModuleCat.restrictScalars φ).map (c01.π.app ⟨.right⟩))
            (((s₁ * s₂ : SX) : PolyQ) • w) =
            c01.π.app ⟨.right⟩ (rB b)
          erw [((ModuleCat.restrictScalars φ).map (c01.π.app ⟨.right⟩)).hom.map_smul,
            hR_app b, hbR, rR.hom.map_smul, ← hy]
          change ((s₁ : PolyQ) * (s₂ : PolyQ)) • wR = (s₁ : PolyQ) • ((s₂ : PolyQ) • wR)
          rw [mul_smul]
      exists_of_eq := fun {b₁ b₂} h => by
        have h1 : rL (c0.π.app ⟨.left⟩ b₁) = rL (c0.π.app ⟨.left⟩ b₂) := by
          rw [← hL_app b₁, ← hL_app b₂, h]
        have h2 : rR (c0.π.app ⟨.right⟩ b₁) = rR (c0.π.app ⟨.right⟩ b₂) := by
          rw [← hR_app b₁, ← hR_app b₂, h]
        obtain ⟨c₁, hc₁⟩ := hL.exists_of_eq h1
        obtain ⟨c₂, hc₂⟩ := hR.exists_of_eq h2
        refine ⟨c₁ * c₂, hinj0 _ _ ?_ ?_⟩
        · change c0.π.app ⟨.left⟩ (((c₁ : PolyQ) * (c₂ : PolyQ)) • b₁) =
            c0.π.app ⟨.left⟩ (((c₁ : PolyQ) * (c₂ : PolyQ)) • b₂)
          rw [(c0.π.app ⟨.left⟩).hom.map_smul, (c0.π.app ⟨.left⟩).hom.map_smul,
            mul_comm (c₁ : PolyQ) (c₂ : PolyQ), mul_smul, mul_smul]
          exact congrArg ((c₂ : PolyQ) • ·) hc₁
        · change c0.π.app ⟨.right⟩ (((c₁ : PolyQ) * (c₂ : PolyQ)) • b₁) =
            c0.π.app ⟨.right⟩ (((c₁ : PolyQ) * (c₂ : PolyQ)) • b₂)
          rw [(c0.π.app ⟨.right⟩).hom.map_smul, (c0.π.app ⟨.right⟩).hom.map_smul,
            mul_smul, mul_smul]
          exact congrArg ((c₁ : PolyQ) • ·) hc₂ }

private instance instIsClosedUnderBinaryProductsQCohP1 :
    isQCohP1.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro _ ⟨p⟩
    have hL : isQCohP1 (p.diag.obj ⟨.left⟩) := p.prop_diag_obj ⟨.left⟩
    have hR : isQCohP1 (p.diag.obj ⟨.right⟩) := p.prop_diag_obj ⟨.right⟩
    have hc0 := isLimitOfPreserves (PresheafOfModules.evaluation p1RingPresheaf (op .u0)) p.isLimit
    have hc1 := isLimitOfPreserves (PresheafOfModules.evaluation p1RingPresheaf (op .u1)) p.isLimit
    have hc01 :=
      isLimitOfPreserves (PresheafOfModules.evaluation p1RingPresheaf (op .u01)) p.isLimit
    exact ⟨isLocalizedModule_pair_chart p1Chart0Hom_isUnit_X hc0 hc01 _ _ _
        ((p.cone.π.app ⟨.left⟩).naturality p1Hom0).symm
        ((p.cone.π.app ⟨.right⟩).naturality p1Hom0).symm hL.1 hR.1,
      isLocalizedModule_pair_chart p1Chart1Hom_isUnit_X hc1 hc01 _ _ _
        ((p.cone.π.app ⟨.left⟩).naturality p1Hom1).symm
        ((p.cone.π.app ⟨.right⟩).naturality p1Hom1).symm hL.2 hR.2⟩

private instance instIsClosedUnderFiniteProductsQCohP1 :
    isQCohP1.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

private lemma hO_isQCohP1 : isQCohP1 (PresheafOfModules.unit p1RingPresheaf) := by
  have htol : Function.Injective p1Chart0Hom := Polynomial.toLaurent_injective
  dsimp only [isQCohP1]
  constructor
  · refine
      { map_units := map_units_laurent p1Chart0Hom p1Chart0Hom_isUnit_X _
        surj := fun y => by
          let y' : LaurQ := y
          obtain ⟨⟨p, s⟩, hp⟩ := IsLocalization.surj SX y'
          refine ⟨⟨p, s⟩, ?_⟩
          change p1Chart0Hom (s : PolyQ) * y' = p1Chart0Hom p
          rw [mul_comm]; exact hp
        exists_of_eq := fun {p q} h => ⟨1, by
          rw [one_smul, one_smul]
          exact htol h⟩ }
  · refine
      { map_units := map_units_laurent p1Chart1Hom p1Chart1Hom_isUnit_X _
        surj := fun y => by
          let y' : LaurQ := y
          obtain ⟨⟨p, s⟩, hp⟩ := IsLocalization.surj SX (LaurentPolynomial.invert y')
          refine ⟨⟨p, s⟩, ?_⟩
          have h1 := congrArg LaurentPolynomial.invert hp
          change LaurentPolynomial.invert (LaurentPolynomial.invert y' * p1Chart0Hom (s : PolyQ)) =
            LaurentPolynomial.invert (p1Chart0Hom p) at h1
          rw [map_mul, LaurentPolynomial.involutive_invert,
            ← show p1Chart1Hom (s : PolyQ) = LaurentPolynomial.invert (p1Chart0Hom (s : PolyQ)) by
              rw [p1Chart1Hom_eq_invert_comp]; rfl,
            ← show p1Chart1Hom p = LaurentPolynomial.invert (p1Chart0Hom p) by
              rw [p1Chart1Hom_eq_invert_comp]; rfl, mul_comm] at h1
          exact h1
        exists_of_eq := fun {p q} h => ⟨1, by
          rw [one_smul, one_smul]
          have h1 : p1Chart0Hom p = p1Chart0Hom q := by
            rw [← invert_p1Chart1Hom p, ← invert_p1Chart1Hom q]
            exact congrArg LaurentPolynomial.invert h
          exact htol h1⟩ }

/-! ### Step B2: Explicit `prod2QCoh`, `J0`, `J1`, `J01`, and adjunctions `ev_i ⊣ J_i` -/

private noncomputable def prod2Presheaf
    (A B : PresheafOfModules.{0} p1RingPresheaf) : PresheafOfModules.{0} p1RingPresheaf where
  obj U := ModuleCat.of (p1RingPresheaf.obj U) (A.obj U × B.obj U)
  map {U V} f :=
    letI : Module (p1RingPresheaf.obj U) ((ModuleCat.restrictScalars (p1RingPresheaf.map f).hom).obj
        (A.obj V)) :=
        ((ModuleCat.restrictScalars (p1RingPresheaf.map f).hom).obj (A.obj V)).isModule
    letI : Module (p1RingPresheaf.obj U) ((ModuleCat.restrictScalars (p1RingPresheaf.map f).hom).obj
        (B.obj V)) :=
        ((ModuleCat.restrictScalars (p1RingPresheaf.map f).hom).obj (B.obj V)).isModule
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (p1RingPresheaf.map f).hom).obj
        (ModuleCat.of (p1RingPresheaf.obj V) (A.obj V × B.obj V)))
      { toFun := fun p => (A.map f p.1, B.map f p.2)
        map_add' := fun p q => Prod.ext ((A.map f).hom.map_add _ _) ((B.map f).hom.map_add _ _)
        map_smul' := fun r p => Prod.ext ((A.map f).hom.map_smul _ _) ((B.map f).hom.map_smul _ _) }
  map_id U := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact Prod.ext
      (congrArg (fun u : A.obj U ⟶ _ => u p.1) (A.map_id U))
      (congrArg (fun u : B.obj U ⟶ _ => u p.2) (B.map_id U))
  map_comp {U V W} f g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact Prod.ext
      (congrArg (fun u : A.obj U ⟶ _ => u p.1) (A.map_comp f g))
      (congrArg (fun u : B.obj U ⟶ _ => u p.2) (B.map_comp f g))

private lemma isQCohP1_prod2 (A B : QCohP1) : isQCohP1 (prod2Presheaf A.obj B.obj) := by
  have mkP : ∀ (φ : PolyQ →+* LaurQ) (hX : IsUnit (φ Polynomial.X))
      {A0 B0 : ModuleCat.{0} PolyQ} {A01 B01 : ModuleCat.{0} LaurQ}
      (rA : A0 ⟶ (ModuleCat.restrictScalars φ).obj A01)
      (rB : B0 ⟶ (ModuleCat.restrictScalars φ).obj B01)
      (hA : IsLocalizedModule SX rA.hom) (hB : IsLocalizedModule SX rB.hom),
      let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj (ModuleCat.of LaurQ (A01 × B01))) :=
        ((ModuleCat.restrictScalars φ).obj (ModuleCat.of LaurQ (A01 × B01))).isModule
      IsLocalizedModule SX (ModuleCat.ofHom
        (X := ModuleCat.of PolyQ (A0 × B0))
        (Y := (ModuleCat.restrictScalars φ).obj (ModuleCat.of LaurQ (A01 × B01)))
        { toFun := fun p => (rA p.1, rB p.2)
          map_add' := fun p q => Prod.ext (rA.hom.map_add _ _) (rB.hom.map_add _ _)
          map_smul' := fun r p => Prod.ext (rA.hom.map_smul _ _) (rB.hom.map_smul _ _) }).hom :=
    fun φ hX {A0 B0 A01 B01} rA rB hA hB =>
      let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj A01) :=
        ((ModuleCat.restrictScalars φ).obj A01).isModule
      let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj B01) :=
        ((ModuleCat.restrictScalars φ).obj B01).isModule
      { map_units := map_units_laurent φ hX (ModuleCat.of LaurQ (A01 × B01))
        surj := fun w => by
          let w1 : (ModuleCat.restrictScalars φ).obj A01 := w.1
          let w2 : (ModuleCat.restrictScalars φ).obj B01 := w.2
          obtain ⟨⟨a, s₁⟩, ha⟩ := hA.surj w1
          obtain ⟨⟨b, s₂⟩, hb⟩ := hB.surj w2
          refine ⟨⟨((s₂ : PolyQ) • a, (s₁ : PolyQ) • b), s₁ * s₂⟩, Prod.ext ?_ ?_⟩
          · change ((s₁ : PolyQ) * (s₂ : PolyQ)) • w1 = rA ((s₂ : PolyQ) • a)
            rw [rA.hom.map_smul, ← ha, mul_comm, mul_smul]; rfl
          · change ((s₁ : PolyQ) * (s₂ : PolyQ)) • w2 = rB ((s₁ : PolyQ) • b)
            rw [rB.hom.map_smul, ← hb, mul_smul]; rfl
        exists_of_eq := fun {p₁ p₂} h => by
          obtain ⟨c₁, hc₁⟩ := hA.exists_of_eq (congrArg Prod.fst h)
          obtain ⟨c₂, hc₂⟩ := hB.exists_of_eq (congrArg Prod.snd h)
          refine ⟨c₁ * c₂, Prod.ext ?_ ?_⟩
          · change ((c₁ : PolyQ) * (c₂ : PolyQ)) • p₁.1 = ((c₁ : PolyQ) * (c₂ : PolyQ)) • p₂.1
            rw [mul_comm (c₁ : PolyQ) (c₂ : PolyQ), mul_smul, mul_smul]
            exact congrArg ((c₂ : PolyQ) • ·) hc₁
          · change ((c₁ : PolyQ) * (c₂ : PolyQ)) • p₁.2 = ((c₁ : PolyQ) * (c₂ : PolyQ)) • p₂.2
            rw [mul_smul, mul_smul]
            exact congrArg ((c₁ : PolyQ) • ·) hc₂ }
  exact ⟨mkP p1Chart0Hom p1Chart0Hom_isUnit_X _ _ A.property.1 B.property.1,
    mkP p1Chart1Hom p1Chart1Hom_isUnit_X _ _ A.property.2 B.property.2⟩

private noncomputable def prod2QCoh (A B : QCohP1) : QCohP1 :=
  ⟨prod2Presheaf A.obj B.obj, isQCohP1_prod2 A B⟩

private noncomputable def prod2Fst (A B : QCohP1) : prod2QCoh A B ⟶ A :=
  ObjectProperty.homMk
    { app := fun U =>
        ModuleCat.ofHom (LinearMap.fst (p1RingPresheaf.obj U) (A.obj.obj U) (B.obj.obj U))
      naturality := fun _ => rfl }

private noncomputable def prod2Snd (A B : QCohP1) : prod2QCoh A B ⟶ B :=
  ObjectProperty.homMk
    { app := fun U =>
        ModuleCat.ofHom (LinearMap.snd (p1RingPresheaf.obj U) (A.obj.obj U) (B.obj.obj U))
      naturality := fun _ => rfl }

private noncomputable def prod2Inl (A B : QCohP1) : A ⟶ prod2QCoh A B :=
  ObjectProperty.homMk
    { app := fun U =>
        ModuleCat.ofHom (LinearMap.inl (p1RingPresheaf.obj U) (A.obj.obj U) (B.obj.obj U))
      naturality := fun f => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact Prod.ext rfl ((B.obj.map f).hom.map_zero).symm }

private noncomputable def prod2Inr (A B : QCohP1) : B ⟶ prod2QCoh A B :=
  ObjectProperty.homMk
    { app := fun U =>
        ModuleCat.ofHom (LinearMap.inr (p1RingPresheaf.obj U) (A.obj.obj U) (B.obj.obj U))
      naturality := fun f => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
        exact Prod.ext ((A.obj.map f).hom.map_zero).symm rfl }

private noncomputable def prod2Lift {X A B : QCohP1} (f : X ⟶ A) (g : X ⟶ B) :
    X ⟶ prod2QCoh A B :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom ((f.hom.app U).hom.prod (g.hom.app U).hom)
      naturality := fun h => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact Prod.ext
          (PresheafOfModules.naturality_apply f.hom h x)
          (PresheafOfModules.naturality_apply g.hom h x) }

private lemma prod2Lift_fst {X A B : QCohP1} (f : X ⟶ A) (g : X ⟶ B) :
    prod2Lift f g ≫ prod2Fst A B = f := by
  apply ObjectProperty.hom_ext; ext1 U; rfl

private lemma prod2Lift_snd {X A B : QCohP1} (f : X ⟶ A) (g : X ⟶ B) :
    prod2Lift f g ≫ prod2Snd A B = g := by
  apply ObjectProperty.hom_ext; ext1 U; rfl

private noncomputable def prod2Map {A A' B B' : QCohP1} (f : A ⟶ A') (g : B ⟶ B') :
    prod2QCoh A B ⟶ prod2QCoh A' B' :=
  prod2Lift (prod2Fst A B ≫ f) (prod2Snd A B ≫ g)

/-- Wrapper for `Q[t] ->_Q V` with `Q[t]`-action `(p • l)(q) = l(p * q)`. -/
private structure CoindPoly (V : ModuleCat.{0} ℚ) where
  toFun : PolyQ →ₗ[ℚ] V

private noncomputable instance (V : ModuleCat.{0} ℚ) : AddCommGroup (CoindPoly V) :=
  letI : Zero (CoindPoly V) := ⟨⟨0⟩⟩
  letI : Add (CoindPoly V) := ⟨fun a b => ⟨a.toFun + b.toFun⟩⟩
  letI : Neg (CoindPoly V) := ⟨fun a => ⟨-a.toFun⟩⟩
  letI : Sub (CoindPoly V) := ⟨fun a b => ⟨a.toFun - b.toFun⟩⟩
  letI : SMul ℕ (CoindPoly V) := ⟨fun n a => ⟨n • a.toFun⟩⟩
  letI : SMul ℤ (CoindPoly V) := ⟨fun n a => ⟨n • a.toFun⟩⟩
  Function.Injective.addCommGroup CoindPoly.toFun
    (fun a b h => by cases a; cases b; exact congrArg CoindPoly.mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private noncomputable instance (V : ModuleCat.{0} ℚ) : Module PolyQ (CoindPoly V) where
  smul p a := ⟨{
    toFun := fun q => a.toFun (p * q)
    map_add' := fun q₁ q₂ => by rw [mul_add, map_add]
    map_smul' := fun r q => by rw [Algebra.mul_smul_comm, map_smul, RingHom.id_apply] }⟩
  one_smul a := by
    cases a; apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q; dsimp; rw [one_mul]
  mul_smul p₁ p₂ a := by
    cases a; apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q
    dsimp; rw [mul_comm p₁ p₂, mul_assoc]; rfl
  smul_zero p := by apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q; rfl
  smul_add p a b := by
    cases a; cases b; apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q; rfl
  add_smul p₁ p₂ a := by
    cases a; apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q
    dsimp; rw [add_mul, map_add]; rfl
  zero_smul a := by
    cases a; apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q
    dsimp; rw [zero_mul, map_zero]

/-- Wrapper for `Q[T, T^{-1}] ->_Q V` with `Q[T, T^{-1}]`-action `(f • l)(g) = l(f * g)`. -/
private structure CoindLaurent (V : ModuleCat.{0} ℚ) where
  toFun : LaurQ →ₗ[ℚ] V

private noncomputable instance (V : ModuleCat.{0} ℚ) : AddCommGroup (CoindLaurent V) :=
  letI : Zero (CoindLaurent V) := ⟨⟨0⟩⟩
  letI : Add (CoindLaurent V) := ⟨fun a b => ⟨a.toFun + b.toFun⟩⟩
  letI : Neg (CoindLaurent V) := ⟨fun a => ⟨-a.toFun⟩⟩
  letI : Sub (CoindLaurent V) := ⟨fun a b => ⟨a.toFun - b.toFun⟩⟩
  letI : SMul ℕ (CoindLaurent V) := ⟨fun n a => ⟨n • a.toFun⟩⟩
  letI : SMul ℤ (CoindLaurent V) := ⟨fun n a => ⟨n • a.toFun⟩⟩
  Function.Injective.addCommGroup CoindLaurent.toFun
    (fun a b h => by cases a; cases b; exact congrArg CoindLaurent.mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private noncomputable instance (V : ModuleCat.{0} ℚ) : Module LaurQ (CoindLaurent V) where
  smul f a := ⟨{
    toFun := fun g => a.toFun (f * g)
    map_add' := fun g₁ g₂ => by rw [mul_add, map_add]
    map_smul' := fun r g => by rw [Algebra.mul_smul_comm, map_smul, RingHom.id_apply] }⟩
  one_smul a := by
    cases a; apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro g; dsimp; rw [one_mul]
  mul_smul f₁ f₂ a := by
    cases a; apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro g
    dsimp; rw [mul_comm f₁ f₂, mul_assoc]; rfl
  smul_zero f := by apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro g; rfl
  smul_add f a b := by
    cases a; cases b; apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro g; rfl
  add_smul f₁ f₂ a := by
    cases a; apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro g
    dsimp; rw [add_mul, map_add]; rfl
  zero_smul a := by
    cases a; apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro g; dsimp
    rw [zero_mul, map_zero]

/-- `LocalizedModule SX (CoindPoly V)` with the chart-0 `Q[T, T^{-1}]`-action. -/
private structure Loc0 (V : ModuleCat.{0} ℚ) where
  val : LocalizedModule SX (CoindPoly V)

private noncomputable instance (V : ModuleCat.{0} ℚ) : AddCommGroup (Loc0 V) :=
  letI : Zero (Loc0 V) := ⟨⟨0⟩⟩
  letI : Add (Loc0 V) := ⟨fun a b => ⟨a.val + b.val⟩⟩
  letI : Neg (Loc0 V) := ⟨fun a => ⟨-a.val⟩⟩
  letI : Sub (Loc0 V) := ⟨fun a b => ⟨a.val - b.val⟩⟩
  letI : SMul ℕ (Loc0 V) := ⟨fun n a => ⟨n • a.val⟩⟩
  letI : SMul ℤ (Loc0 V) := ⟨fun n a => ⟨n • a.val⟩⟩
  Function.Injective.addCommGroup Loc0.val
    (fun a b h => by cases a; cases b; exact congrArg Loc0.mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private noncomputable local instance (V : ModuleCat.{0} ℚ) :
    Module LaurQ (LocalizedModule SX (CoindPoly V)) :=
  LocalizedModule.moduleOfIsLocalization

private noncomputable instance (V : ModuleCat.{0} ℚ) : Module LaurQ (Loc0 V) where
  smul f a := ⟨f • a.val⟩
  one_smul a := by cases a; exact congrArg Loc0.mk (one_smul LaurQ _)
  mul_smul f g a := by cases a; exact congrArg Loc0.mk (mul_smul f g _)
  smul_zero f := congrArg Loc0.mk (smul_zero f)
  smul_add f a b := by cases a; cases b; exact congrArg Loc0.mk (smul_add f _ _)
  add_smul f g a := by cases a; exact congrArg Loc0.mk (add_smul f g _)
  zero_smul a := by cases a; exact congrArg Loc0.mk (zero_smul LaurQ _)

private lemma loc0_smul_chart0 {V : ModuleCat.{0} ℚ} (p : PolyQ) (a : Loc0 V) :
    (p1Chart0Hom p • a) = ⟨p • a.val⟩ := by
  change (⟨(algebraMap PolyQ LaurQ p) • a.val⟩ : Loc0 V) = ⟨p • a.val⟩
  exact congrArg Loc0.mk (IsScalarTower.algebraMap_smul LaurQ p a.val)

/-- `LocalizedModule SX (CoindPoly V)` with the chart-1 `Q[T, T^{-1}]`-action (via `invert`). -/
private structure Loc1 (V : ModuleCat.{0} ℚ) where
  val : LocalizedModule SX (CoindPoly V)

private noncomputable instance (V : ModuleCat.{0} ℚ) : AddCommGroup (Loc1 V) :=
  letI : Zero (Loc1 V) := ⟨⟨0⟩⟩
  letI : Add (Loc1 V) := ⟨fun a b => ⟨a.val + b.val⟩⟩
  letI : Neg (Loc1 V) := ⟨fun a => ⟨-a.val⟩⟩
  letI : Sub (Loc1 V) := ⟨fun a b => ⟨a.val - b.val⟩⟩
  letI : SMul ℕ (Loc1 V) := ⟨fun n a => ⟨n • a.val⟩⟩
  letI : SMul ℤ (Loc1 V) := ⟨fun n a => ⟨n • a.val⟩⟩
  Function.Injective.addCommGroup Loc1.val
    (fun a b h => by cases a; cases b; exact congrArg Loc1.mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private noncomputable instance (V : ModuleCat.{0} ℚ) : Module LaurQ (Loc1 V) where
  smul f a := ⟨(LaurentPolynomial.invert f) • a.val⟩
  one_smul a := by cases a; apply congrArg Loc1.mk; rw [map_one]; exact one_smul LaurQ _
  mul_smul f g a := by
    cases a; apply congrArg Loc1.mk; rw [map_mul]; exact mul_smul _ _ _
  smul_zero f := congrArg Loc1.mk (smul_zero _)
  smul_add f a b := by cases a; cases b; exact congrArg Loc1.mk (smul_add _ _ _)
  add_smul f g a := by
    cases a; apply congrArg Loc1.mk; rw [map_add]; exact add_smul _ _ _
  zero_smul a := by
    cases a; apply congrArg Loc1.mk; rw [map_zero]; exact zero_smul LaurQ _

private lemma loc1_smul_chart1 {V : ModuleCat.{0} ℚ} (p : PolyQ) (a : Loc1 V) :
    (p1Chart1Hom p • a) = ⟨p • a.val⟩ := by
  apply congrArg Loc1.mk
  rw [invert_p1Chart1Hom]
  exact IsScalarTower.algebraMap_smul LaurQ p a.val

private noncomputable local instance (V : ModuleCat.{0} ℚ) :
    Module (p1RingPresheaf.obj (op Cover3.u0)) (CoindPoly V) := inferInstanceAs (Module PolyQ _)
private noncomputable local instance (V : ModuleCat.{0} ℚ) :
    Module (p1RingPresheaf.obj (op Cover3.u1)) (CoindPoly V) := inferInstanceAs (Module PolyQ _)
private noncomputable local instance (V : ModuleCat.{0} ℚ) :
    Module (p1RingPresheaf.obj (op Cover3.u01)) (CoindLaurent V) := inferInstanceAs (Module LaurQ _)
private noncomputable local instance (V : ModuleCat.{0} ℚ) :
    Module (p1RingPresheaf.obj (op Cover3.u01)) (Loc0 V) := inferInstanceAs (Module LaurQ _)
private noncomputable local instance (V : ModuleCat.{0} ℚ) :
    Module (p1RingPresheaf.obj (op Cover3.u01)) (Loc1 V) := inferInstanceAs (Module LaurQ _)

/-- Helper to build a `PresheafOfModules p1RingPresheaf` from its 3 charts and 2 restrictions. -/
private noncomputable def mkP1Presheaf
    (M0 M1 : ModuleCat.{0} PolyQ) (M01 : ModuleCat.{0} LaurQ)
    (r0 : M0 ⟶ (ModuleCat.restrictScalars p1Chart0Hom).obj M01)
    (r1 : M1 ⟶ (ModuleCat.restrictScalars p1Chart1Hom).obj M01) :
    PresheafOfModules.{0} p1RingPresheaf where
  obj := fun ⟨U⟩ => match U with
    | .u0 => M0
    | .u1 => M1
    | .u01 => M01
  map := fun {X Y} f => match X, Y with
    | ⟨.u0⟩, ⟨.u0⟩ => 𝟙 M0
    | ⟨.u1⟩, ⟨.u1⟩ => 𝟙 M1
    | ⟨.u01⟩, ⟨.u01⟩ => 𝟙 M01
    | ⟨.u0⟩, ⟨.u01⟩ => r0
    | ⟨.u1⟩, ⟨.u01⟩ => r1
    | ⟨.u0⟩, ⟨.u1⟩ => False.elim (leOfHom f.unop)
    | ⟨.u1⟩, ⟨.u0⟩ => False.elim (leOfHom f.unop)
    | ⟨.u01⟩, ⟨.u0⟩ => False.elim (leOfHom f.unop)
    | ⟨.u01⟩, ⟨.u1⟩ => False.elim (leOfHom f.unop)
  map_id := fun ⟨U⟩ => match U with
    | .u0 => rfl
    | .u1 => rfl
    | .u01 => rfl
  map_comp := fun {X Y Z} f g => match X, Y, Z with
    | ⟨.u0⟩, ⟨.u0⟩, ⟨.u0⟩ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    | ⟨.u0⟩, ⟨.u0⟩, ⟨.u01⟩ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    | ⟨.u0⟩, ⟨.u01⟩, ⟨.u01⟩ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    | ⟨.u1⟩, ⟨.u1⟩, ⟨.u1⟩ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    | ⟨.u1⟩, ⟨.u1⟩, ⟨.u01⟩ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    | ⟨.u1⟩, ⟨.u01⟩, ⟨.u01⟩ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    | ⟨.u01⟩, ⟨.u01⟩, ⟨.u01⟩ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    | ⟨.u0⟩, ⟨.u1⟩, _ => False.elim (leOfHom f.unop)
    | ⟨.u1⟩, ⟨.u0⟩, _ => False.elim (leOfHom f.unop)
    | ⟨.u01⟩, ⟨.u0⟩, _ => False.elim (leOfHom f.unop)
    | ⟨.u01⟩, ⟨.u1⟩, _ => False.elim (leOfHom f.unop)
    | ⟨.u0⟩, ⟨.u0⟩, ⟨.u1⟩ => False.elim (leOfHom g.unop)
    | ⟨.u0⟩, ⟨.u01⟩, ⟨.u0⟩ => False.elim (leOfHom g.unop)
    | ⟨.u0⟩, ⟨.u01⟩, ⟨.u1⟩ => False.elim (leOfHom g.unop)
    | ⟨.u1⟩, ⟨.u1⟩, ⟨.u0⟩ => False.elim (leOfHom g.unop)
    | ⟨.u1⟩, ⟨.u01⟩, ⟨.u0⟩ => False.elim (leOfHom g.unop)
    | ⟨.u1⟩, ⟨.u01⟩, ⟨.u1⟩ => False.elim (leOfHom g.unop)
    | ⟨.u01⟩, ⟨.u01⟩, ⟨.u0⟩ => False.elim (leOfHom g.unop)
    | ⟨.u01⟩, ⟨.u01⟩, ⟨.u1⟩ => False.elim (leOfHom g.unop)

/-- Helper to build a morphism in `PresheafOfModules p1RingPresheaf` from its 3 components. -/
private noncomputable def mkP1Hom {M N : PresheafOfModules.{0} p1RingPresheaf}
    (f0 : M.obj (op .u0) ⟶ N.obj (op .u0))
    (f1 : M.obj (op .u1) ⟶ N.obj (op .u1))
    (f01 : M.obj (op .u01) ⟶ N.obj (op .u01))
    (h0 : M.map p1Hom0 ≫ (ModuleCat.restrictScalars p1Chart0Hom).map f01 = f0 ≫ N.map p1Hom0)
    (h1 : M.map p1Hom1 ≫ (ModuleCat.restrictScalars p1Chart1Hom).map f01 = f1 ≫ N.map p1Hom1) :
    M ⟶ N where
  app := fun ⟨U⟩ => match U with
    | .u0 => f0
    | .u1 => f1
    | .u01 => f01
  naturality := fun {X Y} g => match X, Y with
    | ⟨.u0⟩, ⟨.u0⟩ => by
      have hg : g = 𝟙 _ := Subsingleton.elim _ _; subst hg
      rw [M.map_id, N.map_id]; exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    | ⟨.u1⟩, ⟨.u1⟩ => by
      have hg : g = 𝟙 _ := Subsingleton.elim _ _; subst hg
      rw [M.map_id, N.map_id]; exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    | ⟨.u01⟩, ⟨.u01⟩ => by
      have hg : g = 𝟙 _ := Subsingleton.elim _ _; subst hg
      rw [M.map_id, N.map_id]; exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    | ⟨.u0⟩, ⟨.u01⟩ => by
      have hg : g = p1Hom0 := Subsingleton.elim _ _; subst hg; exact h0
    | ⟨.u1⟩, ⟨.u01⟩ => by
      have hg : g = p1Hom1 := Subsingleton.elim _ _; subst hg; exact h1
    | ⟨.u0⟩, ⟨.u1⟩ => False.elim (leOfHom g.unop)
    | ⟨.u1⟩, ⟨.u0⟩ => False.elim (leOfHom g.unop)
    | ⟨.u01⟩, ⟨.u0⟩ => False.elim (leOfHom g.unop)
    | ⟨.u01⟩, ⟨.u1⟩ => False.elim (leOfHom g.unop)

private lemma isLocalizedModule_id_laurent (φ : PolyQ →+* LaurQ) (hX : IsUnit (φ Polynomial.X))
    (N : ModuleCat.{0} LaurQ) :
    let _ : Module PolyQ ((ModuleCat.restrictScalars φ).obj N) :=
      ((ModuleCat.restrictScalars φ).obj N).isModule
    IsLocalizedModule SX
      (𝟙 ((ModuleCat.restrictScalars φ).obj N) :
        (ModuleCat.restrictScalars φ).obj N ⟶ (ModuleCat.restrictScalars φ).obj N).hom :=
  { map_units := map_units_laurent φ hX N
    surj := fun y => ⟨⟨y, 1⟩, one_smul _ _⟩
    exists_of_eq := fun h => ⟨1, congrArg _ h⟩ }

private noncomputable def coindPolyMap {V W : ModuleCat.{0} ℚ} (f : V ⟶ W) :
    ModuleCat.of PolyQ (CoindPoly V) ⟶ ModuleCat.of PolyQ (CoindPoly W) :=
  ModuleCat.ofHom
    { toFun := fun a => ⟨f.hom.comp a.toFun⟩
      map_add' := fun _ _ => by
        apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q; exact f.hom.map_add _ _
      map_smul' := fun _ _ => rfl }

private noncomputable def coindLaurentMap {V W : ModuleCat.{0} ℚ} (f : V ⟶ W) :
    ModuleCat.of LaurQ (CoindLaurent V) ⟶ ModuleCat.of LaurQ (CoindLaurent W) :=
  ModuleCat.ofHom
    { toFun := fun a => ⟨f.hom.comp a.toFun⟩
      map_add' := fun _ _ => by
        apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro q; exact f.hom.map_add _ _
      map_smul' := fun _ _ => rfl }

private noncomputable def loc0Map {V W : ModuleCat.{0} ℚ} (f : V ⟶ W) :
    ModuleCat.of LaurQ (Loc0 V) ⟶ ModuleCat.of LaurQ (Loc0 W) :=
  let gPoly : LocalizedModule SX (CoindPoly V) →ₗ[PolyQ] LocalizedModule SX (CoindPoly W) :=
    LocalizedModule.map SX (coindPolyMap f).hom
  ModuleCat.ofHom
    { toFun := fun a => ⟨gPoly a.val⟩
      map_add' := fun a b => congrArg Loc0.mk (gPoly.map_add a.val b.val)
      map_smul' := fun r a => by
        exact laurentLinear_of_chart0
          { toFun := fun x : Loc0 V => (⟨gPoly x.val⟩ : Loc0 W)
            map_zero' := congrArg Loc0.mk gPoly.map_zero
            map_add' := fun x y => congrArg Loc0.mk (gPoly.map_add x.val y.val) }
          (fun p x => by
            rw [loc0_smul_chart0, loc0_smul_chart0]
            exact congrArg Loc0.mk (gPoly.map_smul p x.val)) r a }

private noncomputable def loc1Map {V W : ModuleCat.{0} ℚ} (f : V ⟶ W) :
    ModuleCat.of LaurQ (Loc1 V) ⟶ ModuleCat.of LaurQ (Loc1 W) :=
  let gPoly : LocalizedModule SX (CoindPoly V) →ₗ[PolyQ] LocalizedModule SX (CoindPoly W) :=
    LocalizedModule.map SX (coindPolyMap f).hom
  ModuleCat.ofHom
    { toFun := fun a => ⟨gPoly a.val⟩
      map_add' := fun a b => congrArg Loc1.mk (gPoly.map_add a.val b.val)
      map_smul' := fun r a => by
        exact laurentLinear_of_chart1
          { toFun := fun x : Loc1 V => (⟨gPoly x.val⟩ : Loc1 W)
            map_zero' := congrArg Loc1.mk gPoly.map_zero
            map_add' := fun x y => congrArg Loc1.mk (gPoly.map_add x.val y.val) }
          (fun p x => by
            rw [loc1_smul_chart1, loc1_smul_chart1]
            exact congrArg Loc1.mk (gPoly.map_smul p x.val)) r a }

private noncomputable def r0Loc0 (V : ModuleCat.{0} ℚ) :
    ModuleCat.of PolyQ (CoindPoly V) ⟶
      (ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (Loc0 V)) :=
  letI : Module PolyQ ((ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (Loc0 V))) :=
    ((ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (Loc0 V))).isModule
  ModuleCat.ofHom (X := ModuleCat.of PolyQ (CoindPoly V))
    (Y := (ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (Loc0 V)))
    { toFun := fun a => ⟨LocalizedModule.mk a 1⟩
      map_add' := fun a b => congrArg Loc0.mk ((LocalizedModule.mkLinearMap SX _).map_add a b)
      map_smul' := fun p a => by
        change (⟨LocalizedModule.mk (p • a) 1⟩ : Loc0 V) = p1Chart0Hom p • ⟨LocalizedModule.mk a 1⟩
        rw [loc0_smul_chart0]
        exact congrArg Loc0.mk ((LocalizedModule.mkLinearMap SX _).map_smul p a) }

private noncomputable def r1Loc1 (V : ModuleCat.{0} ℚ) :
    ModuleCat.of PolyQ (CoindPoly V) ⟶
      (ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (Loc1 V)) :=
  letI : Module PolyQ ((ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (Loc1 V))) :=
    ((ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (Loc1 V))).isModule
  ModuleCat.ofHom (X := ModuleCat.of PolyQ (CoindPoly V))
    (Y := (ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (Loc1 V)))
    { toFun := fun a => ⟨LocalizedModule.mk a 1⟩
      map_add' := fun a b => congrArg Loc1.mk ((LocalizedModule.mkLinearMap SX _).map_add a b)
      map_smul' := fun p a => by
        change (⟨LocalizedModule.mk (p • a) 1⟩ : Loc1 V) = p1Chart1Hom p • ⟨LocalizedModule.mk a 1⟩
        rw [loc1_smul_chart1]
        exact congrArg Loc1.mk ((LocalizedModule.mkLinearMap SX _).map_smul p a) }

private lemma isLocalizedModule_r0Loc0 (V : ModuleCat.{0} ℚ) :
    let _ : Module PolyQ
        ((ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (Loc0 V))) :=
      ((ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (Loc0 V))).isModule
    IsLocalizedModule SX (r0Loc0 V).hom :=
  { map_units := map_units_laurent p1Chart0Hom p1Chart0Hom_isUnit_X _
    surj := fun y => by
      let y' : Loc0 V := y
      obtain ⟨⟨a, s⟩, ha⟩ :=
        (localizedModuleIsLocalizedModule (S := SX) (M := CoindPoly V)).surj y'.val
      refine ⟨⟨a, s⟩, ?_⟩
      change p1Chart0Hom (s : PolyQ) • y' = (⟨LocalizedModule.mk a 1⟩ : Loc0 V)
      rw [loc0_smul_chart0]
      exact congrArg Loc0.mk ha
    exists_of_eq := fun {a b} h =>
      (localizedModuleIsLocalizedModule (S := SX) (M := CoindPoly V)).exists_of_eq
        (congrArg Loc0.val
          (show (⟨LocalizedModule.mk a 1⟩ : Loc0 V) = ⟨LocalizedModule.mk b 1⟩ from h)) }

private lemma isLocalizedModule_r1Loc1 (V : ModuleCat.{0} ℚ) :
    let _ : Module PolyQ
        ((ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (Loc1 V))) :=
      ((ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (Loc1 V))).isModule
    IsLocalizedModule SX (r1Loc1 V).hom :=
  { map_units := map_units_laurent p1Chart1Hom p1Chart1Hom_isUnit_X _
    surj := fun y => by
      let y' : Loc1 V := y
      obtain ⟨⟨a, s⟩, ha⟩ :=
        (localizedModuleIsLocalizedModule (S := SX) (M := CoindPoly V)).surj y'.val
      refine ⟨⟨a, s⟩, ?_⟩
      change p1Chart1Hom (s : PolyQ) • y' = (⟨LocalizedModule.mk a 1⟩ : Loc1 V)
      rw [loc1_smul_chart1]
      exact congrArg Loc1.mk ha
    exists_of_eq := fun {a b} h =>
      (localizedModuleIsLocalizedModule (S := SX) (M := CoindPoly V)).exists_of_eq
        (congrArg Loc1.val
          (show (⟨LocalizedModule.mk a 1⟩ : Loc1 V) = ⟨LocalizedModule.mk b 1⟩ from h)) }

/-- Right adjoint `J0 : ModuleCat Q ⥤ QCohP1` to `ev0`. -/
private noncomputable def J0 : ModuleCat.{0} ℚ ⥤ QCohP1 where
  obj V := ⟨mkP1Presheaf
      (ModuleCat.of PolyQ (CoindPoly V))
      ((ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (Loc0 V)))
      (ModuleCat.of LaurQ (Loc0 V))
      (r0Loc0 V) (𝟙 _),
    ⟨isLocalizedModule_r0Loc0 V,
     isLocalizedModule_id_laurent p1Chart1Hom p1Chart1Hom_isUnit_X _⟩⟩
  map f := ObjectProperty.homMk
    (mkP1Hom (coindPolyMap f)
      ((ModuleCat.restrictScalars p1Chart1Hom).map (loc0Map f))
      (loc0Map f)
      (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
        apply congrArg Loc0.mk; exact LocalizedModule.map_mk SX _ a 1)
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
  map_id V := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; cases a; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc0.mk
      erw [LocalizedModule.map_mk]
      cases m; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc0.mk
      erw [LocalizedModule.map_mk]
      cases m; rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; cases a; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc0.mk
      change LocalizedModule.map SX (coindPolyMap (f ≫ g)).hom (LocalizedModule.mk m s) =
        LocalizedModule.map SX (coindPolyMap g).hom
          (LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk m s))
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk]; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc0.mk
      change LocalizedModule.map SX (coindPolyMap (f ≫ g)).hom (LocalizedModule.mk m s) =
        LocalizedModule.map SX (coindPolyMap g).hom
          (LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk m s))
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk]; rfl

/-- Right adjoint `J1 : ModuleCat Q ⥤ QCohP1` to `ev1`. -/
private noncomputable def J1 : ModuleCat.{0} ℚ ⥤ QCohP1 where
  obj V := ⟨mkP1Presheaf
      ((ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (Loc1 V)))
      (ModuleCat.of PolyQ (CoindPoly V))
      (ModuleCat.of LaurQ (Loc1 V))
      (𝟙 _) (r1Loc1 V),
    ⟨isLocalizedModule_id_laurent p1Chart0Hom p1Chart0Hom_isUnit_X _,
     isLocalizedModule_r1Loc1 V⟩⟩
  map f := ObjectProperty.homMk
    (mkP1Hom
      ((ModuleCat.restrictScalars p1Chart0Hom).map (loc1Map f))
      (coindPolyMap f)
      (loc1Map f)
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
        apply congrArg Loc1.mk; exact LocalizedModule.map_mk SX _ a 1))
  map_id V := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc1.mk
      change LocalizedModule.map SX (coindPolyMap (𝟙 V)).hom (LocalizedModule.mk m s) =
        LocalizedModule.mk m s
      rw [LocalizedModule.map_mk]; cases m; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; cases a; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc1.mk
      change LocalizedModule.map SX (coindPolyMap (𝟙 V)).hom (LocalizedModule.mk m s) =
        LocalizedModule.mk m s
      rw [LocalizedModule.map_mk]; cases m; rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc1.mk
      change LocalizedModule.map SX (coindPolyMap (f ≫ g)).hom (LocalizedModule.mk m s) =
        LocalizedModule.map SX (coindPolyMap g).hom
          (LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk m s))
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk]; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; cases a; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc1.mk
      change LocalizedModule.map SX (coindPolyMap (f ≫ g)).hom (LocalizedModule.mk m s) =
        LocalizedModule.map SX (coindPolyMap g).hom
          (LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk m s))
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk]; rfl

/-- Right adjoint `J01 : ModuleCat Q ⥤ QCohP1` to `ev01`. -/
private noncomputable def J01 : ModuleCat.{0} ℚ ⥤ QCohP1 where
  obj V := ⟨mkP1Presheaf
      ((ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (CoindLaurent V)))
      ((ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (CoindLaurent V)))
      (ModuleCat.of LaurQ (CoindLaurent V))
      (𝟙 _) (𝟙 _),
    ⟨isLocalizedModule_id_laurent p1Chart0Hom p1Chart0Hom_isUnit_X _,
     isLocalizedModule_id_laurent p1Chart1Hom p1Chart1Hom_isUnit_X _⟩⟩
  map f := ObjectProperty.homMk
    (mkP1Hom
      ((ModuleCat.restrictScalars p1Chart0Hom).map (coindLaurentMap f))
      ((ModuleCat.restrictScalars p1Chart1Hom).map (coindLaurentMap f))
      (coindLaurentMap f)
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
  map_id V := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U <;> (apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; cases a; rfl)
  map_comp f g := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U <;> (apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; cases a; rfl)

private instance : J0.Additive where
  map_add {V W f g} := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc0.mk
      change LocalizedModule.map SX (coindPolyMap (f + g)).hom (LocalizedModule.mk m s) =
        LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk m s) +
        LocalizedModule.map SX (coindPolyMap g).hom (LocalizedModule.mk m s)
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
        LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, ← smul_add, mul_smul]
      rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc0.mk
      change LocalizedModule.map SX (coindPolyMap (f + g)).hom (LocalizedModule.mk m s) =
        LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk m s) +
        LocalizedModule.map SX (coindPolyMap g).hom (LocalizedModule.mk m s)
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
        LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, ← smul_add, mul_smul]
      rfl

private instance : J1.Additive where
  map_add {V W f g} := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc1.mk
      change LocalizedModule.map SX (coindPolyMap (f + g)).hom (LocalizedModule.mk m s) =
        LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk m s) +
        LocalizedModule.map SX (coindPolyMap g).hom (LocalizedModule.mk m s)
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
        LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, ← smul_add, mul_smul]
      rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      cases a with | mk x =>
      induction x using LocalizedModule.induction_on with | h m s =>
      apply congrArg Loc1.mk
      change LocalizedModule.map SX (coindPolyMap (f + g)).hom (LocalizedModule.mk m s) =
        LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk m s) +
        LocalizedModule.map SX (coindPolyMap g).hom (LocalizedModule.mk m s)
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
        LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, ← smul_add, mul_smul]
      rfl

private instance : J01.Additive where
  map_add {V W f g} := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U <;> (apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl)

private noncomputable def coind0FromEv0 (M : QCohP1) (V : ModuleCat.{0} ℚ)
    (α : ev0.obj M ⟶ V) :
    M.obj.obj (op .u0) ⟶ ModuleCat.of PolyQ (CoindPoly V) :=
  ModuleCat.ofHom (X := M.obj.obj (op .u0)) (Y := ModuleCat.of PolyQ (CoindPoly V))
    { toFun := fun m => ⟨{
        toFun := fun p => α (p • m)
        map_add' := fun p₁ p₂ => by rw [add_smul]; exact α.hom.map_add _ _
        map_smul' := fun r p => by
          rw [Polynomial.smul_eq_C_mul, mul_smul]
          exact α.hom.map_smul r (p • m) }⟩
      map_add' := fun m₁ m₂ => by
        apply congrArg CoindPoly.mk; apply LinearMap.ext; intro p
        change α (p • (m₁ + m₂)) = α (p • m₁) + α (p • m₂)
        rw [smul_add]; exact α.hom.map_add _ _
      map_smul' := fun p m => by
        let p' : PolyQ := p
        apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q
        change α (q • (p' • m)) = α ((p' * q) • m)
        rw [← mul_smul, mul_comm] }

private noncomputable def liftFromChart0 (M : QCohP1) (V : ModuleCat.{0} ℚ)
    (f0 : M.obj.obj (op .u0) ⟶ ModuleCat.of PolyQ (CoindPoly V)) :
    M.obj.obj (op .u01) ⟶ ModuleCat.of LaurQ (Loc0 V) :=
  letI : IsLocalizedModule SX (M.obj.map p1Hom0).hom := M.property.1
  let g01 := IsLocalizedModule.lift SX (M.obj.map p1Hom0).hom (f0 ≫ r0Loc0 V).hom
    (map_units_laurent p1Chart0Hom p1Chart0Hom_isUnit_X _)
  let g01Add : M.obj.obj (op .u01) →+ Loc0 V :=
    { toFun := fun x => g01.toFun x
      map_zero' := g01.map_zero
      map_add' := fun x y => g01.map_add x y }
  ModuleCat.ofHom (X := M.obj.obj (op .u01)) (Y := ModuleCat.of LaurQ (Loc0 V))
    { toFun := g01Add
      map_add' := g01Add.map_add
      map_smul' := laurentLinear_of_chart0 g01Add (fun p x => g01.map_smul p x) }

private lemma liftFromChart0_spec (M : QCohP1) (V : ModuleCat.{0} ℚ)
    (f0 : M.obj.obj (op .u0) ⟶ ModuleCat.of PolyQ (CoindPoly V)) :
    M.obj.map p1Hom0 ≫ (ModuleCat.restrictScalars p1Chart0Hom).map (liftFromChart0 M V f0) =
      f0 ≫ r0Loc0 V := by
  have : IsLocalizedModule SX (M.obj.map p1Hom0).hom := M.property.1
  apply ModuleCat.hom_ext
  exact IsLocalizedModule.lift_comp SX (M.obj.map p1Hom0).hom (f0 ≫ r0Loc0 V).hom
    (map_units_laurent p1Chart0Hom p1Chart0Hom_isUnit_X _)

private lemma chart0_hom_unique (M : QCohP1) (V : ModuleCat.{0} ℚ)
    (a b : M.obj.obj (op .u01) ⟶ ModuleCat.of LaurQ (Loc0 V))
    (hab : M.obj.map p1Hom0 ≫ (ModuleCat.restrictScalars p1Chart0Hom).map a =
      M.obj.map p1Hom0 ≫ (ModuleCat.restrictScalars p1Chart0Hom).map b) : a = b := by
  have : IsLocalizedModule SX (M.obj.map p1Hom0).hom := M.property.1
  have h1 := IsLocalizedModule.lift_unique SX (M.obj.map p1Hom0).hom
    (M.obj.map p1Hom0 ≫ (ModuleCat.restrictScalars p1Chart0Hom).map b).hom
    (map_units_laurent p1Chart0Hom p1Chart0Hom_isUnit_X _)
    ((ModuleCat.restrictScalars p1Chart0Hom).map a).hom
    (congrArg ModuleCat.Hom.hom hab)
  have h2 := IsLocalizedModule.lift_unique SX (M.obj.map p1Hom0).hom
    (M.obj.map p1Hom0 ≫ (ModuleCat.restrictScalars p1Chart0Hom).map b).hom
    (map_units_laurent p1Chart0Hom p1Chart0Hom_isUnit_X _)
    ((ModuleCat.restrictScalars p1Chart0Hom).map b).hom rfl
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  exact congrArg (fun u : ((ModuleCat.restrictScalars (p1RingPresheaf.map p1Hom0).hom).obj
      (M.obj.obj (op .u01))) →ₗ[PolyQ] _ => u.toFun x) (h1.symm.trans h2)

/-- Adjunction `ev0 ⊣ J0` via `Adjunction.mkOfHomEquiv`. -/
private noncomputable def adjEv0 : ev0 ⊣ J0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M V =>
        { toFun := fun α =>
            let f0 := coind0FromEv0 M V α
            let f01 := liftFromChart0 M V f0
            ObjectProperty.homMk
              (mkP1Hom f0 (M.obj.map p1Hom1 ≫ (ModuleCat.restrictScalars p1Chart1Hom).map f01) f01
                (liftFromChart0_spec M V f0)
                (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
          invFun := fun φ =>
            letI : Module ℚ (ev0.obj M) := (ev0.obj M).isModule
            ModuleCat.ofHom (X := ev0.obj M) (Y := V)
              { toFun := fun m => (φ.hom.app (op .u0) m : CoindPoly V).toFun 1
                map_add' := fun m₁ m₂ => by
                  let x₁ : M.obj.obj (op .u0) := m₁
                  let x₂ : M.obj.obj (op .u0) := m₂
                  change (φ.hom.app (op .u0) (x₁ + x₂) : CoindPoly V).toFun 1 = _
                  erw [(φ.hom.app (op .u0)).hom.map_add]; rfl
                map_smul' := fun r m => by
                  let x : M.obj.obj (op .u0) := m
                  change (φ.hom.app (op .u0) ((Polynomial.C r : PolyQ) • x) : CoindPoly V).toFun 1 =
                    r • _
                  erw [(φ.hom.app (op .u0)).hom.map_smul]
                  let y : CoindPoly V := φ.hom.app (op .u0) x
                  change y.toFun (Polynomial.C r * 1) = r • y.toFun 1
                  rw [← Polynomial.smul_eq_C_mul, y.toFun.map_smul] }
          left_inv := fun α => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
            let x : M.obj.obj (op .u0) := m
            change α ((1 : PolyQ) • x) = α x
            rw [one_smul]
          right_inv := fun φ => by
            let α : ev0.obj M ⟶ V :=
              letI : Module ℚ (ev0.obj M) := (ev0.obj M).isModule
              ModuleCat.ofHom (X := ev0.obj M) (Y := V)
                { toFun := fun m => (φ.hom.app (op .u0) m : CoindPoly V).toFun 1
                  map_add' := fun m₁ m₂ => by
                    let x₁ : M.obj.obj (op .u0) := m₁
                    let x₂ : M.obj.obj (op .u0) := m₂
                    change (φ.hom.app (op .u0) (x₁ + x₂) : CoindPoly V).toFun 1 = _
                    erw [(φ.hom.app (op .u0)).hom.map_add]; rfl
                  map_smul' := fun r m => by
                    let x : M.obj.obj (op .u0) := m
                    change (φ.hom.app (op .u0) ((Polynomial.C r : PolyQ) • x) :
                      CoindPoly V).toFun 1 = r • _
                    erw [(φ.hom.app (op .u0)).hom.map_smul]
                    let y : CoindPoly V := φ.hom.app (op .u0) x
                    change y.toFun (Polynomial.C r * 1) = r • y.toFun 1
                    rw [← Polynomial.smul_eq_C_mul, y.toFun.map_smul] }
            have hu0 : coind0FromEv0 M V α = φ.hom.app (op .u0) := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
              cases hm : (φ.hom.app (op .u0) m : CoindPoly V) with | mk l =>
              apply congrArg CoindPoly.mk; apply LinearMap.ext; intro p
              change (φ.hom.app (op .u0) (p • m) : CoindPoly V).toFun 1 = l p
              erw [(φ.hom.app (op .u0)).hom.map_smul, hm]
              change l (p * 1) = l p; rw [mul_one]
            have hu01 : liftFromChart0 M V (coind0FromEv0 M V α) = φ.hom.app (op .u01) :=
              chart0_hom_unique M V _ _ (by
                rw [liftFromChart0_spec, hu0]
                exact (φ.hom.naturality p1Hom0).symm)
            apply ObjectProperty.hom_ext; ext1 ⟨U⟩
            cases U
            · exact hu0
            · change M.obj.map p1Hom1 ≫
                  (ModuleCat.restrictScalars p1Chart1Hom).map
                    (liftFromChart0 M V (coind0FromEv0 M V α)) =
                φ.hom.app (op .u1)
              rw [hu01]
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
              exact PresheafOfModules.naturality_apply φ.hom p1Hom1 m
            · exact hu01 }
      homEquiv_naturality_left_symm := fun f g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; rfl
      homEquiv_naturality_right := fun {M V W} f g => by
        have h0 : coind0FromEv0 M W (f ≫ g) = coind0FromEv0 M V f ≫ coindPolyMap g := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
          apply congrArg CoindPoly.mk; apply LinearMap.ext; intro p; rfl
        have h01 : liftFromChart0 M W (coind0FromEv0 M W (f ≫ g)) =
            liftFromChart0 M V (coind0FromEv0 M V f) ≫ loc0Map g :=
          chart0_hom_unique M W _ _ (by
            have hsW := liftFromChart0_spec M W (coind0FromEv0 M W (f ≫ g))
            have hsV := liftFromChart0_spec M V (coind0FromEv0 M V f)
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
            have hL := congrArg (fun u : M.obj.obj (op .u0) ⟶ _ => u.hom m) hsW
            have hR := congrArg (fun u : M.obj.obj (op .u0) ⟶ _ => (loc0Map g).hom (u.hom m)) hsV
            refine hL.trans (Eq.trans ?_ hR.symm)
            apply congrArg Loc0.mk
            change LocalizedModule.mk ((coindPolyMap g).hom ((coind0FromEv0 M V f).hom m)) 1 =
              LocalizedModule.map SX (coindPolyMap g).hom
                (LocalizedModule.mk ((coind0FromEv0 M V f).hom m) 1)
            exact (LocalizedModule.map_mk SX (coindPolyMap g).hom _ 1).symm)
        apply ObjectProperty.hom_ext; ext1 ⟨U⟩
        cases U
        · exact h0
        · apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
          exact congrArg (fun u : M.obj.obj (op .u01) ⟶ _ => u.hom (M.obj.map p1Hom1 m)) h01
        · exact h01 }

private noncomputable def coind1FromEv1 (M : QCohP1) (V : ModuleCat.{0} ℚ)
    (α : ev1.obj M ⟶ V) :
    M.obj.obj (op .u1) ⟶ ModuleCat.of PolyQ (CoindPoly V) :=
  ModuleCat.ofHom (X := M.obj.obj (op .u1)) (Y := ModuleCat.of PolyQ (CoindPoly V))
    { toFun := fun m => ⟨{
        toFun := fun p => α (p • m)
        map_add' := fun p₁ p₂ => by rw [add_smul]; exact α.hom.map_add _ _
        map_smul' := fun r p => by
          rw [Polynomial.smul_eq_C_mul, mul_smul]
          exact α.hom.map_smul r (p • m) }⟩
      map_add' := fun m₁ m₂ => by
        apply congrArg CoindPoly.mk; apply LinearMap.ext; intro p
        change α (p • (m₁ + m₂)) = α (p • m₁) + α (p • m₂)
        rw [smul_add]; exact α.hom.map_add _ _
      map_smul' := fun p m => by
        let p' : PolyQ := p
        apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q
        change α (q • (p' • m)) = α ((p' * q) • m)
        rw [← mul_smul, mul_comm] }

private noncomputable def liftFromChart1 (M : QCohP1) (V : ModuleCat.{0} ℚ)
    (f1 : M.obj.obj (op .u1) ⟶ ModuleCat.of PolyQ (CoindPoly V)) :
    M.obj.obj (op .u01) ⟶ ModuleCat.of LaurQ (Loc1 V) :=
  letI : IsLocalizedModule SX (M.obj.map p1Hom1).hom := M.property.2
  let g01 := IsLocalizedModule.lift SX (M.obj.map p1Hom1).hom (f1 ≫ r1Loc1 V).hom
    (map_units_laurent p1Chart1Hom p1Chart1Hom_isUnit_X _)
  let g01Add : M.obj.obj (op .u01) →+ Loc1 V :=
    { toFun := fun x => g01.toFun x
      map_zero' := g01.map_zero
      map_add' := fun x y => g01.map_add x y }
  ModuleCat.ofHom (X := M.obj.obj (op .u01)) (Y := ModuleCat.of LaurQ (Loc1 V))
    { toFun := g01Add
      map_add' := g01Add.map_add
      map_smul' := laurentLinear_of_chart1 g01Add (fun p x => g01.map_smul p x) }

private lemma liftFromChart1_spec (M : QCohP1) (V : ModuleCat.{0} ℚ)
    (f1 : M.obj.obj (op .u1) ⟶ ModuleCat.of PolyQ (CoindPoly V)) :
    M.obj.map p1Hom1 ≫ (ModuleCat.restrictScalars p1Chart1Hom).map (liftFromChart1 M V f1) =
      f1 ≫ r1Loc1 V := by
  have : IsLocalizedModule SX (M.obj.map p1Hom1).hom := M.property.2
  apply ModuleCat.hom_ext
  exact IsLocalizedModule.lift_comp SX (M.obj.map p1Hom1).hom (f1 ≫ r1Loc1 V).hom
    (map_units_laurent p1Chart1Hom p1Chart1Hom_isUnit_X _)

private lemma chart1_hom_unique (M : QCohP1) (V : ModuleCat.{0} ℚ)
    (a b : M.obj.obj (op .u01) ⟶ ModuleCat.of LaurQ (Loc1 V))
    (hab : M.obj.map p1Hom1 ≫ (ModuleCat.restrictScalars p1Chart1Hom).map a =
      M.obj.map p1Hom1 ≫ (ModuleCat.restrictScalars p1Chart1Hom).map b) : a = b := by
  have : IsLocalizedModule SX (M.obj.map p1Hom1).hom := M.property.2
  have h1 := IsLocalizedModule.lift_unique SX (M.obj.map p1Hom1).hom
    (M.obj.map p1Hom1 ≫ (ModuleCat.restrictScalars p1Chart1Hom).map b).hom
    (map_units_laurent p1Chart1Hom p1Chart1Hom_isUnit_X _)
    ((ModuleCat.restrictScalars p1Chart1Hom).map a).hom
    (congrArg ModuleCat.Hom.hom hab)
  have h2 := IsLocalizedModule.lift_unique SX (M.obj.map p1Hom1).hom
    (M.obj.map p1Hom1 ≫ (ModuleCat.restrictScalars p1Chart1Hom).map b).hom
    (map_units_laurent p1Chart1Hom p1Chart1Hom_isUnit_X _)
    ((ModuleCat.restrictScalars p1Chart1Hom).map b).hom rfl
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  exact congrArg (fun u : ((ModuleCat.restrictScalars (p1RingPresheaf.map p1Hom1).hom).obj
      (M.obj.obj (op .u01))) →ₗ[PolyQ] _ => u.toFun x) (h1.symm.trans h2)

/-- Adjunction `ev1 ⊣ J1` via `Adjunction.mkOfHomEquiv`. -/
private noncomputable def adjEv1 : ev1 ⊣ J1 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M V =>
        { toFun := fun α =>
            let f1 := coind1FromEv1 M V α
            let f01 := liftFromChart1 M V f1
            ObjectProperty.homMk
              (mkP1Hom (M.obj.map p1Hom0 ≫ (ModuleCat.restrictScalars p1Chart0Hom).map f01) f1 f01
                (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
                (liftFromChart1_spec M V f1))
          invFun := fun φ =>
            letI : Module ℚ (ev1.obj M) := (ev1.obj M).isModule
            ModuleCat.ofHom (X := ev1.obj M) (Y := V)
              { toFun := fun m => (φ.hom.app (op .u1) m : CoindPoly V).toFun 1
                map_add' := fun m₁ m₂ => by
                  let x₁ : M.obj.obj (op .u1) := m₁
                  let x₂ : M.obj.obj (op .u1) := m₂
                  change (φ.hom.app (op .u1) (x₁ + x₂) : CoindPoly V).toFun 1 = _
                  erw [(φ.hom.app (op .u1)).hom.map_add]; rfl
                map_smul' := fun r m => by
                  let x : M.obj.obj (op .u1) := m
                  change (φ.hom.app (op .u1) ((Polynomial.C r : PolyQ) • x) : CoindPoly V).toFun 1 =
                    r • _
                  erw [(φ.hom.app (op .u1)).hom.map_smul]
                  let y : CoindPoly V := φ.hom.app (op .u1) x
                  change y.toFun (Polynomial.C r * 1) = r • y.toFun 1
                  rw [← Polynomial.smul_eq_C_mul, y.toFun.map_smul] }
          left_inv := fun α => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
            let x : M.obj.obj (op .u1) := m
            change α ((1 : PolyQ) • x) = α x
            rw [one_smul]
          right_inv := fun φ => by
            let α : ev1.obj M ⟶ V :=
              letI : Module ℚ (ev1.obj M) := (ev1.obj M).isModule
              ModuleCat.ofHom (X := ev1.obj M) (Y := V)
                { toFun := fun m => (φ.hom.app (op .u1) m : CoindPoly V).toFun 1
                  map_add' := fun m₁ m₂ => by
                    let x₁ : M.obj.obj (op .u1) := m₁
                    let x₂ : M.obj.obj (op .u1) := m₂
                    change (φ.hom.app (op .u1) (x₁ + x₂) : CoindPoly V).toFun 1 = _
                    erw [(φ.hom.app (op .u1)).hom.map_add]; rfl
                  map_smul' := fun r m => by
                    let x : M.obj.obj (op .u1) := m
                    change (φ.hom.app (op .u1) ((Polynomial.C r : PolyQ) • x) :
                      CoindPoly V).toFun 1 = r • _
                    erw [(φ.hom.app (op .u1)).hom.map_smul]
                    let y : CoindPoly V := φ.hom.app (op .u1) x
                    change y.toFun (Polynomial.C r * 1) = r • y.toFun 1
                    rw [← Polynomial.smul_eq_C_mul, y.toFun.map_smul] }
            have hu1 : coind1FromEv1 M V α = φ.hom.app (op .u1) := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
              cases hm : (φ.hom.app (op .u1) m : CoindPoly V) with | mk l =>
              apply congrArg CoindPoly.mk; apply LinearMap.ext; intro p
              change (φ.hom.app (op .u1) (p • m) : CoindPoly V).toFun 1 = l p
              erw [(φ.hom.app (op .u1)).hom.map_smul, hm]
              change l (p * 1) = l p; rw [mul_one]
            have hu01 : liftFromChart1 M V (coind1FromEv1 M V α) = φ.hom.app (op .u01) :=
              chart1_hom_unique M V _ _ (by
                rw [liftFromChart1_spec, hu1]
                exact (φ.hom.naturality p1Hom1).symm)
            apply ObjectProperty.hom_ext; ext1 ⟨U⟩
            cases U
            · change M.obj.map p1Hom0 ≫
                  (ModuleCat.restrictScalars p1Chart0Hom).map
                    (liftFromChart1 M V (coind1FromEv1 M V α)) =
                φ.hom.app (op .u0)
              rw [hu01]
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
              exact PresheafOfModules.naturality_apply φ.hom p1Hom0 m
            · exact hu1
            · exact hu01 }
      homEquiv_naturality_left_symm := fun f g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; rfl
      homEquiv_naturality_right := fun {M V W} f g => by
        have h1 : coind1FromEv1 M W (f ≫ g) = coind1FromEv1 M V f ≫ coindPolyMap g := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
          apply congrArg CoindPoly.mk; apply LinearMap.ext; intro p; rfl
        have h01 : liftFromChart1 M W (coind1FromEv1 M W (f ≫ g)) =
            liftFromChart1 M V (coind1FromEv1 M V f) ≫ loc1Map g :=
          chart1_hom_unique M W _ _ (by
            have hsW := liftFromChart1_spec M W (coind1FromEv1 M W (f ≫ g))
            have hsV := liftFromChart1_spec M V (coind1FromEv1 M V f)
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
            have hL := congrArg (fun u : M.obj.obj (op .u1) ⟶ _ => u.hom m) hsW
            have hR := congrArg (fun u : M.obj.obj (op .u1) ⟶ _ => (loc1Map g).hom (u.hom m)) hsV
            refine hL.trans (Eq.trans ?_ hR.symm)
            apply congrArg Loc1.mk
            change LocalizedModule.mk ((coindPolyMap g).hom ((coind1FromEv1 M V f).hom m)) 1 =
              LocalizedModule.map SX (coindPolyMap g).hom
                (LocalizedModule.mk ((coind1FromEv1 M V f).hom m) 1)
            exact (LocalizedModule.map_mk SX (coindPolyMap g).hom _ 1).symm)
        apply ObjectProperty.hom_ext; ext1 ⟨U⟩
        cases U
        · apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
          exact congrArg (fun u : M.obj.obj (op .u01) ⟶ _ => u.hom (M.obj.map p1Hom0 m)) h01
        · exact h1
        · exact h01 }

/-- Adjunction `ev01 ⊣ J01` via `Adjunction.mkOfHomEquiv`. -/
private noncomputable def adjEv01 : ev01 ⊣ J01 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M V =>
        { toFun := fun α =>
            let f01 : M.obj.obj (op .u01) ⟶ ModuleCat.of LaurQ (CoindLaurent V) :=
              ModuleCat.ofHom (X := M.obj.obj (op .u01)) (Y := ModuleCat.of LaurQ (CoindLaurent V))
                { toFun := fun m => ⟨{
                    toFun := fun f => α (f • m)
                    map_add' := fun f₁ f₂ => by rw [add_smul]; exact α.hom.map_add _ _
                    map_smul' := fun r f => by
                      rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, mul_smul]
                      exact α.hom.map_smul r (f • m) }⟩
                  map_add' := fun m₁ m₂ => by
                    apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro f
                    change α (f • (m₁ + m₂)) = α (f • m₁) + α (f • m₂)
                    rw [smul_add]; exact α.hom.map_add _ _
                  map_smul' := fun f m => by
                    let f' : LaurQ := f
                    apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro g
                    change α (g • (f' • m)) = α ((f' * g) • m)
                    rw [← mul_smul, mul_comm] }
            ObjectProperty.homMk
              (mkP1Hom
                (M.obj.map p1Hom0 ≫ (ModuleCat.restrictScalars p1Chart0Hom).map f01)
                (M.obj.map p1Hom1 ≫ (ModuleCat.restrictScalars p1Chart1Hom).map f01)
                f01
                (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
                (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
          invFun := fun φ =>
            letI : Module ℚ (ev01.obj M) := (ev01.obj M).isModule
            ModuleCat.ofHom (X := ev01.obj M) (Y := V)
              { toFun := fun m => (φ.hom.app (op .u01) m).toFun 1
                map_add' := fun m₁ m₂ => by
                  let x₁ : M.obj.obj (op .u01) := m₁
                  let x₂ : M.obj.obj (op .u01) := m₂
                  change (φ.hom.app (op .u01) (x₁ + x₂)).toFun 1 = _
                  erw [(φ.hom.app (op .u01)).hom.map_add]; rfl
                map_smul' := fun r m => by
                  let x : M.obj.obj (op .u01) := m
                  change (φ.hom.app (op .u01) ((LaurentPolynomial.C r : LaurQ) • x)).toFun 1 = r • _
                  erw [(φ.hom.app (op .u01)).hom.map_smul]
                  let y : CoindLaurent V := φ.hom.app (op .u01) x
                  change y.toFun (LaurentPolynomial.C r * 1) = r • y.toFun 1
                  rw [LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, y.toFun.map_smul] }
          left_inv := fun α => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
            let x : M.obj.obj (op .u01) := m
            change α ((1 : LaurQ) • x) = α x; rw [one_smul]
          right_inv := fun φ => by
            let f01' : M.obj.obj (op .u01) ⟶ ModuleCat.of LaurQ (CoindLaurent V) :=
              ModuleCat.ofHom (X := M.obj.obj (op .u01)) (Y := ModuleCat.of LaurQ (CoindLaurent V))
                { toFun := fun m => ⟨{
                    toFun := fun f => (φ.hom.app (op .u01) (f • m)).toFun 1
                    map_add' := fun f₁ f₂ => by
                      rw [add_smul]; erw [(φ.hom.app (op .u01)).hom.map_add]; rfl
                    map_smul' := fun r f => by
                      rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, mul_smul]
                      erw [(φ.hom.app (op .u01)).hom.map_smul]
                      let y : CoindLaurent V := φ.hom.app (op .u01) (f • m)
                      change y.toFun (LaurentPolynomial.C r * 1) = r • y.toFun 1
                      rw [LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def,
                        y.toFun.map_smul] }⟩
                  map_add' := fun m₁ m₂ => by
                    apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro f
                    change (φ.hom.app (op .u01) (f • (m₁ + m₂))).toFun 1 = _
                    rw [smul_add]; erw [(φ.hom.app (op .u01)).hom.map_add]; rfl
                  map_smul' := fun f m => by
                    let f' : LaurQ := f
                    apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro g
                    change (φ.hom.app (op .u01) (g • (f' • m))).toFun 1 = _
                    rw [← mul_smul, mul_comm]; rfl }
            have hu01 : φ.hom.app (op .u01) = f01' := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
              cases hm : (φ.hom.app (op .u01) m : CoindLaurent V) with | mk l =>
              apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro f
              change l f = (φ.hom.app (op .u01) (f • m)).toFun 1
              erw [(φ.hom.app (op .u01)).hom.map_smul, hm]
              change l f = l (f * 1); rw [mul_one]
            apply ObjectProperty.hom_ext; ext1 ⟨U⟩
            cases U
            · change M.obj.map p1Hom0 ≫ (ModuleCat.restrictScalars p1Chart0Hom).map f01' =
                φ.hom.app (op .u0)
              rw [← hu01]
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
              exact PresheafOfModules.naturality_apply φ.hom p1Hom0 m
            · change M.obj.map p1Hom1 ≫ (ModuleCat.restrictScalars p1Chart1Hom).map f01' =
                φ.hom.app (op .u1)
              rw [← hu01]
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
              exact PresheafOfModules.naturality_apply φ.hom p1Hom1 m
            · exact hu01.symm }
      homEquiv_naturality_left_symm := fun f g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; rfl
      homEquiv_naturality_right := fun {M V W} f g => by
        apply ObjectProperty.hom_ext; ext1 ⟨U⟩
        cases U
        · apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
          apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro h; rfl
        · apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
          apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro h; rfl
        · apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
          apply congrArg CoindLaurent.mk; apply LinearMap.ext; intro h; rfl }

/-! ### Step B3: Natural mates `ρ0 : J01 ⟶ J0` and `ρ1 : J01 ⟶ J1`, and `GFun` -/

private noncomputable def p1Chart0Lin : PolyQ →ₗ[ℚ] LaurQ where
  toFun := p1Chart0Hom
  map_add' := p1Chart0Hom.map_add
  map_smul' r p := by
    rw [Polynomial.smul_eq_C_mul, map_mul, p1Chart0Hom, Polynomial.toLaurent_C,
      RingHom.id_apply, Algebra.smul_def]; rfl

private noncomputable def p1Chart1Lin : PolyQ →ₗ[ℚ] LaurQ where
  toFun := p1Chart1Hom
  map_add' := p1Chart1Hom.map_add
  map_smul' r p := by
    rw [Polynomial.smul_eq_C_mul, map_mul, p1Chart1Hom_C, RingHom.id_apply, Algebra.smul_def]; rfl

private noncomputable def rho0App0 (V : ModuleCat.{0} ℚ) :
    (ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (CoindLaurent V)) ⟶
      ModuleCat.of PolyQ (CoindPoly V) :=
  letI : Module PolyQ
      ((ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (CoindLaurent V))) :=
    ((ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (CoindLaurent V))).isModule
  ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars p1Chart0Hom).obj (ModuleCat.of LaurQ (CoindLaurent V)))
    (Y := ModuleCat.of PolyQ (CoindPoly V))
    { toFun := fun a => ⟨a.toFun.comp p1Chart0Lin⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun p a => by
        apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q
        change a.toFun (p1Chart0Hom p * p1Chart0Hom q) = a.toFun (p1Chart0Hom (p * q))
        rw [p1Chart0Hom.map_mul] }

private noncomputable def rho0App01 (V : ModuleCat.{0} ℚ) :
    ModuleCat.of LaurQ (CoindLaurent V) ⟶ ModuleCat.of LaurQ (Loc0 V) :=
  ModuleCat.ofHom
    { toFun := fun a => (r0Loc0 V) (rho0App0 V a)
      map_add' := fun a b => by
        erw [(rho0App0 V).hom.map_add, (r0Loc0 V).hom.map_add]; rfl
      map_smul' := laurentLinear_of_chart0
        { toFun := fun a => (r0Loc0 V) (rho0App0 V a)
          map_zero' := by erw [(rho0App0 V).hom.map_zero, (r0Loc0 V).hom.map_zero]
          map_add' := fun a b => by erw [(rho0App0 V).hom.map_add, (r0Loc0 V).hom.map_add] }
        (fun p a => by
          let a' : (ModuleCat.restrictScalars p1Chart0Hom).obj
              (ModuleCat.of LaurQ (CoindLaurent V)) := a
          change (r0Loc0 V) (rho0App0 V (p1Chart0Hom p • a')) =
            p1Chart0Hom p • (r0Loc0 V) (rho0App0 V a')
          erw [(rho0App0 V).hom.map_smul p a', (r0Loc0 V).hom.map_smul p _]; rfl) }

private noncomputable def rho0 : J01 ⟶ J0 where
  app V := ObjectProperty.homMk
    (mkP1Hom (rho0App0 V) ((ModuleCat.restrictScalars p1Chart1Hom).map (rho0App01 V)) (rho0App01 V)
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
  naturality V W f := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      apply congrArg Loc0.mk
      change LocalizedModule.mk (coindPolyMap f (rho0App0 V a)) 1 =
        LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk (rho0App0 V a) 1)
      rw [LocalizedModule.map_mk]
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      apply congrArg Loc0.mk
      change LocalizedModule.mk (coindPolyMap f (rho0App0 V a)) 1 =
        LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk (rho0App0 V a) 1)
      rw [LocalizedModule.map_mk]

private noncomputable def rho1App1 (V : ModuleCat.{0} ℚ) :
    (ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (CoindLaurent V)) ⟶
      ModuleCat.of PolyQ (CoindPoly V) :=
  letI : Module PolyQ
      ((ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (CoindLaurent V))) :=
    ((ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (CoindLaurent V))).isModule
  ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars p1Chart1Hom).obj (ModuleCat.of LaurQ (CoindLaurent V)))
    (Y := ModuleCat.of PolyQ (CoindPoly V))
    { toFun := fun a => ⟨a.toFun.comp p1Chart1Lin⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun p a => by
        apply congrArg CoindPoly.mk; apply LinearMap.ext; intro q
        change a.toFun (p1Chart1Hom p * p1Chart1Hom q) = a.toFun (p1Chart1Hom (p * q))
        rw [p1Chart1Hom.map_mul] }

private noncomputable def rho1App01 (V : ModuleCat.{0} ℚ) :
    ModuleCat.of LaurQ (CoindLaurent V) ⟶ ModuleCat.of LaurQ (Loc1 V) :=
  ModuleCat.ofHom
    { toFun := fun a => (r1Loc1 V) (rho1App1 V a)
      map_add' := fun a b => by
        erw [(rho1App1 V).hom.map_add, (r1Loc1 V).hom.map_add]; rfl
      map_smul' := laurentLinear_of_chart1
        { toFun := fun a => (r1Loc1 V) (rho1App1 V a)
          map_zero' := by erw [(rho1App1 V).hom.map_zero, (r1Loc1 V).hom.map_zero]
          map_add' := fun a b => by erw [(rho1App1 V).hom.map_add, (r1Loc1 V).hom.map_add] }
        (fun p a => by
          let a' : (ModuleCat.restrictScalars p1Chart1Hom).obj
              (ModuleCat.of LaurQ (CoindLaurent V)) := a
          change (r1Loc1 V) (rho1App1 V (p1Chart1Hom p • a')) =
            p1Chart1Hom p • (r1Loc1 V) (rho1App1 V a')
          erw [(rho1App1 V).hom.map_smul p a', (r1Loc1 V).hom.map_smul p _]; rfl) }

private noncomputable def rho1 : J01 ⟶ J1 where
  app V := ObjectProperty.homMk
    (mkP1Hom ((ModuleCat.restrictScalars p1Chart0Hom).map (rho1App01 V)) (rho1App1 V) (rho1App01 V)
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
  naturality V W f := by
    apply ObjectProperty.hom_ext; ext1 ⟨U⟩
    cases U
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      apply congrArg Loc1.mk
      change LocalizedModule.mk (coindPolyMap f (rho1App1 V a)) 1 =
        LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk (rho1App1 V a) 1)
      rw [LocalizedModule.map_mk]
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      apply congrArg Loc1.mk
      change LocalizedModule.mk (coindPolyMap f (rho1App1 V a)) 1 =
        LocalizedModule.map SX (coindPolyMap f).hom (LocalizedModule.mk (rho1App1 V a) 1)
      rw [LocalizedModule.map_mk]

private lemma adjEv0_symm_comp_rho0 (M : QCohP1) (V : ModuleCat.{0} ℚ) (g : M ⟶ J01.obj V) :
    (adjEv0.homEquiv M V).symm (g ≫ rho0.app V) =
      cechRes0.app M ≫ (adjEv01.homEquiv M V).symm g := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
  dsimp only [adjEv0, adjEv01, Adjunction.mkOfHomEquiv_homEquiv]
  change (g.hom.app (op .u0) m).toFun (p1Chart0Hom 1) =
    (g.hom.app (op .u01) (M.obj.map p1Hom0 m)).toFun 1
  rw [map_one]
  have hn := PresheafOfModules.naturality_apply g.hom p1Hom0 m
  exact congrArg (fun a : CoindLaurent V => a.toFun 1) hn.symm

private lemma adjEv1_symm_comp_rho1 (M : QCohP1) (V : ModuleCat.{0} ℚ) (g : M ⟶ J01.obj V) :
    (adjEv1.homEquiv M V).symm (g ≫ rho1.app V) =
      cechRes1.app M ≫ (adjEv01.homEquiv M V).symm g := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
  dsimp only [adjEv1, adjEv01, Adjunction.mkOfHomEquiv_homEquiv]
  change (g.hom.app (op .u1) m).toFun (p1Chart1Hom 1) =
    (g.hom.app (op .u01) (M.obj.map p1Hom1 m)).toFun 1
  rw [map_one]
  have hn := PresheafOfModules.naturality_apply g.hom p1Hom1 m
  exact congrArg (fun a : CoindLaurent V => a.toFun 1) hn.symm

/-- Pair functor `J012(V) = J0(V) × J1(V)`. -/
private noncomputable def J012 : ModuleCat.{0} ℚ ⥤ QCohP1 where
  obj V := prod2QCoh (J0.obj V) (J1.obj V)
  map f := prod2Map (J0.map f) (J1.map f)
  map_id V := by
    apply ObjectProperty.hom_ext; ext1 U
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact Prod.ext
      (congrArg (fun u : J0.obj V ⟶ _ => u.hom.app U p.1) (J0.map_id V))
      (congrArg (fun u : J1.obj V ⟶ _ => u.hom.app U p.2) (J1.map_id V))
  map_comp f g := by
    apply ObjectProperty.hom_ext; ext1 U
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact Prod.ext
      (congrArg (fun u : J0.obj _ ⟶ _ => u.hom.app U p.1) (J0.map_comp f g))
      (congrArg (fun u : J1.obj _ ⟶ _ => u.hom.app U p.2) (J1.map_comp f g))

private instance : J012.Additive where
  map_add {V W f g} := by
    apply ObjectProperty.hom_ext; ext1 U
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact Prod.ext
      (congrArg (fun u : J0.obj V ⟶ _ => u.hom.app U p.1) (J0.map_add (f := f) (g := g)))
      (congrArg (fun u : J1.obj V ⟶ _ => u.hom.app U p.2) (J1.map_add (f := f) (g := g)))

/-- Mate of `cechNatTrans`: `(ρ0, -ρ1) : J01 ⟶ J012`. -/
private noncomputable def rhoPair : J01 ⟶ J012 where
  app V := prod2Lift (rho0.app V) (-(rho1.app V))
  naturality V W f := by
    apply ObjectProperty.hom_ext; ext1 U
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
    refine Prod.ext ?_ ?_
    · exact congrArg (fun u : J01.obj V ⟶ _ => u.hom.app U a) (rho0.naturality f)
    · have h1 := congrArg (fun u : J01.obj V ⟶ _ => u.hom.app U a) (rho1.naturality f)
      change -((J01.map f ≫ rho1.app W).hom.app U a) =
        (J1.map f).hom.app U (-((rho1.app V).hom.app U a))
      rw [h1, ((J1.map f).hom.app U).hom.map_neg]; rfl

private noncomputable def adjEv01Pair : ev01Pair ⊣ J012 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M V =>
        { toFun := fun α =>
            letI : Module ℚ (ev0.obj M) := (ev0.obj M).isModule
            letI : Module ℚ (ev1.obj M) := (ev1.obj M).isModule
            let α0 : ev0.obj M ⟶ V :=
              ModuleCat.ofHom (X := ev0.obj M) (Y := V)
                (α.hom.comp (LinearMap.inl ℚ (ev0.obj M) (ev1.obj M)))
            let α1 : ev1.obj M ⟶ V :=
              ModuleCat.ofHom (X := ev1.obj M) (Y := V)
                (α.hom.comp (LinearMap.inr ℚ (ev0.obj M) (ev1.obj M)))
            prod2Lift (adjEv0.homEquiv M V α0) (adjEv1.homEquiv M V α1)
          invFun := fun φ =>
            letI : Module ℚ (ev0.obj M) := (ev0.obj M).isModule
            letI : Module ℚ (ev1.obj M) := (ev1.obj M).isModule
            ModuleCat.ofHom (X := ev01Pair.obj M) (Y := V)
              (((adjEv0.homEquiv M V).symm (φ ≫ prod2Fst _ _)).hom.coprod
                ((adjEv1.homEquiv M V).symm (φ ≫ prod2Snd _ _)).hom)
          left_inv := fun α => by
            let _ : Module ℚ (ev0.obj M) := (ev0.obj M).isModule
            let _ : Module ℚ (ev1.obj M) := (ev1.obj M).isModule
            let α0 : ev0.obj M ⟶ V :=
              ModuleCat.ofHom (X := ev0.obj M) (Y := V)
                (α.hom.comp (LinearMap.inl ℚ (ev0.obj M) (ev1.obj M)))
            let α1 : ev1.obj M ⟶ V :=
              ModuleCat.ofHom (X := ev1.obj M) (Y := V)
                (α.hom.comp (LinearMap.inr ℚ (ev0.obj M) (ev1.obj M)))
            have h0 : (adjEv0.homEquiv M V).symm (adjEv0.homEquiv M V α0) = α0 :=
              (adjEv0.homEquiv M V).left_inv α0
            have h1 : (adjEv1.homEquiv M V).symm (adjEv1.homEquiv M V α1) = α1 :=
              (adjEv1.homEquiv M V).left_inv α1
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
            let q : ev0.obj M × ev1.obj M := p
            let q1 : ev01Pair.obj M := (q.1, 0)
            let q2 : ev01Pair.obj M := (0, q.2)
            change ((adjEv0.homEquiv M V).symm (adjEv0.homEquiv M V α0)) q.1 +
              ((adjEv1.homEquiv M V).symm (adjEv1.homEquiv M V α1)) q.2 = α p
            rw [h0, h1]
            change α q1 + α q2 = α p
            rw [← α.hom.map_add]
            exact congrArg α (Prod.ext (add_zero _) (zero_add _))
          right_inv := fun φ => by
            let _ : Module ℚ (ev0.obj M) := (ev0.obj M).isModule
            let _ : Module ℚ (ev1.obj M) := (ev1.obj M).isModule
            have h0 := (adjEv0.homEquiv M V).right_inv (φ ≫ prod2Fst _ _)
            have h1 := (adjEv1.homEquiv M V).right_inv (φ ≫ prod2Snd _ _)
            apply ObjectProperty.hom_ext; ext1 U
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
            refine Prod.ext ?_ ?_
            · have ha0 : ModuleCat.ofHom (X := ev0.obj M) (Y := V)
                  ((((adjEv0.homEquiv M V).symm (φ ≫ prod2Fst _ _)).hom.coprod
                    ((adjEv1.homEquiv M V).symm (φ ≫ prod2Snd _ _)).hom).comp
                    (LinearMap.inl ℚ (ev0.obj M) (ev1.obj M))) =
                (adjEv0.homEquiv M V).symm (φ ≫ prod2Fst _ _) := by
                apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
                change _ + ((adjEv1.homEquiv M V).symm (φ ≫ prod2Snd _ _)) 0 = _
                rw [((adjEv1.homEquiv M V).symm _).hom.map_zero, add_zero]; rfl
              exact congrArg (fun u : M ⟶ J0.obj V => u.hom.app U m)
                ((congrArg (adjEv0.homEquiv M V) ha0).trans h0)
            · have ha1 : ModuleCat.ofHom (X := ev1.obj M) (Y := V)
                  ((((adjEv0.homEquiv M V).symm (φ ≫ prod2Fst _ _)).hom.coprod
                    ((adjEv1.homEquiv M V).symm (φ ≫ prod2Snd _ _)).hom).comp
                    (LinearMap.inr ℚ (ev0.obj M) (ev1.obj M))) =
                (adjEv1.homEquiv M V).symm (φ ≫ prod2Snd _ _) := by
                apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
                change ((adjEv0.homEquiv M V).symm (φ ≫ prod2Fst _ _)) 0 + _ = _
                rw [((adjEv0.homEquiv M V).symm _).hom.map_zero, zero_add]; rfl
              exact congrArg (fun u : M ⟶ J1.obj V => u.hom.app U m)
                ((congrArg (adjEv1.homEquiv M V) ha1).trans h1) }
      homEquiv_naturality_left_symm := fun f g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
        have h0 := congrArg (fun u : ev0.obj _ ⟶ _ => u p.1)
          (adjEv0.homEquiv_naturality_left_symm f (g ≫ prod2Fst _ _))
        have h1 := congrArg (fun u : ev1.obj _ ⟶ _ => u p.2)
          (adjEv1.homEquiv_naturality_left_symm f (g ≫ prod2Snd _ _))
        exact congrArg₂ (· + ·) h0 h1
      homEquiv_naturality_right := fun {M V W} f g => by
        let _ : Module ℚ (ev0.obj M) := (ev0.obj M).isModule
        let _ : Module ℚ (ev1.obj M) := (ev1.obj M).isModule
        let f0 : ev0.obj M ⟶ V :=
          ModuleCat.ofHom (X := ev0.obj M) (Y := V)
            (f.hom.comp (LinearMap.inl ℚ (ev0.obj M) (ev1.obj M)))
        let f1 : ev1.obj M ⟶ V :=
          ModuleCat.ofHom (X := ev1.obj M) (Y := V)
            (f.hom.comp (LinearMap.inr ℚ (ev0.obj M) (ev1.obj M)))
        have h0 := adjEv0.homEquiv_naturality_right f0 g
        have h1 := adjEv1.homEquiv_naturality_right f1 g
        apply ObjectProperty.hom_ext; ext1 U
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
        refine Prod.ext ?_ ?_
        · change (adjEv0.homEquiv M W (f0 ≫ g)).hom.app U m =
            (adjEv0.homEquiv M V f0 ≫ J0.map g).hom.app U m
          rw [h0]
        · change (adjEv1.homEquiv M W (f1 ≫ g)).hom.app U m =
            (adjEv1.homEquiv M V f1 ≫ J1.map g).hom.app U m
          rw [h1] }

private lemma adjEv1_symm_neg (M : QCohP1) (V : ModuleCat.{0} ℚ) (f : M ⟶ J1.obj V) :
    (adjEv1.homEquiv M V).symm (-f) = -(adjEv1.homEquiv M V).symm f := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; rfl

private lemma adjEv01_symm_neg (M : QCohP1) (V : ModuleCat.{0} ℚ) (f : M ⟶ J01.obj V) :
    (adjEv01.homEquiv M V).symm (-f) = -(adjEv01.homEquiv M V).symm f := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; rfl

private lemma adjEv01Pair_symm_add (M : QCohP1) (V : ModuleCat.{0} ℚ) (f g : M ⟶ J012.obj V) :
    (adjEv01Pair.homEquiv M V).symm (f + g) =
      (adjEv01Pair.homEquiv M V).symm f + (adjEv01Pair.homEquiv M V).symm g := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
  dsimp only [adjEv01Pair, Adjunction.mkOfHomEquiv_homEquiv]
  change (f.hom.app (op .u0) p.1 + g.hom.app (op .u0) p.1).1.toFun 1 +
      (f.hom.app (op .u1) p.2 + g.hom.app (op .u1) p.2).2.toFun 1 = _
  exact add_add_add_comm _ _ _ _

private lemma adjEv01Pair_symm_comp_rhoPair (M : QCohP1) (V : ModuleCat.{0} ℚ) (g : M ⟶ J01.obj V) :
    (adjEv01Pair.homEquiv M V).symm (g ≫ rhoPair.app V) =
      cechNatTrans.app M ≫ (adjEv01.homEquiv M V).symm g := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
  dsimp only [adjEv01Pair, Adjunction.mkOfHomEquiv_homEquiv]
  have h0 := congrArg (fun u : ev0.obj M ⟶ V => u p.1) (adjEv0_symm_comp_rho0 M V g)
  have h1 := congrArg (fun u : ev1.obj M ⟶ V => u p.2) (adjEv1_symm_comp_rho1 M V g)
  change ((adjEv0.homEquiv M V).symm (g ≫ rho0.app V)) p.1 +
    ((adjEv1.homEquiv M V).symm (g ≫ (-rho1.app V))) p.2 =
    ((adjEv01.homEquiv M V).symm g) (cechRes0.app M p.1 - cechRes1.app M p.2)
  rw [Preadditive.comp_neg, adjEv1_symm_neg]
  change ((adjEv0.homEquiv M V).symm (g ≫ rho0.app V)) p.1 +
    -(((adjEv1.homEquiv M V).symm (g ≫ rho1.app V)) p.2) = _
  rw [h0, h1, ← sub_eq_add_neg, ((adjEv01.homEquiv M V).symm g).hom.map_sub]; rfl

/-- Explicit right adjoint `GFun` to `cechFunctor`:
`G(V)^n = J012(V^n) × J01(V^{n+1})` with `d^n(a, b) = (J012(d^n)(a) + ρ(b), -J01(d^{n+1})(b))`. -/
private noncomputable def GObj (V : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    CochainComplex QCohP1 ℤ where
  X n := prod2QCoh (J012.obj (V.X n)) (J01.obj (V.X (n + 1)))
  d i j :=
    if h : i + 1 = j then
      let fA : prod2QCoh (J012.obj (V.X i)) (J01.obj (V.X (i + 1))) ⟶ J012.obj (V.X j) :=
        prod2Fst _ _ ≫ J012.map (V.d i j) +
          prod2Snd _ _ ≫ rhoPair.app (V.X (i + 1)) ≫ eqToHom (by rw [h])
      let fB : prod2QCoh (J012.obj (V.X i)) (J01.obj (V.X (i + 1))) ⟶ J01.obj (V.X (j + 1)) :=
        -(prod2Snd _ _ ≫ J01.map (V.d (i + 1) (j + 1)))
      prod2Lift fA fB
    else 0
  shape i j hij := dif_neg hij
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij; change j + 1 = k at hjk
    subst hij; subst hjk
    rw [dif_pos rfl, dif_pos rfl]
    apply ObjectProperty.hom_ext; ext1 U
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    refine Prod.ext ?_ ?_
    · change (J012.map (V.d (i + 1) (i + 1 + 1))).hom.app U
          ((J012.map (V.d i (i + 1))).hom.app U p.1 + (rhoPair.app (V.X (i + 1))).hom.app U p.2) +
        (rhoPair.app (V.X (i + 1 + 1))).hom.app U
          (-((J01.map (V.d (i + 1) (i + 1 + 1))).hom.app U p.2)) = 0
      rw [((J012.map _).hom.app U).hom.map_add, ((rhoPair.app _).hom.app U).hom.map_neg]
      have hd0 : J012.map (V.d i (i + 1)) ≫ J012.map (V.d (i + 1) (i + 1 + 1)) = 0 := by
        rw [← J012.map_comp, V.d_comp_d, J012.map_zero]
      have h1 : (J012.map (V.d (i + 1) (i + 1 + 1))).hom.app U
          ((J012.map (V.d i (i + 1))).hom.app U p.1) = 0 :=
        congrArg (fun u : J012.obj (V.X i) ⟶ _ => u.hom.app U p.1) hd0
      have hnat := congrArg (fun u : J01.obj (V.X (i + 1)) ⟶ _ => u.hom.app U p.2)
        (rhoPair.naturality (V.d (i + 1) (i + 1 + 1)))
      rw [h1, zero_add]
      change (rhoPair.app (V.X (i + 1)) ≫ J012.map (V.d (i + 1) (i + 1 + 1))).hom.app U p.2 +
        -((J01.map (V.d (i + 1) (i + 1 + 1)) ≫ rhoPair.app (V.X (i + 1 + 1))).hom.app U p.2) = 0
      rw [← hnat, add_neg_cancel]
    · change -((J01.map (V.d (i + 1 + 1) (i + 1 + 1 + 1))).hom.app U
          (-((J01.map (V.d (i + 1) (i + 1 + 1))).hom.app U p.2))) = 0
      rw [((J01.map _).hom.app U).hom.map_neg, neg_neg]
      have hd0 : J01.map (V.d (i + 1) (i + 1 + 1)) ≫
          J01.map (V.d (i + 1 + 1) (i + 1 + 1 + 1)) = 0 := by
        rw [← J01.map_comp, V.d_comp_d, J01.map_zero]
      exact congrArg (fun u : J01.obj (V.X (i + 1)) ⟶ _ => u.hom.app U p.2) hd0

private noncomputable def GFun :
    CochainComplex (ModuleCat.{0} ℚ) ℤ ⥤ CochainComplex QCohP1 ℤ where
  obj := GObj
  map {V W} f :=
    { f := fun n => prod2Map (J012.map (f.f n)) (J01.map (f.f (n + 1)))
      comm' := fun i j hij => by
        change i + 1 = j at hij; subst hij
        dsimp [GObj]; rw [if_pos rfl, if_pos rfl]
        apply ObjectProperty.hom_ext; ext1 U
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
        refine Prod.ext ?_ ?_
        · change (J012.map (W.d i (i + 1))).hom.app U ((J012.map (f.f i)).hom.app U p.1) +
              (rhoPair.app (W.X (i + 1))).hom.app U ((J01.map (f.f (i + 1))).hom.app U p.2) =
            (J012.map (f.f (i + 1))).hom.app U
              ((J012.map (V.d i (i + 1))).hom.app U p.1 +
                (rhoPair.app (V.X (i + 1))).hom.app U p.2)
          rw [((J012.map _).hom.app U).hom.map_add]
          have h1 : J012.map (f.f i) ≫ J012.map (W.d i (i + 1)) =
              J012.map (V.d i (i + 1)) ≫ J012.map (f.f (i + 1)) := by
            rw [← J012.map_comp, ← J012.map_comp, f.comm i (i + 1)]
          exact congrArg₂ (· + ·)
            (congrArg (fun u : J012.obj (V.X i) ⟶ _ => u.hom.app U p.1) h1)
            (congrArg (fun u : J01.obj (V.X (i + 1)) ⟶ _ => u.hom.app U p.2)
              (rhoPair.naturality (f.f (i + 1))))
        · change -((J01.map (W.d (i + 1) (i + 1 + 1))).hom.app U
              ((J01.map (f.f (i + 1))).hom.app U p.2)) =
            (J01.map (f.f (i + 1 + 1))).hom.app U
              (-((J01.map (V.d (i + 1) (i + 1 + 1))).hom.app U p.2))
          rw [((J01.map _).hom.app U).hom.map_neg]
          have h2 : J01.map (f.f (i + 1)) ≫ J01.map (W.d (i + 1) (i + 1 + 1)) =
              J01.map (V.d (i + 1) (i + 1 + 1)) ≫ J01.map (f.f (i + 1 + 1)) := by
            rw [← J01.map_comp, ← J01.map_comp, f.comm (i + 1) (i + 1 + 1)]
          exact congrArg Neg.neg
            (congrArg (fun u : J01.obj (V.X (i + 1)) ⟶ _ => u.hom.app U p.2) h2) }
  map_id V := by
    apply HomologicalComplex.hom_ext; intro n
    apply ObjectProperty.hom_ext; ext1 U
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact Prod.ext
      (congrArg (fun u : J012.obj _ ⟶ _ => u.hom.app U p.1) (J012.map_id (V.X n)))
      (congrArg (fun u : J01.obj _ ⟶ _ => u.hom.app U p.2) (J01.map_id (V.X (n + 1))))
  map_comp f g := by
    apply HomologicalComplex.hom_ext; intro n
    apply ObjectProperty.hom_ext; ext1 U
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact Prod.ext
      (congrArg (fun u : J012.obj _ ⟶ _ => u.hom.app U p.1) (J012.map_comp (f.f n) (g.f n)))
      (congrArg (fun u : J01.obj _ ⟶ _ => u.hom.app U p.2)
        (J01.map_comp (f.f (n + 1)) (g.f (n + 1))))

/-! ### Step B4: Adjunction `cechFunctor ⊣ GFun` -/

private lemma mappingCocone_ext_from {K L V : CochainComplex (ModuleCat.{0} ℚ) ℤ}
    {φ : K ⟶ L} {ψ₁ ψ₂ : CochainComplex.mappingCocone φ ⟶ V}
    (h1 : ∀ p, (CochainComplex.mappingCocone.inl φ).v p p (add_zero p) ≫ ψ₁.f p =
      (CochainComplex.mappingCocone.inl φ).v p p (add_zero p) ≫ ψ₂.f p)
    (h2 : ∀ p, (CochainComplex.mappingCocone.inr φ).1.v p (p + 1) rfl ≫ ψ₁.f (p + 1) =
      (CochainComplex.mappingCocone.inr φ).1.v p (p + 1) rfl ≫ ψ₂.f (p + 1)) :
    ψ₁ = ψ₂ := by
  apply HomologicalComplex.hom_ext
  intro n
  have hid := CochainComplex.mappingCocone.id_X φ n (n - 1) (by omega)
  calc ψ₁.f n
      = 𝟙 _ ≫ ψ₁.f n := (id_comp _).symm
    _ = ((CochainComplex.mappingCocone.fst φ).f n ≫
          (CochainComplex.mappingCocone.inl φ).v n n (add_zero n) +
        (CochainComplex.mappingCocone.snd φ).v n (n - 1) (by omega) ≫
          (CochainComplex.mappingCocone.inr φ).1.v (n - 1) n (by omega)) ≫ ψ₁.f n := by rw [hid]
    _ = (CochainComplex.mappingCocone.fst φ).f n ≫
          ((CochainComplex.mappingCocone.inl φ).v n n (add_zero n) ≫ ψ₁.f n) +
        (CochainComplex.mappingCocone.snd φ).v n (n - 1) (by omega) ≫
          ((CochainComplex.mappingCocone.inr φ).1.v (n - 1) n (by omega) ≫ ψ₁.f n) := by
        rw [Preadditive.add_comp, assoc, assoc]
    _ = (CochainComplex.mappingCocone.fst φ).f n ≫
          ((CochainComplex.mappingCocone.inl φ).v n n (add_zero n) ≫ ψ₂.f n) +
        (CochainComplex.mappingCocone.snd φ).v n (n - 1) (by omega) ≫
          ((CochainComplex.mappingCocone.inr φ).1.v (n - 1) n (by omega) ≫ ψ₂.f n) := by
        have hm : n - 1 + 1 = n := by omega
        have h2' : (CochainComplex.mappingCocone.inr φ).1.v (n - 1) n (by omega) ≫ ψ₁.f n =
            (CochainComplex.mappingCocone.inr φ).1.v (n - 1) n (by omega) ≫ ψ₂.f n := by
          have := h2 (n - 1); revert this; generalize n - 1 = m at hm ⊢; subst hm; exact id
        rw [h1 n, h2']
    _ = ((CochainComplex.mappingCocone.fst φ).f n ≫
          (CochainComplex.mappingCocone.inl φ).v n n (add_zero n) +
        (CochainComplex.mappingCocone.snd φ).v n (n - 1) (by omega) ≫
          (CochainComplex.mappingCocone.inr φ).1.v (n - 1) n (by omega)) ≫ ψ₂.f n := by
        rw [Preadditive.add_comp, assoc, assoc]
    _ = 𝟙 _ ≫ ψ₂.f n := by rw [hid]
    _ = ψ₂.f n := id_comp _

private lemma inl_cechFunctor_map {F F' : CochainComplex QCohP1 ℤ} (f : F ⟶ F') (p : ℤ) :
    (CochainComplex.mappingCocone.inl (cechComplexDiff F)).v p p (add_zero p) ≫
      (cechFunctor.map f).f p =
    ((ev01Pair.mapHomologicalComplex _).map f).f p ≫
      (CochainComplex.mappingCocone.inl (cechComplexDiff F')).v p p (add_zero p) := by
  dsimp only [cechFunctor, CochainComplex.mappingCocone, CochainComplex.mappingCocone.inl,
    CochainComplex.mappingCone.map, CochainComplex.HomComplex.Cochain.rightShift,
    CochainComplex.HomComplex.Cochain.mk_v]
  simp only [CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv]
  erw [comp_id, comp_id, CochainComplex.mappingCone.inl_v_desc_f]
  simp only [CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
    CochainComplex.HomComplex.Cochain.ofHom_v]
  rfl

private lemma inr_cechFunctor_map {F F' : CochainComplex QCohP1 ℤ} (f : F ⟶ F') (p q : ℤ)
    (hpq : p + 1 = q) :
    (CochainComplex.mappingCocone.inr (cechComplexDiff F)).1.v p q hpq ≫
      (cechFunctor.map f).f q =
    ((ev01.mapHomologicalComplex _).map f).f p ≫
      (CochainComplex.mappingCocone.inr (cechComplexDiff F')).1.v p q hpq := by
  subst hpq
  have hsh : ∀ {a b : ℤ} (h : a + -1 = b)
      (g : CochainComplex.mappingCone (cechComplexDiff F) ⟶
        CochainComplex.mappingCone (cechComplexDiff F')),
      (HomologicalComplex.XIsoOfEq (CochainComplex.mappingCone (cechComplexDiff F)) h).inv ≫
        g.f (a + -1) =
      g.f b ≫
        (HomologicalComplex.XIsoOfEq (CochainComplex.mappingCone (cechComplexDiff F')) h).inv := by
    intro a b h g; subst h; simp
  have hL : (CochainComplex.mappingCocone.inr (cechComplexDiff F)).1.v p (p + 1) rfl =
      (CochainComplex.mappingCone.inr (cechComplexDiff F)).f p ≫
        (HomologicalComplex.XIsoOfEq (CochainComplex.mappingCone (cechComplexDiff F))
          (by omega : p + 1 + -1 = p)).inv := by
    dsimp only [CochainComplex.mappingCocone.inr, CochainComplex.HomComplex.Cocycle.rightShift,
      CochainComplex.HomComplex.Cochain.rightShift, CochainComplex.HomComplex.Cocycle.mk_coe,
      CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cocycle.ofHom_coe,
      CochainComplex.HomComplex.Cochain.ofHom_v, CochainComplex.shiftFunctorObjXIso]
    have h1 : ∀ {r : ℤ} (hr : r = p),
        ((CochainComplex.HomComplex.Cochain.ofHom
            (CochainComplex.mappingCone.inr (cechComplexDiff F))).v p r (by omega)) ≫
          (HomologicalComplex.XIsoOfEq (CochainComplex.mappingCone (cechComplexDiff F))
            (by omega : p + 1 + -1 = r)).inv =
        (CochainComplex.mappingCone.inr (cechComplexDiff F)).f p ≫
          (HomologicalComplex.XIsoOfEq (CochainComplex.mappingCone (cechComplexDiff F))
            (by omega : p + 1 + -1 = p)).inv := by
      intro r hr; subst hr; simp
    exact h1 (add_zero p)
  have hR : (CochainComplex.mappingCocone.inr (cechComplexDiff F')).1.v p (p + 1) rfl =
      (CochainComplex.mappingCone.inr (cechComplexDiff F')).f p ≫
        (HomologicalComplex.XIsoOfEq (CochainComplex.mappingCone (cechComplexDiff F'))
          (by omega : p + 1 + -1 = p)).inv := by
    dsimp only [CochainComplex.mappingCocone.inr, CochainComplex.HomComplex.Cocycle.rightShift,
      CochainComplex.HomComplex.Cochain.rightShift, CochainComplex.HomComplex.Cocycle.mk_coe,
      CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cocycle.ofHom_coe,
      CochainComplex.HomComplex.Cochain.ofHom_v, CochainComplex.shiftFunctorObjXIso]
    have h1 : ∀ {r : ℤ} (hr : r = p),
        ((CochainComplex.HomComplex.Cochain.ofHom
            (CochainComplex.mappingCone.inr (cechComplexDiff F'))).v p r (by omega)) ≫
          (HomologicalComplex.XIsoOfEq (CochainComplex.mappingCone (cechComplexDiff F'))
            (by omega : p + 1 + -1 = r)).inv =
        (CochainComplex.mappingCone.inr (cechComplexDiff F')).f p ≫
          (HomologicalComplex.XIsoOfEq (CochainComplex.mappingCone (cechComplexDiff F'))
            (by omega : p + 1 + -1 = p)).inv := by
      intro r hr; subst hr; simp
    exact h1 (add_zero p)
  rw [hL, hR]
  change (_ ≫ _) ≫
      (CochainComplex.mappingCone.map (cechComplexDiff F) (cechComplexDiff F')
        ((ev01Pair.mapHomologicalComplex _).map f)
        ((ev01.mapHomologicalComplex _).map f)
        (cechComplexDiffNat.naturality f).symm).f (p + 1 + -1) = _
  rw [assoc, hsh (by omega : p + 1 + -1 = p), ← assoc]
  dsimp only [CochainComplex.mappingCone.map]
  rw [CochainComplex.mappingCone.inr_f_desc_f, HomologicalComplex.comp_f, assoc]
  rfl

private noncomputable def gFst {F : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ} (g : F ⟶ GFun.obj V) (n : ℤ) :
    F.X n ⟶ J012.obj (V.X n) :=
  g.f n ≫ prod2Fst (J012.obj (V.X n)) (J01.obj (V.X (n + 1)))

private noncomputable def gSnd {F : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ} (g : F ⟶ GFun.obj V) (n : ℤ) :
    F.X n ⟶ J01.obj (V.X (n + 1)) :=
  g.f n ≫ prod2Snd (J012.obj (V.X n)) (J01.obj (V.X (n + 1)))

private lemma gFst_comp {F F' : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : F ⟶ F') (g : F' ⟶ GFun.obj V) (n : ℤ) :
    gFst (f ≫ g) n = f.f n ≫ gFst g n := by
  apply ObjectProperty.hom_ext; ext1 U; rfl

private lemma gSnd_comp {F F' : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : F ⟶ F') (g : F' ⟶ GFun.obj V) (n : ℤ) :
    gSnd (f ≫ g) n = f.f n ≫ gSnd g n := by
  apply ObjectProperty.hom_ext; ext1 U; rfl

private noncomputable def cechToG {F : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ}
    (ψ : CochainComplex.mappingCocone (cechComplexDiff F) ⟶ V) :
    F ⟶ GFun.obj V :=
  let φ := cechComplexDiff F
  let α := (CochainComplex.mappingCocone.inl φ).comp
    (CochainComplex.HomComplex.Cochain.ofHom ψ) (zero_add 0)
  let β := (CochainComplex.mappingCocone.inr φ).1.comp
    (CochainComplex.HomComplex.Cochain.ofHom ψ) (add_zero 1)
  have hdesc : CochainComplex.HomComplex.Cochain.ofHom ψ =
      CochainComplex.mappingCocone.descCochain φ α β (zero_add 1) := by
    apply CochainComplex.HomComplex.Cochain.ext₀; intro n
    simp only [CochainComplex.HomComplex.Cochain.ofHom_v]
    have hid := CochainComplex.mappingCocone.id_X φ n (n - 1) (by omega)
    calc ψ.f n
        = 𝟙 ((CochainComplex.mappingCocone φ).X n) ≫ ψ.f n := (id_comp _).symm
      _ = ((CochainComplex.mappingCocone.fst φ).f n ≫
            (CochainComplex.mappingCocone.inl φ).v n n (add_zero n) +
          (CochainComplex.mappingCocone.snd φ).v n (n - 1) (by omega) ≫
            (CochainComplex.mappingCocone.inr φ).1.v (n - 1) n (by omega)) ≫ ψ.f n := by
          rw [hid]
      _ = (CochainComplex.mappingCocone.fst φ).f n ≫ α.v n n (add_zero n) +
          (CochainComplex.mappingCocone.snd φ).v n (n - 1) (by omega) ≫
            β.v (n - 1) n (by omega) := by
          rw [Preadditive.add_comp, assoc, assoc]
          simp only [α, β, CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
            CochainComplex.HomComplex.Cochain.comp_v (CochainComplex.mappingCocone.inr φ).1
              (CochainComplex.HomComplex.Cochain.ofHom ψ) (add_zero 1) (n - 1) n n
              (by omega) (add_zero n),
            CochainComplex.HomComplex.Cochain.ofHom_v]
      _ = (CochainComplex.mappingCocone.fst φ).f n ≫
            ((CochainComplex.mappingCocone.inl φ).v n n (add_zero n) ≫
              (CochainComplex.mappingCocone.descCochain φ α β (zero_add 1)).v n n
                (add_zero n)) +
          (CochainComplex.mappingCocone.snd φ).v n (n - 1) (by omega) ≫
            ((CochainComplex.mappingCocone.inr φ).1.v (n - 1) n (by omega) ≫
              (CochainComplex.mappingCocone.descCochain φ α β (zero_add 1)).v n n
                (add_zero n)) := by
          rw [CochainComplex.mappingCocone.inl_v_descCochain_v,
            CochainComplex.mappingCocone.inr_v_descCochain_v]
      _ = 𝟙 ((CochainComplex.mappingCocone φ).X n) ≫
            (CochainComplex.mappingCocone.descCochain φ α β (zero_add 1)).v n n
              (add_zero n) := by
          rw [← assoc, ← assoc, ← Preadditive.add_comp, hid]
      _ = (CochainComplex.mappingCocone.descCochain φ α β (zero_add 1)).v n n
            (add_zero n) := id_comp _
  have hδ0 : (CochainComplex.HomComplex.Cochain.ofHom
        (CochainComplex.mappingCocone.fst φ)).comp
      (CochainComplex.HomComplex.δ 0 1 α + (0 : ℤ).negOnePow •
        (CochainComplex.HomComplex.Cochain.ofHom φ).comp β (zero_add 1)) (zero_add 1) +
      (CochainComplex.mappingCocone.snd φ).comp
        (CochainComplex.HomComplex.δ 1 2 β) (by omega) = 0 := by
    rw [← CochainComplex.mappingCocone.δ_descCochain φ α β (zero_add 1) 2 (by omega),
      ← hdesc, CochainComplex.HomComplex.δ_ofHom ψ]
  have hα : CochainComplex.HomComplex.δ 0 1 α +
      (CochainComplex.HomComplex.Cochain.ofHom φ).comp β (zero_add 1) = 0 := by
    apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
    have hv := CochainComplex.HomComplex.Cochain.congr_v hδ0 p q hpq
    have hleft := congrArg ((CochainComplex.mappingCocone.inl φ).v p p (add_zero p) ≫ ·) hv
    rw [CochainComplex.HomComplex.Cochain.add_v,
      CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add 1) p p q (add_zero p) hpq,
      CochainComplex.HomComplex.Cochain.ofHom_v,
      CochainComplex.HomComplex.Cochain.comp_v _ _ (by omega : (-1 : ℤ) + 2 = 1)
        p (p - 1) q (by omega) (by omega),
      CochainComplex.HomComplex.Cochain.zero_v,
      Preadditive.comp_add, ← assoc, ← assoc, comp_zero,
      CochainComplex.mappingCocone.inl_v_fst_f, id_comp,
      CochainComplex.mappingCocone.inl_v_snd_v, zero_comp, add_zero] at hleft
    have h0p : Int.negOnePow (0 : ℤ) = 1 := rfl
    rw [h0p, one_smul] at hleft
    exact hleft
  have hβ : CochainComplex.HomComplex.δ 1 2 β = 0 := by
    apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
    have hv := CochainComplex.HomComplex.Cochain.congr_v hδ0 (p + 1) q (by omega)
    have hleft := congrArg ((CochainComplex.mappingCocone.inr φ).1.v p (p + 1) rfl ≫ ·) hv
    rw [CochainComplex.HomComplex.Cochain.add_v,
      CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add 1) (p + 1) (p + 1) q
        (add_zero (p + 1)) (by omega),
      CochainComplex.HomComplex.Cochain.ofHom_v,
      CochainComplex.HomComplex.Cochain.comp_v _ _ (by omega : (-1 : ℤ) + 2 = 1)
        (p + 1) p q (by omega) hpq,
      CochainComplex.HomComplex.Cochain.zero_v,
      Preadditive.comp_add, ← assoc, ← assoc, comp_zero,
      CochainComplex.mappingCocone.inr_v_fst_f, zero_comp, zero_add,
      CochainComplex.mappingCocone.inr_v_snd_v, id_comp] at hleft
    exact hleft
  let αv (k : ℤ) : ev01Pair.obj (F.X k) ⟶ V.X k := α.v k k (add_zero k)
  let βv (k : ℤ) : ev01.obj (F.X k) ⟶ V.X (k + 1) := β.v k (k + 1) rfl
  { f := fun n =>
      prod2Lift
        (adjEv01Pair.homEquiv (F.X n) (V.X n) (αv n))
        (adjEv01.homEquiv (F.X n) (V.X (n + 1)) (βv n))
    comm' := fun i j hij => by
      change i + 1 = j at hij; subst hij
      dsimp [GFun, GObj]; rw [if_pos rfl]
      apply ObjectProperty.hom_ext; ext1 U
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
      have hαi := CochainComplex.HomComplex.Cochain.congr_v hα i (i + 1) rfl
      rw [CochainComplex.HomComplex.Cochain.add_v,
        CochainComplex.HomComplex.δ_v 0 1 (zero_add 1) α i (i + 1) rfl i (i + 1)
          (by omega) rfl,
        CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add 1) i i (i + 1) (add_zero i) rfl,
        CochainComplex.HomComplex.Cochain.ofHom_v,
        CochainComplex.HomComplex.Cochain.zero_v] at hαi
      have hαi0 : αv i ≫ V.d i (i + 1) + -(ev01Pair.map (F.d i (i + 1)) ≫ αv (i + 1)) +
          cechNatTrans.app (F.X i) ≫ βv i = 0 := by
        simp only [Int.negOnePow_one, Units.neg_smul, one_smul] at hαi
        exact hαi
      have hαi' : ev01Pair.map (F.d i (i + 1)) ≫ αv (i + 1) =
          αv i ≫ V.d i (i + 1) + cechNatTrans.app (F.X i) ≫ βv i := by
        rw [← sub_eq_zero, show (ev01Pair.map (F.d i (i + 1)) ≫ αv (i + 1)) -
          (αv i ≫ V.d i (i + 1) + cechNatTrans.app (F.X i) ≫ βv i) =
          -(αv i ≫ V.d i (i + 1) + -(ev01Pair.map (F.d i (i + 1)) ≫ αv (i + 1)) +
            cechNatTrans.app (F.X i) ≫ βv i) by abel, hαi0, neg_zero]
      have hβi := CochainComplex.HomComplex.Cochain.congr_v hβ i (i + 1 + 1) (by omega)
      rw [CochainComplex.HomComplex.δ_v 1 2 (by omega) β i (i + 1 + 1) (by omega)
          (i + 1) (i + 1) (by omega) rfl, CochainComplex.HomComplex.Cochain.zero_v] at hβi
      have hβi0 : βv i ≫ V.d (i + 1) (i + 1 + 1) +
          ev01.map (F.d i (i + 1)) ≫ βv (i + 1) = 0 := by
        have h2p : Int.negOnePow (2 : ℤ) = 1 := rfl
        simp only [h2p, one_smul] at hβi
        exact hβi
      have hβi' : ev01.map (F.d i (i + 1)) ≫ βv (i + 1) =
          -(βv i ≫ V.d (i + 1) (i + 1 + 1)) :=
        eq_neg_of_add_eq_zero_right hβi0
      have hcomm1 : F.d i (i + 1) ≫ adjEv01Pair.homEquiv (F.X (i + 1)) (V.X (i + 1)) (αv (i + 1)) =
          adjEv01Pair.homEquiv (F.X i) (V.X i) (αv i) ≫ J012.map (V.d i (i + 1)) +
          adjEv01.homEquiv (F.X i) (V.X (i + 1)) (βv i) ≫ rhoPair.app (V.X (i + 1)) := by
        apply (adjEv01Pair.homEquiv (F.X i) (V.X (i + 1))).symm.injective
        rw [adjEv01Pair.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
          adjEv01Pair_symm_add, adjEv01Pair.homEquiv_naturality_right_symm, Equiv.symm_apply_apply,
          adjEv01Pair_symm_comp_rhoPair, Equiv.symm_apply_apply]
        exact hαi'
      have hcomm2 : F.d i (i + 1) ≫ adjEv01.homEquiv (F.X (i + 1)) (V.X (i + 1 + 1)) (βv (i + 1)) =
          -(adjEv01.homEquiv (F.X i) (V.X (i + 1)) (βv i) ≫
            J01.map (V.d (i + 1) (i + 1 + 1))) := by
        apply (adjEv01.homEquiv (F.X i) (V.X (i + 1 + 1))).symm.injective
        rw [adjEv01.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
          adjEv01_symm_neg, adjEv01.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
        exact hβi'
      refine Prod.ext ?_ ?_
      · exact (congrArg (fun u : F.X i ⟶ _ => u.hom.app U m) hcomm1).symm
      · exact (congrArg (fun u : F.X i ⟶ _ => u.hom.app U m) hcomm2).symm }

private lemma gFst_cechToG {F : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ}
    (ψ : CochainComplex.mappingCocone (cechComplexDiff F) ⟶ V) (n : ℤ) :
    gFst (cechToG ψ) n = adjEv01Pair.homEquiv (F.X n) (V.X n)
      ((CochainComplex.mappingCocone.inl (cechComplexDiff F)).v n n (add_zero n) ≫ ψ.f n) := by
  dsimp only [gFst, cechToG]
  erw [prod2Lift_fst]
  congr 1
  erw [CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
    CochainComplex.HomComplex.Cochain.ofHom_v]
  rfl

private lemma gSnd_cechToG {F : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ}
    (ψ : CochainComplex.mappingCocone (cechComplexDiff F) ⟶ V) (n : ℤ) :
    gSnd (cechToG ψ) n = adjEv01.homEquiv (F.X n) (V.X (n + 1))
      ((CochainComplex.mappingCocone.inr (cechComplexDiff F)).1.v n (n + 1) rfl ≫ ψ.f (n + 1)) := by
  dsimp only [gSnd, cechToG]
  erw [prod2Lift_snd]
  congr 1

private noncomputable def gToCech {F : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ} (g : F ⟶ GFun.obj V) :
    CochainComplex.mappingCocone (cechComplexDiff F) ⟶ V :=
  let φ := cechComplexDiff F
  let α : CochainComplex.HomComplex.Cochain
      ((ev01Pair.mapHomologicalComplex _).obj F) V 0 :=
    CochainComplex.HomComplex.Cochain.ofHoms fun n =>
      (adjEv01Pair.homEquiv (F.X n) (V.X n)).symm (gFst g n)
  let βc : CochainComplex.HomComplex.Cochain
      ((ev01.mapHomologicalComplex _).obj F) V 1 :=
    CochainComplex.HomComplex.Cochain.mk fun p q hpq =>
      (adjEv01.homEquiv (F.X p) (V.X (p + 1))).symm (gSnd g p) ≫
        eqToHom (by rw [hpq])
  have hβ : CochainComplex.HomComplex.δ 1 2 βc = 0 := by
    apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
    obtain rfl : q = p + 1 + 1 := by omega
    rw [CochainComplex.HomComplex.δ_v 1 2 (by omega) βc p (p + 1 + 1) (by omega)
      (p + 1) (p + 1) (by omega) rfl, CochainComplex.HomComplex.Cochain.zero_v]
    have h2p : Int.negOnePow (2 : ℤ) = 1 := rfl
    simp only [h2p, one_smul, βc, CochainComplex.HomComplex.Cochain.mk_v, eqToHom_refl]
    have hg2 : F.d p (p + 1) ≫ gSnd g (p + 1) =
        -(gSnd g p ≫ J01.map (V.d (p + 1) (p + 1 + 1))) := by
      have hc := congrArg (fun u : F.X p ⟶ (GFun.obj V).X (p + 1) =>
        u ≫ prod2Snd (J012.obj (V.X (p + 1))) (J01.obj (V.X (p + 1 + 1)))) (g.comm p (p + 1))
      apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
      have hcm := congrArg (fun u : F.X p ⟶ J01.obj (V.X (p + 1 + 1)) => u.hom.app U m) hc
      dsimp [GFun, GObj] at hcm; rw [if_pos rfl] at hcm
      exact hcm.symm
    have hsym := congrArg (adjEv01.homEquiv (F.X p) (V.X (p + 1 + 1))).symm hg2
    rw [adjEv01.homEquiv_naturality_left_symm, adjEv01_symm_neg,
      adjEv01.homEquiv_naturality_right_symm] at hsym
    change (adjEv01.homEquiv (F.X p) (V.X (p + 1))).symm (gSnd g p) ≫ V.d (p + 1) (p + 1 + 1) +
      ev01.map (F.d p (p + 1)) ≫ (adjEv01.homEquiv (F.X (p + 1)) (V.X (p + 1 + 1))).symm
        (gSnd g (p + 1)) = 0
    rw [hsym, add_neg_cancel]
  let β : CochainComplex.HomComplex.Cocycle
      ((ev01.mapHomologicalComplex _).obj F) V 1 :=
    CochainComplex.HomComplex.Cocycle.mk βc 2 (by omega) hβ
  have hαβ : CochainComplex.HomComplex.δ 0 1 α +
      (CochainComplex.HomComplex.Cochain.ofHom φ).comp β.1 (zero_add 1) = 0 := by
    apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
    obtain rfl : q = p + 1 := by omega
    rw [CochainComplex.HomComplex.Cochain.add_v,
      CochainComplex.HomComplex.δ_v 0 1 (zero_add 1) α p (p + 1) rfl p (p + 1)
        (by omega) rfl,
      CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add 1) p p (p + 1) (add_zero p) rfl,
      CochainComplex.HomComplex.Cochain.ofHom_v,
      CochainComplex.HomComplex.Cochain.zero_v]
    simp only [Int.negOnePow_one, Units.neg_smul, one_smul, α, β, βc,
      CochainComplex.HomComplex.Cocycle.mk_coe,
      CochainComplex.HomComplex.Cochain.mk_v, eqToHom_refl]
    have hg1 : F.d p (p + 1) ≫ gFst g (p + 1) =
        gFst g p ≫ J012.map (V.d p (p + 1)) +
        gSnd g p ≫ rhoPair.app (V.X (p + 1)) := by
      have hc := congrArg (fun u : F.X p ⟶ (GFun.obj V).X (p + 1) =>
        u ≫ prod2Fst (J012.obj (V.X (p + 1))) (J01.obj (V.X (p + 1 + 1)))) (g.comm p (p + 1))
      apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
      have hcm := congrArg (fun u : F.X p ⟶ J012.obj (V.X (p + 1)) => u.hom.app U m) hc
      dsimp [GFun, GObj] at hcm; rw [if_pos rfl] at hcm
      exact hcm.symm
    have hsym := congrArg (adjEv01Pair.homEquiv (F.X p) (V.X (p + 1))).symm hg1
    rw [adjEv01Pair.homEquiv_naturality_left_symm, adjEv01Pair_symm_add,
      adjEv01Pair.homEquiv_naturality_right_symm,
      adjEv01Pair_symm_comp_rhoPair] at hsym
    change (adjEv01Pair.homEquiv (F.X p) (V.X p)).symm (gFst g p) ≫ V.d p (p + 1) +
      -(ev01Pair.map (F.d p (p + 1)) ≫
        (adjEv01Pair.homEquiv (F.X (p + 1)) (V.X (p + 1))).symm (gFst g (p + 1))) +
      cechNatTrans.app (F.X p) ≫ (adjEv01.homEquiv (F.X p) (V.X (p + 1))).symm (gSnd g p) = 0
    rw [hsym]; abel
  CochainComplex.mappingCocone.desc φ α β hαβ

private lemma inl_gToCech {F : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ} (g : F ⟶ GFun.obj V) (p : ℤ) :
    (CochainComplex.mappingCocone.inl (cechComplexDiff F)).v p p (add_zero p) ≫
      (gToCech g).f p =
    (adjEv01Pair.homEquiv (F.X p) (V.X p)).symm (gFst g p) := by
  dsimp only [gToCech]
  erw [CochainComplex.mappingCocone.inl_v_desc_f, CochainComplex.HomComplex.Cochain.ofHoms_v]

private lemma inr_gToCech {F : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ} (g : F ⟶ GFun.obj V) (p : ℤ) :
    (CochainComplex.mappingCocone.inr (cechComplexDiff F)).1.v p (p + 1) rfl ≫
      (gToCech g).f (p + 1) =
    (adjEv01.homEquiv (F.X p) (V.X (p + 1))).symm (gSnd g p) := by
  dsimp only [gToCech]
  erw [CochainComplex.mappingCocone.inr_v_desc_f]
  simp only [CochainComplex.HomComplex.Cocycle.mk_coe, CochainComplex.HomComplex.Cochain.mk_v,
    eqToHom_refl]
  exact comp_id _

private lemma adjCechG_left_inv {F : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ} (ψ : cechFunctor.obj F ⟶ V) :
    gToCech (cechToG ψ) = ψ := by
  let ψ' : CochainComplex.mappingCocone (cechComplexDiff F) ⟶ V := ψ
  apply mappingCocone_ext_from
  · intro p
    erw [inl_gToCech, gFst_cechToG ψ' p, Equiv.symm_apply_apply]
    rfl
  · intro p
    erw [inr_gToCech, gSnd_cechToG ψ' p, Equiv.symm_apply_apply]
    rfl

private lemma adjCechG_right_inv {F : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ} (g : F ⟶ GFun.obj V) :
    cechToG (gToCech g) = g := by
  apply HomologicalComplex.hom_ext; intro n
  apply ObjectProperty.hom_ext; ext1 U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
  refine Prod.ext ?_ ?_
  · have h1 : gFst (cechToG (gToCech g)) n = gFst g n := by
      erw [gFst_cechToG, inl_gToCech, Equiv.apply_symm_apply]
    exact congrArg (fun u : F.X n ⟶ J012.obj (V.X n) => u.hom.app U m) h1
  · have h2 : gSnd (cechToG (gToCech g)) n = gSnd g n := by
      erw [gSnd_cechToG, inr_gToCech, Equiv.apply_symm_apply]
    exact congrArg (fun u : F.X n ⟶ J01.obj (V.X (n + 1)) => u.hom.app U m) h2

private lemma adjCechG_nat_left {F F' : CochainComplex QCohP1 ℤ}
    {V : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : F ⟶ F') (g : F' ⟶ GFun.obj V) :
    gToCech (f ≫ g) = cechFunctor.map f ≫ gToCech g := by
  apply mappingCocone_ext_from
  · intro p
    rw [inl_gToCech, gFst_comp]
    have hnat := adjEv01Pair.homEquiv_naturality_left_symm (f.f p) (gFst g p)
    have h1 : (CochainComplex.mappingCocone.inl (cechComplexDiff F)).v p p (add_zero p) ≫
        (cechFunctor.map f ≫ gToCech g).f p =
        ev01Pair.map (f.f p) ≫ (adjEv01Pair.homEquiv (F'.X p) (V.X p)).symm (gFst g p) := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      have ha := congrArg
        (fun u : ((ev01Pair.mapHomologicalComplex (ComplexShape.up ℤ)).obj F).X p ⟶
          (CochainComplex.mappingCocone (cechComplexDiff F')).X p => (gToCech g).f p (u x))
        (inl_cechFunctor_map f p)
      have hb := congrArg (fun u : ev01Pair.obj (F'.X p) ⟶ V.X p => u (ev01Pair.map (f.f p) x))
        (inl_gToCech g p)
      exact ha.trans hb
    exact hnat.trans h1.symm
  · intro p
    rw [inr_gToCech, gSnd_comp]
    have hnat := adjEv01.homEquiv_naturality_left_symm (f.f p) (gSnd g p)
    have h1 : (CochainComplex.mappingCocone.inr (cechComplexDiff F)).1.v p (p + 1) rfl ≫
        (cechFunctor.map f ≫ gToCech g).f (p + 1) =
        ev01.map (f.f p) ≫ (adjEv01.homEquiv (F'.X p) (V.X (p + 1))).symm (gSnd g p) := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      have ha := congrArg (fun u : ((ev01.mapHomologicalComplex (ComplexShape.up ℤ)).obj F).X p ⟶
          (CochainComplex.mappingCocone (cechComplexDiff F')).X (p + 1) =>
          (gToCech g).f (p + 1) (u x))
        (inr_cechFunctor_map f p (p + 1) rfl)
      have hb := congrArg (fun u : ev01.obj (F'.X p) ⟶ V.X (p + 1) => u (ev01.map (f.f p) x))
        (inr_gToCech g p)
      exact ha.trans hb
    exact hnat.trans h1.symm

private lemma adjCechG_nat_right {F : CochainComplex QCohP1 ℤ}
    {V W : CochainComplex (ModuleCat.{0} ℚ) ℤ} (ψ : cechFunctor.obj F ⟶ V) (f : V ⟶ W) :
    cechToG (ψ ≫ f) = cechToG ψ ≫ GFun.map f := by
  let ψ' : CochainComplex.mappingCocone (cechComplexDiff F) ⟶ V := ψ
  apply HomologicalComplex.hom_ext; intro n
  apply ObjectProperty.hom_ext; ext1 U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
  refine Prod.ext ?_ ?_
  · have h1 : gFst (cechToG (ψ' ≫ f)) n = gFst (cechToG ψ') n ≫ J012.map (f.f n) := by
      erw [gFst_cechToG (ψ' ≫ f) n, gFst_cechToG ψ' n, HomologicalComplex.comp_f, ← assoc]
      exact adjEv01Pair.homEquiv_naturality_right _ (f.f n)
    exact congrArg (fun u : F.X n ⟶ J012.obj (W.X n) => u.hom.app U m) h1
  · have h2 : gSnd (cechToG (ψ' ≫ f)) n = gSnd (cechToG ψ') n ≫ J01.map (f.f (n + 1)) := by
      erw [gSnd_cechToG (ψ' ≫ f) n, gSnd_cechToG ψ' n, HomologicalComplex.comp_f, ← assoc]
      exact adjEv01.homEquiv_naturality_right _ (f.f (n + 1))
    exact congrArg (fun u : F.X n ⟶ J01.obj (W.X (n + 1)) => u.hom.app U m) h2

private noncomputable def adjCechG : cechFunctor ⊣ GFun :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := cechToG
          invFun := gToCech
          left_inv := adjCechG_left_inv
          right_inv := adjCechG_right_inv }
      homEquiv_naturality_left_symm := adjCechG_nat_left
      homEquiv_naturality_right := adjCechG_nat_right }

/-! ### Step B5: Exactness & `QuasiIso` preservation for `cechFunctor` and `GFun` -/

/-- Every additive functor out of `ModuleCat Q` into an abelian category preserves homology. -/
private lemma preservesHomology_of_moduleCatQ {A : Type*} [Category* A] [Abelian A]
    (F : ModuleCat.{0} ℚ ⥤ A) [F.Additive] : F.PreservesHomology := by
  refine
    { preservesKernels := fun {V W} g => by
        let K := LinearMap.ker g.hom
        let I := LinearMap.range g.hom
        obtain ⟨I', hI'⟩ := Submodule.exists_isCompl I
        let q : W ⟶ ModuleCat.of ℚ I := ModuleCat.ofHom (I.projectionOnto I' hI')
        let gR : V →ₗ[ℚ] I := g.hom.rangeRestrict
        have hgR : Function.Surjective gR := LinearMap.surjective_rangeRestrict g.hom
        let sLin : I →ₗ[ℚ] V :=
          (LinearMap.exists_rightInverse_of_surjective gR (LinearMap.range_eq_top.mpr hgR)).choose
        have hsLin : gR.comp sLin = LinearMap.id :=
          (LinearMap.exists_rightInverse_of_surjective gR
            (LinearMap.range_eq_top.mpr hgR)).choose_spec
        let s : ModuleCat.of ℚ I ⟶ V := ModuleCat.ofHom sLin
        have hqg : ∀ v : V, q (g v) = gR v := fun v => by
          change I.projectionOnto I' hI' (I.subtype (gR v)) = gR v
          exact Submodule.projectionOnto_apply_left hI' (gR v)
        have hgs : ∀ y : I, g (sLin y) = y.1 := fun y =>
          congrArg Subtype.val (LinearMap.congr_fun hsLin y)
        let r : V ⟶ ModuleCat.of ℚ K := ModuleCat.ofHom
          (LinearMap.codRestrict K (LinearMap.id - sLin.comp gR) fun v => by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
            change g (v - sLin (gR v)) = 0
            rw [g.hom.map_sub, hgs]; exact sub_self _)
        let ι : ModuleCat.of ℚ K ⟶ V := ModuleCat.ofHom K.subtype
        have hιr : ι ≫ r = 𝟙 _ := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          apply Subtype.ext
          change x.1 - sLin (gR x.1) = x.1
          have hx0 : gR x.1 = 0 := Subtype.ext (LinearMap.mem_ker.mp x.2)
          rw [hx0, map_zero, sub_zero]
        have hsplit : r ≫ ι + g ≫ (q ≫ s) = 𝟙 V := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
          change (v - sLin (gR v)) + sLin (q (g v)) = v
          rw [hqg v, sub_add_cancel]
        have hc : IsLimit ((ModuleCat.kernelCone g).map F) := by
          refine Fork.IsLimit.mk _ (fun t => t.ι ≫ F.map r) (fun t => ?_) (fun t m hm => ?_)
          · change (t.ι ≫ F.map r) ≫ F.map ι = t.ι
            calc (t.ι ≫ F.map r) ≫ F.map ι
                = t.ι ≫ (F.map r ≫ F.map ι + F.map g ≫ F.map (q ≫ s)) := by
                  rw [Preadditive.comp_add, ← assoc t.ι (F.map r), ← assoc t.ι (F.map g),
                    KernelFork.condition t, zero_comp, add_zero]
              _ = t.ι ≫ F.map (r ≫ ι + g ≫ (q ≫ s)) := by
                  rw [F.map_add, F.map_comp r ι, F.map_comp g (q ≫ s)]
              _ = t.ι ≫ F.map (𝟙 V) := by rw [hsplit]
              _ = t.ι := by rw [F.map_id, comp_id]
          · let m' : t.pt ⟶ F.obj (ModuleCat.of ℚ K) := m
            change m' = t.ι ≫ F.map r
            have hm' : m' ≫ F.map ι = t.ι := hm
            rw [← hm', assoc, ← F.map_comp, hιr, F.map_id, comp_id]
        exact preservesLimit_of_preserves_limit_cone (ModuleCat.kernelIsLimit g)
          (((ModuleCat.kernelCone g).isLimitMapConeEquiv F).symm hc)
      preservesCokernels := fun {V W} g => by
        let I := LinearMap.range g.hom
        let gR : V →ₗ[ℚ] I := g.hom.rangeRestrict
        have hgR : Function.Surjective gR := LinearMap.surjective_rangeRestrict g.hom
        let sLin : I →ₗ[ℚ] V :=
          (LinearMap.exists_rightInverse_of_surjective gR (LinearMap.range_eq_top.mpr hgR)).choose
        have hsLin : gR.comp sLin = LinearMap.id :=
          (LinearMap.exists_rightInverse_of_surjective gR
            (LinearMap.range_eq_top.mpr hgR)).choose_spec
        let tLin : (W ⧸ I) →ₗ[ℚ] W :=
          (LinearMap.exists_rightInverse_of_surjective I.mkQ (Submodule.range_mkQ I)).choose
        have htLin : I.mkQ.comp tLin = LinearMap.id :=
          (LinearMap.exists_rightInverse_of_surjective I.mkQ (Submodule.range_mkQ I)).choose_spec
        let t : ModuleCat.of ℚ (W ⧸ I) ⟶ W := ModuleCat.ofHom tLin
        let π : W ⟶ ModuleCat.of ℚ (W ⧸ I) := ModuleCat.ofHom I.mkQ
        let q' : W ⟶ ModuleCat.of ℚ I := ModuleCat.ofHom
          (LinearMap.codRestrict I (LinearMap.id - tLin.comp I.mkQ) fun w => by
            rw [← Submodule.Quotient.mk_eq_zero]
            change I.mkQ (w - tLin (I.mkQ w)) = 0
            rw [map_sub, show I.mkQ (tLin (I.mkQ w)) = I.mkQ w from
              LinearMap.congr_fun htLin (I.mkQ w), sub_self])
        let s : ModuleCat.of ℚ I ⟶ V := ModuleCat.ofHom sLin
        have htπ : t ≫ π = 𝟙 _ := by
          apply ModuleCat.hom_ext; exact htLin
        have hsplit : (q' ≫ s) ≫ g + π ≫ t = 𝟙 W := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro w
          change g (sLin (q' w)) + tLin (I.mkQ w) = w
          have hgs : g (sLin (q' w)) = (q' w).1 :=
            congrArg Subtype.val (LinearMap.congr_fun hsLin (q' w))
          rw [hgs]
          change (w - tLin (I.mkQ w)) + tLin (I.mkQ w) = w
          exact sub_add_cancel _ _
        have hc : IsColimit ((ModuleCat.cokernelCocone g).map F) := by
          refine Cofork.IsColimit.mk _ (fun u => F.map t ≫ u.π) (fun u => ?_) (fun u m hm => ?_)
          · change F.map π ≫ (F.map t ≫ u.π) = u.π
            calc F.map π ≫ (F.map t ≫ u.π)
                = (F.map (q' ≫ s) ≫ F.map g + F.map π ≫ F.map t) ≫ u.π := by
                  rw [Preadditive.add_comp, assoc, assoc, CokernelCofork.condition u,
                    comp_zero, zero_add]
              _ = F.map ((q' ≫ s) ≫ g + π ≫ t) ≫ u.π := by
                  rw [F.map_add, F.map_comp (q' ≫ s) g, F.map_comp π t]
              _ = F.map (𝟙 W) ≫ u.π := by rw [hsplit]
              _ = u.π := by rw [F.map_id, id_comp]
          · let m' : F.obj (ModuleCat.of ℚ (W ⧸ I)) ⟶ u.pt := m
            change m' = F.map t ≫ u.π
            have hm' : F.map π ≫ m' = u.π := hm
            rw [← hm', ← assoc, ← F.map_comp, htπ, F.map_id, id_comp]
        exact preservesColimit_of_preserves_colimit_cocone (ModuleCat.cokernelIsColimit g)
          (((ModuleCat.cokernelCocone g).isColimitMapCoconeEquiv F).symm hc) }

private instance : ev0.Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private instance : ev1.Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private lemma ev0_preservesHomology : ev0.PreservesHomology := by
  refine
    { preservesKernels := fun {X Y} f => by
        have := isQCohP1.preservesKernels_ι f
        have : PreservesLimit ((parallelPair f 0 ⋙ isQCohP1.ι) ⋙
            PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u0))
            (ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ)) :=
          ModuleCat.preservesLimit_restrictScalars (Polynomial.C : ℚ →+* PolyQ) _
        have : PreservesLimit (parallelPair f 0 ⋙ isQCohP1.ι)
            (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u0) ⋙
              ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ)) :=
          Limits.comp_preservesLimit (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u0))
            (ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ))
        dsimp only [ev0]
        exact Limits.comp_preservesLimit isQCohP1.ι _
      preservesCokernels := fun {X Y} f => by
        have := isQCohP1.preservesCokernels_ι f
        have : PreservesColimit ((parallelPair f 0 ⋙ isQCohP1.ι) ⋙
            PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u0))
            (ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ)) :=
          ModuleCat.preservesColimit_restrictScalars (Polynomial.C : ℚ →+* PolyQ) _
        have : PreservesColimit (parallelPair f 0 ⋙ isQCohP1.ι)
            (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u0) ⋙
              ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ)) :=
          Limits.comp_preservesColimit (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u0))
            (ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ))
        dsimp only [ev0]
        exact Limits.comp_preservesColimit isQCohP1.ι _ }

private lemma ev1_preservesHomology : ev1.PreservesHomology := by
  refine
    { preservesKernels := fun {X Y} f => by
        have := isQCohP1.preservesKernels_ι f
        have : PreservesLimit ((parallelPair f 0 ⋙ isQCohP1.ι) ⋙
            PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u1))
            (ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ)) :=
          ModuleCat.preservesLimit_restrictScalars (Polynomial.C : ℚ →+* PolyQ) _
        have : PreservesLimit (parallelPair f 0 ⋙ isQCohP1.ι)
            (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u1) ⋙
              ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ)) :=
          Limits.comp_preservesLimit (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u1))
            (ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ))
        dsimp only [ev1]
        exact Limits.comp_preservesLimit isQCohP1.ι _
      preservesCokernels := fun {X Y} f => by
        have := isQCohP1.preservesCokernels_ι f
        have : PreservesColimit ((parallelPair f 0 ⋙ isQCohP1.ι) ⋙
            PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u1))
            (ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ)) :=
          ModuleCat.preservesColimit_restrictScalars (Polynomial.C : ℚ →+* PolyQ) _
        have : PreservesColimit (parallelPair f 0 ⋙ isQCohP1.ι)
            (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u1) ⋙
              ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ)) :=
          Limits.comp_preservesColimit (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u1))
            (ModuleCat.restrictScalars (Polynomial.C : ℚ →+* PolyQ))
        dsimp only [ev1]
        exact Limits.comp_preservesColimit isQCohP1.ι _ }

private lemma ev01_preservesHomology : ev01.PreservesHomology := by
  refine
    { preservesKernels := fun {X Y} f => by
        have := isQCohP1.preservesKernels_ι f
        have : PreservesLimit ((parallelPair f 0 ⋙ isQCohP1.ι) ⋙
            PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u01))
            (ModuleCat.restrictScalars (LaurentPolynomial.C : ℚ →+* LaurQ)) :=
          ModuleCat.preservesLimit_restrictScalars (LaurentPolynomial.C : ℚ →+* LaurQ) _
        have : PreservesLimit (parallelPair f 0 ⋙ isQCohP1.ι)
            (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u01) ⋙
              ModuleCat.restrictScalars (LaurentPolynomial.C : ℚ →+* LaurQ)) :=
          Limits.comp_preservesLimit (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u01))
            (ModuleCat.restrictScalars (LaurentPolynomial.C : ℚ →+* LaurQ))
        dsimp only [ev01]
        exact Limits.comp_preservesLimit isQCohP1.ι _
      preservesCokernels := fun {X Y} f => by
        have := isQCohP1.preservesCokernels_ι f
        have : PreservesColimit ((parallelPair f 0 ⋙ isQCohP1.ι) ⋙
            PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u01))
            (ModuleCat.restrictScalars (LaurentPolynomial.C : ℚ →+* LaurQ)) :=
          ModuleCat.preservesColimit_restrictScalars (LaurentPolynomial.C : ℚ →+* LaurQ) _
        have : PreservesColimit (parallelPair f 0 ⋙ isQCohP1.ι)
            (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u01) ⋙
              ModuleCat.restrictScalars (LaurentPolynomial.C : ℚ →+* LaurQ)) :=
          Limits.comp_preservesColimit (PresheafOfModules.evaluation p1RingPresheaf (op Cover3.u01))
            (ModuleCat.restrictScalars (LaurentPolynomial.C : ℚ →+* LaurQ))
        dsimp only [ev01]
        exact Limits.comp_preservesColimit isQCohP1.ι _ }

private lemma ev01Pair_preservesHomology : ev01Pair.PreservesHomology := by
  refine
    { preservesKernels := fun {X Y} f => by
        have := ev0_preservesHomology.preservesKernels f
        have := ev1_preservesHomology.preservesKernels f
        have h0 := KernelFork.mapIsLimit (KernelFork.ofι (kernel.ι f) (kernel.condition f))
          (kernelIsKernel f) ev0
        have h1 := KernelFork.mapIsLimit (KernelFork.ofι (kernel.ι f) (kernel.condition f))
          (kernelIsKernel f) ev1
        obtain ⟨hinj0, hmem0⟩ := kernelFork_inj_and_mem h0
        obtain ⟨hinj1, hmem1⟩ := kernelFork_inj_and_mem h1
        have hlim : IsLimit (KernelFork.ofι (ev01Pair.map (kernel.ι f))
            (by rw [← ev01Pair.map_comp, kernel.condition, ev01Pair.map_zero])) := by
          refine ModuleCat.isLimitKernelFork (ev01Pair.map (kernel.ι f)) (ev01Pair.map f) ?_ ?_
          · intro p
            constructor
            · intro hp
              obtain ⟨z0, hz0⟩ := hmem0 p.1 (congrArg Prod.fst hp)
              obtain ⟨z1, hz1⟩ := hmem1 p.2 (congrArg Prod.snd hp)
              exact ⟨(z0, z1), Prod.ext hz0 hz1⟩
            · rintro ⟨z, rfl⟩
              have hc : ev01Pair.map (kernel.ι f) ≫ ev01Pair.map f = 0 := by
                rw [← ev01Pair.map_comp, kernel.condition, ev01Pair.map_zero]
              exact congrArg (fun u : ev01Pair.obj (kernel f) ⟶ ev01Pair.obj Y => u z) hc
          · intro p₁ p₂ hp
            exact Prod.ext (hinj0 (congrArg Prod.fst hp)) (hinj1 (congrArg Prod.snd hp))
        exact preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
          (((KernelFork.ofι (kernel.ι f) (kernel.condition f)).isLimitMapConeEquiv
            ev01Pair).symm hlim)
      preservesCokernels := fun {X Y} f => by
        have := ev0_preservesHomology.preservesCokernels f
        have := ev1_preservesHomology.preservesCokernels f
        have h0 := CokernelCofork.mapIsColimit
          (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))
          (cokernelIsCokernel f) ev0
        have h1 := CokernelCofork.mapIsColimit
          (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))
          (cokernelIsCokernel f) ev1
        obtain ⟨hsurj0, hker0⟩ := cokernelCofork_surj_and_ker h0
        obtain ⟨hsurj1, hker1⟩ := cokernelCofork_surj_and_ker h1
        have hcolim : IsColimit (CokernelCofork.ofπ (ev01Pair.map (cokernel.π f))
            (by rw [← ev01Pair.map_comp, cokernel.condition, ev01Pair.map_zero])) := by
          refine ModuleCat.isColimitCokernelCofork
            (ev01Pair.map f) (ev01Pair.map (cokernel.π f)) ?_ ?_
          · intro p
            constructor
            · intro hp
              obtain ⟨x0, hx0⟩ := hker0 p.1 (congrArg Prod.fst hp)
              obtain ⟨x1, hx1⟩ := hker1 p.2 (congrArg Prod.snd hp)
              exact ⟨(x0, x1), Prod.ext hx0 hx1⟩
            · rintro ⟨x, rfl⟩
              have hc : ev01Pair.map f ≫ ev01Pair.map (cokernel.π f) = 0 := by
                rw [← ev01Pair.map_comp, cokernel.condition, ev01Pair.map_zero]
              exact congrArg (fun u : ev01Pair.obj X ⟶ ev01Pair.obj (cokernel f) => u x) hc
          · intro p
            obtain ⟨y0, hy0⟩ := hsurj0 p.1
            obtain ⟨y1, hy1⟩ := hsurj1 p.2
            exact ⟨(y0, y1), Prod.ext hy0 hy1⟩
        exact preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
          (((CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)).isColimitMapCoconeEquiv
            ev01Pair).symm hcolim) }

private lemma quasiIso_cechFunctor_map [HasDerivedCategory.{1} QCohP1]
    [HasDerivedCategory.{1} (ModuleCat.{0} ℚ)]
    {F F' : CochainComplex QCohP1 ℤ} (f : F ⟶ F') [QuasiIso f] :
    QuasiIso (cechFunctor.map f) := by
  have := ev01_preservesHomology
  have := ev01Pair_preservesHomology
  let a := (ev01Pair.mapHomologicalComplex (ComplexShape.up ℤ)).map f
  let b := (ev01.mapHomologicalComplex (ComplexShape.up ℤ)).map f
  have hcomm : cechComplexDiff F ≫ b = a ≫ cechComplexDiff F' :=
    (cechComplexDiffNat.naturality f).symm
  let m := CochainComplex.mappingCone.map (cechComplexDiff F) (cechComplexDiff F') a b hcomm
  have ha : QuasiIso a := inferInstance
  have hb : QuasiIso b := inferInstance
  have hm : QuasiIso m := by
    rw [quasiIso_iff_isIso_Q]
    let φh := CochainComplex.mappingCone.trianglehMapOfHomotopy (Homotopy.ofEq hcomm)
    let φ := DerivedCategory.Qh.mapTriangle.map φh
    have h1 : IsIso φ.hom₁ := (quasiIso_iff_isIso_Q a).mp ha
    have h2 : IsIso φ.hom₂ := (quasiIso_iff_isIso_Q b).mp hb
    have h3 : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ
      (DerivedCategory.Qh.map_distinguished _
        (HomotopyCategory.mappingCone_triangleh_distinguished _))
      (DerivedCategory.Qh.map_distinguished _
        (HomotopyCategory.mappingCone_triangleh_distinguished _))
      h1 h2
    have hmeq : m = CochainComplex.mappingCone.mapOfHomotopy (Homotopy.ofEq hcomm) :=
      CochainComplex.mappingCone.map_eq_mapOfHomotopy _ _ _ _ hcomm
    rw [hmeq]
    exact h3
  change QuasiIso ((shiftFunctor (CochainComplex (ModuleCat.{0} ℚ) ℤ) (-1 : ℤ)).map m)
  rw [quasiIso_iff_isIso_Q]
  have : IsIso (DerivedCategory.Q.map m) := (quasiIso_iff_isIso_Q m).mp hm
  have hcommShift := (DerivedCategory.Q.commShiftIso (-1 : ℤ)).hom.naturality m
  dsimp only [Functor.comp_map] at hcommShift
  have : IsIso ((shiftFunctor (DerivedCategory (ModuleCat.{0} ℚ)) (-1 : ℤ)).map
      (DerivedCategory.Q.map m)) := inferInstance
  have hEq : DerivedCategory.Q.map ((shiftFunctor _ (-1 : ℤ)).map m) =
      (DerivedCategory.Q.commShiftIso (-1 : ℤ)).hom.app _ ≫
        (shiftFunctor _ (-1 : ℤ)).map (DerivedCategory.Q.map m) ≫
        (DerivedCategory.Q.commShiftIso (-1 : ℤ)).inv.app _ := by
    rw [← assoc, ← hcommShift, assoc, Iso.hom_inv_id_app, comp_id]
  rw [hEq]
  infer_instance

private lemma prod2_shortExact (A B : QCohP1) :
    (ShortComplex.mk (prod2Inl A B) (prod2Snd A B) (by
      apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext
      intro x; rfl)).ShortExact := by
  let S := ShortComplex.mk (prod2Inl A B) (prod2Snd A B) (by
    apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro x; rfl)
  have hSplit : S.Splitting :=
    { r := prod2Fst A B
      s := prod2Inr A B
      f_r := by apply ObjectProperty.hom_ext; ext1 U; rfl
      s_g := by apply ObjectProperty.hom_ext; ext1 U; rfl
      id := by
        apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext
        intro p; exact Prod.ext (add_zero _) (zero_add _) }
  exact hSplit.shortExact

/-- The short exact sequence `0 -> J012(V) -> GFun(V) -> (J01(V))[1] -> 0`. -/
private noncomputable def sesGFun (V : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    ShortComplex (CochainComplex QCohP1 ℤ) :=
  let i₁ : (J012.mapHomologicalComplex (ComplexShape.up ℤ)).obj V ⟶ GFun.obj V :=
    { f := fun n => prod2Inl (J012.obj (V.X n)) (J01.obj (V.X (n + 1)))
      comm' := fun i j hij => by
        change i + 1 = j at hij; subst hij
        dsimp [GFun, GObj]; rw [if_pos rfl]
        apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext
        intro a
        refine Prod.ext ?_ ?_
        · change (J012.map (V.d i (i + 1))).hom.app U a +
            (rhoPair.app (V.X (i + 1))).hom.app U 0 = _
          rw [((rhoPair.app _).hom.app U).hom.map_zero, add_zero]; rfl
        · change -((J01.map (V.d (i + 1) (i + 1 + 1))).hom.app U 0) = 0
          rw [((J01.map _).hom.app U).hom.map_zero, neg_zero] }
  let p₂ : GFun.obj V ⟶
      (shiftFunctor (CochainComplex QCohP1 ℤ) (1 : ℤ)).obj
        ((J01.mapHomologicalComplex (ComplexShape.up ℤ)).obj V) :=
    { f := fun n => prod2Snd (J012.obj (V.X n)) (J01.obj (V.X (n + 1)))
      comm' := fun i j hij => by
        change i + 1 = j at hij; subst hij
        dsimp [GFun, GObj]; rw [if_pos rfl]
        change prod2Snd _ _ ≫ ((1 : ℤ).negOnePow • J01.map (V.d (i + 1) (i + 1 + 1))) =
          prod2Lift _ _ ≫ prod2Snd _ _
        rw [prod2Lift_snd, Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.comp_neg] }
  ShortComplex.mk i₁ p₂
    (by
      apply HomologicalComplex.hom_ext; intro n
      apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext
      intro a; rfl)

private lemma sesGFun_shortExact (V : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    (sesGFun V).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  exact prod2_shortExact (J012.obj (V.X n)) (J01.obj (V.X (n + 1)))

private lemma quasiIso_GFun_map [HasDerivedCategory.{1} QCohP1]
    {V W : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : V ⟶ W) [QuasiIso f] :
    QuasiIso (GFun.map f) := by
  have : J012.PreservesHomology := preservesHomology_of_moduleCatQ J012
  have : J01.PreservesHomology := preservesHomology_of_moduleCatQ J01
  let τ : sesGFun V ⟶ sesGFun W :=
    { τ₁ := (J012.mapHomologicalComplex (ComplexShape.up ℤ)).map f
      τ₂ := GFun.map f
      τ₃ := (shiftFunctor (CochainComplex QCohP1 ℤ) (1 : ℤ)).map
        ((J01.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      comm₁₂ := by
        apply HomologicalComplex.hom_ext; intro n
        apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext
        intro a; exact Prod.ext rfl ((J01.map (f.f (n + 1))).hom.app U).hom.map_zero.symm
      comm₂₃ := by
        apply HomologicalComplex.hom_ext; intro n
        apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext
        intro p; rfl }
  have h1 : QuasiIso τ.τ₁ := by
    change QuasiIso ((J012.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
    infer_instance
  have h3 : QuasiIso τ.τ₃ := by
    change QuasiIso ((shiftFunctor _ (1 : ℤ)).map ((J01.mapHomologicalComplex _).map f))
    rw [quasiIso_iff_isIso_Q]
    have : IsIso (DerivedCategory.Q.map ((J01.mapHomologicalComplex _).map f)) :=
      (quasiIso_iff_isIso_Q _).mp inferInstance
    have hcomm := (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.naturality
      ((J01.mapHomologicalComplex _).map f)
    dsimp only [Functor.comp_map] at hcomm
    have hEq : DerivedCategory.Q.map ((shiftFunctor _ (1 : ℤ)).map
        ((J01.mapHomologicalComplex _).map f)) =
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app _ ≫
          (shiftFunctor _ (1 : ℤ)).map
            (DerivedCategory.Q.map ((J01.mapHomologicalComplex _).map f)) ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app _ := by
      rw [← assoc, ← hcomm, assoc, Iso.hom_inv_id_app, comp_id]
    rw [hEq]
    infer_instance
  exact quasiIso_of_ses_middle (sesGFun_shortExact V) (sesGFun_shortExact W) τ

/-! ### Step B6: Surjectivity of `rhoPair.app Q` on all 3 charts and LHS = 0 vs RHS ≠ 0 -/

/-- Build a `Q`-linear functional `Q[T, T^{-1}] ->_Q Q` from coefficients `c : Z -> Q`. -/
private noncomputable def mkLaurentFunc (c : ℤ → ℚ) : CoindLaurent (ModuleCat.of ℚ ℚ) :=
  ⟨{ toFun := fun f => Finsupp.linearCombination ℚ c f.coeff
     map_add' := fun f g => by rw [AddMonoidAlgebra.coeff_add, map_add]
     map_smul' := fun a f => by
       have hsm : (a • f).coeff = a • f.coeff := rfl
       rw [hsm, map_smul]; rfl }⟩

private lemma mkLaurentFunc_T (c : ℤ → ℚ) (n : ℤ) :
    (mkLaurentFunc c).toFun (LaurentPolynomial.T n) = c n := by
  change Finsupp.linearCombination ℚ c (LaurentPolynomial.T n : LaurQ).coeff = c n
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
    smul_eq_mul, one_mul]

private lemma coindPoly_smul_submonoid_apply {V : ModuleCat.{0} ℚ} (u s : SX)
    (a : CoindPoly V) (q : PolyQ) :
    (u • (s • a)).toFun q = a.toFun (s.1 * (u.1 * q)) := rfl

private lemma coindPoly_ext_X_pow {a b : CoindPoly (ModuleCat.of ℚ ℚ)}
    (h : ∀ n : ℕ, a.toFun (Polynomial.X ^ n) = b.toFun (Polynomial.X ^ n)) : a = b := by
  cases a with | mk la =>
  cases b with | mk lb =>
  apply congrArg CoindPoly.mk
  apply LinearMap.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul, h n]

private lemma p1Chart1Hom_X_pow (n : ℕ) :
    p1Chart1Hom (Polynomial.X ^ n) = LaurentPolynomial.T (-(n : ℤ)) := by
  rw [map_pow, p1Chart1Hom_X, LaurentPolynomial.T_pow, mul_neg, mul_one]

/-- `rhoPair.app Q : J01(Q) -> J0(Q) × J1(Q)` is an epimorphism in `QCohP1`. -/
private lemma epi_rhoPair_Q : Epi (rhoPair.app (ModuleCat.of ℚ ℚ)) := by
  let Q0 := ModuleCat.of ℚ ℚ
  have hsurj : ∀ U : Cover3ᵒᵖ, Function.Surjective ((rhoPair.app Q0).hom.app U).hom := by
    rintro ⟨U⟩
    cases U
    · -- Chart u0: `(d0, y1) ∈ CoindPoly Q × Loc1 Q`
      rintro ⟨d0, ⟨y1⟩⟩
      induction y1 using LocalizedModule.induction_on with | h d1 s =>
      obtain ⟨N, hN⟩ := s.2
      let c : ℤ → ℚ := fun k =>
        if 0 ≤ k then d0.toFun (Polynomial.X ^ k.toNat)
        else if k ≤ -((N + 1 : ℕ) : ℤ) then -(d1.toFun (Polynomial.X ^ ((-k - N).toNat)))
        else 0
      refine ⟨mkLaurentFunc c, Prod.ext ?_ ?_⟩
      · apply coindPoly_ext_X_pow
        intro n
        change (mkLaurentFunc c).toFun (p1Chart0Hom (Polynomial.X ^ n)) =
          d0.toFun (Polynomial.X ^ n)
        rw [p1Chart0Hom, Polynomial.toLaurent_X_pow, mkLaurentFunc_T]
        simp [c]
      · apply congrArg Loc1.mk
        change -LocalizedModule.mk ⟨(mkLaurentFunc c).toFun.comp p1Chart1Lin⟩ 1 =
          LocalizedModule.mk d1 s
        rw [← LocalizedModule.mk_neg, LocalizedModule.mk_eq]
        refine ⟨⟨Polynomial.X, 1, pow_one _⟩, ?_⟩
        apply coindPoly_ext_X_pow
        intro m
        rw [coindPoly_smul_submonoid_apply, coindPoly_smul_submonoid_apply]
        change -((mkLaurentFunc c).toFun (p1Chart1Hom (s.1 * (Polynomial.X * Polynomial.X ^ m)))) =
          d1.toFun (1 * (Polynomial.X * Polynomial.X ^ m))
        rw [← hN, one_mul, ← pow_succ', ← pow_add, p1Chart1Hom_X_pow, mkLaurentFunc_T]
        have hk1 : ¬ (0 : ℤ) ≤ -((N + (m + 1) : ℕ) : ℤ) := by omega
        have hk2 : -((N + (m + 1) : ℕ) : ℤ) ≤ -((N + 1 : ℕ) : ℤ) := by omega
        have htoNat : (((N + (m + 1) : ℕ) : ℤ) - (N : ℤ)).toNat = m + 1 := by omega
        simp only [c, hk1, hk2, ↓reduceIte, neg_neg, htoNat]
    · -- Chart u1: `(y0, d1) ∈ Loc0 Q × CoindPoly Q`
      rintro ⟨⟨y0⟩, d1⟩
      induction y0 using LocalizedModule.induction_on with | h d0 s =>
      obtain ⟨N, hN⟩ := s.2
      let c : ℤ → ℚ := fun k =>
        if k ≤ 0 then -(d1.toFun (Polynomial.X ^ (-k).toNat))
        else if ((N + 1 : ℕ) : ℤ) ≤ k then d0.toFun (Polynomial.X ^ (k - N).toNat)
        else 0
      refine ⟨mkLaurentFunc c, Prod.ext ?_ ?_⟩
      · apply congrArg Loc0.mk
        change LocalizedModule.mk ⟨(mkLaurentFunc c).toFun.comp p1Chart0Lin⟩ 1 =
          LocalizedModule.mk d0 s
        rw [LocalizedModule.mk_eq]
        refine ⟨⟨Polynomial.X, 1, pow_one _⟩, ?_⟩
        apply coindPoly_ext_X_pow
        intro m
        rw [coindPoly_smul_submonoid_apply, coindPoly_smul_submonoid_apply]
        change (mkLaurentFunc c).toFun (p1Chart0Hom (s.1 * (Polynomial.X * Polynomial.X ^ m))) =
          d0.toFun (1 * (Polynomial.X * Polynomial.X ^ m))
        rw [← hN, one_mul, ← pow_succ', ← pow_add, p1Chart0Hom, Polynomial.toLaurent_X_pow,
          mkLaurentFunc_T]
        have hk1 : ¬ ((N + (m + 1) : ℕ) : ℤ) ≤ 0 := by omega
        have hk2 : ((N + 1 : ℕ) : ℤ) ≤ ((N + (m + 1) : ℕ) : ℤ) := by omega
        have htoNat : (((N + (m + 1) : ℕ) : ℤ) - (N : ℤ)).toNat = m + 1 := by omega
        simp only [c, hk1, hk2, ↓reduceIte, htoNat]
      · apply coindPoly_ext_X_pow
        intro n
        change -((mkLaurentFunc c).toFun (p1Chart1Hom (Polynomial.X ^ n))) =
          d1.toFun (Polynomial.X ^ n)
        rw [p1Chart1Hom_X_pow, mkLaurentFunc_T]
        have hk : -((n : ℤ)) ≤ 0 := by omega
        simp [c, hk]
    · -- Chart u01: `(y0, y1) ∈ Loc0 Q × Loc1 Q`
      rintro ⟨⟨y0⟩, ⟨y1⟩⟩
      induction y0 using LocalizedModule.induction_on with | h d0 s0 =>
      induction y1 using LocalizedModule.induction_on with | h d1 s1 =>
      obtain ⟨N0, hN0⟩ := s0.2
      obtain ⟨N1, hN1⟩ := s1.2
      let c : ℤ → ℚ := fun k =>
        if ((N0 + 1 : ℕ) : ℤ) ≤ k then d0.toFun (Polynomial.X ^ (k - N0).toNat)
        else if k ≤ -((N1 + 1 : ℕ) : ℤ) then -(d1.toFun (Polynomial.X ^ (-k - N1).toNat))
        else 0
      refine ⟨mkLaurentFunc c, Prod.ext ?_ ?_⟩
      · apply congrArg Loc0.mk
        change LocalizedModule.mk ⟨(mkLaurentFunc c).toFun.comp p1Chart0Lin⟩ 1 =
          LocalizedModule.mk d0 s0
        rw [LocalizedModule.mk_eq]
        refine ⟨⟨Polynomial.X, 1, pow_one _⟩, ?_⟩
        apply coindPoly_ext_X_pow
        intro m
        rw [coindPoly_smul_submonoid_apply, coindPoly_smul_submonoid_apply]
        change (mkLaurentFunc c).toFun (p1Chart0Hom (s0.1 * (Polynomial.X * Polynomial.X ^ m))) =
          d0.toFun (1 * (Polynomial.X * Polynomial.X ^ m))
        rw [← hN0, one_mul, ← pow_succ', ← pow_add, p1Chart0Hom, Polynomial.toLaurent_X_pow,
          mkLaurentFunc_T]
        have hk1 : ((N0 + 1 : ℕ) : ℤ) ≤ ((N0 + (m + 1) : ℕ) : ℤ) := by omega
        have htoNat : (((N0 + (m + 1) : ℕ) : ℤ) - (N0 : ℤ)).toNat = m + 1 := by omega
        simp only [c, hk1, ↓reduceIte, htoNat]
      · apply congrArg Loc1.mk
        change -LocalizedModule.mk ⟨(mkLaurentFunc c).toFun.comp p1Chart1Lin⟩ 1 =
          LocalizedModule.mk d1 s1
        rw [← LocalizedModule.mk_neg, LocalizedModule.mk_eq]
        refine ⟨⟨Polynomial.X, 1, pow_one _⟩, ?_⟩
        apply coindPoly_ext_X_pow
        intro m
        rw [coindPoly_smul_submonoid_apply, coindPoly_smul_submonoid_apply]
        change -((mkLaurentFunc c).toFun (p1Chart1Hom (s1.1 * (Polynomial.X * Polynomial.X ^ m)))) =
          d1.toFun (1 * (Polynomial.X * Polynomial.X ^ m))
        rw [← hN1, one_mul, ← pow_succ', ← pow_add, p1Chart1Hom_X_pow, mkLaurentFunc_T]
        have hk1 : ¬ ((N0 + 1 : ℕ) : ℤ) ≤ -((N1 + (m + 1) : ℕ) : ℤ) := by omega
        have hk2 : -((N1 + (m + 1) : ℕ) : ℤ) ≤ -((N1 + 1 : ℕ) : ℤ) := by omega
        have htoNat : (((N1 + (m + 1) : ℕ) : ℤ) - (N1 : ℤ)).toNat = m + 1 := by omega
        simp only [c, hk1, hk2, ↓reduceIte, neg_neg, htoNat]
  refine ⟨fun {Z} g₁ g₂ hg => ?_⟩
  apply ObjectProperty.hom_ext; ext1 U
  have : Epi ((rhoPair.app Q0).hom.app U) := (ModuleCat.epi_iff_surjective _).mpr (hsurj U)
  have hU : (rhoPair.app Q0).hom.app U ≫ g₁.hom.app U = (rhoPair.app Q0).hom.app U ≫ g₂.hom.app U :=
    congrArg (fun u : J01.obj Q0 ⟶ Z => u.hom.app U) hg
  exact (cancel_epi _).mp hU

private lemma isZero_homology_zero_GFun_singleQ :
    IsZero ((GFun.obj ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj
      (ModuleCat.of ℚ ℚ))).homology 0) := by
  let Q0 := ModuleCat.of ℚ ℚ
  let S0 := (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q0
  let G := GFun.obj S0
  have hX1 : IsZero (S0.X 1) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q0 1 (by omega)
  have hXneg1 : IsZero (S0.X (-1)) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q0 (-1) (by omega)
  have hGX1 : IsZero (G.X 1) := by
    have hX2 : IsZero (S0.X 2) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q0 2 (by omega)
    have h1 : IsZero (J012.obj (S0.X 1)) := J012.map_isZero hX1
    have h2 : IsZero (J01.obj (S0.X (1 + 1))) := J01.map_isZero hX2
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    have hz1 := congrArg (fun u : J012.obj (S0.X 1) ⟶ _ => u.hom.app U p.1) (h1.eq_of_src (𝟙 _) 0)
    have hz2 := congrArg (fun u : J01.obj (S0.X 2) ⟶ _ => u.hom.app U p.2) (h2.eq_of_src (𝟙 _) 0)
    exact Prod.ext hz1 hz2
  have hEpi : Epi (G.d (-1) 0) := by
    have e0 : S0.X 0 ≅ Q0 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q0
    have hZ01 : IsZero (J01.obj (S0.X (0 + 1))) := J01.map_isZero hX1
    have : Epi (rhoPair.app Q0) := epi_rhoPair_Q
    have : IsIso (prod2Inl (J012.obj (S0.X 0)) (J01.obj (S0.X (0 + 1)))) :=
      ⟨⟨prod2Fst _ _,
        by apply ObjectProperty.hom_ext; ext1 U; rfl,
        by
          apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext
          intro p
          refine Prod.ext rfl ?_
          have hz := congrArg (fun u : J01.obj (S0.X (0 + 1)) ⟶ _ => u.hom.app U p.2)
            (hZ01.eq_of_src (𝟙 _) 0)
          exact hz.symm⟩⟩
    have hfac : prod2Inr (J012.obj (S0.X (-1))) (J01.obj (S0.X 0)) ≫ G.d (-1) 0 =
        J01.map e0.hom ≫ rhoPair.app Q0 ≫ J012.map e0.inv ≫
          prod2Inl (J012.obj (S0.X 0)) (J01.obj (S0.X (0 + 1))) := by
      dsimp [G, GFun, GObj]
      apply ObjectProperty.hom_ext; ext1 U; apply ModuleCat.hom_ext; apply LinearMap.ext; intro b
      have h0eq : (J012.map (S0.d (-1) 0)).hom.app U 0 = 0 :=
        ((J012.map _).hom.app U).hom.map_zero
      refine Prod.ext ?_ ?_
      · change (J012.map (S0.d (-1) 0)).hom.app U 0 +
            ((rhoPair.app (S0.X 0) ≫ 𝟙 _).hom.app U b) =
          ((J01.map e0.hom ≫ rhoPair.app Q0) ≫ J012.map e0.inv).hom.app U b
        rw [h0eq, zero_add, comp_id, rhoPair.naturality e0.hom, assoc, ← J012.map_comp,
          e0.hom_inv_id, J012.map_id, comp_id]
      · have hz := congrArg (fun u : J01.obj (S0.X (0 + 1)) ⟶ _ =>
            u.hom.app U (-((J01.map (S0.d 0 1)).hom.app U b)))
          (hZ01.eq_of_src (𝟙 _) 0)
        exact hz
    have hE1 : Epi (J012.map e0.inv ≫ prod2Inl (J012.obj (S0.X 0)) (J01.obj (S0.X (0 + 1)))) :=
      epi_comp _ _
    have hE2 : Epi (rhoPair.app Q0 ≫ J012.map e0.inv ≫
        prod2Inl (J012.obj (S0.X 0)) (J01.obj (S0.X (0 + 1)))) := epi_comp _ _
    have hE3 : Epi (J01.map e0.hom ≫ rhoPair.app Q0 ≫ J012.map e0.inv ≫
        prod2Inl (J012.obj (S0.X 0)) (J01.obj (S0.X (0 + 1)))) := epi_comp _ _
    have : Epi (prod2Inr (J012.obj (S0.X (-1))) (J01.obj (S0.X 0)) ≫ G.d (-1) 0) := by
      rw [hfac]; exact hE3
    exact epi_of_epi (prod2Inr (J012.obj (S0.X (-1))) (J01.obj (S0.X 0))) (G.d (-1) 0)
  have hsc' : (G.sc' (-1) 0 1).Exact := by
    rw [ShortComplex.exact_iff_epi _ (hGX1.eq_of_tgt _ _)]
    exact hEpi
  have hsc : (G.sc 0).Exact :=
    (ShortComplex.exact_iff_of_iso (G.isoSc' (-1) 0 1 (by simp) (by simp))).mpr hsc'
  exact (ShortComplex.exact_iff_isZero_homology _).mp hsc

/-- Non-vanishing of `H^0(internalHomComplex Q (cechFunctor(O_{P^1}[0])) Q[0])`. -/
private lemma not_isZero_homology_zero_RHom_P1 :
    ¬ IsZero ((internalHomComplex ℚ
        (cechFunctor.obj ((CochainComplex.singleFunctor QCohP1 0).obj
          ⟨PresheafOfModules.unit p1RingPresheaf, hO_isQCohP1⟩))
        ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj
          (ModuleCat.of ℚ ℚ))).homology 0) := by
  let O0 : QCohP1 := ⟨PresheafOfModules.unit p1RingPresheaf, hO_isQCohP1⟩
  let F := (CochainComplex.singleFunctor QCohP1 0).obj O0
  let Q0 := ModuleCat.of ℚ ℚ
  let Y := (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q0
  let φ := cechComplexDiff F
  let C : CochainComplex (ModuleCat.{0} ℚ) ℤ := CochainComplex.mappingCocone φ
  let H := internalHomComplex ℚ C Y
  let K := (ev01Pair.mapHomologicalComplex (ComplexShape.up ℤ)).obj F
  let L := (ev01.mapHomologicalComplex (ComplexShape.up ℤ)).obj F
  -- Step 1: Chain map `jK : Y ⟶ K` sending `r : Q` in degree 0 to `(C r, C r)`.
  have eF0 : F.X 0 ≅ O0 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O0
  have eY0 : Y.X 0 ≅ Q0 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q0
  let diag0 : Q0 ⟶ ev01Pair.obj O0 :=
    ModuleCat.ofHom
      { toFun := fun r => (Polynomial.C r, Polynomial.C r)
        map_add' := fun r₁ r₂ => Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun a r => by
          refine Prod.ext ?_ ?_
          · change Polynomial.C (a * r) = Polynomial.C a * Polynomial.C r; rw [map_mul]
          · change Polynomial.C (a * r) = Polynomial.C a * Polynomial.C r; rw [map_mul] }
  let jK0 : Y.X 0 ⟶ K.X 0 := eY0.hom ≫ diag0 ≫ ev01Pair.map eF0.inv
  let jK : Y ⟶ K :=
    { f := fun n =>
        if h : n = 0 then eqToHom (by rw [h]) ≫ jK0 ≫ eqToHom (by rw [h]) else 0
      comm' := fun i j hij => by
        change i + 1 = j at hij
        by_cases hi : i = 0
        · subst hi
          have hj : j ≠ 0 := by omega
          rw [dif_pos rfl, dif_neg hj, comp_zero]
          have hK1 : IsZero (K.X j) := ev01Pair.map_isZero
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 O0 j hj)
          exact hK1.eq_of_tgt _ _
        · rw [dif_neg hi, zero_comp]
          have hYi : IsZero (Y.X i) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q0 i hi
          exact (hYi.eq_of_src _ _).symm }
  have hjKφ : jK ≫ φ = 0 := by
    apply HomologicalComplex.hom_ext; intro n
    by_cases hn : n = 0
    · subst hn
      dsimp [jK, jK0, φ, cechComplexDiff]
      rw [id_comp, comp_id]
      erw [assoc, assoc]
      have h0 : diag0 ≫ ev01Pair.map eF0.inv ≫ cechNatTrans.app (F.X 0) = 0 := by
        rw [cechNatTrans.naturality eF0.inv, ← assoc]
        have hdiag : diag0 ≫ cechNatTrans.app O0 = 0 := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
          change p1Chart0Hom (Polynomial.C r) - p1Chart1Hom (Polynomial.C r) = 0
          rw [p1Chart0Hom, Polynomial.toLaurent_C, p1Chart1Hom_C, sub_self]
        rw [hdiag, zero_comp]
      erw [h0, comp_zero]
    · dsimp [jK]; rw [dif_neg hn, zero_comp]
  let j : Y ⟶ CochainComplex.mappingCocone φ :=
    CochainComplex.mappingCocone.lift φ jK 0 (by simp [hjKφ])
  -- Step 2: Chain map `zMap : C ⟶ Y` sending `(p, q)` in degree 0 to `p.eval 0`.
  let eval0 : ev01Pair.obj O0 ⟶ Q0 :=
    ModuleCat.ofHom
      { toFun := fun p => Polynomial.eval 0 p.1
        map_add' := fun p q => Polynomial.eval_add
        map_smul' := fun a p => by
          let q : PolyQ := p.1
          change Polynomial.eval 0 (Polynomial.C a * q) = a * Polynomial.eval 0 q
          rw [Polynomial.eval_mul, Polynomial.eval_C] }
  let α0 : K.X 0 ⟶ Y.X 0 := ev01Pair.map eF0.hom ≫ eval0 ≫ eY0.inv
  let α : CochainComplex.HomComplex.Cochain K Y 0 :=
    CochainComplex.HomComplex.Cochain.ofHoms fun n =>
      if h : n = 0 then eqToHom (by rw [h]) ≫ α0 ≫ eqToHom (by rw [h]) else 0
  have hδα : CochainComplex.HomComplex.δ 0 1 α = 0 := by
    apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
    obtain rfl : q = p + 1 := by omega
    rw [CochainComplex.HomComplex.δ_v 0 1 (zero_add 1) α p (p + 1) rfl p (p + 1) (by omega) rfl,
      CochainComplex.HomComplex.Cochain.zero_v]
    by_cases hp : p = 0
    · subst hp
      have hY1 : IsZero (Y.X 1) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q0 1 (by omega)
      exact hY1.eq_of_tgt _ _
    · have hKp : IsZero (K.X p) := ev01Pair.map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 O0 p hp)
      exact hKp.eq_of_src _ _
  let zMap : CochainComplex.mappingCocone φ ⟶ Y :=
    CochainComplex.mappingCocone.desc φ α 0 (by simp [hδα])
  -- Step 3: Check `(j ≫ zMap).f 0` equals `𝟙 (Y.X 0)`!
  have hjz : (j ≫ zMap).f 0 = 𝟙 (Y.X 0) := by
    have hid := CochainComplex.mappingCocone.id_X φ 0 (-1) (by omega)
    calc (j ≫ zMap).f 0
        = j.f 0 ≫ 𝟙 ((CochainComplex.mappingCocone φ).X 0) ≫ zMap.f 0 := by rw [id_comp]; rfl
      _ = j.f 0 ≫ ((CochainComplex.mappingCocone.fst φ).f 0 ≫
            (CochainComplex.mappingCocone.inl φ).v 0 0 (add_zero 0) +
          (CochainComplex.mappingCocone.snd φ).v 0 (-1) (by omega) ≫
            (CochainComplex.mappingCocone.inr φ).1.v (-1) 0 (by omega)) ≫ zMap.f 0 := by rw [hid]
      _ = (j.f 0 ≫ (CochainComplex.mappingCocone.fst φ).f 0) ≫
            ((CochainComplex.mappingCocone.inl φ).v 0 0 (add_zero 0) ≫ zMap.f 0) +
          (j.f 0 ≫ (CochainComplex.mappingCocone.snd φ).v 0 (-1) (by omega)) ≫
            ((CochainComplex.mappingCocone.inr φ).1.v (-1) 0 (by omega) ≫ zMap.f 0) := by
          rw [Preadditive.add_comp, Preadditive.comp_add, assoc, assoc, assoc, assoc]
      _ = jK.f 0 ≫ α.v 0 0 (add_zero 0) + 0 ≫ 0 := by
          dsimp only [j, zMap]
          rw [CochainComplex.mappingCocone.lift_f_fst_f, CochainComplex.mappingCocone.inl_v_desc_f,
            CochainComplex.mappingCocone.lift_f_snd_v, CochainComplex.mappingCocone.inr_v_desc_f]
          rfl
      _ = eY0.hom ≫ (diag0 ≫ eval0) ≫ eY0.inv := by
          rw [comp_zero, add_zero]
          dsimp only [jK, α]
          rw [CochainComplex.HomComplex.Cochain.ofHoms_v, dif_pos rfl, dif_pos rfl]
          simp only [eqToHom_refl, id_comp, comp_id]
          dsimp only [jK0, α0]
          change eY0.hom ≫ (diag0 ≫ ev01Pair.map eF0.inv) ≫
              (ev01Pair.map eF0.hom ≫ eval0 ≫ eY0.inv) =
            eY0.hom ≫ (diag0 ≫ eval0) ≫ eY0.inv
          rw [assoc, assoc, ← ev01Pair.map_comp_assoc, eF0.inv_hom_id, ev01Pair.map_id, id_comp]
      _ = 𝟙 (Y.X 0) := by
          have hde : diag0 ≫ eval0 = 𝟙 Q0 := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
            exact Polynomial.eval_C
          rw [hde, id_comp, eY0.hom_inv_id]
  -- Step 4: Evaluate 0-cochains at `c0 := j.f 0 (eY0.inv 1)` and descend to `H.homology 0 ⟶ Q0`!
  let c0 : C.X 0 := j.f 0 (eY0.inv (1 : ℚ))
  have hc0 : C.d 0 1 c0 = 0 := by
    have hcomm := congrArg (fun u : Y.X 0 ⟶ C.X 1 => u (eY0.inv (1 : ℚ))) (j.comm 0 1)
    have hY1 : IsZero (Y.X 1) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q0 1 (by omega)
    have hd0 : Y.d 0 1 = 0 := hY1.eq_of_tgt _ _
    rw [hd0, zero_comp] at hcomm
    change (j.f 0 ≫ C.d 0 1) (eY0.inv (1 : ℚ)) = 0
    rw [hcomm]; rfl
  let S := H.sc' (-1) 0 1
  let ev : S.X₂ ⟶ Q0 :=
    ModuleCat.ofHom
      { toFun := fun z => eY0.hom (z.v 0 0 (add_zero 0) c0)
        map_add' := fun z₁ z₂ => by
          change eY0.hom (z₁.v 0 0 (add_zero 0) c0 + z₂.v 0 0 (add_zero 0) c0) = _
          exact eY0.hom.hom.map_add _ _
        map_smul' := fun r z => by
          change eY0.hom (r • z.v 0 0 (add_zero 0) c0) = r • eY0.hom (z.v 0 0 (add_zero 0) c0)
          exact eY0.hom.hom.map_smul _ _ }
  have hev_cob : S.f ≫ ev = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro w
    change eY0.hom ((CochainComplex.HomComplex.δ (-1) 0 w).v 0 0 (add_zero 0) c0) = 0
    rw [CochainComplex.HomComplex.δ_v (-1) 0 (by omega) w 0 0 (add_zero 0) (-1) 1 (by omega) rfl]
    have hYneg1 : IsZero (Y.X (-1)) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q0 (-1) (by omega)
    have hdneg : Y.d (-1) 0 = 0 := hYneg1.eq_of_src _ _
    rw [hdneg, comp_zero, zero_add]
    have h0p : Int.negOnePow (0 : ℤ) = 1 := rfl
    rw [h0p, one_smul]
    change eY0.hom (w.v 1 0 (by omega) (C.d 0 1 c0)) = 0
    rw [hc0, (w.v 1 0 (by omega)).hom.map_zero, eY0.hom.hom.map_zero]
  let z0 : S.X₂ := CochainComplex.HomComplex.Cochain.ofHom zMap
  have hz0_cyc : S.g z0 = 0 := CochainComplex.HomComplex.δ_ofHom zMap
  intro hZero
  -- Descend `ev` from `S.cycles` to `S.homology ≅ H.homology 0`:
  have hZeroS : IsZero S.homology :=
    hZero.of_iso ((ShortComplex.homologyFunctor (ModuleCat.{0} ℚ)).mapIso
      (H.isoSc' (-1) 0 1 (by simp) (by simp))).symm
  have hcomp : S.toCycles ≫ (S.iCycles ≫ ev) = 0 := by
    rw [← assoc, S.toCycles_i]
    exact hev_cob
  let descEv : S.homology ⟶ Q0 := S.descHomology (S.iCycles ≫ ev) hcomp
  have hdesc0 : descEv = 0 := hZeroS.eq_of_src _ _
  have hcycle0 : S.iCycles ≫ ev = 0 := by
    rw [← S.π_descHomology (S.iCycles ≫ ev) hcomp]
    change S.homologyπ ≫ descEv = 0
    rw [hdesc0, comp_zero]
  have hker : ∀ z : S.X₂, S.g z = 0 → ∃ c : S.cycles, S.iCycles c = z := fun z hz =>
    (kernelFork_inj_and_mem S.cyclesIsKernel).2 z hz
  obtain ⟨zc, hzc⟩ := hker z0 hz0_cyc
  have hev_z0 : ev z0 = 0 := by
    have := congrArg (fun u : S.cycles ⟶ Q0 => u zc) hcycle0
    rw [ConcreteCategory.comp_apply, hzc] at this
    exact this
  have hev_z0_one : ev z0 = (1 : ℚ) := by
    change eY0.hom ((j ≫ zMap).f 0 (eY0.inv (1 : ℚ))) = 1
    rw [hjz]
    change (eY0.inv ≫ eY0.hom) (1 : ℚ) = 1
    rw [eY0.inv_hom_id]; rfl
  exact one_ne_zero (hev_z0_one.symm.trans hev_z0)

/-- Disproof of Reading (B): `¬ ReadingH0RHom`. -/
theorem not_readingH0RHom : ¬ ReadingH0RHom := by
  intro h
  let _ : HasDerivedCategory.{1} QCohP1 := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
  -- Construct concrete `Rf0 ⊣ fShriek0` by localizing `adjCechG : cechFunctor ⊣ GFun`!
  let W_P1 := HomologicalComplex.quasiIso QCohP1 (ComplexShape.up ℤ)
  let W_Q := HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
  have hW_cech : W_P1.IsInvertedBy (cechFunctor ⋙ DerivedCategory.Q) := by
    intro F F' f hf
    have : QuasiIso f := hf
    exact (quasiIso_iff_isIso_Q (cechFunctor.map f)).mp (quasiIso_cechFunctor_map f)
  have hW_G : W_Q.IsInvertedBy (GFun ⋙ DerivedCategory.Q) := by
    intro V W f hf
    have : QuasiIso f := hf
    exact (quasiIso_iff_isIso_Q (GFun.map f)).mp (quasiIso_GFun_map f)
  let Rf0 : DerivedCategory QCohP1 ⥤ DerivedCategory (ModuleCat.{0} ℚ) :=
    Localization.lift (cechFunctor ⋙ DerivedCategory.Q) hW_cech DerivedCategory.Q
  let fShriek0 : DerivedCategory (ModuleCat.{0} ℚ) ⥤ DerivedCategory QCohP1 :=
    Localization.lift (GFun ⋙ DerivedCategory.Q) hW_G DerivedCategory.Q
  have : CatCommSq cechFunctor DerivedCategory.Q DerivedCategory.Q Rf0 :=
    ⟨(Localization.fac (cechFunctor ⋙ DerivedCategory.Q) hW_cech DerivedCategory.Q).symm⟩
  have : CatCommSq GFun DerivedCategory.Q DerivedCategory.Q fShriek0 :=
    ⟨(Localization.fac (GFun ⋙ DerivedCategory.Q) hW_G DerivedCategory.Q).symm⟩
  let hAdj0 : Rf0 ⊣ fShriek0 :=
    adjCechG.localization DerivedCategory.Q W_P1 DerivedCategory.Q W_Q Rf0 fShriek0
  have hFacRf0 : DerivedCategory.Q ⋙ Rf0 ≅ cechFunctor ⋙ DerivedCategory.Q :=
    Localization.fac (cechFunctor ⋙ DerivedCategory.Q) hW_cech DerivedCategory.Q
  -- Apply `h` directly to our concrete `Rf0` and `fShriek0`!
  obtain ⟨e⟩ := h hO_isQCohP1 Rf0 ⟨hFacRf0⟩ fShriek0 ⟨hAdj0⟩
  -- Step 1: Show `H^0(fShriek0(Q[0]))` is zero!
  let Q0 := ModuleCat.of ℚ ℚ
  let S0 := (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q0
  have hIsoSingleQ : (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q0 ≅
      DerivedCategory.Q.obj S0 :=
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} ℚ) 0).app Q0
  have hIsoFShriek : fShriek0.obj ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q0) ≅
      DerivedCategory.Q.obj (GFun.obj S0) :=
    fShriek0.mapIso hIsoSingleQ ≪≫
      (Localization.fac (GFun ⋙ DerivedCategory.Q) hW_G DerivedCategory.Q).app S0
  have hIsoH0 : (DerivedCategory.homologyFunctor QCohP1 0).obj
        (fShriek0.obj ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q0)) ≅
      (GFun.obj S0).homology 0 :=
    (DerivedCategory.homologyFunctor QCohP1 0).mapIso hIsoFShriek ≪≫
      (DerivedCategory.homologyFunctorFactors QCohP1 0).app (GFun.obj S0)
  have hZeroH0 : IsZero ((DerivedCategory.homologyFunctor QCohP1 0).obj
      (fShriek0.obj ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q0))) :=
    isZero_homology_zero_GFun_singleQ.of_iso hIsoH0
  -- Step 2: Show `LHS` is zero!
  let Z0 := (DerivedCategory.homologyFunctor QCohP1 0).obj
    (fShriek0.obj ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q0))
  have hZeroSingleZ0 : IsZero ((CochainComplex.singleFunctor QCohP1 0).obj Z0) :=
    (CochainComplex.singleFunctor QCohP1 0).map_isZero hZeroH0
  have hIsoLHS : Rf0.obj ((DerivedCategory.singleFunctor QCohP1 0).obj Z0) ≅
      DerivedCategory.Q.obj (cechFunctor.obj ((CochainComplex.singleFunctor QCohP1 0).obj Z0)) :=
    Rf0.mapIso ((DerivedCategory.singleFunctorIsoCompQ QCohP1 0).app Z0) ≪≫
      hFacRf0.app ((CochainComplex.singleFunctor QCohP1 0).obj Z0)
  have hZeroCech : IsZero (cechFunctor.obj ((CochainComplex.singleFunctor QCohP1 0).obj Z0)) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext; intro i
    have hXi : IsZero ((cechFunctor.obj ((CochainComplex.singleFunctor QCohP1 0).obj Z0)).X i) := by
      change IsZero ((CochainComplex.mappingCone (cechComplexDiff _)).X (i + -1))
      rw [CochainComplex.mappingCone.isZero_X_iff]
      exact ⟨ev01Pair.map_isZero ((HomologicalComplex.eval _ _ _).map_isZero hZeroSingleZ0),
        ev01.map_isZero ((HomologicalComplex.eval _ _ _).map_isZero hZeroSingleZ0)⟩
    exact hXi.eq_of_src _ _
  have hZeroLHS : IsZero (Rf0.obj ((DerivedCategory.singleFunctor QCohP1 0).obj Z0)) :=
    (DerivedCategory.Q.map_isZero hZeroCech).of_iso hIsoLHS
  -- Step 3: Transfer `IsZero` across `e` to `RHS`, take `H^0`, and derive a contradiction.
  have hZeroRHS : IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).obj
        (DerivedCategory.Q.obj
          (internalHomComplex ℚ
            (cechFunctor.obj ((CochainComplex.singleFunctor QCohP1 0).obj
              ⟨PresheafOfModules.unit p1RingPresheaf, hO_isQCohP1⟩))
            S0)))) :=
    hZeroLHS.of_iso e.symm
  let H0RHom := (DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).obj
    (DerivedCategory.Q.obj
      (internalHomComplex ℚ
        (cechFunctor.obj ((CochainComplex.singleFunctor QCohP1 0).obj
          ⟨PresheafOfModules.unit p1RingPresheaf, hO_isQCohP1⟩))
        S0))
  have hIsoH0RHS : (DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj H0RHom) ≅ H0RHom :=
    (DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} ℚ) 0).app H0RHom) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) 0).app
        ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj H0RHom) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 H0RHom
  have hZeroH0RHom : IsZero H0RHom :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).map_isZero hZeroRHS).of_iso
      hIsoH0RHS.symm
  have hIsoRaw : H0RHom ≅ (internalHomComplex ℚ
      (cechFunctor.obj ((CochainComplex.singleFunctor QCohP1 0).obj
        ⟨PresheafOfModules.unit p1RingPresheaf, hO_isQCohP1⟩)) S0).homology 0 :=
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) 0).app _
  exact not_isZero_homology_zero_RHom_P1 (hZeroH0RHom.of_iso hIsoRaw.symm)

end ReadingB

end OMA_mo_416397_ProofB

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416397.main) :=
  fun h => h.elim OMA_mo_416397_ProofA.not_readingUnderivedHom
    OMA_mo_416397_ProofB.not_readingH0RHom
