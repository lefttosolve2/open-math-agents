import OMAStatements.S_mo_232611

/-!
# Proof of MathOverflow 232611

We prove that for any finite disjoint union `⨆ i, Q i` of finite quivers over a field `k`:
1. `PathAlgebra k (DisjointQuiver Q) ≃ₐ[k] ∀ i, PathAlgebra k (Q i)`,
2. `PreprojectiveAlgebra k (DisjointQuiver Q) ≃ₐ[k] ∀ i, PreprojectiveAlgebra k (Q i)`,
3. `ProjMod (∀ i, R i) ≌ ∀ i, ProjMod (R i)` as `k`-linear categories,
4. `BoundedDerived k (∀ i, A i) ≌ ∀ i, BoundedDerived k (A i)` as `k`-linear categories
   commuting with triangulated shift,
5. Serre functors are unique up to natural isomorphism, transport along `k`-linear equivalences,
   and form products over finite index sets,
6. Keller's orbit category is independent of the choice of coherent `ℤ`-action generating `τ`,
   transports along `k`-linear equivalences, and satisfies
   `OrbitCat k (∀ i, C i) (piHasShift h) ≌ ∀ i, OrbitCat k (C i) (h i)`.
Combining these bridges establishes `OMA.S_mo_232611.main`.
-/

namespace OMA.P_mo_232611

open CategoryTheory Category Limits Preadditive
open OMA.S_mo_232611
open scoped ModuleCat DirectSum

universe u v w

private lemma pi_single_mul_same {I : Type*} [DecidableEq I] {R : I → Type*} [∀ i, Ring (R i)]
    (i : I) (a b : R i) :
    (Pi.single i a : ∀ j, R j) * Pi.single i b = Pi.single i (a * b) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma pi_single_mul_ne {I : Type*} [DecidableEq I] {R : I → Type*} [∀ i, Ring (R i)]
    {i j : I} (hij : i ≠ j) (a : R i) (b : R j) :
    (Pi.single i a : ∀ l, R l) * Pi.single j b = 0 := by
  ext l
  by_cases h : l = i
  · subst h; simp [Pi.single_eq_of_ne hij]
  · simp [Pi.single_eq_of_ne h]

private def mkDisjointArrow {I : Type u} [DecidableEq I] {Q : I → Type u}
    [∀ i, Quiver.{u} (Q i)] (i : I) {x y : Q i} (a : x ⟶ y) :
    (⟨i, x⟩ : DisjointQuiver Q) ⟶ ⟨i, y⟩ :=
  ⟨⟨rfl⟩, a⟩

/-! ## Section 1: Algebra Decompositions for Disjoint Unions of Quivers -/

section AlgebraDecomp

variable (k : Type u) [Field k]

/-- Unital corner `k`-algebra `e B e` attached to a central idempotent `e : B`. -/
structure CornerAlg {B : Type u} [Ring B] [Algebra k B] (e : B)
    (he : e * e = e) (hc : ∀ x : B, e * x = x * e) where
  val : B
  mul_eq : e * val = val

namespace CornerAlg

variable {k} {B : Type u} [Ring B] [Algebra k B] {e : B}
  {he : e * e = e} {hc : ∀ x : B, e * x = x * e}

private lemma ext_val {x y : CornerAlg k e he hc} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private lemma mul_e (x : CornerAlg k e he hc) : x.val * e = x.val := by
  rw [← hc, x.mul_eq]

instance : Zero (CornerAlg k e he hc) := ⟨⟨0, mul_zero e⟩⟩
instance : One (CornerAlg k e he hc) := ⟨⟨e, he⟩⟩
instance : Add (CornerAlg k e he hc) :=
  ⟨fun x y => ⟨x.val + y.val, by rw [mul_add, x.mul_eq, y.mul_eq]⟩⟩
instance : Neg (CornerAlg k e he hc) :=
  ⟨fun x => ⟨-x.val, by rw [mul_neg, x.mul_eq]⟩⟩
instance : Sub (CornerAlg k e he hc) :=
  ⟨fun x y => ⟨x.val - y.val, by rw [mul_sub, x.mul_eq, y.mul_eq]⟩⟩
instance : Mul (CornerAlg k e he hc) :=
  ⟨fun x y => ⟨x.val * y.val, by rw [← mul_assoc, x.mul_eq]⟩⟩
instance : SMul k (CornerAlg k e he hc) :=
  ⟨fun r x => ⟨r • x.val, by rw [mul_smul_comm, x.mul_eq]⟩⟩

instance : Ring (CornerAlg k e he hc) where
  add_assoc a b c := ext_val (add_assoc a.val b.val c.val)
  zero_add a := ext_val (zero_add a.val)
  add_zero a := ext_val (add_zero a.val)
  add_comm a b := ext_val (add_comm a.val b.val)
  neg_add_cancel a := ext_val (neg_add_cancel a.val)
  sub_eq_add_neg a b := ext_val (sub_eq_add_neg a.val b.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := ext_val (mul_assoc a.val b.val c.val)
  one_mul a := ext_val a.mul_eq
  mul_one a := ext_val (mul_e a)
  zero_mul a := ext_val (zero_mul a.val)
  mul_zero a := ext_val (mul_zero a.val)
  left_distrib a b c := ext_val (left_distrib a.val b.val c.val)
  right_distrib a b c := ext_val (right_distrib a.val b.val c.val)

instance : Module k (CornerAlg k e he hc) where
  one_smul x := ext_val (one_smul k x.val)
  mul_smul r s x := ext_val (mul_smul r s x.val)
  smul_zero r := ext_val (smul_zero r)
  smul_add r x y := ext_val (smul_add r x.val y.val)
  add_smul r s x := ext_val (add_smul r s x.val)
  zero_smul x := ext_val (zero_smul k x.val)

instance : Algebra k (CornerAlg k e he hc) :=
  Algebra.ofModule
    (fun r x y => ext_val (smul_mul_assoc r x.val y.val))
    (fun r x y => ext_val (mul_smul_comm r x.val y.val))

private lemma val_sum {ι : Type*} (s : Finset ι) (f : ι → CornerAlg k e he hc) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  refine Finset.induction_on s rfl ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact congrArg ((f a).val + ·) ih

private lemma algebraMap_val (r : k) :
    (algebraMap k (CornerAlg k e he hc) r).val = r • e := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

end CornerAlg

/-- Assemble a family of `k`-algebra maps into orthogonal central idempotent corners into a
single unital `k`-algebra map from the finite product. -/
noncomputable def piToCorners {I : Type u} [Fintype I] [DecidableEq I]
    {A : I → Type u} [∀ i, Ring (A i)] [∀ i, Algebra k (A i)]
    {B : Type u} [Ring B] [Algebra k B]
    (e : I → B)
    (he : ∀ i, e i * e i = e i)
    (hc : ∀ i (x : B), e i * x = x * e i)
    (horth : ∀ i j, i ≠ j → e i * e j = 0)
    (hsum : ∑ i : I, e i = 1)
    (φ : ∀ i, A i →ₐ[k] CornerAlg k (e i) (he i) (hc i)) :
    (∀ i, A i) →ₐ[k] B where
  toFun f := ∑ i : I, (φ i (f i)).val
  map_one' := by
    simp only [Pi.one_apply, map_one]
    exact hsum
  map_mul' f g := by
    have hmul : ∀ i j : I,
        (φ i (f i)).val * (φ j (g j)).val =
          if i = j then (φ i (f i * g i)).val else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, map_mul]
        rfl
      · simp only [hij, ite_false]
        calc
          (φ i (f i)).val * (φ j (g j)).val
              = (e i * (φ i (f i)).val) * (e j * (φ j (g j)).val) := by
                  rw [(φ i (f i)).mul_eq, (φ j (g j)).mul_eq]
          _ = ((φ i (f i)).val * (e i * e j)) * (φ j (g j)).val := by
                  rw [hc i, mul_assoc, mul_assoc, ← mul_assoc (e i)]
          _ = 0 := by rw [horth i j hij, mul_zero, zero_mul]
    rw [Finset.sum_mul_sum]
    simp_rw [hmul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  map_zero' := by
    simp only [Pi.zero_apply, map_zero]
    exact Finset.sum_const_zero
  map_add' f g := by
    simp only [Pi.add_apply, map_add]
    exact Finset.sum_add_distrib
  commutes' r := by
    simp only [Pi.algebraMap_apply, AlgHom.commutes, CornerAlg.algebraMap_val, Algebra.smul_def]
    rw [← Finset.mul_sum, hsum, mul_one]

/-- Path algebras are invariant under quiver equivalences. -/
noncomputable def pathAlgebraCongr
    {V₁ V₂ : Type u} [Quiver.{u} V₁] [Quiver.{u} V₂] [Fintype V₁] [Fintype V₂]
    (eV : V₁ ≃ V₂) (eA : ∀ x y : V₁, (x ⟶ y) ≃ (eV x ⟶ eV y)) :
    PathAlgebra k V₁ ≃ₐ[k] PathAlgebra k V₂ := by
  let fwdGen : QuiverGen V₁ → PathAlgebra k V₂
    | Sum.inl v => RingQuot.mkAlgHom k (PathRel k V₂) (vertexGen k V₂ (eV v))
    | Sum.inr ⟨x, y, a⟩ => RingQuot.mkAlgHom k (PathRel k V₂) (arrowGen k V₂ (eA x y a))
  let bwdGen : QuiverGen V₂ → PathAlgebra k V₁
    | Sum.inl v => RingQuot.mkAlgHom k (PathRel k V₁) (vertexGen k V₁ (eV.symm v))
    | Sum.inr ⟨x, y, a⟩ =>
        let a' : eV (eV.symm x) ⟶ eV (eV.symm y) :=
          (eV.apply_symm_apply x).symm ▸ (eV.apply_symm_apply y).symm ▸ a
        RingQuot.mkAlgHom k (PathRel k V₁) (arrowGen k V₁ ((eA (eV.symm x) (eV.symm y)).symm a'))
  let fwdFree : FreeAlgebra k (QuiverGen V₁) →ₐ[k] PathAlgebra k V₂ := FreeAlgebra.lift k fwdGen
  let bwdFree : FreeAlgebra k (QuiverGen V₂) →ₐ[k] PathAlgebra k V₁ := FreeAlgebra.lift k bwdGen
  have hfwd : ∀ ⦃x y⦄, PathRel k V₁ x y → fwdFree x = fwdFree y := by
    intro x y h
    cases h with
    | idemp v =>
      simpa [fwdFree, fwdGen, vertexGen, map_mul] using
        RingQuot.mkAlgHom_rel k (PathRel.idemp (k := k) (V := V₂) (eV v))
    | orth hne =>
      simpa [fwdFree, fwdGen, vertexGen, map_mul] using
        RingQuot.mkAlgHom_rel k (PathRel.orth (k := k) (V := V₂) (eV.injective.ne hne))
    | sum_one =>
      simp only [fwdFree, map_sum, map_one]
      have hterm : ∀ v : V₁, FreeAlgebra.lift k fwdGen (vertexGen k V₁ v) =
          RingQuot.mkAlgHom k (PathRel k V₂) (vertexGen k V₂ (eV v)) := fun v => by
        simp [vertexGen, fwdGen]
      simp_rw [hterm, ← map_sum]
      rw [Fintype.sum_equiv eV _ (fun w => vertexGen k V₂ w) (fun _ => rfl)]
      simpa using RingQuot.mkAlgHom_rel k (PathRel.sum_one (k := k) (V := V₂))
    | target_mul a =>
      simpa [fwdFree, fwdGen, vertexGen, arrowGen, map_mul] using
        RingQuot.mkAlgHom_rel k (PathRel.target_mul (k := k) (V := V₂) (eA _ _ a))
    | mul_source a =>
      simpa [fwdFree, fwdGen, vertexGen, arrowGen, map_mul] using
        RingQuot.mkAlgHom_rel k (PathRel.mul_source (k := k) (V := V₂) (eA _ _ a))
  have hbwd : ∀ ⦃x y⦄, PathRel k V₂ x y → bwdFree x = bwdFree y := by
    intro x y h
    cases h with
    | idemp v =>
      simpa [bwdFree, bwdGen, vertexGen, map_mul] using
        RingQuot.mkAlgHom_rel k (PathRel.idemp (k := k) (V := V₁) (eV.symm v))
    | orth hne =>
      simpa [bwdFree, bwdGen, vertexGen, map_mul] using
        RingQuot.mkAlgHom_rel k (PathRel.orth (k := k) (V := V₁) (eV.symm.injective.ne hne))
    | sum_one =>
      simp only [bwdFree, map_sum, map_one]
      have hterm : ∀ v : V₂, FreeAlgebra.lift k bwdGen (vertexGen k V₂ v) =
          RingQuot.mkAlgHom k (PathRel k V₁) (vertexGen k V₁ (eV.symm v)) := fun v => by
        simp [vertexGen, bwdGen]
      simp_rw [hterm, ← map_sum]
      rw [Fintype.sum_equiv eV.symm _ (fun w => vertexGen k V₁ w) (fun _ => rfl)]
      simpa using RingQuot.mkAlgHom_rel k (PathRel.sum_one (k := k) (V := V₁))
    | target_mul a =>
      simpa [bwdFree, bwdGen, vertexGen, arrowGen, map_mul] using
        RingQuot.mkAlgHom_rel k (PathRel.target_mul (k := k) (V := V₁) _)
    | mul_source a =>
      simpa [bwdFree, bwdGen, vertexGen, arrowGen, map_mul] using
        RingQuot.mkAlgHom_rel k (PathRel.mul_source (k := k) (V := V₁) _)
  let fwd : PathAlgebra k V₁ →ₐ[k] PathAlgebra k V₂ := RingQuot.liftAlgHom k ⟨fwdFree, hfwd⟩
  let bwd : PathAlgebra k V₂ →ₐ[k] PathAlgebra k V₁ := RingQuot.liftAlgHom k ⟨bwdFree, hbwd⟩
  have hleft : bwd.comp fwd = AlgHom.id k _ := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    ext g
    cases g with
    | inl v => simp [fwd, bwd, fwdFree, bwdFree, fwdGen, bwdGen, vertexGen]
    | inr s =>
      rcases s with ⟨x, y, a⟩
      change bwd (fwd (RingQuot.mkAlgHom k (PathRel k V₁) (arrowGen k V₁ a))) =
        RingQuot.mkAlgHom k (PathRel k V₁) (arrowGen k V₁ a)
      simp only [fwd, bwd, RingQuot.liftAlgHom_mkAlgHom_apply, fwdFree, bwdFree, arrowGen,
        FreeAlgebra.lift_ι_apply, fwdGen, bwdGen]
      apply congrArg (RingQuot.mkAlgHom k (PathRel k V₁))
      have hcast : ∀ {x' y' : V₁} (hx' : x' = x) (hy' : y' = y) (b : eV x' ⟶ eV y'),
          FreeAlgebra.ι k (Sum.inr ⟨x', y', (eA x' y').symm b⟩ : QuiverGen V₁) =
            FreeAlgebra.ι k (Sum.inr ⟨x, y, (eA x y).symm (hx' ▸ hy' ▸ b)⟩ : QuiverGen V₁) := by
        rintro _ _ rfl rfl _; rfl
      rw [hcast (eV.symm_apply_apply x) (eV.symm_apply_apply y)]
      have heq_aux : ∀ {x' y' : V₁} (hx : x' = x) (hy : y' = y)
          (hx2 : eV x' = eV x) (hy2 : eV y' = eV y),
          hx ▸ hy ▸ (hx2.symm ▸ hy2.symm ▸ eA x y a) = eA x y a := by
        rintro _ _ rfl rfl _ _; rfl
      have heq := heq_aux (eV.symm_apply_apply x) (eV.symm_apply_apply y)
        (eV.apply_symm_apply (eV x)) (eV.apply_symm_apply (eV y))
      rw [heq, Equiv.symm_apply_apply]
  have hright : fwd.comp bwd = AlgHom.id k _ := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    ext g
    cases g with
    | inl v => simp [fwd, bwd, fwdFree, bwdFree, fwdGen, bwdGen, vertexGen]
    | inr s =>
      rcases s with ⟨x, y, a⟩
      change fwd (bwd (RingQuot.mkAlgHom k (PathRel k V₂) (arrowGen k V₂ a))) =
        RingQuot.mkAlgHom k (PathRel k V₂) (arrowGen k V₂ a)
      simp only [fwd, bwd, RingQuot.liftAlgHom_mkAlgHom_apply, fwdFree, bwdFree, arrowGen,
        FreeAlgebra.lift_ι_apply, bwdGen, fwdGen, Equiv.apply_symm_apply]
      apply congrArg (RingQuot.mkAlgHom k (PathRel k V₂))
      have hcast : ∀ {x' y' : V₂} (hx' : x' = x) (hy' : y' = y),
          FreeAlgebra.ι k (Sum.inr ⟨x', y', hx'.symm ▸ hy'.symm ▸ a⟩ : QuiverGen V₂) =
            FreeAlgebra.ι k (Sum.inr ⟨x, y, a⟩ : QuiverGen V₂) := by
        rintro _ _ rfl rfl; rfl
      exact hcast (eV.apply_symm_apply x) (eV.apply_symm_apply y)
  exact AlgEquiv.ofAlgHom fwd bwd hright hleft

/-- Path algebra of a finite disjoint union of finite quivers decomposes as the finite product
of the component path algebras. -/
noncomputable def pathAlgebraDisjointEquiv
    {I : Type u} [Fintype I] [DecidableEq I]
    (Q : I → Type u) [∀ i, Quiver.{u} (Q i)] [∀ i, Fintype (Q i)] :
    PathAlgebra k (DisjointQuiver Q) ≃ₐ[k] ∀ i : I, PathAlgebra k (Q i) := by
  let mkTot := RingQuot.mkAlgHom k (PathRel k (DisjointQuiver Q))
  let mkComp (i : I) := RingQuot.mkAlgHom k (PathRel k (Q i))
  let toPiGen : QuiverGen (DisjointQuiver Q) → ∀ i : I, PathAlgebra k (Q i)
    | Sum.inl ⟨i, v⟩ => Pi.single i (mkComp i (vertexGen k (Q i) v))
    | Sum.inr ⟨⟨i, x⟩, ⟨j, y⟩, ⟨⟨h⟩, a⟩⟩ => by
        cases h
        exact Pi.single i (mkComp i (arrowGen k (Q i) a))
  let toPiFree : FreeAlgebra k (QuiverGen (DisjointQuiver Q)) →ₐ[k]
      ∀ i : I, PathAlgebra k (Q i) :=
    FreeAlgebra.lift k toPiGen
  have hFreeV : ∀ (i : I) (v : Q i),
      toPiFree (vertexGen k (DisjointQuiver Q) ⟨i, v⟩) =
        Pi.single i (mkComp i (vertexGen k (Q i) v)) := fun i v => by
    simp [toPiFree, vertexGen, toPiGen]
  have hFreeA : ∀ (i : I) {x y : Q i} (a : x ⟶ y),
      toPiFree (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a)) =
        Pi.single i (mkComp i (arrowGen k (Q i) a)) := fun i a => by
    simp [toPiFree, arrowGen, toPiGen, mkDisjointArrow]
  have htoPi : ∀ ⦃x y⦄, PathRel k (DisjointQuiver Q) x y → toPiFree x = toPiFree y := by
    intro x y hr
    cases hr with
    | idemp v =>
      rcases v with ⟨i, v⟩
      rw [map_mul, hFreeV, pi_single_mul_same, ← map_mul]
      exact congrArg (Pi.single i) (RingQuot.mkAlgHom_rel k (PathRel.idemp (k := k) (V := Q i) v))
    | orth hne =>
      rename_i v w
      rcases v with ⟨i, v⟩; rcases w with ⟨j, w⟩
      rw [map_mul, map_zero, hFreeV, hFreeV]
      by_cases hij : i = j
      · subst hij
        have hvw : v ≠ w := fun h => hne (congrArg (Sigma.mk i) h)
        rw [pi_single_mul_same, ← map_mul,
          RingQuot.mkAlgHom_rel k (PathRel.orth (k := k) (V := Q i) hvw), map_zero, Pi.single_zero]
      · exact pi_single_mul_ne hij _ _
    | sum_one =>
      rw [map_sum, map_one, Fintype.sum_sigma]
      simp_rw [hFreeV]
      ext i
      simp only [Finset.sum_apply, Pi.one_apply]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same]
        rw [← map_sum]
        simpa using RingQuot.mkAlgHom_rel k (PathRel.sum_one (k := k) (V := Q i))
      · intro j _ hji
        simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    | target_mul a =>
      rename_i x y
      rcases x with ⟨i, x⟩; rcases y with ⟨j, y⟩; rcases a with ⟨⟨h⟩, a⟩
      cases h; dsimp at a
      change toPiFree (vertexGen k (DisjointQuiver Q) ⟨i, y⟩ *
          arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a)) =
        toPiFree (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a))
      rw [map_mul, hFreeV, hFreeA, pi_single_mul_same, ← map_mul]
      exact congrArg (Pi.single i)
        (RingQuot.mkAlgHom_rel k (PathRel.target_mul (k := k) (V := Q i) a))
    | mul_source a =>
      rename_i x y
      rcases x with ⟨i, x⟩; rcases y with ⟨j, y⟩; rcases a with ⟨⟨h⟩, a⟩
      cases h; dsimp at a
      change toPiFree (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a) *
          vertexGen k (DisjointQuiver Q) ⟨i, x⟩) =
        toPiFree (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a))
      rw [map_mul, hFreeV, hFreeA, pi_single_mul_same, ← map_mul]
      exact congrArg (Pi.single i)
        (RingQuot.mkAlgHom_rel k (PathRel.mul_source (k := k) (V := Q i) a))
  let toPi : PathAlgebra k (DisjointQuiver Q) →ₐ[k] ∀ i : I, PathAlgebra k (Q i) :=
    RingQuot.liftAlgHom k ⟨toPiFree, htoPi⟩
  -- Component central idempotents in `PathAlgebra k (DisjointQuiver Q)`.
  let compE (i : I) : PathAlgebra k (DisjointQuiver Q) :=
    ∑ v : Q i, mkTot (vertexGen k (DisjointQuiver Q) ⟨i, v⟩)
  have hcomp_v : ∀ (i j : I) (w : Q j),
      compE i * mkTot (vertexGen k (DisjointQuiver Q) ⟨j, w⟩) =
        if i = j then mkTot (vertexGen k (DisjointQuiver Q) ⟨j, w⟩) else 0 := by
    intro i j w
    simp only [compE, Finset.sum_mul]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single w]
      · simpa [map_mul] using
          RingQuot.mkAlgHom_rel k (PathRel.idemp (k := k) (V := DisjointQuiver Q) ⟨i, w⟩)
      · intro v _ hvw
        have hne : (⟨i, v⟩ : DisjointQuiver Q) ≠ ⟨i, w⟩ := fun h => hvw (by cases h; rfl)
        simpa [map_mul] using RingQuot.mkAlgHom_rel k (PathRel.orth (k := k) hne)
      · intro hw; exact (hw (Finset.mem_univ w)).elim
    · simp only [hij, ite_false]
      apply Finset.sum_eq_zero
      intro v _
      have hne : (⟨i, v⟩ : DisjointQuiver Q) ≠ ⟨j, w⟩ := fun h => hij (congrArg Sigma.fst h)
      simpa [map_mul] using RingQuot.mkAlgHom_rel k (PathRel.orth (k := k) hne)
  have hv_comp : ∀ (i j : I) (w : Q j),
      mkTot (vertexGen k (DisjointQuiver Q) ⟨j, w⟩) * compE i =
        if i = j then mkTot (vertexGen k (DisjointQuiver Q) ⟨j, w⟩) else 0 := by
    intro i j w
    simp only [compE, Finset.mul_sum]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single w]
      · simpa [map_mul] using
          RingQuot.mkAlgHom_rel k (PathRel.idemp (k := k) (V := DisjointQuiver Q) ⟨i, w⟩)
      · intro v _ hvw
        have hne : (⟨i, w⟩ : DisjointQuiver Q) ≠ ⟨i, v⟩ := fun h => hvw (by cases h; rfl)
        simpa [map_mul] using RingQuot.mkAlgHom_rel k (PathRel.orth (k := k) hne)
      · intro hw; exact (hw (Finset.mem_univ w)).elim
    · simp only [hij, ite_false]
      apply Finset.sum_eq_zero
      intro v _
      have hne : (⟨j, w⟩ : DisjointQuiver Q) ≠ ⟨i, v⟩ := fun h => hij (congrArg Sigma.fst h).symm
      simpa [map_mul] using RingQuot.mkAlgHom_rel k (PathRel.orth (k := k) hne)
  have hcomp_a : ∀ (i : I) {x y : DisjointQuiver Q} (a : x ⟶ y),
      compE i * mkTot (arrowGen k (DisjointQuiver Q) a) =
        mkTot (arrowGen k (DisjointQuiver Q) a) * compE i := by
    intro i x y a
    rcases x with ⟨j, x⟩; rcases y with ⟨l, y⟩; rcases a with ⟨⟨h⟩, a⟩
    cases h
    have htm := RingQuot.mkAlgHom_rel k
      (PathRel.target_mul (k := k) (V := DisjointQuiver Q) (mkDisjointArrow j a))
    have hms := RingQuot.mkAlgHom_rel k
      (PathRel.mul_source (k := k) (V := DisjointQuiver Q) (mkDisjointArrow j a))
    simp only [map_mul] at htm hms
    calc
      compE i * mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow j a))
          = (compE i * mkTot (vertexGen k (DisjointQuiver Q) ⟨j, y⟩)) *
              mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow j a)) := by
              rw [mul_assoc, htm]
      _ = (if i = j then mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow j a)) else 0) := by
              rw [hcomp_v]; split_ifs
              · exact htm
              · exact zero_mul _
      _ = mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow j a)) *
            (mkTot (vertexGen k (DisjointQuiver Q) ⟨j, x⟩) * compE i) := by
              rw [hv_comp]; split_ifs
              · exact hms.symm
              · exact (mul_zero _).symm
      _ = mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow j a)) * compE i := by
              rw [← mul_assoc, hms]
  have hcomp_comm : ∀ (i : I) (x : PathAlgebra k (DisjointQuiver Q)),
      compE i * x = x * compE i := by
    intro i x
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (PathRel k (DisjointQuiver Q)) x
    induction y using FreeAlgebra.induction with
    | grade0 r => simp [AlgHom.commutes, Algebra.commutes]
    | grade1 g =>
      cases g with
      | inl v =>
        rcases v with ⟨j, w⟩
        change compE i * mkTot (vertexGen k (DisjointQuiver Q) ⟨j, w⟩) =
          mkTot (vertexGen k (DisjointQuiver Q) ⟨j, w⟩) * compE i
        rw [hcomp_v, hv_comp]
      | inr s => rcases s with ⟨u, v, a⟩; exact hcomp_a i a
    | add a b iha ihb => simp only [map_add, mul_add, add_mul, iha, ihb]
    | mul a b iha ihb =>
      simp only [map_mul]
      rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
  have hcomp_idemp : ∀ i : I, compE i * compE i = compE i := by
    intro i
    simp only [compE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simpa [compE] using hcomp_v i i v
  have hcomp_orth : ∀ i j : I, i ≠ j → compE i * compE j = 0 := by
    intro i j hij
    simp only [compE, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro v _
    simpa [compE, hij] using hcomp_v i j v
  have hcomp_sum : ∑ i : I, compE i = 1 := by
    simp only [compE, ← map_sum, ← Fintype.sum_sigma]
    simpa using RingQuot.mkAlgHom_rel k (PathRel.sum_one (k := k) (V := DisjointQuiver Q))
  -- Inclusion of each component into its corner algebra.
  let inclCorner (i : I) :
      PathAlgebra k (Q i) →ₐ[k] CornerAlg k (compE i) (hcomp_idemp i) (hcomp_comm i) := by
    let gen : QuiverGen (Q i) → CornerAlg k (compE i) (hcomp_idemp i) (hcomp_comm i)
      | Sum.inl v =>
          ⟨mkTot (vertexGen k (DisjointQuiver Q) ⟨i, v⟩), by simpa using hcomp_v i i v⟩
      | Sum.inr ⟨x, y, a⟩ =>
          ⟨mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a)), by
            have htm := RingQuot.mkAlgHom_rel k
              (PathRel.target_mul (k := k) (V := DisjointQuiver Q) (mkDisjointArrow i a))
            simp only [map_mul] at htm
            calc
              compE i * mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a))
                  = (compE i * mkTot (vertexGen k (DisjointQuiver Q) ⟨i, y⟩)) *
                      mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a)) := by
                      rw [mul_assoc, htm]
              _ = _ := by rw [hcomp_v]; simp only [ite_true]; exact htm⟩
    refine RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k gen, ?_⟩
    intro x y hr
    cases hr with
    | idemp v =>
      apply CornerAlg.ext_val
      simp only [map_mul, vertexGen, FreeAlgebra.lift_ι_apply]
      change mkTot (vertexGen k (DisjointQuiver Q) ⟨i, v⟩) *
          mkTot (vertexGen k (DisjointQuiver Q) ⟨i, v⟩) =
        mkTot (vertexGen k (DisjointQuiver Q) ⟨i, v⟩)
      rw [← map_mul]
      exact RingQuot.mkAlgHom_rel k (PathRel.idemp (k := k) (V := DisjointQuiver Q) ⟨i, v⟩)
    | orth hvw =>
      rename_i v w
      apply CornerAlg.ext_val
      have hne : (⟨i, v⟩ : DisjointQuiver Q) ≠ ⟨i, w⟩ := fun h => hvw (by cases h; rfl)
      simp only [map_mul, map_zero, vertexGen, FreeAlgebra.lift_ι_apply]
      change mkTot (vertexGen k (DisjointQuiver Q) ⟨i, v⟩) *
          mkTot (vertexGen k (DisjointQuiver Q) ⟨i, w⟩) = 0
      rw [← map_mul]
      simpa using RingQuot.mkAlgHom_rel k (PathRel.orth (k := k) (V := DisjointQuiver Q) hne)
    | sum_one =>
      apply CornerAlg.ext_val
      rw [map_sum, CornerAlg.val_sum, map_one]
      simp only [vertexGen, FreeAlgebra.lift_ι_apply, gen]
      rfl
    | target_mul a =>
      rename_i x y
      apply CornerAlg.ext_val
      simp only [map_mul, vertexGen, arrowGen, FreeAlgebra.lift_ι_apply]
      change mkTot (vertexGen k (DisjointQuiver Q) ⟨i, y⟩) *
          mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a)) =
        mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a))
      rw [← map_mul]
      exact RingQuot.mkAlgHom_rel k
        (PathRel.target_mul (k := k) (V := DisjointQuiver Q) (mkDisjointArrow i a))
    | mul_source a =>
      rename_i x y
      apply CornerAlg.ext_val
      simp only [map_mul, vertexGen, arrowGen, FreeAlgebra.lift_ι_apply]
      change mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a)) *
          mkTot (vertexGen k (DisjointQuiver Q) ⟨i, x⟩) =
        mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a))
      rw [← map_mul]
      exact RingQuot.mkAlgHom_rel k
        (PathRel.mul_source (k := k) (V := DisjointQuiver Q) (mkDisjointArrow i a))
  let fromPi : (∀ i : I, PathAlgebra k (Q i)) →ₐ[k] PathAlgebra k (DisjointQuiver Q) :=
    piToCorners k compE hcomp_idemp hcomp_comm hcomp_orth hcomp_sum inclCorner
  have hleft : fromPi.comp toPi = AlgHom.id k _ := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    ext g
    cases g with
    | inl v =>
      rcases v with ⟨i, v⟩
      simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
      have h1 : toPi (RingQuot.mkAlgHom k (PathRel k (DisjointQuiver Q))
          (FreeAlgebra.ι k (Sum.inl ⟨i, v⟩))) =
          Pi.single i (mkComp i (vertexGen k (Q i) v)) := by
        simpa [toPi, vertexGen] using hFreeV i v
      rw [h1]
      change (∑ j : I, (inclCorner j
          ((Pi.single i (mkComp i (vertexGen k (Q i) v)) : ∀ l, PathAlgebra k (Q l)) j)).val) = _
      rw [Finset.sum_eq_single i]
      · simp [inclCorner, vertexGen, mkComp, mkTot]
      · intro j _ hji
        simp only [Pi.single_eq_of_ne hji, map_zero]; rfl
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    | inr s =>
      rcases s with ⟨⟨i, x⟩, ⟨j, y⟩, ⟨⟨h⟩, a⟩⟩
      cases h; dsimp at a
      simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
      change fromPi (toPi (RingQuot.mkAlgHom k (PathRel k (DisjointQuiver Q))
          (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a)))) =
        RingQuot.mkAlgHom k (PathRel k (DisjointQuiver Q))
          (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a))
      have h1 : toPi (RingQuot.mkAlgHom k (PathRel k (DisjointQuiver Q))
          (arrowGen k (DisjointQuiver Q) (mkDisjointArrow i a))) =
          Pi.single i (mkComp i (arrowGen k (Q i) a)) := by
        simpa [toPi] using hFreeA i a
      rw [h1]
      change (∑ l : I, (inclCorner l
          ((Pi.single i (mkComp i (arrowGen k (Q i) a)) : ∀ m, PathAlgebra k (Q m)) l)).val) = _
      rw [Finset.sum_eq_single i]
      · simp [inclCorner, arrowGen, mkComp, mkTot, mkDisjointArrow]
      · intro l _ hli
        simp only [Pi.single_eq_of_ne hli, map_zero]; rfl
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hright : toPi.comp fromPi = AlgHom.id k _ := by
    ext f i
    have heval : ∀ (j : I) (x : PathAlgebra k (Q j)),
        toPi (inclCorner j x).val i = if h : j = i then h ▸ x else 0 := by
      intro j x
      obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (PathRel k (Q j)) x
      induction y using FreeAlgebra.induction with
      | grade0 r =>
        have hce : toPi (compE j) i = if j = i then 1 else 0 := by
          have ht : ∀ v : Q j, toPi (mkTot (vertexGen k (DisjointQuiver Q) ⟨j, v⟩)) i =
              (Pi.single j (mkComp j (vertexGen k (Q j) v)) : ∀ l, PathAlgebra k (Q l)) i :=
            fun v => by simp [toPi, toPiFree, mkTot, vertexGen, toPiGen]
          simp only [compE, map_sum, Finset.sum_apply]
          simp_rw [ht]
          by_cases hij : j = i
          · subst hij
            simp only [ite_true, Pi.single_eq_same, ← map_sum]
            simpa using RingQuot.mkAlgHom_rel k (PathRel.sum_one (k := k) (V := Q j))
          · simp [hij]
        simp only [AlgHom.commutes, CornerAlg.algebraMap_val]
        rw [map_smul, Pi.smul_apply, hce]
        split_ifs with h
        · subst h; simp [Algebra.algebraMap_eq_smul_one]
        · simp
      | grade1 g =>
        cases g with
        | inl v =>
          have hv : (inclCorner j (RingQuot.mkAlgHom k (PathRel k (Q j))
              (FreeAlgebra.ι k (Sum.inl v)))).val =
              mkTot (vertexGen k (DisjointQuiver Q) ⟨j, v⟩) := by
            simp [inclCorner, vertexGen]
          rw [hv]
          have ht : toPi (mkTot (vertexGen k (DisjointQuiver Q) ⟨j, v⟩)) i =
              (Pi.single j (mkComp j (vertexGen k (Q j) v)) : ∀ l, PathAlgebra k (Q l)) i := by
            simp [toPi, toPiFree, mkTot, vertexGen, toPiGen]
          rw [ht]
          by_cases hij : j = i
          · subst hij; simp [mkComp, vertexGen]
          · simp [hij]
        | inr s =>
          rcases s with ⟨x, y, a⟩
          have ha : (inclCorner j (RingQuot.mkAlgHom k (PathRel k (Q j))
              (FreeAlgebra.ι k (Sum.inr ⟨x, y, a⟩)))).val =
              mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow j a)) := by
            simp [inclCorner, arrowGen]
          rw [ha]
          have ht : toPi (mkTot (arrowGen k (DisjointQuiver Q) (mkDisjointArrow j a))) i =
              (Pi.single j (mkComp j (arrowGen k (Q j) a)) : ∀ l, PathAlgebra k (Q l)) i := by
            simp [toPi, toPiFree, mkTot, arrowGen, toPiGen, mkDisjointArrow]
          rw [ht]
          by_cases hij : j = i
          · subst hij; simp [mkComp, arrowGen]
          · simp [hij]
      | add a b iha ihb =>
        simp only [map_add] at iha ihb ⊢
        change toPi ((inclCorner j _).val + (inclCorner j _).val) i = _
        rw [map_add, Pi.add_apply, iha, ihb]
        split_ifs with h
        · subst h; rfl
        · simp
      | mul a b iha ihb =>
        simp only [map_mul] at iha ihb ⊢
        change toPi ((inclCorner j _).val * (inclCorner j _).val) i = _
        rw [map_mul, Pi.mul_apply, iha, ihb]
        split_ifs with h
        · subst h; rfl
        · simp
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fromPi, piToCorners, AlgHom.coe_mk,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_sum, Finset.sum_apply]
    simp_rw [heval]
    simp
  exact AlgEquiv.ofAlgHom toPi fromPi hright hleft

/-- Path algebra of the doubled disjoint union decomposes as the product of doubled path
algebras. -/
noncomputable def doubledDisjointEquiv
    {I : Type u} [Fintype I] [DecidableEq I]
    (Q : I → Type u) [∀ i, Quiver.{u} (Q i)] [∀ i, Fintype (Q i)] :
    PathAlgebra k (DoubledQuiver (DisjointQuiver Q)) ≃ₐ[k]
      ∀ i : I, PathAlgebra k (DoubledQuiver (Q i)) :=
  let eV : DoubledQuiver (DisjointQuiver Q) ≃ DisjointQuiver (fun i => DoubledQuiver (Q i)) :=
    { toFun := fun v => ⟨v.val.1, ⟨v.val.2⟩⟩
      invFun := fun v => ⟨⟨v.1, v.2.val⟩⟩
      left_inv := fun ⟨⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_⟩⟩ => rfl }
  let eA : ∀ x y : DoubledQuiver (DisjointQuiver Q), (x ⟶ y) ≃ (eV x ⟶ eV y) := fun x y => by
    rcases x with ⟨⟨i, x⟩⟩; rcases y with ⟨⟨j, y⟩⟩
    exact
      { toFun := fun a =>
          match a with
          | Sum.inl ⟨⟨h⟩, f⟩ => by cases h; exact ⟨⟨rfl⟩, Sum.inl f⟩
          | Sum.inr ⟨⟨h⟩, f⟩ => by cases h; exact ⟨⟨rfl⟩, Sum.inr f⟩
        invFun := fun a =>
          match a with
          | ⟨⟨h⟩, Sum.inl f⟩ => by cases h; exact Sum.inl ⟨⟨rfl⟩, f⟩
          | ⟨⟨h⟩, Sum.inr f⟩ => by cases h; exact Sum.inr ⟨⟨rfl⟩, f⟩
        left_inv := fun a => by
          rcases a with ⟨⟨h⟩, f⟩ | ⟨⟨h⟩, f⟩ <;> cases h <;> rfl
        right_inv := fun a => by
          rcases a with ⟨⟨h⟩, f | f⟩ <;> cases h <;> rfl }
  (pathAlgebraCongr k eV eA).trans (pathAlgebraDisjointEquiv k (fun i => DoubledQuiver (Q i)))

private lemma doubledDisjointEquiv_preprojRelElem
    {I : Type u} [Fintype I] [DecidableEq I]
    (Q : I → Type u) [∀ i, Quiver.{u} (Q i)] [∀ i, Fintype (Q i)]
    [∀ i (x y : Q i), Fintype (x ⟶ y)] (i : I) (v : Q i) :
    doubledDisjointEquiv k Q (preprojRelElem k (DisjointQuiver Q) ⟨i, v⟩) =
      Pi.single i (preprojRelElem k (Q i) v) := by
  have hfwdA : ∀ {x y : Q i} (a : x ⟶ y),
      doubledDisjointEquiv k Q (doubledArrow k (DisjointQuiver Q) (mkDisjointArrow i a)) =
        Pi.single i (doubledArrow k (Q i) a) := by
    intro x y a
    simp [doubledDisjointEquiv, pathAlgebraCongr, pathAlgebraDisjointEquiv, doubledArrow,
      arrowGen, mkDisjointArrow]
  have hrevA : ∀ {x y : Q i} (a : x ⟶ y),
      doubledDisjointEquiv k Q (doubledArrowRev k (DisjointQuiver Q) (mkDisjointArrow i a)) =
        Pi.single i (doubledArrowRev k (Q i) a) := by
    intro x y a
    simp [doubledDisjointEquiv, pathAlgebraCongr, pathAlgebraDisjointEquiv, doubledArrowRev,
      arrowGen, mkDisjointArrow]
  simp only [preprojRelElem, map_sub, map_sum, Fintype.sum_sigma]
  have h1 : (∑ j : I, ∑ w : Q j, ∑ a : (⟨i, v⟩ : DisjointQuiver Q) ⟶ ⟨j, w⟩,
      doubledDisjointEquiv k Q (doubledArrowRev k (DisjointQuiver Q) a *
        doubledArrow k (DisjointQuiver Q) a)) =
      Pi.single i (∑ w : Q i, ∑ a : v ⟶ w,
        doubledArrowRev k (Q i) a * doubledArrow k (Q i) a) := by
    rw [Finset.sum_eq_single i]
    · simp only [map_mul]
      have hsumSingle : ∀ {α : Type u} [Fintype α] (f : α → PathAlgebra k (DoubledQuiver (Q i))),
          (∑ x : α, (Pi.single i (f x) : ∀ j, PathAlgebra k (DoubledQuiver (Q j)))) =
            Pi.single i (∑ x : α, f x) := fun f => by
        ext j; simp only [Finset.sum_apply]
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      rw [← hsumSingle (fun w : Q i => ∑ a : v ⟶ w,
        doubledArrowRev k (Q i) a * doubledArrow k (Q i) a)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← hsumSingle (fun a : v ⟶ w => doubledArrowRev k (Q i) a * doubledArrow k (Q i) a)]
      let e : ((⟨i, v⟩ : DisjointQuiver Q) ⟶ ⟨i, w⟩) ≃ (v ⟶ w) :=
        { toFun := fun ⟨⟨_⟩, a⟩ => a
          invFun := fun a => mkDisjointArrow i a
          left_inv := fun ⟨⟨_⟩, _⟩ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv e _ _ fun a => ?_
      rcases a with ⟨⟨_⟩, a⟩
      change doubledDisjointEquiv k Q (doubledArrowRev k (DisjointQuiver Q) (mkDisjointArrow i a)) *
          doubledDisjointEquiv k Q (doubledArrow k (DisjointQuiver Q) (mkDisjointArrow i a)) =
        Pi.single i (doubledArrowRev k (Q i) a * doubledArrow k (Q i) a)
      rw [hfwdA, hrevA, pi_single_mul_same]
    · intro j _ hji
      apply Finset.sum_eq_zero; intro w _
      apply Finset.sum_eq_zero; intro a _
      exact (hji a.1.down.symm).elim
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h2 : (∑ j : I, ∑ u : Q j, ∑ b : (⟨j, u⟩ : DisjointQuiver Q) ⟶ ⟨i, v⟩,
      doubledDisjointEquiv k Q (doubledArrow k (DisjointQuiver Q) b *
        doubledArrowRev k (DisjointQuiver Q) b)) =
      Pi.single i (∑ u : Q i, ∑ b : u ⟶ v,
        doubledArrow k (Q i) b * doubledArrowRev k (Q i) b) := by
    rw [Finset.sum_eq_single i]
    · simp only [map_mul]
      have hsumSingle : ∀ {α : Type u} [Fintype α] (f : α → PathAlgebra k (DoubledQuiver (Q i))),
          (∑ x : α, (Pi.single i (f x) : ∀ j, PathAlgebra k (DoubledQuiver (Q j)))) =
            Pi.single i (∑ x : α, f x) := fun f => by
        ext j; simp only [Finset.sum_apply]
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      rw [← hsumSingle (fun u : Q i => ∑ b : u ⟶ v,
        doubledArrow k (Q i) b * doubledArrowRev k (Q i) b)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hsumSingle (fun b : u ⟶ v => doubledArrow k (Q i) b * doubledArrowRev k (Q i) b)]
      let e : ((⟨i, u⟩ : DisjointQuiver Q) ⟶ ⟨i, v⟩) ≃ (u ⟶ v) :=
        { toFun := fun ⟨⟨_⟩, b⟩ => b
          invFun := fun b => mkDisjointArrow i b
          left_inv := fun ⟨⟨_⟩, _⟩ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv e _ _ fun b => ?_
      rcases b with ⟨⟨_⟩, b⟩
      change doubledDisjointEquiv k Q (doubledArrow k (DisjointQuiver Q) (mkDisjointArrow i b)) *
          doubledDisjointEquiv k Q (doubledArrowRev k (DisjointQuiver Q) (mkDisjointArrow i b)) =
        Pi.single i (doubledArrow k (Q i) b * doubledArrowRev k (Q i) b)
      rw [hfwdA, hrevA, pi_single_mul_same]
    · intro j _ hji
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro b _
      exact (hji b.1.down).elim
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h1, h2, ← Pi.single_sub]

/-- Preprojective algebra of a finite disjoint union of finite quivers decomposes as the finite
product of the component preprojective algebras. -/
noncomputable def preprojDisjointEquiv
    {I : Type u} [Fintype I] [DecidableEq I]
    (Q : I → Type u) [∀ i, Quiver.{u} (Q i)] [∀ i, Fintype (Q i)]
    [∀ i (x y : Q i), Fintype (x ⟶ y)] :
    PreprojectiveAlgebra k (DisjointQuiver Q) ≃ₐ[k]
      ∀ i : I, PreprojectiveAlgebra k (Q i) := by
  let eD := doubledDisjointEquiv k Q
  let mkTot := RingQuot.mkAlgHom k (PreprojRel k (DisjointQuiver Q))
  let mkComp (i : I) := RingQuot.mkAlgHom k (PreprojRel k (Q i))
  let toPiBase : PathAlgebra k (DoubledQuiver (DisjointQuiver Q)) →ₐ[k]
      ∀ i : I, PreprojectiveAlgebra k (Q i) :=
    { toFun := fun x i => mkComp i (eD x i)
      map_one' := funext fun i => by simp
      map_mul' := fun x y => funext fun i => by simp
      map_zero' := funext fun i => by simp
      map_add' := fun x y => funext fun i => by simp
      commutes' := fun r => funext fun i => by
        simp [Pi.algebraMap_apply] }
  have htoPi : ∀ ⦃x y⦄, PreprojRel k (DisjointQuiver Q) x y → toPiBase x = toPiBase y := by
    intro x y hr
    cases hr with
    | vertex w =>
      rcases w with ⟨i, v⟩
      ext j
      simp only [toPiBase, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        map_zero, Pi.zero_apply, eD, doubledDisjointEquiv_preprojRelElem]
      by_cases hji : j = i
      · subst hji
        simpa using RingQuot.mkAlgHom_rel k (PreprojRel.vertex (k := k) (V := Q j) v)
      · simp [Pi.single_eq_of_ne hji]
  let toPi : PreprojectiveAlgebra k (DisjointQuiver Q) →ₐ[k]
      ∀ i : I, PreprojectiveAlgebra k (Q i) :=
    RingQuot.liftAlgHom k ⟨toPiBase, htoPi⟩
  let pE (i : I) : PreprojectiveAlgebra k (DisjointQuiver Q) :=
    mkTot (eD.symm (Pi.single i 1))
  have hpE_idemp : ∀ i : I, pE i * pE i = pE i := by
    intro i
    simp only [pE, ← map_mul, pi_single_mul_same, mul_one]
  have hpE_orth : ∀ i j : I, i ≠ j → pE i * pE j = 0 := by
    intro i j hij
    simp only [pE, ← map_mul, pi_single_mul_ne hij, map_zero]
  have hpE_sum : ∑ i : I, pE i = 1 := by
    simp only [pE, ← map_sum]
    have h1 : (∑ i : I, (Pi.single i (1 : PathAlgebra k (DoubledQuiver (Q i))) :
        ∀ j, PathAlgebra k (DoubledQuiver (Q j)))) = 1 := by
      ext j; simp
    rw [h1, map_one, map_one]
  have hpE_comm : ∀ (i : I) (x : PreprojectiveAlgebra k (DisjointQuiver Q)),
      pE i * x = x * pE i := by
    intro i x
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (PreprojRel k (DisjointQuiver Q)) x
    change mkTot (eD.symm (Pi.single i 1)) * mkTot y = mkTot y * mkTot (eD.symm (Pi.single i 1))
    rw [← map_mul, ← map_mul]
    apply congrArg mkTot
    apply eD.injective
    ext j
    simp only [map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  let inclCorner (i : I) :
      PreprojectiveAlgebra k (Q i) →ₐ[k] CornerAlg k (pE i) (hpE_idemp i) (hpE_comm i) := by
    let base : PathAlgebra k (DoubledQuiver (Q i)) →ₐ[k]
        CornerAlg k (pE i) (hpE_idemp i) (hpE_comm i) :=
      { toFun := fun x =>
          ⟨mkTot (eD.symm (Pi.single i x)), by
            simp only [pE, ← map_mul, pi_single_mul_same, one_mul]⟩
        map_one' := rfl
        map_mul' := fun x y => by
          apply CornerAlg.ext_val
          change mkTot (eD.symm (Pi.single i (x * y))) =
            mkTot (eD.symm (Pi.single i x)) * mkTot (eD.symm (Pi.single i y))
          rw [← map_mul, ← map_mul, pi_single_mul_same]
        map_zero' := by
          apply CornerAlg.ext_val
          change mkTot (eD.symm (Pi.single i 0)) = 0
          rw [Pi.single_zero, map_zero, map_zero]
        map_add' := fun x y => by
          apply CornerAlg.ext_val
          change mkTot (eD.symm (Pi.single i (x + y))) =
            mkTot (eD.symm (Pi.single i x)) + mkTot (eD.symm (Pi.single i y))
          rw [← map_add, ← map_add, Pi.single_add]
        commutes' := fun r => by
          apply CornerAlg.ext_val
          rw [CornerAlg.algebraMap_val]
          change mkTot (eD.symm (Pi.single i (algebraMap k _ r))) = r • pE i
          rw [Algebra.algebraMap_eq_smul_one, Pi.single_smul, map_smul, map_smul] }
    refine RingQuot.liftAlgHom k ⟨base, ?_⟩
    intro x y hr
    cases hr with
    | vertex v =>
      apply CornerAlg.ext_val
      have hrel : eD.symm (Pi.single i (preprojRelElem k (Q i) v)) =
          preprojRelElem k (DisjointQuiver Q) ⟨i, v⟩ := by
        apply eD.injective
        rw [AlgEquiv.apply_symm_apply, doubledDisjointEquiv_preprojRelElem]
      simpa [base, hrel] using
        RingQuot.mkAlgHom_rel k (PreprojRel.vertex (k := k) (V := DisjointQuiver Q) ⟨i, v⟩)
  let fromPi : (∀ i : I, PreprojectiveAlgebra k (Q i)) →ₐ[k]
      PreprojectiveAlgebra k (DisjointQuiver Q) :=
    piToCorners (A := fun i => PreprojectiveAlgebra k (Q i)) k pE hpE_idemp hpE_comm hpE_orth
      hpE_sum inclCorner
  have hleft : fromPi.comp toPi = AlgHom.id k _ := by
    apply RingQuot.ringQuot_ext'
    apply AlgHom.ext; intro x
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toPi, RingQuot.liftAlgHom_mkAlgHom_apply,
      toPiBase, fromPi, piToCorners, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk]
    have ht : ∀ i : I, (inclCorner i (mkComp i (eD x i))).val =
        mkTot (eD.symm (Pi.single i (eD x i))) := fun i => by
      simp [inclCorner, mkComp]
    simp_rw [ht, ← map_sum]
    change mkTot (eD.symm (∑ j : I, Pi.single j (eD x j))) = mkTot x
    apply congrArg mkTot
    apply eD.injective
    rw [AlgEquiv.apply_symm_apply]
    ext j
    simp
  have hright : toPi.comp fromPi = AlgHom.id k _ := by
    ext f j
    have heval : ∀ (i : I) (y : PreprojectiveAlgebra k (Q i)),
        toPi (inclCorner i y).val j = if h : i = j then h ▸ y else 0 := by
      intro i y
      obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (PreprojRel k (Q i)) y
      have h1 : (inclCorner i (RingQuot.mkAlgHom k (PreprojRel k (Q i)) x)).val =
          mkTot (eD.symm (Pi.single i x)) := by
        simp [inclCorner]
      rw [h1]
      have h2 : toPi (mkTot (eD.symm (Pi.single i x))) j =
          mkComp j ((Pi.single i x : ∀ l, PathAlgebra k (DoubledQuiver (Q l))) j) := by
        simp [toPi, toPiBase, mkTot]
      rw [h2]
      by_cases hji : i = j
      · subst hji; simp [mkComp]
      · simp [hji]
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fromPi, piToCorners, AlgHom.coe_mk,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_sum, Finset.sum_apply]
    simp_rw [heval]
    simp
  exact AlgEquiv.ofAlgHom toPi fromPi hright hleft

end AlgebraDecomp

/-! ## Section 2: `Pi` Linear Categories, `ModuleCat`, and `ProjMod` Decomposition -/

section ModuleDecomp

variable (k : Type u) [Field k]

instance instPreadditivePi {I : Type u} (C : I → Type*) [∀ i, Category* (C i)]
    [∀ i, Preadditive (C i)] : Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f₁ f₂ g := funext fun i => Preadditive.add_comp _ _ _ (f₁ i) (f₂ i) (g i)
  comp_add _ _ _ f g₁ g₂ := funext fun i => Preadditive.comp_add _ _ _ (f i) (g₁ i) (g₂ i)

lemma piHom_sum_apply {I : Type u} {C : I → Type*} [∀ i, Category* (C i)]
    [∀ i, Preadditive (C i)] {α : Type*} (s : Finset α) {X Y : ∀ i, C i}
    (g : α → (X ⟶ Y)) (j : I) : (∑ a ∈ s, g a) j = ∑ a ∈ s, g a j := by
  classical
  refine Finset.induction_on s rfl fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact congrArg (g a j + ·) ih

instance instLinearPi {I : Type u} (C : I → Type*) [∀ i, Category* (C i)]
    [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] : Linear k (∀ i, C i) where
  homModule X Y := inferInstanceAs (Module k (∀ i, X i ⟶ Y i))
  smul_comp _ _ _ r f g := funext fun i => Linear.smul_comp _ _ _ r (f i) (g i)
  comp_smul _ _ _ f r g := funext fun i => Linear.comp_smul _ _ _ (f i) r (g i)

/-- Pointwise equivalence of indexed product categories. -/
def piEquiv {I : Type u} {C D : I → Type*} [∀ i, Category* (C i)] [∀ i, Category* (D i)]
    (E : ∀ i, C i ≌ D i) : (∀ i, C i) ≌ (∀ i, D i) where
  functor :=
    { obj := fun X i => (E i).functor.obj (X i)
      map := fun f i => (E i).functor.map (f i)
      map_id := fun X => funext fun i => (E i).functor.map_id (X i)
      map_comp := fun f g => funext fun i => (E i).functor.map_comp (f i) (g i) }
  inverse :=
    { obj := fun Y i => (E i).inverse.obj (Y i)
      map := fun g i => (E i).inverse.map (g i)
      map_id := fun Y => funext fun i => (E i).inverse.map_id (Y i)
      map_comp := fun f g => funext fun i => (E i).inverse.map_comp (f i) (g i) }
  unitIso :=
    NatIso.ofComponents
      (fun X =>
        { hom := fun i => (E i).unitIso.hom.app (X i)
          inv := fun i => (E i).unitIso.inv.app (X i)
          hom_inv_id := funext fun i => (E i).unitIso.hom_inv_id_app (X i)
          inv_hom_id := funext fun i => (E i).unitIso.inv_hom_id_app (X i) })
      (fun f => funext fun i => (E i).unitIso.hom.naturality (f i))
  counitIso :=
    NatIso.ofComponents
      (fun Y =>
        { hom := fun i => (E i).counitIso.hom.app (Y i)
          inv := fun i => (E i).counitIso.inv.app (Y i)
          hom_inv_id := funext fun i => (E i).counitIso.hom_inv_id_app (Y i)
          inv_hom_id := funext fun i => (E i).counitIso.inv_hom_id_app (Y i) })
      (fun g => funext fun i => (E i).counitIso.hom.naturality (g i))
  functor_unitIso_comp X := funext fun i => (E i).functor_unitIso_comp (X i)

instance instAdditivePiEquiv {I : Type u} {C D : I → Type*} [∀ i, Category* (C i)]
    [∀ i, Category* (D i)] [∀ i, Preadditive (C i)] [∀ i, Preadditive (D i)]
    (E : ∀ i, C i ≌ D i) [∀ i, (E i).functor.Additive] :
    (piEquiv E).functor.Additive where
  map_add := funext fun i => (E i).functor.map_add

instance instLinearPiEquiv {I : Type u} {C D : I → Type*} [∀ i, Category* (C i)]
    [∀ i, Category* (D i)] [∀ i, Preadditive (C i)] [∀ i, Preadditive (D i)]
    [∀ i, Linear k (C i)] [∀ i, Linear k (D i)]
    (E : ∀ i, C i ≌ D i) [∀ i, (E i).functor.Linear k] :
    (piEquiv E).functor.Linear k where
  map_smul f r := funext fun i => (E i).functor.map_smul r (f i)

private lemma equivInverseAdditive {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (E : C ≌ D) [E.functor.Additive] :
    E.inverse.Additive := by
  refine ⟨fun {X Y} {f g} => ?_⟩
  apply E.functor.map_injective
  rw [← cancel_mono (E.counitIso.hom.app Y)]
  simp only [Functor.map_add, add_comp]

private lemma equivInverseLinear {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    (E : C ≌ D) [E.functor.Linear k] : E.inverse.Linear k := by
  refine ⟨fun {X Y} f r => ?_⟩
  apply E.functor.map_injective
  rw [← cancel_mono (E.counitIso.hom.app Y)]
  simp

/-- Clean wrapper for restriction of scalars along any ring homomorphism `f : R →+* S`. -/
structure PullbackMod {R S : Type u} [Ring R] [Ring S] (f : R →+* S) (M : ModuleCat.{u} S) where
  val : M

namespace PullbackMod

variable {R S : Type u} [Ring R] [Ring S] {f : R →+* S} {M : ModuleCat.{u} S}

private lemma ext_val {x y : PullbackMod f M} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : Zero (PullbackMod f M) := ⟨⟨0⟩⟩
instance : Add (PullbackMod f M) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (PullbackMod f M) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (PullbackMod f M) := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance : AddCommGroup (PullbackMod f M) where
  add_assoc a b c := ext_val (add_assoc a.val b.val c.val)
  zero_add a := ext_val (zero_add a.val)
  add_zero a := ext_val (add_zero a.val)
  add_comm a b := ext_val (add_comm a.val b.val)
  neg_add_cancel a := ext_val (neg_add_cancel a.val)
  sub_eq_add_neg a b := ext_val (sub_eq_add_neg a.val b.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module R (PullbackMod f M) where
  smul r x := ⟨f r • x.val⟩
  one_smul x := ext_val (by change f 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul r s x := ext_val (by
    change f (r * s) • x.val = f r • f s • x.val; rw [map_mul, mul_smul])
  smul_zero r := ext_val (smul_zero (f r))
  smul_add r x y := ext_val (smul_add (f r) x.val y.val)
  add_smul r s x := ext_val (by
    change f (r + s) • x.val = f r • x.val + f s • x.val; rw [map_add, add_smul])
  zero_smul x := ext_val (by change f 0 • x.val = 0; rw [map_zero, zero_smul])

end PullbackMod

/-- Exact `k`-linear pullback functor `ModuleCat S ⥤ ModuleCat R` along `f : R →+* S`. -/
def pullbackMod {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    ModuleCat.{u} S ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (PullbackMod f M)
  map g := ModuleCat.ofHom
    { toFun := fun x => ⟨g.hom x.val⟩
      map_add' := fun a b => PullbackMod.ext_val (map_add g.hom a.val b.val)
      map_smul' := fun r x => PullbackMod.ext_val (map_smul g.hom (f r) x.val) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance instPullbackModAdditive {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    (pullbackMod f).Additive where
  map_add := rfl

lemma pullbackMod_exact {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    PreservesFiniteLimits (pullbackMod f) ∧ PreservesFiniteColimits (pullbackMod f) := by
  have hex : ∀ (T : ShortComplex (ModuleCat.{u} S)), T.Exact → (T.map (pullbackMod f)).Exact := by
    intro T hT
    rw [CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢
    intro x
    constructor
    · intro hx
      have hx' : T.g.hom x.val = 0 := congrArg PullbackMod.val hx
      obtain ⟨y, hy⟩ := (hT x.val).mp hx'
      exact ⟨⟨y⟩, PullbackMod.ext_val hy⟩
    · rintro ⟨⟨y⟩, hy⟩
      apply PullbackMod.ext_val
      exact (hT x.val).mpr ⟨y, congrArg PullbackMod.val hy⟩
  exact ((Functor.exact_tfae (pullbackMod f)).out 1 3).mp hex

lemma pullbackMod_linear {R S : Type u} [Ring R] [Ring S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) : (pullbackMod f.toRingHom).Linear k where
  map_smul g r := by
    ext x
    apply PullbackMod.ext_val
    simp only [pullbackMod, ModuleCat.hom_smul, ModuleCat.hom_ofHom, LinearMap.smul_apply]
    change algebraMap k S r • g.hom x.val = f (algebraMap k R r) • g.hom x.val
    rw [f.commutes r]

/-- Equivalence `ModuleCat R ≌ ModuleCat S` induced by a `k`-algebra isomorphism `e : R ≃ₐ[k] S`. -/
def moduleCatAlgEquiv {R S : Type u} [Ring R] [Ring S] [Algebra k R] [Algebra k S]
    (e : R ≃ₐ[k] S) : ModuleCat.{u} R ≌ ModuleCat.{u} S where
  functor := pullbackMod e.symm.toRingHom
  inverse := pullbackMod e.toRingHom
  unitIso :=
    NatIso.ofComponents
      (fun M =>
        { hom := ModuleCat.ofHom
            { toFun := fun m => ⟨⟨m⟩⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun r x => by
                apply PullbackMod.ext_val; apply PullbackMod.ext_val
                change r • x = e.symm (e r) • x
                rw [e.symm_apply_apply] }
          inv := ModuleCat.ofHom
            { toFun := fun x => x.val.val
              map_add' := fun _ _ => rfl
              map_smul' := fun r x => by
                change e.symm (e r) • x.val.val = r • x.val.val
                rw [e.symm_apply_apply] }
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun _ => rfl)
  counitIso :=
    NatIso.ofComponents
      (fun N =>
        { hom := ModuleCat.ofHom
            { toFun := fun x => x.val.val
              map_add' := fun _ _ => rfl
              map_smul' := fun s x => by
                change e (e.symm s) • x.val.val = s • x.val.val
                rw [e.apply_symm_apply] }
          inv := ModuleCat.ofHom
            { toFun := fun n => ⟨⟨n⟩⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun s x => by
                apply PullbackMod.ext_val; apply PullbackMod.ext_val
                change s • x = e (e.symm s) • x
                rw [e.apply_symm_apply] }
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun _ => rfl)
  functor_unitIso_comp _ := rfl

/-- Transport of `ProjMod` along a `k`-algebra isomorphism. -/
noncomputable def projModAlgEquiv {R S : Type u} [Ring R] [Ring S] [Algebra k R] [Algebra k S]
    (e : R ≃ₐ[k] S) : ProjMod R ≌ ProjMod S := by
  classical
  let E := moduleCatAlgEquiv k e
  have hpres : ∀ (M : ModuleCat.{u} R), isFinProj R M → isFinProj S (E.functor.obj M) := by
    intro M ⟨hfin, hproj⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨s, hs⟩ := hfin
      let mkP : M → E.functor.obj M := PullbackMod.mk
      refine ⟨s.image mkP, Submodule.eq_top_iff'.mpr fun x => ?_⟩
      have hx : x.val ∈ Submodule.span R (s : Set M) := hs.symm ▸ Submodule.mem_top
      have hmk : ∀ m ∈ Submodule.span R (s : Set M),
          (mkP m : E.functor.obj M) ∈ Submodule.span S ((s.image mkP : Finset _) : Set _) := by
        intro m hm
        refine Submodule.span_induction (fun y hy => Submodule.subset_span
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
          (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) (fun r y _ hy => ?_) hm
        have : mkP (r • y) = (e r) • mkP y :=
          PullbackMod.ext_val (by change r • y = e.symm (e r) • y; rw [e.symm_apply_apply])
        rw [this]
        exact Submodule.smul_mem _ (e r) hy
      exact hmk x.val hx
    · have : Module.Projective R M := hproj
      have : CategoryTheory.Projective M := inferInstance
      have : CategoryTheory.Projective (E.functor.obj M) :=
        ⟨fun {A B} f g _ => by
          let g' : E.inverse.obj A ⟶ E.inverse.obj B := E.inverse.map g
          have : Epi g' := inferInstance
          let f' : M ⟶ E.inverse.obj B := E.unitIso.hom.app M ≫ E.inverse.map f
          refine ⟨E.functor.map (Projective.factorThru f' g') ≫ E.counitIso.hom.app A, ?_⟩
          have hnat : E.counitIso.hom.app A ≫ g =
              E.functor.map (E.inverse.map g) ≫ E.counitIso.hom.app B :=
            (E.counitIso.hom.naturality g).symm
          rw [assoc, hnat, ← Functor.map_comp_assoc, Projective.factorThru_comp]
          have hnatf := E.counitIso.hom.naturality f
          dsimp at hnatf
          rw [Functor.map_comp, assoc, hnatf, ← assoc, E.functor_unitIso_comp, id_comp]⟩
      exact ModuleCat.projective_of_module_projective (E.functor.obj M)
  have hpresInv : ∀ (N : ModuleCat.{u} S), isFinProj S N → isFinProj R (E.inverse.obj N) := by
    intro N ⟨hfin, hproj⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨s, hs⟩ := hfin
      let mkP : N → E.inverse.obj N := PullbackMod.mk
      refine ⟨s.image mkP, Submodule.eq_top_iff'.mpr fun x => ?_⟩
      have hx : x.val ∈ Submodule.span S (s : Set N) := hs.symm ▸ Submodule.mem_top
      have hmk : ∀ n ∈ Submodule.span S (s : Set N),
          (mkP n : E.inverse.obj N) ∈ Submodule.span R ((s.image mkP : Finset _) : Set _) := by
        intro n hn
        refine Submodule.span_induction (fun y hy => Submodule.subset_span
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
          (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) (fun s y _ hy => ?_) hn
        have : mkP (s • y) = (e.symm s) • mkP y :=
          PullbackMod.ext_val (by change s • y = e (e.symm s) • y; rw [e.apply_symm_apply])
        rw [this]
        exact Submodule.smul_mem _ (e.symm s) hy
      exact hmk x.val hx
    · have : Module.Projective S N := hproj
      have : CategoryTheory.Projective N := inferInstance
      have : CategoryTheory.Projective (E.inverse.obj N) :=
        ⟨fun {A B} f g _ => by
          let g' : E.functor.obj A ⟶ E.functor.obj B := E.functor.map g
          have : Epi g' := inferInstance
          let f' : N ⟶ E.functor.obj B := E.counitIso.inv.app N ≫ E.functor.map f
          refine ⟨E.inverse.map (Projective.factorThru f' g') ≫ E.unitIso.inv.app A, ?_⟩
          have hnat : E.unitIso.inv.app A ≫ g =
              E.inverse.map (E.functor.map g) ≫ E.unitIso.inv.app B :=
            (E.unitIso.inv.naturality g).symm
          rw [assoc, hnat, ← Functor.map_comp_assoc, Projective.factorThru_comp]
          have hnatf := E.unitIso.inv.naturality f
          dsimp at hnatf
          have htri : E.inverse.map (E.counitIso.inv.app N) ≫ E.unitIso.inv.app (E.inverse.obj N) =
              𝟙 (E.inverse.obj N) := E.symm.functor_unitIso_comp N
          rw [Functor.map_comp, assoc, hnatf, ← assoc, htri, id_comp]⟩
      exact ModuleCat.projective_of_module_projective (E.inverse.obj N)
  exact
    { functor := ObjectProperty.lift _ ((isFinProj R).ι ⋙ E.functor) (fun M => hpres M.obj M.2)
      inverse := ObjectProperty.lift _ ((isFinProj S).ι ⋙ E.inverse) (fun N => hpresInv N.obj N.2)
      unitIso := NatIso.ofComponents
        (fun M => (isFinProj R).fullyFaithfulι.preimageIso (E.unitIso.app M.obj))
        (fun f => (isFinProj R).fullyFaithfulι.map_injective (E.unitIso.hom.naturality f.hom))
      counitIso := NatIso.ofComponents
        (fun N => (isFinProj S).fullyFaithfulι.preimageIso (E.counitIso.app N.obj))
        (fun f => (isFinProj S).fullyFaithfulι.map_injective (E.counitIso.hom.naturality f.hom))
      functor_unitIso_comp := fun M =>
        (isFinProj S).fullyFaithfulι.map_injective (E.functor_unitIso_comp M.obj) }

lemma projModAlgEquiv_additive_linear {R S : Type u} [Ring R] [Ring S] [Algebra k R] [Algebra k S]
    (e : R ≃ₐ[k] S) :
    (projModAlgEquiv k e).functor.Additive ∧ (projModAlgEquiv k e).functor.Linear k := by
  have : (pullbackMod e.symm.toRingHom).Linear k := pullbackMod_linear k e.symm.toAlgHom
  exact ⟨⟨by intro _ _ f g; apply InducedCategory.hom_ext; rfl⟩, ⟨fun f r => by
    apply InducedCategory.hom_ext
    exact (pullbackMod e.symm.toRingHom).map_smul r f.hom⟩⟩

/-- Component submodule `e_i • M` of a module `M` over a finite product ring `∀ j, R j`. -/
structure CompSubmod {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)]
    (i : I) (M : ModuleCat.{u} (∀ j, R j)) where
  val : M
  fixed : (Pi.single i (1 : R i) : ∀ j, R j) • val = val

namespace CompSubmod

variable {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)]
  {i : I} {M : ModuleCat.{u} (∀ j, R j)}

private lemma ext_val {x y : CompSubmod i M} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : Zero (CompSubmod i M) := ⟨⟨0, smul_zero _⟩⟩
instance : Add (CompSubmod i M) :=
  ⟨fun x y => ⟨x.val + y.val, by rw [smul_add, x.fixed, y.fixed]⟩⟩
instance : Neg (CompSubmod i M) :=
  ⟨fun x => ⟨-x.val, by rw [smul_neg, x.fixed]⟩⟩
instance : Sub (CompSubmod i M) :=
  ⟨fun x y => ⟨x.val - y.val, by rw [smul_sub, x.fixed, y.fixed]⟩⟩

instance : AddCommGroup (CompSubmod i M) where
  add_assoc a b c := ext_val (add_assoc a.val b.val c.val)
  zero_add a := ext_val (zero_add a.val)
  add_zero a := ext_val (add_zero a.val)
  add_comm a b := ext_val (add_comm a.val b.val)
  neg_add_cancel a := ext_val (neg_add_cancel a.val)
  sub_eq_add_neg a b := ext_val (sub_eq_add_neg a.val b.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module (R i) (CompSubmod i M) where
  smul r x := ⟨(Pi.single i r : ∀ j, R j) • x.val, by
    rw [smul_smul, pi_single_mul_same, one_mul]⟩
  one_smul x := ext_val x.fixed
  mul_smul r s x := ext_val (by
    change (Pi.single i (r * s) : ∀ j, R j) • x.val =
      (Pi.single i r : ∀ j, R j) • ((Pi.single i s : ∀ j, R j) • x.val)
    rw [smul_smul, pi_single_mul_same])
  smul_zero r := ext_val (smul_zero _)
  smul_add r x y := ext_val (smul_add _ x.val y.val)
  add_smul r s x := ext_val (by
    change (Pi.single i (r + s) : ∀ j, R j) • x.val =
      (Pi.single i r : ∀ j, R j) • x.val + (Pi.single i s : ∀ j, R j) • x.val
    rw [Pi.single_add, add_smul])
  zero_smul x := ext_val (by
    change (Pi.single i (0 : R i) : ∀ j, R j) • x.val = 0
    rw [Pi.single_zero, zero_smul])

end CompSubmod

/-- Projection functor `M ↦ e_i • M : ModuleCat (∀ j, R j) ⥤ ModuleCat (R i)`. -/
def modProj {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)] (i : I) :
    ModuleCat.{u} (∀ j, R j) ⥤ ModuleCat.{u} (R i) where
  obj M := ModuleCat.of (R i) (CompSubmod i M)
  map f := ModuleCat.ofHom
    { toFun := fun x => ⟨f.hom x.val, by rw [← map_smul, x.fixed]⟩
      map_add' := fun x y => CompSubmod.ext_val (map_add f.hom x.val y.val)
      map_smul' := fun r x => CompSubmod.ext_val (map_smul f.hom (Pi.single i r) x.val) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inclusion functor `ModuleCat (R i) ⥤ ModuleCat (∀ j, R j)` via `Pi.evalRingHom`. -/
def modIncl {I : Type u} {R : I → Type u} [∀ i, Ring (R i)] (i : I) :
    ModuleCat.{u} (R i) ⥤ ModuleCat.{u} (∀ j, R j) :=
  pullbackMod (Pi.evalRingHom R i)

instance instModProjAdditive {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)]
    (i : I) : (modProj (R := R) i).Additive where
  map_add := rfl

instance instModInclAdditive {I : Type u} {R : I → Type u} [∀ i, Ring (R i)]
    (i : I) : (modIncl (R := R) i).Additive where
  map_add := rfl

lemma modProj_exact {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)] (i : I) :
    PreservesFiniteLimits (modProj (R := R) i) ∧ PreservesFiniteColimits (modProj (R := R) i) := by
  have hex : ∀ (T : ShortComplex (ModuleCat.{u} (∀ j, R j))), T.Exact →
      (T.map (modProj (R := R) i)).Exact := by
    intro T hT
    rw [CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢
    intro x
    constructor
    · intro hx
      have hx' : T.g.hom x.val = 0 := congrArg CompSubmod.val hx
      obtain ⟨y, hy⟩ := (hT x.val).mp hx'
      refine ⟨⟨(Pi.single i (1 : R i) : ∀ j, R j) • y, by
        rw [smul_smul, pi_single_mul_same, one_mul]⟩, ?_⟩
      apply CompSubmod.ext_val
      change T.f.hom ((Pi.single i (1 : R i) : ∀ j, R j) • y) = x.val
      rw [map_smul, hy, x.fixed]
    · rintro ⟨y, hy⟩
      apply CompSubmod.ext_val
      exact (hT x.val).mpr ⟨y.val, congrArg CompSubmod.val hy⟩
  exact ((Functor.exact_tfae (modProj (R := R) i)).out 1 3).mp hex

lemma modProj_linear {I : Type u} [DecidableEq I] {R : I → Type u}
    [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] (i : I) :
    (modProj (R := R) i).Linear k where
  map_smul f r := by
    ext x
    apply CompSubmod.ext_val
    simp only [modProj, ModuleCat.hom_smul, ModuleCat.hom_ofHom, LinearMap.smul_apply]
    change algebraMap k (∀ j, R j) r • f.hom x.val =
      (Pi.single i (algebraMap k (R i) r) : ∀ j, R j) • f.hom x.val
    have h : (Pi.single i (algebraMap k (R i) r) : ∀ j, R j) =
        algebraMap k (∀ j, R j) r * Pi.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    rw [h, mul_smul, ← map_smul f.hom (Pi.single i 1) x.val, x.fixed]

lemma modIncl_linear {I : Type u} {R : I → Type u}
    [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] (i : I) :
    (modIncl (R := R) i).Linear k :=
  pullbackMod_linear k (Pi.evalAlgHom k R i)

lemma modIncl_exact {I : Type u} {R : I → Type u} [∀ i, Ring (R i)] (i : I) :
    PreservesFiniteLimits (modIncl (R := R) i) ∧ PreservesFiniteColimits (modIncl (R := R) i) :=
  pullbackMod_exact (Pi.evalRingHom R i)

/-- Natural projection `p_i : 𝟭 ⟶ modProj i ⋙ modIncl i`. -/
def modPiProj {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)] (i : I) :
    𝟭 (ModuleCat.{u} (∀ j, R j)) ⟶ modProj (R := R) i ⋙ modIncl (R := R) i where
  app M := ModuleCat.ofHom
    { toFun := fun m => ⟨⟨(Pi.single i (1 : R i) : ∀ j, R j) • m, by
        rw [smul_smul, pi_single_mul_same, one_mul]⟩⟩
      map_add' := fun a b => PullbackMod.ext_val (CompSubmod.ext_val (smul_add _ a b))
      map_smul' := fun r m => PullbackMod.ext_val (CompSubmod.ext_val (by
        change (Pi.single i (1 : R i) : ∀ j, R j) • (r • m) =
          (Pi.single i (r i) : ∀ j, R j) • ((Pi.single i (1 : R i) : ∀ j, R j) • m)
        rw [smul_smul, smul_smul]
        congr 1
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji])) }
  naturality M N f := by
    ext m
    apply PullbackMod.ext_val; apply CompSubmod.ext_val
    exact (map_smul f.hom (Pi.single i 1) m).symm

/-- Natural inclusion `ι_i : modProj i ⋙ modIncl i ⟶ 𝟭`. -/
def modPiIncl {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)] (i : I) :
    modProj (R := R) i ⋙ modIncl (R := R) i ⟶ 𝟭 (ModuleCat.{u} (∀ j, R j)) where
  app M := ModuleCat.ofHom
    { toFun := fun x => x.val.val
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change (Pi.single i (r i) : ∀ j, R j) • x.val.val = r • x.val.val
        have h : (Pi.single i (r i) : ∀ j, R j) = r * Pi.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_eq_of_ne hji]
        rw [h, mul_smul, x.val.fixed] }
  naturality _ _ _ := rfl

lemma modPiIncl_comp_proj {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)]
    (i : I) : modPiIncl (R := R) i ≫ modPiProj (R := R) i = 𝟙 _ := by
  ext M x
  apply PullbackMod.ext_val; apply CompSubmod.ext_val
  exact x.val.fixed

lemma modPiIncl_comp_proj_ne {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)]
    {i j : I} (h : i ≠ j) :
    modPiIncl (R := R) i ≫ modPiProj (R := R) j = 0 := by
  ext M x
  apply PullbackMod.ext_val; apply CompSubmod.ext_val
  change (Pi.single j (1 : R j) : ∀ l, R l) • x.val.val = 0
  rw [← x.val.fixed, smul_smul, pi_single_mul_ne h.symm, zero_smul]

lemma sum_modPiProj_comp_incl {I : Type u} [Fintype I] [DecidableEq I]
    {R : I → Type u} [∀ i, Ring (R i)] (M : ModuleCat.{u} (∀ j, R j)) :
    (∑ i : I, (modPiProj (R := R) i).app M ≫ (modPiIncl (R := R) i).app M) = 𝟙 M := by
  ext m
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (∑ i : I, (Pi.single i (1 : R i) : ∀ j, R j) • m) = m
  rw [← Finset.sum_smul]
  have h1 : (∑ i : I, (Pi.single i (1 : R i) : ∀ j, R j)) = 1 := by ext j; simp
  rw [h1, one_smul]

/-- Natural isomorphism `modIncl i ⋙ modProj i ≅ 𝟭 (ModuleCat (R i))`. -/
def modInclProjIso {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)] (i : I) :
    modIncl (R := R) i ⋙ modProj (R := R) i ≅ 𝟭 (ModuleCat.{u} (R i)) :=
  NatIso.ofComponents
    (fun N =>
      { hom := ModuleCat.ofHom
          { toFun := fun x => x.val.val
            map_add' := fun _ _ => rfl
            map_smul' := fun r x => by
              change (Pi.single i r : ∀ j, R j) i • x.val.val = r • x.val.val
              simp }
        inv := ModuleCat.ofHom
          { toFun := fun n => ⟨⟨n⟩, PullbackMod.ext_val (by
              change (Pi.single i (1 : R i) : ∀ j, R j) i • n = n; simp)⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun r n => CompSubmod.ext_val (PullbackMod.ext_val (by
              change r • n = (Pi.single i r : ∀ j, R j) i • n; simp)) }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)

lemma modInclProj_isZero_ne {I : Type u} [DecidableEq I] {R : I → Type u} [∀ i, Ring (R i)]
    {i j : I} (h : i ≠ j) (N : ModuleCat.{u} (R i)) :
    IsZero ((modProj (R := R) j).obj ((modIncl (R := R) i).obj N)) := by
  rw [IsZero.iff_id_eq_zero]
  ext x
  apply CompSubmod.ext_val; apply PullbackMod.ext_val
  have hx := congrArg PullbackMod.val x.fixed
  change (Pi.single j (1 : R j) : ∀ l, R l) i • x.val.val = x.val.val at hx
  rw [Pi.single_eq_of_ne h, zero_smul] at hx
  exact hx.symm

/-- Decomposition equivalence `ProjMod (∀ i, R i) ≌ ∀ i, ProjMod (R i)` for finite `I`. -/
noncomputable def projModPiEquiv {I : Type u} [Fintype I] [DecidableEq I]
    (R : I → Type u) [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] :
    ProjMod (∀ i, R i) ≌ ∀ i : I, ProjMod (R i) := by
  let modFwd : ModuleCat.{u} (∀ i, R i) ⥤ ∀ i : I, ModuleCat.{u} (R i) :=
    { obj := fun M i => (modProj (R := R) i).obj M
      map := fun f i => (modProj (R := R) i).map f
      map_id := fun M => funext fun i => (modProj (R := R) i).map_id M
      map_comp := fun f g => funext fun i => (modProj (R := R) i).map_comp f g }
  let modBwd : (∀ i : I, ModuleCat.{u} (R i)) ⥤ ModuleCat.{u} (∀ i, R i) :=
    { obj := fun N => ModuleCat.of (∀ i, R i) (∀ i, N i)
      map := fun f => ModuleCat.ofHom
        { toFun := fun x i => (f i).hom (x i)
          map_add' := fun x y => funext fun i => map_add (f i).hom (x i) (y i)
          map_smul' := fun r x => funext fun i => map_smul (f i).hom (r i) (x i) }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let unitIso : 𝟭 _ ≅ modFwd ⋙ modBwd :=
    NatIso.ofComponents
      (fun M =>
        { hom := ModuleCat.ofHom
            { toFun := fun m i => (((modPiProj (R := R) i).app M).hom m).val
              map_add' := fun a b => funext fun i => CompSubmod.ext_val (smul_add _ a b)
              map_smul' := fun r m => funext fun i =>
                congrArg PullbackMod.val (((modPiProj (R := R) i).app M).hom.map_smul r m) }
          inv := ModuleCat.ofHom
            { toFun := fun x => ∑ i : I, (x i).val
              map_add' := fun x y => Finset.sum_add_distrib
              map_smul' := fun r x => by
                simp only [Finset.smul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                exact (((modPiIncl (R := R) i).app M).hom.map_smul r ⟨x i⟩) }
          hom_inv_id := by
            ext m
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
              LinearMap.coe_mk, AddHom.coe_mk, ModuleCat.hom_id, LinearMap.id_apply]
            change (∑ i : I, (Pi.single i (1 : R i) : ∀ j, R j) • m) = m
            rw [← Finset.sum_smul]
            have h1 : (∑ i : I, (Pi.single i (1 : R i) : ∀ j, R j)) = 1 := by ext j; simp
            rw [h1, one_smul]
          inv_hom_id := by
            ext x
            funext i
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
              LinearMap.coe_mk, AddHom.coe_mk, ModuleCat.hom_id, LinearMap.id_apply]
            apply CompSubmod.ext_val
            change (Pi.single i (1 : R i) : ∀ j, R j) • (∑ j : I, (x j).val) = (x i).val
            rw [Finset.smul_sum, Finset.sum_eq_single i]
            · exact (x i).fixed
            · intro j _ hji
              rw [← (x j).fixed, smul_smul, pi_single_mul_ne hji.symm, zero_smul]
            · intro hi; exact (hi (Finset.mem_univ i)).elim })
      (fun f => by
        apply ModuleCat.hom_ext; ext m; funext i
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          LinearMap.coe_mk, AddHom.coe_mk]
        apply CompSubmod.ext_val
        exact (map_smul f.hom (Pi.single i 1) m).symm)
  let counitIso : modBwd ⋙ modFwd ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun N =>
        { hom := fun i => ModuleCat.ofHom
            { toFun := fun x => x.val i
              map_add' := fun _ _ => rfl
              map_smul' := fun r x => by
                change (Pi.single i r : ∀ j, R j) i • x.val i = r • x.val i
                rw [Pi.single_eq_same] }
          inv := fun i => ModuleCat.ofHom
            { toFun := fun n => ⟨Pi.single i n, by
                ext j
                change (Pi.single i (1 : R i) : ∀ l, R l) j • (Pi.single i n : ∀ l, N l) j =
                  (Pi.single i n : ∀ l, N l) j
                by_cases hji : j = i
                · subst hji; simp [Pi.single_eq_same]
                · simp [Pi.single_eq_of_ne hji]⟩
              map_add' := fun a b => CompSubmod.ext_val (by
                ext j
                change (Pi.single i (a + b) : ∀ l, N l) j =
                  (Pi.single i a : ∀ l, N l) j + (Pi.single i b : ∀ l, N l) j
                by_cases hji : j = i
                · subst hji; simp [Pi.single_eq_same]
                · simp [Pi.single_eq_of_ne hji])
              map_smul' := fun r n => CompSubmod.ext_val (by
                ext j
                change (Pi.single i (r • n) : ∀ l, N l) j =
                  (Pi.single i r : ∀ l, R l) j • (Pi.single i n : ∀ l, N l) j
                by_cases hji : j = i
                · subst hji; simp [Pi.single_eq_same]
                · simp [Pi.single_eq_of_ne hji]) }
          hom_inv_id := funext fun i => by
            ext x
            simp only [Pi.id_apply, ModuleCat.hom_id, LinearMap.id_apply]
            apply CompSubmod.ext_val
            ext j
            change (Pi.single i (x.val i) : ∀ l, N l) j = x.val j
            by_cases hji : j = i
            · subst hji; simp
            · have hx : (Pi.single i (1 : R i) : ∀ l, R l) j • x.val j = x.val j :=
                congrFun x.fixed j
              rw [Pi.single_eq_of_ne hji, zero_smul] at hx
              rw [Pi.single_eq_of_ne hji]
              exact hx
          inv_hom_id := funext fun i => ModuleCat.hom_ext <| LinearMap.ext fun n => by
            change (Pi.single i n : ∀ l, N l) i = n
            exact @Pi.single_eq_same I (fun l => N l) _ _ i n })
      (fun _ => funext fun _ => rfl)
  let modEq : ModuleCat.{u} (∀ i, R i) ≌ ∀ i : I, ModuleCat.{u} (R i) :=
    { functor := modFwd
      inverse := modBwd
      unitIso := unitIso
      counitIso := counitIso
      functor_unitIso_comp := fun M => funext fun i => by
        ext x
        change (⟨(Pi.single i (1 : R i) : ∀ j, R j) • x.val, _⟩ : CompSubmod i M) = x
        exact CompSubmod.ext_val x.fixed }
  have hFwd : ∀ (M : ModuleCat.{u} (∀ i, R i)),
      isFinProj (∀ i, R i) M → ∀ i, isFinProj (R i) (modFwd.obj M i) := by
    classical
    intro M ⟨hfin, hproj⟩ i
    refine ⟨?_, ?_⟩
    · obtain ⟨s, hs⟩ := hfin
      let p : M → CompSubmod i M := fun m => (((modPiProj (R := R) i).app M).hom m).val
      refine ⟨s.image p, Submodule.eq_top_iff'.mpr fun x => ?_⟩
      have hx : x.val ∈ Submodule.span (∀ j, R j) (s : Set M) := hs.symm ▸ Submodule.mem_top
      have hpx : p x.val = x := CompSubmod.ext_val x.fixed
      rw [← hpx]
      refine Submodule.span_induction (fun y hy => Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hy)))
        (by
          have hp0 : p 0 = 0 := CompSubmod.ext_val (smul_zero _)
          rw [hp0]; exact Submodule.zero_mem _)
        (fun a b _ _ iha ihb => by
          have : p (a + b) = p a + p b := CompSubmod.ext_val (smul_add _ a b)
          rw [this]; exact Submodule.add_mem _ iha ihb)
        (fun r a _ iha => by
          have : p (r • a) = r i • p a :=
            congrArg PullbackMod.val (((modPiProj (R := R) i).app M).hom.map_smul r a)
          rw [this]; exact Submodule.smul_mem _ (r i) iha) hx
    · have : Module.Projective (∀ j, R j) M := hproj
      refine Module.Projective.of_lifting_property fun {A B} _ _ _ _ f g hf => ?_
      let f' : (modIncl (R := R) i).obj (ModuleCat.of (R i) A) ⟶
          (modIncl (R := R) i).obj (ModuleCat.of (R i) B) :=
        (modIncl (R := R) i).map (ModuleCat.ofHom f)
      let g' : M ⟶ (modIncl (R := R) i).obj (ModuleCat.of (R i) B) :=
        (modPiProj (R := R) i).app M ≫ (modIncl (R := R) i).map (ModuleCat.ofHom g)
      have hf' : Function.Surjective f'.hom := fun ⟨b⟩ => by
        obtain ⟨a, ha⟩ := hf b
        exact ⟨⟨a⟩, PullbackMod.ext_val ha⟩
      obtain ⟨h', hh'⟩ := Module.projective_lifting_property f'.hom g'.hom hf'
      refine ⟨{ toFun := fun x => (h' x.val).val
                map_add' := fun a b => congrArg PullbackMod.val (map_add h' a.val b.val)
                map_smul' := fun r x => by
                  have h1 := congrArg PullbackMod.val (h'.map_smul (Pi.single i r) x.val)
                  change (h' ((Pi.single i r : ∀ j, R j) • x.val)).val = r • (h' x.val).val
                  rw [h1]
                  change (Pi.single i r : ∀ j, R j) i • (h' x.val).val = r • (h' x.val).val
                  rw [Pi.single_eq_same] }, ?_⟩
      ext x
      have h0 := congrArg PullbackMod.val (LinearMap.congr_fun hh' x.val)
      have hpx : (((modPiProj (R := R) i).app M).hom x.val).val = x := CompSubmod.ext_val x.fixed
      change f (h' x.val).val = g (((modPiProj (R := R) i).app M).hom x.val).val at h0
      rw [hpx] at h0
      exact h0
  have hBwd : ∀ (N : ∀ i : I, ModuleCat.{u} (R i)),
      (∀ i, isFinProj (R i) (N i)) → isFinProj (∀ i, R i) (modBwd.obj N) := by
    classical
    intro N hN
    refine ⟨?_, ?_⟩
    · choose s hs using fun i => (hN i).1.fg_top
      refine ⟨Finset.univ.biUnion fun i => (s i).image (Pi.single i),
        Submodule.eq_top_iff'.mpr fun x => ?_⟩
      have hx : x = ∑ i : I, Pi.single i (x i) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same]
        · intro i _ hij; simp only [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hx]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hxi : x i ∈ Submodule.span (R i) (s i : Set (N i)) := (hs i).symm ▸ Submodule.mem_top
      refine Submodule.span_induction (fun y hy => Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hy⟩)))
        (by rw [Pi.single_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ iha ihb => by
          have ha : (Pi.single i (a + b) : ∀ l, N l) =
              (Pi.single i a : ∀ l, N l) + (Pi.single i b : ∀ l, N l) := by
            ext j; by_cases hji : j = i
            · subst hji; simp [Pi.single_eq_same]
            · simp [Pi.single_eq_of_ne hji]
          rw [ha]; exact Submodule.add_mem _ iha ihb)
        (fun r a _ iha => by
          have : (Pi.single i (r • a) : ∀ j, N j) =
              (Pi.single i r : ∀ j, R j) • (Pi.single i a : ∀ j, N j) := by
            ext j
            change (Pi.single i (r • a) : ∀ l, N l) j =
              (Pi.single i r : ∀ l, R l) j • (Pi.single i a : ∀ l, N l) j
            by_cases hji : j = i
            · subst hji; simp [Pi.single_eq_same]
            · simp [Pi.single_eq_of_ne hji]
          rw [this]; exact Submodule.smul_mem _ _ iha) hxi
    · refine Module.Projective.of_lifting_property fun {A B} _ _ _ _ f g hf => ?_
      let AM := ModuleCat.of (∀ j, R j) A
      have hlift : ∀ i : I, ∃ hi : N i →ₗ[R i] CompSubmod i AM,
          ((modProj (R := R) i).map (ModuleCat.ofHom f)).hom.comp hi =
            ((modProj (R := R) i).map (ModuleCat.ofHom g)).hom.comp
              (counitIso.inv.app N i).hom := by
        intro i
        have : Module.Projective (R i) (N i) := (hN i).2
        refine Module.projective_lifting_property _ _ fun y => ?_
        obtain ⟨a, ha⟩ := hf y.val
        refine ⟨⟨(Pi.single i (1 : R i) : ∀ j, R j) • a, by
          rw [smul_smul, pi_single_mul_same, one_mul]⟩, ?_⟩
        apply CompSubmod.ext_val
        change f ((Pi.single i (1 : R i) : ∀ j, R j) • a) = y.val
        rw [map_smul, ha, y.fixed]
      choose hi hhi using hlift
      refine ⟨{ toFun := fun x => ∑ i : I, (hi i (x i)).val
                map_add' := fun x y => by
                  change (∑ i : I, (hi i (x i + y i)).val) =
                    (∑ i : I, (hi i (x i)).val) + ∑ i : I, (hi i (y i)).val
                  simp only [map_add]
                  exact Finset.sum_add_distrib
                map_smul' := fun r x => by
                  change (∑ i : I, (hi i (r i • x i)).val) = r • ∑ i : I, (hi i (x i)).val
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [map_smul]
                  change (Pi.single i (r i) : ∀ j, R j) • (hi i (x i)).val = r • (hi i (x i)).val
                  have hrm : (Pi.single i (r i) : ∀ j, R j) = r * Pi.single i (1 : R i) := by
                    ext j; by_cases hji : j = i
                    · subst hji; simp [Pi.single_eq_same]
                    · simp [Pi.single_eq_of_ne hji]
                  rw [hrm, mul_smul, (hi i (x i)).fixed] }, ?_⟩
      ext x
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      have hstep : ∀ i : I, f (hi i (x i)).val = g (Pi.single i (x i)) := fun i =>
        congrArg CompSubmod.val (LinearMap.congr_fun (hhi i) (x i))
      simp_rw [hstep, ← map_sum]
      congr 1; ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same]
      · intro i _ hij; simp only [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  exact
    { functor :=
        { obj := fun M i => ⟨modFwd.obj M.obj i, hFwd M.obj M.2 i⟩
          map := fun f i => InducedCategory.homMk (modFwd.map f.hom i)
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      inverse :=
        { obj := fun N => ⟨modBwd.obj (fun i => (N i).obj), hBwd _ (fun i => (N i).2)⟩
          map := fun f => InducedCategory.homMk
            (modBwd.map (fun i => (f i).hom))
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      unitIso := NatIso.ofComponents
        (fun M => (isFinProj (∀ i, R i)).fullyFaithfulι.preimageIso (modEq.unitIso.app M.obj))
        (fun f => (isFinProj (∀ i, R i)).fullyFaithfulι.map_injective
          (modEq.unitIso.hom.naturality f.hom))
      counitIso := NatIso.ofComponents
        (fun N =>
          { hom := fun i => InducedCategory.homMk
              (modEq.counitIso.hom.app (fun j => (N j).obj) i)
            inv := fun i => InducedCategory.homMk
              (modEq.counitIso.inv.app (fun j => (N j).obj) i)
            hom_inv_id := funext fun i => InducedCategory.hom_ext
              (congrFun (modEq.counitIso.hom_inv_id_app (fun j => (N j).obj)) i)
            inv_hom_id := funext fun i => InducedCategory.hom_ext
              (congrFun (modEq.counitIso.inv_hom_id_app (fun j => (N j).obj)) i) })
        (fun f => funext fun i => InducedCategory.hom_ext
          (congrFun (modEq.counitIso.hom.naturality (fun j => (f j).hom)) i))
      functor_unitIso_comp := fun M => funext fun i => InducedCategory.hom_ext
        (congrFun (modEq.functor_unitIso_comp M.obj) i) }

lemma projModPiEquiv_additive_linear {I : Type u} [Fintype I] [DecidableEq I]
    (R : I → Type u) [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] :
    (projModPiEquiv k R).functor.Additive ∧ (projModPiEquiv k R).functor.Linear k := by
  have := fun i => modProj_linear k (R := R) i
  refine ⟨⟨by
    intro _ _ f g
    funext i
    apply InducedCategory.hom_ext
    dsimp [projModPiEquiv]
    exact (modProj (R := R) i).map_add⟩, ⟨fun f r => funext fun i => by
    apply InducedCategory.hom_ext
    dsimp [projModPiEquiv]
    exact (modProj (R := R) i).map_smul r f.hom⟩⟩

end ModuleDecomp

/-! ## Section 3: `BoundedDerived` Transport and Finite-Product Decomposition -/

section DerivedDecomp

variable (k : Type u) [Field k]

private lemma biproduct_lift_eq_u {C : Type*} [Category* C] [Preadditive C]
    {I : Type u} [Fintype I] [DecidableEq I] {f : I → C} [HasBiproduct f]
    {T : C} (g : ∀ i, T ⟶ f i) :
    biproduct.lift g = ∑ i : I, g i ≫ biproduct.ι f i := by
  apply biproduct.hom_ext; intro j
  simp only [Preadditive.sum_comp, biproduct.ι_π, comp_dite, biproduct.lift_π,
    assoc, comp_zero, Finset.sum_dite_eq', Finset.mem_univ, eqToHom_refl, comp_id, ite_true]

private lemma biproduct_desc_eq_u {C : Type*} [Category* C] [Preadditive C]
    {I : Type u} [Fintype I] [DecidableEq I] {f : I → C} [HasBiproduct f]
    {U : C} (h : ∀ i, f i ⟶ U) :
    biproduct.desc h = ∑ i : I, biproduct.π f i ≫ h i := by
  apply biproduct.hom_ext'; intro j
  simp only [Preadditive.comp_sum, biproduct.ι_π_assoc, dite_comp, biproduct.ι_desc,
    zero_comp, Finset.sum_dite_eq, Finset.mem_univ, eqToHom_refl, id_comp, ite_true]

private lemma biproduct_lift_desc_u {C : Type*} [Category* C] [Preadditive C]
    {I : Type u} [Fintype I] [DecidableEq I] {f : I → C} [HasBiproduct f]
    {T U : C} (g : ∀ i, T ⟶ f i) (h : ∀ i, f i ⟶ U) :
    biproduct.lift g ≫ biproduct.desc h = ∑ i : I, g i ≫ h i := by
  rw [biproduct_lift_eq_u, biproduct_desc_eq_u]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, assoc, biproduct.ι_π_assoc,
    dite_comp, comp_dite, zero_comp, comp_zero,
    Finset.sum_dite_eq', Finset.mem_univ, eqToHom_refl, id_comp, ite_true]

private lemma biproduct_total_u {C : Type*} [Category* C] [Preadditive C]
    {I : Type u} [Fintype I] [DecidableEq I] (f : I → C) [HasBiproduct f] :
    (∑ i : I, biproduct.π f i ≫ biproduct.ι f i) = 𝟙 (⨁ f) := by
  apply biproduct.hom_ext'; intro j
  simp only [Preadditive.comp_sum, biproduct.ι_π_assoc, dite_comp, zero_comp,
    Finset.sum_dite_eq, Finset.mem_univ, eqToHom_refl, id_comp, comp_id, ite_true]

/-- For an exact `k`-linear functor `F : ModuleCat A ⥤ ModuleCat B` preserving `Module.Finite k`,
the induced functor `F.mapDerivedCategory` preserves `boundedFinDimProp k`. -/
lemma mapDerivedCategory_preserves_boundedFinDim
    {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (F : ModuleCat.{u} A ⥤ ModuleCat.{u} B)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Linear k]
    (hFfin : ∀ M : ModuleCat.{u} A, Module.Finite k M → Module.Finite k (F.obj M))
    (X : DerivedCategory (ModuleCat.{u} A)) (hX : boundedFinDimProp k A X) :
    boundedFinDimProp k B (F.mapDerivedCategory.obj X) := by
  have hHomIso : ∀ (n : ℤ),
      Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) n).obj
        (F.mapDerivedCategory.obj X) ≅
        F.obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X)) := by
    intro n
    let K := DerivedCategory.Q.objPreimage X
    let eX : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
    let e1 : F.mapDerivedCategory.obj X ≅
        DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
      F.mapDerivedCategory.mapIso eX.symm ≪≫ F.mapDerivedCategoryFactors.app K
    let e2 := (DerivedCategory.homologyFunctor (ModuleCat.{u} B) n).mapIso e1 ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) n).app _
    let e3 : ((F.mapHomologicalComplex (.up ℤ)).obj K).homology n ≅ F.obj (K.homology n) :=
      (K.sc n).mapHomologyIso F
    let e4 := F.mapIso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).symm.app K ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).mapIso eX)
    exact ⟨e2 ≪≫ e3 ≪≫ e4⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hX.1
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · change DerivedCategory.IsGE X a at ha
      change DerivedCategory.IsGE (F.mapDerivedCategory.obj X) a
      rw [DerivedCategory.isGE_iff] at ha ⊢
      intro n hn
      obtain ⟨e⟩ := hHomIso n
      exact (F.map_isZero (ha n hn)).of_iso e
    · change DerivedCategory.IsLE X b at hb
      change DerivedCategory.IsLE (F.mapDerivedCategory.obj X) b
      rw [DerivedCategory.isLE_iff] at hb ⊢
      intro n hn
      obtain ⟨e⟩ := hHomIso n
      exact (F.map_isZero (hb n hn)).of_iso e
  · intro n
    obtain ⟨e⟩ := hHomIso n
    have : Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X) := hX.2 n
    have : Module.Finite k (F.obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X)) :=
      hFfin _ inferInstance
    let f : F.obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X) ≃ₗ[k]
        (DerivedCategory.homologyFunctor (ModuleCat.{u} B) n).obj (F.mapDerivedCategory.obj X) :=
      { toAddEquiv := e.symm.toLinearEquiv.toAddEquiv
        map_smul' := fun r x => e.symm.toLinearEquiv.map_smul (algebraMap k B r) x }
    exact Module.Finite.equiv f

/-- Lift a natural transformation `τ : F₁ ⟶ F₂` between exact functors to `DerivedCategory`. -/
noncomputable def liftDerivedNatTrans {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    {F₁ F₂ : C₁ ⥤ C₂}
    [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    (τ : F₁ ⟶ F₂) : F₁.mapDerivedCategory ⟶ F₂.mapDerivedCategory :=
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    (F₁.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (F₂.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    F₁.mapDerivedCategory F₂.mapDerivedCategory
    (Functor.whiskerRight ((NatTrans.mapHomologicalComplex τ (.up ℤ))) DerivedCategory.Q)

/-- Composition isomorphism
`(F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory`. -/
noncomputable def mapDerivedCategoryComp {C₁ C₂ C₃ : Type*}
    [Category* C₁] [Category* C₂] [Category* C₃]
    [Abelian C₁] [Abelian C₂] [Abelian C₃]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory := by
  haveI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)) _⟩
  exact Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (F ⋙ G).mapDerivedCategory (F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (Iso.refl _)

/-- Identity isomorphism `(𝟭 C).mapDerivedCategory ≅ 𝟭 (DerivedCategory C)`. -/
noncomputable def mapDerivedCategoryId (C : Type*) [Category* C] [Abelian C]
    [HasDerivedCategory C] :
    (𝟭 C).mapDerivedCategory ≅ 𝟭 (DerivedCategory C) :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      ((𝟭 C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) (𝟭 (DerivedCategory C)) :=
    ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso C (.up ℤ)).symm _⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    ((𝟭 C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    ((𝟭 C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (𝟭 C).mapDerivedCategory (𝟭 (DerivedCategory C)) (Iso.refl _)

/-- Equivalence `BoundedDerived k A ≌ BoundedDerived k B` induced by `e : A ≃ₐ[k] B`,
commuting with triangulated shift and `k`-linear. -/
noncomputable def boundedDerivedAlgEquiv
    {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    BoundedDerived k A ≌ BoundedDerived k B := by
  let E := moduleCatAlgEquiv k e
  haveI : E.functor.Additive := instPullbackModAdditive e.symm.toRingHom
  haveI : E.inverse.Additive := instPullbackModAdditive e.toRingHom
  haveI : PreservesFiniteLimits E.functor := (pullbackMod_exact e.symm.toRingHom).1
  haveI : PreservesFiniteColimits E.functor := (pullbackMod_exact e.symm.toRingHom).2
  haveI : PreservesFiniteLimits E.inverse := (pullbackMod_exact e.toRingHom).1
  haveI : PreservesFiniteColimits E.inverse := (pullbackMod_exact e.toRingHom).2
  haveI : E.functor.Linear k := pullbackMod_linear k e.symm.toAlgHom
  haveI : E.inverse.Linear k := pullbackMod_linear k e.toAlgHom
  let FD := E.functor.mapDerivedCategory
  let GD := E.inverse.mapDerivedCategory
  have hunitD : 𝟭 _ ≅ FD ⋙ GD :=
    (mapDerivedCategoryId (ModuleCat.{u} A)).symm ≪≫
      Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _ _ _ _
        (Functor.isoWhiskerRight
          (NatIso.mapHomologicalComplex E.unitIso (.up ℤ)) DerivedCategory.Q) ≪≫
      mapDerivedCategoryComp E.functor E.inverse
  have hcounitD : GD ⋙ FD ≅ 𝟭 _ :=
    (mapDerivedCategoryComp E.inverse E.functor).symm ≪≫
      Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _ _ _ _
        (Functor.isoWhiskerRight
          (NatIso.mapHomologicalComplex E.counitIso (.up ℤ)) DerivedCategory.Q) ≪≫
      mapDerivedCategoryId (ModuleCat.{u} B)
  let ED' : DerivedCategory (ModuleCat.{u} A) ≌ DerivedCategory (ModuleCat.{u} B) :=
    CategoryTheory.Equivalence.mk FD GD hunitD hcounitD
  have hFinF : ∀ M : ModuleCat.{u} A, Module.Finite k M → Module.Finite k (E.functor.obj M) := by
    intro M hM
    let f : M ≃ₗ[k] E.functor.obj M :=
      { toFun := PullbackMod.mk, invFun := PullbackMod.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun r x => PullbackMod.ext_val (by
          change algebraMap k A r • x = e.symm (algebraMap k B r) • x
          rw [e.symm.commutes]) }
    exact Module.Finite.equiv f
  have hFinG : ∀ N : ModuleCat.{u} B, Module.Finite k N → Module.Finite k (E.inverse.obj N) := by
    intro N hN
    let f : N ≃ₗ[k] E.inverse.obj N :=
      { toFun := PullbackMod.mk, invFun := PullbackMod.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun r x => PullbackMod.ext_val (by
          change algebraMap k B r • x = e (algebraMap k A r) • x
          rw [e.commutes]) }
    exact Module.Finite.equiv f
  exact
    { functor := ObjectProperty.lift _ ((boundedFinDimProp k A).ι ⋙ ED'.functor)
        (fun X => mapDerivedCategory_preserves_boundedFinDim k E.functor hFinF X.obj X.2)
      inverse := ObjectProperty.lift _ ((boundedFinDimProp k B).ι ⋙ ED'.inverse)
        (fun Y => mapDerivedCategory_preserves_boundedFinDim k E.inverse hFinG Y.obj Y.2)
      unitIso := NatIso.ofComponents
        (fun X => (boundedFinDimProp k A).fullyFaithfulι.preimageIso (ED'.unitIso.app X.obj))
        (fun f => (boundedFinDimProp k A).fullyFaithfulι.map_injective
          (ED'.unitIso.hom.naturality f.hom))
      counitIso := NatIso.ofComponents
        (fun Y => (boundedFinDimProp k B).fullyFaithfulι.preimageIso (ED'.counitIso.app Y.obj))
        (fun f => (boundedFinDimProp k B).fullyFaithfulι.map_injective
          (ED'.counitIso.hom.naturality f.hom))
      functor_unitIso_comp := fun X =>
        (boundedFinDimProp k B).fullyFaithfulι.map_injective (ED'.functor_unitIso_comp X.obj) }

lemma boundedDerivedAlgEquiv_props
    {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    (boundedDerivedAlgEquiv k e).functor.Additive ∧
    (boundedDerivedAlgEquiv k e).functor.Linear k ∧
    Nonempty ((boundedDerivedAlgEquiv k e).functor.CommShift ℤ) := by
  have : (moduleCatAlgEquiv k e).functor.Additive := instPullbackModAdditive e.symm.toRingHom
  have : PreservesFiniteLimits (moduleCatAlgEquiv k e).functor :=
    (pullbackMod_exact e.symm.toRingHom).1
  have : PreservesFiniteColimits (moduleCatAlgEquiv k e).functor :=
    (pullbackMod_exact e.symm.toRingHom).2
  have : (moduleCatAlgEquiv k e).functor.Linear k := pullbackMod_linear k e.symm.toAlgHom
  refine ⟨⟨by intro _ _ f g; apply InducedCategory.hom_ext
              dsimp [boundedDerivedAlgEquiv, CategoryTheory.Equivalence.mk]
              exact (moduleCatAlgEquiv k e).functor.mapDerivedCategory.map_add⟩,
          ⟨fun f r => by apply InducedCategory.hom_ext
                         dsimp [boundedDerivedAlgEquiv, CategoryTheory.Equivalence.mk]
                         exact (moduleCatAlgEquiv k e).functor.mapDerivedCategory.map_smul r f.hom⟩,
          ⟨by
            dsimp [boundedDerivedAlgEquiv, CategoryTheory.Equivalence.mk]
            have : ((boundedFinDimProp k A).ι ⋙
                (moduleCatAlgEquiv k e).functor.mapDerivedCategory).CommShift ℤ := inferInstance
            infer_instance⟩⟩

/-- Pointwise `HasShift` on a product category `∀ i, C i`. -/
noncomputable abbrev piHasShift {I : Type u} (C : I → Type*) [∀ i, Category* (C i)]
    (h : ∀ i, HasShift (C i) ℤ) : HasShift (∀ i, C i) ℤ :=
  hasShiftMk (∀ i, C i) ℤ
    { F := fun n =>
        { obj := fun X i => (@shiftFunctor (C i) ℤ _ _ (h i) n).obj (X i)
          map := fun f i => (@shiftFunctor (C i) ℤ _ _ (h i) n).map (f i)
          map_id := fun X => funext fun i => (@shiftFunctor (C i) ℤ _ _ (h i) n).map_id (X i)
          map_comp := fun f g => funext fun i =>
            (@shiftFunctor (C i) ℤ _ _ (h i) n).map_comp (f i) (g i) }
      zero := NatIso.ofComponents
        (fun X =>
          { hom := fun i => (@shiftFunctorZero (C i) ℤ _ _ (h i)).hom.app (X i)
            inv := fun i => (@shiftFunctorZero (C i) ℤ _ _ (h i)).inv.app (X i)
            hom_inv_id := funext fun i => (@shiftFunctorZero (C i) ℤ _ _ (h i)).hom_inv_id_app (X i)
            inv_hom_id := funext fun i =>
              (@shiftFunctorZero (C i) ℤ _ _ (h i)).inv_hom_id_app (X i) })
        (fun f => funext fun i => (@shiftFunctorZero (C i) ℤ _ _ (h i)).hom.naturality (f i))
      add := fun a b => NatIso.ofComponents
        (fun X =>
          { hom := fun i => (@shiftFunctorAdd (C i) ℤ _ _ (h i) a b).hom.app (X i)
            inv := fun i => (@shiftFunctorAdd (C i) ℤ _ _ (h i) a b).inv.app (X i)
            hom_inv_id := funext fun i =>
              (@shiftFunctorAdd (C i) ℤ _ _ (h i) a b).hom_inv_id_app (X i)
            inv_hom_id := funext fun i =>
              (@shiftFunctorAdd (C i) ℤ _ _ (h i) a b).inv_hom_id_app (X i) })
        (fun f => funext fun i => (@shiftFunctorAdd (C i) ℤ _ _ (h i) a b).hom.naturality (f i))
      assoc_hom_app := fun m₁ m₂ m₃ X => funext fun i => by
        let _ := h i
        have := shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ (X i)
        simpa [shiftFunctorAdd', eqToHom_map, eqToHom_app] using this
      zero_add_hom_app := fun n X => funext fun i => by
        let _ := h i
        simpa [eqToHom_map] using (shiftFunctorAdd_zero_add_hom_app n (X i))
      add_zero_hom_app := fun n X => funext fun i => by
        let _ := h i
        simpa [eqToHom_map] using (shiftFunctorAdd_add_zero_hom_app n (X i)) }

instance instAdditivePiHasShift {I : Type u} (C : I → Type*) [∀ i, Category* (C i)]
    [∀ i, Preadditive (C i)] (h : ∀ i, HasShift (C i) ℤ)
    [∀ i (n : ℤ), (@shiftFunctor (C i) ℤ _ _ (h i) n).Additive] (n : ℤ) :
    (@shiftFunctor (∀ i, C i) ℤ _ _ (piHasShift C h) n).Additive where
  map_add := funext fun i => (@shiftFunctor (C i) ℤ _ _ (h i) n).map_add

instance instLinearPiHasShift {I : Type u} (C : I → Type*) [∀ i, Category* (C i)]
    [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] (h : ∀ i, HasShift (C i) ℤ)
    [∀ i (n : ℤ), (@shiftFunctor (C i) ℤ _ _ (h i) n).Linear k] (n : ℤ) :
    (@shiftFunctor (∀ i, C i) ℤ _ _ (piHasShift C h) n).Linear k where
  map_smul f r := funext fun i => (@shiftFunctor (C i) ℤ _ _ (h i) n).map_smul r (f i)

/-- Product decomposition `BoundedDerived k (∀ i, A i) ≌ ∀ i, BoundedDerived k (A i)`
for finite `I`, which is `k`-linear and commutes with triangulated shift. -/
noncomputable def boundedDerivedPiEquiv {I : Type u} [Fintype I] [DecidableEq I]
    (A : I → Type u) [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] :
    BoundedDerived k (∀ i, A i) ≌ ∀ i : I, BoundedDerived k (A i) := by
  have := fun i => (modProj_exact (R := A) i).1
  have := fun i => (modProj_exact (R := A) i).2
  haveI := fun i => (modIncl_exact (R := A) i).1
  haveI := fun i => (modIncl_exact (R := A) i).2
  have := fun i => modProj_linear k (R := A) i
  haveI := fun i => modIncl_linear k (R := A) i
  let P (i : I) := (modProj (R := A) i).mapDerivedCategory
  let J (i : I) := (modIncl (R := A) i).mapDerivedCategory
  let F : DerivedCategory (ModuleCat.{u} (∀ i, A i)) ⥤
      ∀ i : I, DerivedCategory (ModuleCat.{u} (A i)) :=
    { obj := fun X i => (P i).obj X
      map := fun f i => (P i).map f
      map_id := fun X => funext fun i => (P i).map_id X
      map_comp := fun f g => funext fun i => (P i).map_comp f g }
  let G : (∀ i : I, DerivedCategory (ModuleCat.{u} (A i))) ⥤
      DerivedCategory (ModuleCat.{u} (∀ i, A i)) :=
    { obj := fun X => ⨁ (fun i : I => (J i).obj (X i))
      map := fun f => biproduct.map (fun i => (J i).map (f i))
      map_id := fun X => by
        ext i; simp
      map_comp := fun f g => by
        ext i; simp [Functor.map_comp] }
  -- Lifted projection/inclusion natural transformations on `DerivedCategory`.
  let pD (i : I) : 𝟭 (DerivedCategory (ModuleCat.{u} (∀ j, A j))) ⟶ P i ⋙ J i :=
    (mapDerivedCategoryId _).symm.hom ≫
      liftDerivedNatTrans (F₁ := 𝟭 _) (F₂ := modProj (R := A) i ⋙ modIncl (R := A) i)
        (modPiProj (R := A) i) ≫
      (mapDerivedCategoryComp (modProj (R := A) i) (modIncl (R := A) i)).hom
  let ιD (i : I) : P i ⋙ J i ⟶ 𝟭 (DerivedCategory (ModuleCat.{u} (∀ j, A j))) :=
    (mapDerivedCategoryComp (modProj (R := A) i) (modIncl (R := A) i)).inv ≫
      liftDerivedNatTrans (F₁ := modProj (R := A) i ⋙ modIncl (R := A) i) (F₂ := 𝟭 _)
        (modPiIncl (R := A) i) ≫
      (mapDerivedCategoryId _).hom
  have hιp_same : ∀ i : I, ιD i ≫ pD i = 𝟙 (P i ⋙ J i) := by
    intro i
    simp only [ιD, pD, liftDerivedNatTrans, Iso.symm_hom, assoc, Iso.hom_inv_id_assoc,
      Localization.comp_liftNatTrans_assoc]
    have hcomp : Functor.whiskerRight
          (NatTrans.mapHomologicalComplex (modPiIncl (R := A) i) (.up ℤ)) DerivedCategory.Q ≫
        Functor.whiskerRight
          (NatTrans.mapHomologicalComplex (modPiProj (R := A) i) (.up ℤ)) DerivedCategory.Q =
        𝟙 _ := by
      ext K
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.id_app,
        ← Functor.map_comp]
      have h1 : (NatTrans.mapHomologicalComplex (modPiIncl (R := A) i) (.up ℤ)).app K ≫
          (NatTrans.mapHomologicalComplex (modPiProj (R := A) i) (.up ℤ)).app K = 𝟙 _ := by
        apply HomologicalComplex.hom_ext; intro n
        exact congrArg (fun τ : (modProj (R := A) i ⋙ modIncl (R := A) i) ⟶
            (modProj (R := A) i ⋙ modIncl (R := A) i) => τ.app (K.X n))
          (modPiIncl_comp_proj (R := A) i)
      rw [h1, CategoryTheory.Functor.map_id]
      rfl
    rw [hcomp, Localization.liftNatTrans_id, id_comp, Iso.inv_hom_id]
  have hιp_ne : ∀ {i j : I}, i ≠ j → ιD i ≫ pD j = 0 := by
    intro i j hij
    simp only [ιD, pD, liftDerivedNatTrans, Iso.symm_hom, assoc, Iso.hom_inv_id_assoc,
      Localization.comp_liftNatTrans_assoc]
    have hzero : Functor.whiskerRight
          (NatTrans.mapHomologicalComplex (modPiIncl (R := A) i) (.up ℤ)) DerivedCategory.Q ≫
        Functor.whiskerRight
          (NatTrans.mapHomologicalComplex (modPiProj (R := A) j) (.up ℤ)) DerivedCategory.Q =
        0 := by
      ext K
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.app_zero,
        ← Functor.map_comp]
      have h0 : (NatTrans.mapHomologicalComplex (modPiIncl (R := A) i) (.up ℤ)).app K ≫
          (NatTrans.mapHomologicalComplex (modPiProj (R := A) j) (.up ℤ)).app K = 0 := by
        apply HomologicalComplex.hom_ext; intro n
        exact congrArg (fun τ : (modProj (R := A) i ⋙ modIncl (R := A) i) ⟶
            (modProj (R := A) j ⋙ modIncl (R := A) j) => τ.app (K.X n))
          (modPiIncl_comp_proj_ne (R := A) hij)
      rw [h0, Functor.map_zero]
    rw [hzero]
    have hlift0 : Localization.liftNatTrans DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (.up ℤ))
        ((modProj (R := A) i ⋙ modIncl (R := A) i).mapHomologicalComplex (.up ℤ) ⋙
          DerivedCategory.Q)
        ((modProj (R := A) j ⋙ modIncl (R := A) j).mapHomologicalComplex (.up ℤ) ⋙
          DerivedCategory.Q)
        ((modProj (R := A) i ⋙ modIncl (R := A) i).mapDerivedCategory)
        ((modProj (R := A) j ⋙ modIncl (R := A) j).mapDerivedCategory) (0 : _ ⟶ _) = 0 := by
      apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
      intro K
      simp
    rw [hlift0, zero_comp, comp_zero]
  have hsum_pι : ∀ X : DerivedCategory (ModuleCat.{u} (∀ j, A j)),
      (∑ i : I, (pD i).app X ≫ (ιD i).app X) = 𝟙 X := by
    have hnat : (∑ i : I, pD i ≫ ιD i) = 𝟙 (𝟭 _) := by
      apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
      intro K
      rw [NatTrans.app_sum]
      simp only [NatTrans.comp_app, NatTrans.id_app, pD, ιD, Iso.symm_hom, assoc,
        Iso.hom_inv_id_assoc]
      let eK := (Functor.mapHomologicalComplexIdIso (ModuleCat.{u} (∀ j, A j)) (.up ℤ)).app K
      have hterm : ∀ i : I,
          (mapDerivedCategoryId _).inv.app (DerivedCategory.Q.obj K) ≫
            (liftDerivedNatTrans (modPiProj (R := A) i)).app (DerivedCategory.Q.obj K) ≫
            (liftDerivedNatTrans (modPiIncl (R := A) i)).app (DerivedCategory.Q.obj K) ≫
            (mapDerivedCategoryId _).hom.app (DerivedCategory.Q.obj K) =
          DerivedCategory.Q.map
            (eK.inv ≫
              (NatTrans.mapHomologicalComplex (modPiProj (R := A) i) (.up ℤ)).app K ≫
              (NatTrans.mapHomologicalComplex (modPiIncl (R := A) i) (.up ℤ)).app K ≫
              eK.hom) := fun i => by
        simp only [mapDerivedCategoryId, liftDerivedNatTrans, Localization.liftNatIso_inv,
          Localization.liftNatIso_hom, Localization.liftNatTrans_app, Iso.refl_inv, Iso.refl_hom,
          NatTrans.id_app, id_comp, assoc, Iso.inv_hom_id_app_assoc,
          Functor.whiskerRight_app]
        simp only [eK, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          Iso.symm_inv, Functor.rightUnitor_hom_app, Functor.rightUnitor_inv_app,
          Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app, Functor.isoWhiskerRight_hom,
          Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, NatTrans.comp_app,
          id_comp, comp_id, assoc]
        dsimp
        rw [id_comp, comp_id, ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp,
          ← DerivedCategory.Q.map_comp]
      simp_rw [hterm]
      rw [← Functor.map_sum, ← Preadditive.comp_sum]
      simp_rw [← assoc]
      rw [← Preadditive.sum_comp]
      have hK : (∑ i : I,
          (NatTrans.mapHomologicalComplex (modPiProj (R := A) i) (.up ℤ)).app K ≫
          (NatTrans.mapHomologicalComplex (modPiIncl (R := A) i) (.up ℤ)).app K) = 𝟙 _ := by
        apply HomologicalComplex.hom_ext; intro n
        change ((HomologicalComplex.eval (ModuleCat.{u} (∀ j, A j)) (.up ℤ) n).map
          (∑ i : I, _)) = _
        rw [Functor.map_sum]
        exact sum_modPiProj_comp_incl (R := A) (K.X n)
      rw [hK, id_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      rfl
    intro X
    have hX := congrArg (fun τ : 𝟭 (DerivedCategory (ModuleCat.{u} (∀ j, A j))) ⟶ 𝟭 _ => τ.app X)
      hnat
    simpa [NatTrans.app_sum] using hX
  -- Unit isomorphism `𝟭 ≅ F ⋙ G`.
  let unitD : 𝟭 _ ≅ F ⋙ G :=
    NatIso.ofComponents
      (fun X =>
        { hom := biproduct.lift (fun i => (pD i).app X)
          inv := biproduct.desc (fun i => (ιD i).app X)
          hom_inv_id := by
            dsimp [F, G]
            rw [biproduct_lift_desc_u]
            exact hsum_pι X
          inv_hom_id := by
            dsimp [F, G]
            apply biproduct.hom_ext'; intro i
            apply biproduct.hom_ext; intro j
            simp only [assoc, biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_π,
              Category.comp_id]
            by_cases hij : i = j
            · subst hij
              simpa [dite_true] using congrArg (fun τ : P i ⋙ J i ⟶ P i ⋙ J i => τ.app X)
                (hιp_same i)
            · simpa [hij] using congrArg (fun τ : P i ⋙ J i ⟶ P j ⋙ J j => τ.app X)
                (hιp_ne hij) })
      (fun f => by
        dsimp [F, G]
        apply biproduct.hom_ext; intro i
        simp only [assoc, biproduct.lift_π, biproduct.map_π, biproduct.lift_π_assoc]
        exact (pD i).naturality f)
  -- Counit isomorphism `G ⋙ F ≅ 𝟭`.
  have hJP_same : ∀ i : I, J i ⋙ P i ≅ 𝟭 (DerivedCategory (ModuleCat.{u} (A i))) := fun i =>
    (mapDerivedCategoryComp (modIncl (R := A) i) (modProj (R := A) i)).symm ≪≫
      Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _ _ _ _
        (Functor.isoWhiskerRight
          (NatIso.mapHomologicalComplex (modInclProjIso (R := A) i) (.up ℤ)) DerivedCategory.Q) ≪≫
      mapDerivedCategoryId (ModuleCat.{u} (A i))
  have hJP_zero : ∀ {i j : I}, i ≠ j →
      ∀ Y : DerivedCategory (ModuleCat.{u} (A i)), IsZero ((P j).obj ((J i).obj Y)) := by
    intro i j hij Y
    let K := DerivedCategory.Q.objPreimage Y
    let eY : DerivedCategory.Q.obj K ≅ Y := DerivedCategory.Q.objObjPreimageIso Y
    let e1 : (P j).obj ((J i).obj Y) ≅
        DerivedCategory.Q.obj (((modIncl (R := A) i ⋙ modProj (R := A) j).mapHomologicalComplex
          (.up ℤ)).obj K) :=
      (P j).mapIso ((J i).mapIso eY.symm) ≪≫
        (mapDerivedCategoryComp (modIncl (R := A) i) (modProj (R := A) j)).symm.app
          (DerivedCategory.Q.obj K) ≪≫
        (modIncl (R := A) i ⋙ modProj (R := A) j).mapDerivedCategoryFactors.app K
    have hzK : IsZero (((modIncl (R := A) i ⋙ modProj (R := A) j).mapHomologicalComplex
        (.up ℤ)).obj K) := by
      rw [IsZero.iff_id_eq_zero]
      apply HomologicalComplex.hom_ext; intro n
      exact (modInclProj_isZero_ne (R := A) hij (K.X n)).eq_of_src _ _
    exact (DerivedCategory.Q.map_isZero hzK).of_iso e1
  let counitD : G ⋙ F ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun X =>
        { hom := fun j => (P j).map (biproduct.π (fun i => (J i).obj (X i)) j) ≫
            (hJP_same j).hom.app (X j)
          inv := fun j => (hJP_same j).inv.app (X j) ≫
            (P j).map (biproduct.ι (fun i => (J i).obj (X i)) j)
          hom_inv_id := funext fun j => by
            dsimp [F, G]
            have hsum : (∑ i : I,
                (P j).map (biproduct.π (fun l => (J l).obj (X l)) i) ≫
                (P j).map (biproduct.ι (fun l => (J l).obj (X l)) i)) =
                𝟙 ((P j).obj (⨁ (fun l => (J l).obj (X l)))) := by
              simp_rw [← Functor.map_comp]
              rw [← Functor.map_sum, biproduct_total_u, CategoryTheory.Functor.map_id]
            rw [← hsum]
            symm
            rw [Finset.sum_eq_single j]
            · simp only [assoc, Iso.hom_inv_id_app_assoc]
            · intro i _ hij
              have hz : (P j).map (biproduct.π (fun l => (J l).obj (X l)) i) = 0 :=
                (hJP_zero hij (X i)).eq_of_tgt _ _
              rw [hz, zero_comp]
            · intro hj; exact (hj (Finset.mem_univ j)).elim
          inv_hom_id := funext fun j => by
            dsimp [F, G]
            rw [assoc, ← (P j).map_comp_assoc, biproduct.ι_π_self, (P j).map_id, id_comp,
              Iso.inv_hom_id_app]
            rfl })
      (fun f => funext fun j => by
        dsimp [F, G]
        rw [assoc, ← Functor.map_comp_assoc, biproduct.map_π, Functor.map_comp_assoc]
        have hnat := (hJP_same j).hom.naturality (f j)
        dsimp at hnat
        rw [hnat])
  let ED : DerivedCategory (ModuleCat.{u} (∀ i, A i)) ≌
      ∀ i : I, DerivedCategory (ModuleCat.{u} (A i)) :=
    CategoryTheory.Equivalence.mk F G unitD counitD
  -- Show `F` and `G` preserve `boundedFinDimProp k`.
  have hFinP : ∀ (i : I) (M : ModuleCat.{u} (∀ j, A j)),
      Module.Finite k M → Module.Finite k ((modProj (R := A) i).obj M) := by
    intro i M hM
    let pLin : M →ₗ[k] (modProj (R := A) i).obj M :=
      { toFun := fun m => (((modPiProj (R := A) i).app M).hom m).val
        map_add' := fun a b => CompSubmod.ext_val (smul_add _ a b)
        map_smul' := fun r m => congrArg PullbackMod.val
          (((modPiProj (R := A) i).app M).hom.map_smul (algebraMap k (∀ j, A j) r) m) }
    have hsurj : Function.Surjective pLin := fun x => ⟨x.val, CompSubmod.ext_val x.fixed⟩
    exact Module.Finite.of_surjective pLin hsurj
  have hFinJ : ∀ (i : I) (N : ModuleCat.{u} (A i)),
      Module.Finite k N → Module.Finite k ((modIncl (R := A) i).obj N) := by
    intro i N hN
    let f : N ≃ₗ[k] (modIncl (R := A) i).obj N :=
      { toFun := PullbackMod.mk, invFun := PullbackMod.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact Module.Finite.equiv f
  have hPresF : ∀ X, boundedFinDimProp k (∀ i, A i) X →
      ∀ i, boundedFinDimProp k (A i) (F.obj X i) := fun X hX i =>
    mapDerivedCategory_preserves_boundedFinDim k (modProj (R := A) i) (hFinP i) X hX
  have hPresG : ∀ X, (∀ i, boundedFinDimProp k (A i) (X i)) →
      boundedFinDimProp k (∀ i, A i) (G.obj X) := by
    intro X hX
    have hcomp : ∀ i : I, boundedFinDimProp k (∀ j, A j) ((J i).obj (X i)) := fun i =>
      mapDerivedCategory_preserves_boundedFinDim k (modIncl (R := A) i) (hFinJ i) (X i) (hX i)
    -- Homology of a finite biproduct is the finite biproduct of homologies.
    have hHomBip : ∀ n : ℤ,
        Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} (∀ j, A j)) n).obj (G.obj X) ≅
          ⨁ (fun i : I => (DerivedCategory.homologyFunctor (ModuleCat.{u} (∀ j, A j)) n).obj
            ((J i).obj (X i)))) := fun n => by
      let Hn := DerivedCategory.homologyFunctor (ModuleCat.{u} (∀ j, A j)) n
      refine ⟨{ hom := biproduct.lift (fun i => Hn.map (biproduct.π (fun l => (J l).obj (X l)) i))
                inv := biproduct.desc (fun i => Hn.map (biproduct.ι (fun l => (J l).obj (X l)) i))
                hom_inv_id := by
                  rw [biproduct_lift_desc_u]
                  simp_rw [← Functor.map_comp]
                  rw [← Functor.map_sum, biproduct_total_u, CategoryTheory.Functor.map_id]
                inv_hom_id := by
                  apply biproduct.hom_ext'; intro i
                  apply biproduct.hom_ext; intro j
                  simp only [assoc, biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_π,
                    ← Functor.map_comp]
                  by_cases hij : i = j
                  · subst hij
                    simp only [dite_true, eqToHom_refl, Category.id_comp, biproduct.ι_π_self,
                      Hn.map_id]
                    rfl
                  · simp [hij] }⟩
    refine ⟨?_, ?_⟩
    · choose a ha using fun i => (hcomp i).1.1
      choose b hb using fun i => (hcomp i).1.2
      let a₀ : ℤ := Finset.univ.fold min 0 a
      let b₀ : ℤ := Finset.univ.fold max 0 b
      have ha₀ : ∀ i : I, a₀ ≤ a i := fun i =>
        (Finset.fold_min_le _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
      have hb₀ : ∀ i : I, b i ≤ b₀ := fun i =>
        (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
      refine ⟨⟨a₀, ?_⟩, ⟨b₀, ?_⟩⟩
      · change DerivedCategory.IsGE (G.obj X) a₀
        rw [DerivedCategory.isGE_iff]
        intro n hn
        obtain ⟨e⟩ := hHomBip n
        apply IsZero.of_iso _ e
        rw [IsZero.iff_id_eq_zero]
        apply biproduct.hom_ext'; intro i
        have hzi : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (∀ j, A j)) n).obj
            ((J i).obj (X i))) :=
          (DerivedCategory.isGE_iff _ _).mp (ha i) n (lt_of_lt_of_le hn (ha₀ i))
        exact hzi.eq_of_src _ _
      · change DerivedCategory.IsLE (G.obj X) b₀
        rw [DerivedCategory.isLE_iff]
        intro n hn
        obtain ⟨e⟩ := hHomBip n
        apply IsZero.of_iso _ e
        rw [IsZero.iff_id_eq_zero]
        apply biproduct.hom_ext'; intro i
        have hzi : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (∀ j, A j)) n).obj
            ((J i).obj (X i))) :=
          (DerivedCategory.isLE_iff _ _).mp (hb i) n (lt_of_le_of_lt (hb₀ i) hn)
        exact hzi.eq_of_src _ _
    · intro n
      obtain ⟨e⟩ := hHomBip n
      let H := fun i =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u} (∀ j, A j)) n).obj ((J i).obj (X i))
      have : ∀ i, Module.Finite k (H i) := fun i => (hcomp i).2 n
      have : Module.Finite k (∀ i : I, H i) := inferInstance
      -- `⨁ H ≅ ModuleCat.of (∀ i, H i)` in `ModuleCat`.
      let singleHom (l : I) : H l ⟶ ModuleCat.of (∀ j, A j) (∀ i : I, H i) :=
        ModuleCat.ofHom
          { toFun := fun y => Pi.single l y
            map_add' := fun a b => by
              ext j; by_cases hjl : j = l
              · subst hjl; simp [Pi.single_eq_same]
              · simp [Pi.single_eq_of_ne hjl]
            map_smul' := fun r y => by
              ext j; by_cases hjl : j = l
              · subst hjl; simp [Pi.single_eq_same]
              · simp [Pi.single_eq_of_ne hjl] }
      let eBip : (⨁ H) ≅ ModuleCat.of (∀ j, A j) (∀ i : I, H i) :=
        { hom := biproduct.desc singleHom
          inv := ModuleCat.ofHom
            { toFun := fun x => ∑ i : I, (biproduct.ι H i).hom (x i)
              map_add' := fun x y => by simp [Finset.sum_add_distrib]
              map_smul' := fun r x => by simp [Finset.smul_sum] }
          hom_inv_id := by
            apply biproduct.hom_ext'; intro i
            simp only [biproduct.ι_desc_assoc, Category.comp_id]
            apply ModuleCat.hom_ext; ext y
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
              LinearMap.coe_mk, AddHom.coe_mk, singleHom]
            rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hli; simp [Pi.single_eq_of_ne hli]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          inv_hom_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            funext j
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
              LinearMap.coe_mk, AddHom.coe_mk, map_sum, ModuleCat.hom_id, LinearMap.id_apply]
            have hterm : ∀ i : I,
                (biproduct.desc singleHom).hom ((biproduct.ι H i).hom (x i)) =
                  Pi.single i (x i) := fun i =>
              congrArg (fun u : H i ⟶ _ => u.hom (x i)) (biproduct.ι_desc singleHom i)
            simp_rw [hterm]
            rw [Finset.sum_apply, Finset.sum_eq_single j]
            · simp only [Pi.single_eq_same]
            · intro i _ hij; simp only [Pi.single_eq_of_ne (Ne.symm hij)]
            · intro hj; exact (hj (Finset.mem_univ j)).elim }
      let eTot := e ≪≫ eBip
      let f : (∀ i : I, H i) ≃ₗ[k]
          (DerivedCategory.homologyFunctor (ModuleCat.{u} (∀ j, A j)) n).obj (G.obj X) :=
        { toAddEquiv := eTot.symm.toLinearEquiv.toAddEquiv
          map_smul' := fun r x =>
            eTot.symm.toLinearEquiv.map_smul (algebraMap k (∀ j, A j) r) x }
      exact Module.Finite.equiv f
  exact
    { functor :=
        { obj := fun X i => ⟨F.obj X.obj i, hPresF X.obj X.2 i⟩
          map := fun f i => InducedCategory.homMk (F.map f.hom i)
          map_id := fun _ => funext fun i => InducedCategory.hom_ext
            ((P i).map_id _)
          map_comp := fun f g => funext fun i => InducedCategory.hom_ext
            ((P i).map_comp f.hom g.hom) }
      inverse :=
        { obj := fun X => ⟨G.obj (fun i => (X i).obj), hPresG _ (fun i => (X i).2)⟩
          map := fun f => InducedCategory.homMk
            (G.map (fun i => (f i).hom))
          map_id := fun X => InducedCategory.hom_ext (G.map_id _)
          map_comp := fun f g => InducedCategory.hom_ext
            (G.map_comp (fun i => (f i).hom) (fun i => (g i).hom)) }
      unitIso := NatIso.ofComponents
        (fun X => (boundedFinDimProp k (∀ i, A i)).fullyFaithfulι.preimageIso
          (ED.unitIso.app X.obj))
        (fun f => (boundedFinDimProp k (∀ i, A i)).fullyFaithfulι.map_injective
          (ED.unitIso.hom.naturality f.hom))
      counitIso := NatIso.ofComponents
        (fun X =>
          { hom := fun i => InducedCategory.homMk
              (ED.counitIso.hom.app (fun j => (X j).obj) i)
            inv := fun i => InducedCategory.homMk
              (ED.counitIso.inv.app (fun j => (X j).obj) i)
            hom_inv_id := funext fun i => InducedCategory.hom_ext
              (congrFun (ED.counitIso.hom_inv_id_app (fun j => (X j).obj)) i)
            inv_hom_id := funext fun i => InducedCategory.hom_ext
              (congrFun (ED.counitIso.inv_hom_id_app (fun j => (X j).obj)) i) })
        (fun f => funext fun i => InducedCategory.hom_ext
          (congrFun (ED.counitIso.hom.naturality (fun j => (f j).hom)) i))
      functor_unitIso_comp := fun X => funext fun i => InducedCategory.hom_ext
        (congrFun (ED.functor_unitIso_comp X.obj) i) }

noncomputable abbrev boundedDerivedPiShift {I : Type u} (A : I → Type u)
    [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] :
    HasShift (∀ i : I, BoundedDerived k (A i)) ℤ :=
  piHasShift (fun i => BoundedDerived k (A i)) (fun i => (boundedFinDimProp k (A i)).hasShift)

lemma boundedDerivedPiEquiv_props {I : Type u} [Fintype I] [DecidableEq I]
    (A : I → Type u) [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] :
    (boundedDerivedPiEquiv k A).functor.Additive ∧
    (boundedDerivedPiEquiv k A).functor.Linear k ∧
    Nonempty (@Functor.CommShift _ _ _ _ (boundedDerivedPiEquiv k A).functor ℤ _
      (boundedFinDimProp k (∀ i, A i)).hasShift (boundedDerivedPiShift k A)) := by
  have := fun i => (modProj_exact (R := A) i).1
  have := fun i => (modProj_exact (R := A) i).2
  have := fun i => modProj_linear k (R := A) i
  refine ⟨⟨by intro _ _ f g; funext i; apply InducedCategory.hom_ext
              dsimp [boundedDerivedPiEquiv]
              exact (modProj (R := A) i).mapDerivedCategory.map_add⟩,
          ⟨fun f r => funext fun i => by
              apply InducedCategory.hom_ext
              dsimp [boundedDerivedPiEquiv]
              exact (modProj (R := A) i).mapDerivedCategory.map_smul r f.hom⟩,
          ⟨?_⟩⟩
  have hFinP : ∀ (i : I) (M : ModuleCat.{u} (∀ j, A j)),
      Module.Finite k M → Module.Finite k ((modProj (R := A) i).obj M) := by
    intro i M hM
    let pLin : M →ₗ[k] (modProj (R := A) i).obj M :=
      { toFun := fun m => (((modPiProj (R := A) i).app M).hom m).val
        map_add' := fun a b => CompSubmod.ext_val (smul_add _ a b)
        map_smul' := fun r m => congrArg PullbackMod.val
          (((modPiProj (R := A) i).app M).hom.map_smul (algebraMap k (∀ j, A j) r) m) }
    exact Module.Finite.of_surjective pLin (fun x => ⟨x.val, CompSubmod.ext_val x.fixed⟩)
  have hPresFi : ∀ (i : I) (X : BoundedDerived k (∀ j, A j)),
      boundedFinDimProp k (A i) (((boundedFinDimProp k (∀ j, A j)).ι ⋙
        (modProj (R := A) i).mapDerivedCategory).obj X) := fun i X =>
    mapDerivedCategory_preserves_boundedFinDim k (modProj (R := A) i) (hFinP i) X.obj X.2
  let Fi (i : I) : BoundedDerived k (∀ j, A j) ⥤ BoundedDerived k (A i) :=
    ObjectProperty.lift (boundedFinDimProp k (A i))
      ((boundedFinDimProp k (∀ j, A j)).ι ⋙ (modProj (R := A) i).mapDerivedCategory)
      (hPresFi i)
  have : ∀ i : I, (Fi i).CommShift ℤ := fun i => by dsimp [Fi]; infer_instance
  have hEqObj : ∀ (X : BoundedDerived k (∀ j, A j)) (i : I),
      (boundedDerivedPiEquiv k A).functor.obj X i = (Fi i).obj X := fun _ _ => rfl
  let : HasShift (∀ i : I, BoundedDerived k (A i)) ℤ := boundedDerivedPiShift k A
  refine @Functor.CommShift.mk _ _ _ _ (boundedDerivedPiEquiv k A).functor ℤ _
      (boundedFinDimProp k (∀ i, A i)).hasShift (boundedDerivedPiShift k A)
    (fun a =>
      NatIso.ofComponents
        (fun X =>
          { hom := fun i => InducedCategory.homMk (((Fi i).commShiftIso a).hom.app X).hom
            inv := fun i => InducedCategory.homMk (((Fi i).commShiftIso a).inv.app X).hom
            hom_inv_id := funext fun i => InducedCategory.hom_ext
              (congrArg InducedCategory.Hom.hom (((Fi i).commShiftIso a).hom_inv_id_app X))
            inv_hom_id := funext fun i => InducedCategory.hom_ext
              (congrArg InducedCategory.Hom.hom (((Fi i).commShiftIso a).inv_hom_id_app X)) })
        (fun f => funext fun i => InducedCategory.hom_ext
          (congrArg InducedCategory.Hom.hom (((Fi i).commShiftIso a).hom.naturality f)))) ?_ ?_
  · ext X i
    have h0 := congrArg (fun e => (e.hom.app X).hom) ((Fi i).commShiftIso_zero ℤ)
    simp only [Functor.CommShift.isoZero_hom_app] at h0 ⊢
    exact h0
  · intro a b; ext X i
    have hab := congrArg (fun e => (e.hom.app X).hom) ((Fi i).commShiftIso_add a b)
    simp only [Functor.CommShift.isoAdd_hom_app] at hab ⊢
    exact hab

end DerivedDecomp

/-! ## Section 4: Serre Functors — Uniqueness, Transport, and Products -/

section SerreSection

variable (k : Type u) [Field k]

/-- Any two Serre functors on a `k`-linear category are naturally isomorphic (Yoneda). -/
lemma serre_unique {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {S₁ S₂ : C ≌ C} (h₁ : IsSerreFunctor k C S₁) (h₂ : IsSerreFunctor k C S₂) :
    Nonempty (S₁.functor ≅ S₂.functor) := by
  obtain ⟨⟨φ₁, h₁X, h₁Y⟩⟩ := h₁
  obtain ⟨⟨φ₂, h₂X, h₂Y⟩⟩ := h₂
  have h₁X_symm : ∀ {X' X Y : C} (f : X' ⟶ X) (u : X ⟶ S₁.functor.obj Y),
      (φ₁ X' Y).symm (f ≫ u) = ((φ₁ X Y).symm u).comp (Linear.rightComp k Y f) := by
    intro X' X Y f u
    apply (φ₁ X' Y).injective
    rw [LinearEquiv.apply_symm_apply, h₁X, LinearEquiv.apply_symm_apply]
  have h₂X_symm : ∀ {X' X Y : C} (f : X' ⟶ X) (u : X ⟶ S₂.functor.obj Y),
      (φ₂ X' Y).symm (f ≫ u) = ((φ₂ X Y).symm u).comp (Linear.rightComp k Y f) := by
    intro X' X Y f u
    apply (φ₂ X' Y).injective
    rw [LinearEquiv.apply_symm_apply, h₂X, LinearEquiv.apply_symm_apply]
  have h₁Y_symm : ∀ {X Y Y' : C} (h : Y ⟶ Y') (u : X ⟶ S₁.functor.obj Y),
      (φ₁ X Y').symm (u ≫ S₁.functor.map h) = ((φ₁ X Y).symm u).comp (Linear.leftComp k X h) := by
    intro X Y Y' h u
    apply (φ₁ X Y').injective
    rw [LinearEquiv.apply_symm_apply, h₁Y, LinearEquiv.apply_symm_apply]
  let α (Y : C) : S₁.functor.obj Y ⟶ S₂.functor.obj Y :=
    φ₂ (S₁.functor.obj Y) Y ((φ₁ (S₁.functor.obj Y) Y).symm (𝟙 (S₁.functor.obj Y)))
  let β (Y : C) : S₂.functor.obj Y ⟶ S₁.functor.obj Y :=
    φ₁ (S₂.functor.obj Y) Y ((φ₂ (S₂.functor.obj Y) Y).symm (𝟙 (S₂.functor.obj Y)))
  have hα_form : ∀ (X Y : C) (u : X ⟶ S₁.functor.obj Y),
      u ≫ α Y = φ₂ X Y ((φ₁ X Y).symm u) := by
    intro X Y u
    rw [← h₂X u, ← h₁X_symm u, comp_id]
  have hβ_form : ∀ (X Y : C) (v : X ⟶ S₂.functor.obj Y),
      v ≫ β Y = φ₁ X Y ((φ₂ X Y).symm v) := by
    intro X Y v
    rw [← h₁X v, ← h₂X_symm v, comp_id]
  refine ⟨NatIso.ofComponents
    (fun Y =>
      { hom := α Y
        inv := β Y
        hom_inv_id := by rw [hβ_form, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
        inv_hom_id := by rw [hα_form, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] })
    (fun {Y Y'} h => by
      dsimp
      rw [hα_form, ← h₂Y h, ← h₁Y_symm h, id_comp])⟩

/-- Transport a Serre functor along a `k`-linear equivalence `E : C ≌ D`. -/
lemma serre_transport {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear k]
    (S : D ≌ D) (hS : IsSerreFunctor k D S) :
    IsSerreFunctor k C (E.trans (S.trans E.symm)) := by
  have : E.inverse.Additive := equivInverseAdditive E
  have : E.inverse.Linear k := equivInverseLinear k E
  obtain ⟨⟨φ, hX, hY⟩⟩ := hS
  let eHom (A B : C) : (A ⟶ B) ≃ₗ[k] (E.functor.obj A ⟶ E.functor.obj B) :=
    { toFun := E.functor.map
      invFun := fun g => E.unitIso.hom.app A ≫ E.inverse.map g ≫ E.unitIso.inv.app B
      left_inv := fun f => by simp
      right_inv := fun g => by
        dsimp
        have h1 : E.functor.map (E.unitIso.inv.app B) = E.counitIso.hom.app (E.functor.obj B) := by
          rw [← cancel_epi (E.functor.map (E.unitIso.hom.app B)), ← Functor.map_comp,
            Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
          exact (E.functor_unitIso_comp B).symm
        have hnat := E.counitIso.hom.naturality g
        dsimp at hnat
        rw [Functor.map_comp, Functor.map_comp, h1, hnat, ← assoc,
          E.functor_unitIso_comp, id_comp]
      map_add' := fun _ _ => E.functor.map_add
      map_smul' := fun r f => E.functor.map_smul r f }
  let eDual (A B : C) : Module.Dual k (A ⟶ B) ≃ₗ[k]
      Module.Dual k (E.functor.obj A ⟶ E.functor.obj B) :=
    { toFun := fun α => α.comp (eHom A B).symm.toLinearMap
      invFun := fun β => β.comp (eHom A B).toLinearMap
      left_inv := fun α => by ext f; simp
      right_inv := fun β => by ext g; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eBack (X Y : C) : (E.functor.obj X ⟶ S.functor.obj (E.functor.obj Y)) ≃ₗ[k]
      (X ⟶ E.inverse.obj (S.functor.obj (E.functor.obj Y))) :=
    { toFun := fun u => E.unitIso.hom.app X ≫ E.inverse.map u
      invFun := fun v => E.functor.map v ≫ E.counitIso.hom.app (S.functor.obj (E.functor.obj Y))
      left_inv := fun u => by
        dsimp
        have hnat := E.counitIso.hom.naturality u
        dsimp at hnat
        rw [Functor.map_comp, assoc, hnat, ← assoc, E.functor_unitIso_comp, id_comp]
      right_inv := fun v => by
        dsimp
        have hnat := E.unitIso.hom.naturality v
        dsimp at hnat
        rw [Functor.map_comp, ← assoc, ← hnat, assoc, E.unit_inverse_comp, comp_id]
      map_add' := fun u₁ u₂ => by simp [E.inverse.map_add, Preadditive.comp_add]
      map_smul' := fun r u => by simp [E.inverse.map_smul, Linear.comp_smul] }
  let ψ (X Y : C) : Module.Dual k (Y ⟶ X) ≃ₗ[k]
      (X ⟶ (E.trans (S.trans E.symm)).functor.obj Y) :=
    (eDual Y X).trans ((φ (E.functor.obj X) (E.functor.obj Y)).trans (eBack X Y))
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · intro X' X Y f α
    have hcomp : eDual Y X' (α.comp (Linear.rightComp k Y f)) =
        (eDual Y X α).comp (Linear.rightComp k (E.functor.obj Y) (E.functor.map f)) := by
      ext g
      change α ((eHom Y X').symm g ≫ f) = α ((eHom Y X).symm (g ≫ E.functor.map f))
      congr 1
      apply (eHom Y X).injective
      simp [eHom, Functor.map_comp]
    change eBack X' Y (φ (E.functor.obj X') (E.functor.obj Y)
        (eDual Y X' (α.comp (Linear.rightComp k Y f)))) =
      f ≫ eBack X Y (φ (E.functor.obj X) (E.functor.obj Y) (eDual Y X α))
    rw [hcomp, hX]
    dsimp [eBack]
    rw [Functor.map_comp]
    have hnat := E.unitIso.hom.naturality f
    dsimp at hnat
    rw [← assoc, ← hnat, assoc]
  · intro X Y Y' h α
    have hcomp : eDual Y' X (α.comp (Linear.leftComp k X h)) =
        (eDual Y X α).comp (Linear.leftComp k (E.functor.obj X) (E.functor.map h)) := by
      ext g
      change α (h ≫ (eHom Y' X).symm g) = α ((eHom Y X).symm (E.functor.map h ≫ g))
      congr 1
      apply (eHom Y X).injective
      simp [eHom, Functor.map_comp]
    change eBack X Y' (φ (E.functor.obj X) (E.functor.obj Y')
        (eDual Y' X (α.comp (Linear.leftComp k X h)))) =
      eBack X Y (φ (E.functor.obj X) (E.functor.obj Y) (eDual Y X α)) ≫
        E.inverse.map (S.functor.map (E.functor.map h))
    rw [hcomp, hY]
    dsimp [eBack]
    rw [Functor.map_comp, assoc]

/-- Finite product of Serre functors is a Serre functor on the product category. -/
lemma serre_pi {I : Type u} [Fintype I] [DecidableEq I]
    (C : I → Type*) [∀ i, Category* (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    (S : ∀ i, C i ≌ C i) (hS : ∀ i, IsSerreFunctor k (C i) (S i)) :
    IsSerreFunctor k (∀ i, C i) (piEquiv S) := by
  let s := fun i => Classical.choice (hS i)
  let φ i := (s i).1
  have hX : ∀ (i : I) {X' X Y : C i} (f : X' ⟶ X) (α : Module.Dual k (Y ⟶ X)),
      φ i X' Y (α.comp (Linear.rightComp k Y f)) = f ≫ φ i X Y α := fun i => (s i).2.1
  have hY : ∀ (i : I) {X Y Y' : C i} (h : Y ⟶ Y') (α : Module.Dual k (Y ⟶ X)),
      φ i X Y' (α.comp (Linear.leftComp k X h)) = φ i X Y α ≫ (S i).functor.map h :=
    fun i => (s i).2.2
  let eDualPi (X Y : ∀ i, C i) :
      Module.Dual k (Y ⟶ X) ≃ₗ[k] ∀ i : I, Module.Dual k (Y i ⟶ X i) :=
    { toFun := fun α i => α.comp (LinearMap.single k (fun j => Y j ⟶ X j) i)
      invFun := fun β => ∑ i : I, (β i).comp (LinearMap.proj i)
      left_inv := fun α => by
        ext f
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum]
        congr 1; funext j
        rw [piHom_sum_apply, Finset.sum_eq_single j]
        · exact @Pi.single_eq_same I (fun l => Y l ⟶ X l) _ _ j (f j)
        · intro i _ hij
          exact @Pi.single_eq_of_ne I (fun l => Y l ⟶ X l) _ _ i j (Ne.symm hij) (f i)
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      right_inv := fun β => funext fun i => by
        ext f
        simp only [LinearMap.comp_apply, LinearMap.sum_apply]
        rw [Finset.sum_eq_single i]
        · change β i ((Pi.single i f : ∀ l, Y l ⟶ X l) i) = β i f
          rw [@Pi.single_eq_same I (fun l => Y l ⟶ X l) _ _ i f]
        · intro j _ hji
          change β j ((Pi.single i f : ∀ l, Y l ⟶ X l) j) = 0
          rw [@Pi.single_eq_of_ne I (fun l => Y l ⟶ X l) _ _ i j hji f, map_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ (X Y : ∀ i, C i) : Module.Dual k (Y ⟶ X) ≃ₗ[k] (X ⟶ (piEquiv S).functor.obj Y) :=
    (eDualPi X Y).trans (LinearEquiv.piCongrRight fun i => φ i (X i) (Y i))
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · intro X' X Y f α
    funext i
    have hcomp : (eDualPi X' Y (α.comp (Linear.rightComp k Y f))) i =
        ((eDualPi X Y α) i).comp (Linear.rightComp k (Y i) (f i)) := by
      ext g
      change α (Pi.single i g ≫ f) = α (Pi.single i (g ≫ f i))
      congr 1; funext j; by_cases hji : j = i
      · subst hji; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hji]
    change φ i (X' i) (Y i) ((eDualPi X' Y (α.comp (Linear.rightComp k Y f))) i) =
      f i ≫ φ i (X i) (Y i) (eDualPi X Y α i)
    rw [hcomp]
    exact hX i (f i) (eDualPi X Y α i)
  · intro X Y Y' h α
    funext i
    have hcomp : (eDualPi X Y' (α.comp (Linear.leftComp k X h))) i =
        ((eDualPi X Y α) i).comp (Linear.leftComp k (X i) (h i)) := by
      ext g
      change α (h ≫ Pi.single i g) = α (Pi.single i (h i ≫ g))
      congr 1; funext j; by_cases hji : j = i
      · subst hji; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hji]
    change φ i (X i) (Y' i) ((eDualPi X Y' (α.comp (Linear.leftComp k X h))) i) =
      φ i (X i) (Y i) (eDualPi X Y α i) ≫ (S i).functor.map (h i)
    rw [hcomp]
    exact hY i (h i) (eDualPi X Y α i)

end SerreSection

/-! ## Section 5: Orbit Category Transport, Uniqueness, and Finite-Product Equivalence -/

section OrbitSection

variable (k : Type u) [Field k]

/-- Transport a `ℤ`-action `hD` on `D` back along an equivalence `E : C ≌ D` via Mathlib's
`Functor.FullyFaithful.hasShift`. -/
noncomputable abbrev transportHasShift {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) (hD : HasShift D ℤ) : HasShift C ℤ :=
  letI := hD
  E.fullyFaithfulFunctor.hasShift
    (fun n => E.functor ⋙ shiftFunctor D n ⋙ E.inverse)
    (fun n => NatIso.ofComponents
      (fun X => E.counitIso.app ((shiftFunctor D n).obj (E.functor.obj X)))
      (fun f => E.counitIso.hom.naturality ((shiftFunctor D n).map (E.functor.map f))))

noncomputable abbrev transportHasShift_commShift {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) (hD : HasShift D ℤ) :
    @Functor.CommShift C D _ _ E.functor ℤ _ (transportHasShift E hD) hD :=
  letI := hD
  Functor.CommShift.ofHasShiftOfFullyFaithful E.fullyFaithfulFunctor
    (fun n => E.functor ⋙ shiftFunctor D n ⋙ E.inverse)
    (fun n => NatIso.ofComponents
      (fun X => E.counitIso.app ((shiftFunctor D n).obj (E.functor.obj X)))
      (fun f => E.counitIso.hom.naturality ((shiftFunctor D n).map (E.functor.map f))))

/-- Any two coherent `ℤ`-actions `h₁ h₂` on `C` with naturally isomorphic degree-`1` functors
give `CommShift ℤ` on `𝟭 C`. -/
noncomputable abbrev commShiftIdOfIsoOne {C : Type*} [Category* C]
    (h₁ h₂ : HasShift C ℤ) (e : (@shiftFunctor C ℤ _ _ h₁ 1) ≅ (@shiftFunctor C ℤ _ _ h₂ 1)) :
    @Functor.CommShift C C _ _ (𝟭 C) ℤ _ h₁ h₂ := by
  let F₁ (n : ℤ) := @shiftFunctor C ℤ _ _ h₁ n
  let F₂ (n : ℤ) := @shiftFunctor C ℤ _ _ h₂ n
  let z : (F₁ 0 ⋙ 𝟭 C) ≅ (𝟭 C ⋙ F₂ 0) := @Functor.CommShift.isoZero C C _ _ (𝟭 C) ℤ _ h₁ h₂
  let e' : (F₁ 1 ⋙ 𝟭 C) ≅ (𝟭 C ⋙ F₂ 1) :=
    Functor.rightUnitor (F₁ 1) ≪≫ e ≪≫ (Functor.leftUnitor (F₂ 1)).symm
  let φNat : ∀ n : ℕ, (F₁ (n : ℤ) ⋙ 𝟭 C) ≅ (𝟭 C ⋙ F₂ (n : ℤ)) :=
    Nat.rec z fun n ih =>
      @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ (n : ℤ) 1 ((n + 1 : ℕ) : ℤ)
        (by push_cast; rfl) ih e'
  let targetIso (n : ℕ) (X : C) :
      (F₂ (n : ℤ)).obj ((F₁ (-(n : ℤ))).obj X) ≅ (F₂ (n : ℤ)).obj ((F₂ (-(n : ℤ))).obj X) :=
    ((φNat n).app ((F₁ (-(n : ℤ))).obj X)).symm ≪≫
      ((@shiftFunctorAdd' C ℤ _ _ h₁ (-(n : ℤ)) (n : ℤ) 0 (neg_add_cancel _)).app X).symm ≪≫
      z.app X ≪≫
      (@shiftFunctorAdd' C ℤ _ _ h₂ (-(n : ℤ)) (n : ℤ) 0 (neg_add_cancel _)).app X
  let φNeg (n : ℕ) : (F₁ (-(n : ℤ)) ⋙ 𝟭 C) ≅ (𝟭 C ⋙ F₂ (-(n : ℤ))) :=
    letI := h₂
    NatIso.ofComponents
      (fun X => (shiftEquiv C (n : ℤ)).fullyFaithfulFunctor.preimageIso (targetIso n X))
      (fun {X Y} f => (shiftEquiv C (n : ℤ)).functor.map_injective (by
        have hmp : ∀ Z, (shiftEquiv C (n : ℤ)).functor.map
            ((shiftEquiv C (n : ℤ)).fullyFaithfulFunctor.preimageIso (targetIso n Z)).hom =
            (targetIso n Z).hom := fun Z =>
          (shiftEquiv C (n : ℤ)).fullyFaithfulFunctor.map_preimage (targetIso n Z).hom
        rw [Functor.map_comp, Functor.map_comp, hmp Y, hmp X]
        dsimp [targetIso, shiftEquiv, shiftEquiv']
        have h1 := ((φNat n).inv).naturality ((F₁ (-(n : ℤ))).map f)
        have h2 := (@shiftFunctorAdd' C ℤ _ _ h₁ (-(n : ℤ)) (n : ℤ) 0
          (neg_add_cancel _)).inv.naturality f
        have h3 := z.hom.naturality f
        have h4 := (@shiftFunctorAdd' C ℤ _ _ h₂ (-(n : ℤ)) (n : ℤ) 0
          (neg_add_cancel _)).hom.naturality f
        dsimp at h1 h2 h3 h4
        simp only [assoc]
        rw [← assoc ((F₂ (n : ℤ)).map _), h1, assoc,
          ← assoc ((F₁ (n : ℤ)).map _), h2, assoc,
          ← assoc ((F₁ 0).map _), h3, assoc, h4]))
  let φ : ∀ n : ℤ, (F₁ n ⋙ 𝟭 C) ≅ (𝟭 C ⋙ F₂ n)
    | Int.ofNat n => φNat n
    | Int.negSucc n => φNeg (n + 1)
  let P (a b : ℤ) : Prop :=
    φ (a + b) = @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ a b (a + b) rfl (φ a) (φ b)
  have hP'_iff : ∀ {a b c : ℤ} (h : a + b = c),
      (φ c = @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ a b c h (φ a) (φ b)) ↔ P a b := by
    rintro a b _ rfl; rfl
  have isoA_cancel_right : ∀ {a b c : ℤ} (h : a + b = c)
      {u v : (F₁ a ⋙ 𝟭 C) ≅ (𝟭 C ⋙ F₂ a)} {w : (F₁ b ⋙ 𝟭 C) ≅ (𝟭 C ⋙ F₂ b)},
      @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ a b c h u w =
        @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ a b c h v w → u = v := by
    intro a b c h u v w heq
    ext X
    have hX := congrArg (fun τ => τ.hom.app X) heq
    simp only [Functor.CommShift.isoAdd'_hom_app] at hX
    have h1 := (cancel_epi ((@shiftFunctorAdd' C ℤ _ _ h₁ a b c h).hom.app X)).mp hX
    have h2 := (cancel_epi (w.hom.app ((F₁ a).obj X))).mp h1
    have h3 := (cancel_mono ((@shiftFunctorAdd' C ℤ _ _ h₂ a b c h).inv.app X)).mp h2
    let _ := h₂
    exact (shiftEquiv C b).functor.map_injective h3
  have hP_zero_right : ∀ a : ℤ, P a 0 := fun a =>
    (hP'_iff (add_zero a)).mp
      (@Functor.CommShift.isoAdd'_isoZero C C _ _ (𝟭 C) ℤ _ h₁ h₂ a (φ a)).symm
  have hP_zero_left : ∀ b : ℤ, P 0 b := fun b =>
    (hP'_iff (zero_add b)).mp
      (@Functor.CommShift.isoZero_isoAdd'_ C C _ _ (𝟭 C) ℤ _ h₁ h₂ b (φ b)).symm
  have hφ1 : φ 1 = e' :=
    @Functor.CommShift.isoZero_isoAdd'_ C C _ _ (𝟭 C) ℤ _ h₁ h₂ 1 e'
  have hStep_right : ∀ a b c : ℤ, P a b → P (a + b) c → P b c → P a (b + c) := by
    intro a b c hab habc hbc
    have h1 := @Functor.CommShift.isoAdd'_assoc C C _ _ (𝟭 C) ℤ _ h₁ h₂
      a b c (a + b) (b + c) (a + b + c) (φ a) (φ b) (φ c) rfl rfl rfl
    have hL : φ (a + b + c) = @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂
        (a + b) c (a + b + c) rfl
        (@Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ a b (a + b) rfl (φ a) (φ b)) (φ c) := by
      rw [habc, ← hab]
    have hR : @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ a (b + c) (a + b + c)
          (add_assoc a b c).symm (φ a) (φ (b + c)) =
        @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ a (b + c) (a + b + c)
          (add_assoc a b c).symm (φ a)
          (@Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ b c (b + c) rfl (φ b) (φ c)) := by
      rw [hbc]
    exact (hP'_iff (add_assoc a b c).symm).mp (hL.trans (h1.trans hR.symm))
  have hStep_cancel_right : ∀ a b c : ℤ, P a (b + c) → P (a + b) c → P b c → P a b := by
    intro a b c habc' habc hbc
    have h1 := @Functor.CommShift.isoAdd'_assoc C C _ _ (𝟭 C) ℤ _ h₁ h₂
      a b c (a + b) (b + c) (a + b + c) (φ a) (φ b) (φ c) rfl rfl rfl
    have hR : φ (a + b + c) = @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂
        a (b + c) (a + b + c) (add_assoc a b c).symm (φ a)
        (@Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ b c (b + c) rfl (φ b) (φ c)) := by
      rw [(hP'_iff (add_assoc a b c).symm).mpr habc', ← hbc]
    have heq : @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂
          (a + b) c (a + b + c) rfl (φ (a + b)) (φ c) =
        @Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂
          (a + b) c (a + b + c) rfl
          (@Functor.CommShift.isoAdd' C C _ _ (𝟭 C) ℤ _ h₁ h₂ a b (a + b) rfl (φ a) (φ b))
          (φ c) := by
      rw [← habc, hR, ← h1]
    exact isoA_cancel_right rfl heq
  have hP_cast : ∀ {a b a' b' : ℤ}, a = a' → b = b' → P a b → P a' b' := by
    rintro a b _ _ rfl rfl h; exact h
  have hP_nat : ∀ (m n : ℕ), P (m : ℤ) (n : ℤ) := by
    intro m n
    induction n with
    | zero => exact hP_zero_right m
    | succ n ih =>
      have hsucc : ∀ t : ℕ, P (t : ℤ) 1 := fun t => by
        refine (hP'_iff (by push_cast; rfl : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ))).mp ?_
        rw [hφ1]
      have hmn : P ((m : ℤ) + (n : ℤ)) 1 :=
        hP_cast (by push_cast; rfl : ((m + n : ℕ) : ℤ) = (m : ℤ) + (n : ℤ))
          (rfl : (1 : ℤ) = 1) (hsucc (m + n))
      exact hP_cast (rfl : (m : ℤ) = (m : ℤ))
        (by push_cast; rfl : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ))
        (hStep_right m n 1 ih hmn (hsucc n))
  have hP_neg_cancel : ∀ k : ℕ, P (-(k : ℤ)) (k : ℤ) := by
    intro k
    cases k with
    | zero => exact hP_zero_left 0
    | succ n =>
      refine (hP'_iff (neg_add_cancel ((n + 1 : ℕ) : ℤ))).mp ?_
      have hφ0 : φ 0 = z := rfl
      have hφpos : φ ((n + 1 : ℕ) : ℤ) = φNat (n + 1) := rfl
      have hφneg : φ (-((n + 1 : ℕ) : ℤ)) = φNeg (n + 1) := rfl
      rw [hφ0, hφpos, hφneg]
      ext X
      rw [@Functor.CommShift.isoAdd'_hom_app C C _ _ (𝟭 C) ℤ _ h₁ h₂]
      have hmp : (F₂ ((n + 1 : ℕ) : ℤ)).map ((φNeg (n + 1)).hom.app X) =
          (targetIso (n + 1) X).hom := by
        let _ := h₂
        exact (shiftEquiv C ((n + 1 : ℕ) : ℤ)).fullyFaithfulFunctor.map_preimage
          (targetIso (n + 1) X).hom
      change z.hom.app X =
        (@shiftFunctorAdd' C ℤ _ _ h₁ (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) 0
          (neg_add_cancel _)).hom.app X ≫
        (φNat (n + 1)).hom.app ((F₁ (-((n + 1 : ℕ) : ℤ))).obj X) ≫
        (F₂ ((n + 1 : ℕ) : ℤ)).map ((φNeg (n + 1)).hom.app X) ≫
        (@shiftFunctorAdd' C ℤ _ _ h₂ (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) 0
          (neg_add_cancel _)).inv.app X
      rw [hmp]
      dsimp [targetIso]
      simp only [assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
      exact (comp_id (z.hom.app X)).symm
  have hP_int_nat : ∀ (a : ℤ) (n : ℕ), P a (n : ℤ) := by
    intro a n
    cases a with
    | ofNat m => exact hP_nat m n
    | negSucc m =>
      let k : ℕ := m + 1
      change P (-(k : ℤ)) (n : ℤ)
      by_cases hkn : k ≤ n
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkn
        have h1 : P (-(k : ℤ) + (k : ℤ)) (r : ℤ) :=
          hP_cast (neg_add_cancel (k : ℤ)).symm rfl (hP_zero_left r)
        exact hP_cast rfl (by push_cast; rfl)
          (hStep_right (-(k : ℤ)) (k : ℤ) (r : ℤ) (hP_neg_cancel k) h1 (hP_nat k r))
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hkn)
        rw [hr]
        have h1 : P (-(↑(n + r) : ℤ)) ((n : ℤ) + (r : ℤ)) :=
          hP_cast rfl (by push_cast; rfl) (hP_neg_cancel (n + r))
        have h2 : P (-(↑(n + r) : ℤ) + (n : ℤ)) (r : ℤ) :=
          hP_cast (by push_cast; ring) rfl (hP_neg_cancel r)
        exact hStep_cancel_right (-(↑(n + r) : ℤ)) (n : ℤ) (r : ℤ) h1 h2 (hP_nat n r)
  have hP_all : ∀ a b : ℤ, P a b := by
    intro a b
    cases b with
    | ofNat n => exact hP_int_nat a n
    | negSucc m =>
      let k : ℕ := m + 1
      change P a (-(k : ℤ))
      have h1 : P a (-(k : ℤ) + (k : ℤ)) :=
        hP_cast rfl (neg_add_cancel (k : ℤ)).symm (hP_zero_right a)
      exact hStep_cancel_right a (-(k : ℤ)) (k : ℤ) h1 (hP_int_nat (a + -(k : ℤ)) k)
        (hP_neg_cancel k)
  exact @Functor.CommShift.mk C C _ _ (𝟭 C) ℤ _ h₁ h₂ φ rfl hP_all

/-- A `k`-linear functor `F : C ⥤ D` commuting with `ℤ`-actions `hC`, `hD` induces a `k`-linear
functor `OrbitCat k C hC ⥤ OrbitCat k D hD`. -/
noncomputable def orbitCatMap {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    (hC : HasShift C ℤ) (hD : HasShift D ℤ)
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ hC n).Additive]
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ hC n).Linear k]
    [∀ n : ℤ, (@shiftFunctor D ℤ _ _ hD n).Additive]
    [∀ n : ℤ, (@shiftFunctor D ℤ _ _ hD n).Linear k]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [@Functor.CommShift C D _ _ F ℤ _ hC hD] :
    OrbitCat k C hC ⥤ OrbitCat k D hD where
  obj X := ⟨F.obj X.as⟩
  map {X Y} :=
    DirectSum.toModule k ℤ _ fun n =>
      { toFun := fun f => DirectSum.lof k ℤ _ n (@ShiftedHom.map C _ D _ ℤ _ hC hD _ _ n f F _)
        map_add' := fun f₁ f₂ => by
          rw [@ShiftedHom.map_add C _ D _ ℤ _ hC hD _ _ _ _ n f₁ f₂ F _ _, map_add]
        map_smul' := fun r f => by
          have hs := @ShiftedHom.map_smul C _ D _ ℤ _ hC hD _ _ k _ _ _ _ _ r n f F _ _
          rw [hs, map_smul]; rfl }
  map_id X := by
    change DirectSum.toModule k ℤ _ _ (DirectSum.lof k ℤ _ (0 : ℤ) _) = _
    rw [DirectSum.toModule_lof]
    dsimp [orbitId]
    rw [@ShiftedHom.map_mk₀ C _ D _ ℤ _ hC hD _ _ (0 : ℤ) rfl (𝟙 X.as) F _, F.map_id]
    rfl
  map_comp {X Y Z} f g := by
    refine DirectSum.induction_on f (by simp) (fun a u => ?_)
      (fun f₁ f₂ ih₁ ih₂ => by
        rw [Preadditive.add_comp, map_add, ih₁, ih₂, map_add, Preadditive.add_comp])
    refine DirectSum.induction_on g (by simp) (fun b v => ?_)
      (fun g₁ g₂ ih₁ ih₂ => by
        rw [Preadditive.comp_add, map_add, ih₁, ih₂, map_add, Preadditive.comp_add])
    change DirectSum.toModule k ℤ _ _ (orbitCompLin k hC X Y Z (DirectSum.lof k ℤ _ a u)
        (DirectSum.lof k ℤ _ b v)) =
      orbitCompLin k hD ⟨F.obj X.as⟩ ⟨F.obj Y.as⟩ ⟨F.obj Z.as⟩
        (DirectSum.toModule k ℤ _ _ (DirectSum.lof k ℤ _ a u))
        (DirectSum.toModule k ℤ _ _ (DirectSum.lof k ℤ _ b v))
    simp only [orbitCompLin, DirectSum.toModule_lof, orbitCompStep, orbitCompStep₂,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [@ShiftedHom.map_comp C _ D _ ℤ _ hC hD _ _ _ a b (b + a) u v rfl F _]

lemma orbitCatMap_additive_linear {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    (hC : HasShift C ℤ) (hD : HasShift D ℤ)
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ hC n).Additive]
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ hC n).Linear k]
    [∀ n : ℤ, (@shiftFunctor D ℤ _ _ hD n).Additive]
    [∀ n : ℤ, (@shiftFunctor D ℤ _ _ hD n).Linear k]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [@Functor.CommShift C D _ _ F ℤ _ hC hD] :
    (orbitCatMap k hC hD F).Additive ∧ (orbitCatMap k hC hD F).Linear k :=
  ⟨⟨fun {_ _} {f g} => map_add _ f g⟩, ⟨fun f r => map_smul _ r f⟩⟩

/-- A `k`-linear equivalence `E : C ≌ D` commuting with `ℤ`-actions `hC`, `hD` induces a
`k`-linear equivalence `OrbitCat k C hC ≌ OrbitCat k D hD`. -/
noncomputable def orbitCatMapEquiv {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    (hC : HasShift C ℤ) (hD : HasShift D ℤ)
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ hC n).Additive]
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ hC n).Linear k]
    [∀ n : ℤ, (@shiftFunctor D ℤ _ _ hD n).Additive]
    [∀ n : ℤ, (@shiftFunctor D ℤ _ _ hD n).Linear k]
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear k]
    [@Functor.CommShift C D _ _ E.functor ℤ _ hC hD] :
    OrbitCat k C hC ≌ OrbitCat k D hD := by
  let F := orbitCatMap k hC hD E.functor
  haveI : F.Additive := (orbitCatMap_additive_linear k hC hD E.functor).1
  let mk0D {A B : D} (f : A ⟶ B) : (⟨A⟩ : OrbitCat k D hD) ⟶ ⟨B⟩ :=
    DirectSum.lof k ℤ _ (0 : ℤ) (@ShiftedHom.mk₀ D _ ℤ _ hD _ _ (0 : ℤ) rfl f)
  have hmk0D_comp : ∀ {A B B' : D} (f : A ⟶ B) (g : B ⟶ B'), mk0D f ≫ mk0D g = mk0D (f ≫ g) := by
    intro A B B' f g
    change orbitCompLin k hD _ _ _ (DirectSum.lof k ℤ _ (0 : ℤ) _)
        (DirectSum.lof k ℤ _ (0 : ℤ) _) = _
    simp only [orbitCompLin, DirectSum.toModule_lof, orbitCompStep, orbitCompStep₂,
      LinearMap.coe_mk, AddHom.coe_mk]
    let _ := hD
    rw [ShiftedHom.mk₀_comp_mk₀]
    rfl
  let invDeg (X Y : OrbitCat k C hC) (n : ℤ) :
      @ShiftedHom D _ ℤ _ hD (E.functor.obj X.as) (E.functor.obj Y.as) n →ₗ[k]
        @ShiftedHom C _ ℤ _ hC X.as Y.as n :=
    { toFun := fun g => E.fullyFaithfulFunctor.preimage
        (g ≫ ((@Functor.commShiftIso C D _ _ E.functor ℤ _ hC hD _ n).inv.app Y.as))
      map_add' := fun g₁ g₂ => by
        apply E.functor.map_injective
        simp [E.fullyFaithfulFunctor.map_preimage, Preadditive.add_comp]
      map_smul' := fun r g => by
        apply E.functor.map_injective
        simp [E.fullyFaithfulFunctor.map_preimage, Linear.smul_comp] }
  let invHom (X Y : OrbitCat k C hC) :
      OrbitHom k hD ⟨E.functor.obj X.as⟩ ⟨E.functor.obj Y.as⟩ →ₗ[k] OrbitHom k hC X Y :=
    DirectSum.toModule k ℤ _ fun n => (DirectSum.lof k ℤ _ n).comp (invDeg X Y n)
  have hFMapLof : ∀ {X Y : OrbitCat k C hC} (n : ℤ) (u : @ShiftedHom C _ ℤ _ hC X.as Y.as n),
      F.map (DirectSum.lof k ℤ _ n u) =
        DirectSum.lof k ℤ _ n (@ShiftedHom.map C _ D _ ℤ _ hC hD _ _ n u E.functor _) := by
    intro X Y n u
    change DirectSum.toModule k ℤ (OrbitHom k hD ⟨E.functor.obj X.as⟩ ⟨E.functor.obj Y.as⟩) _
      (DirectSum.lof k ℤ _ n u) = _
    rw [DirectSum.toModule_lof]; rfl
  have hInvLof : ∀ {X Y : OrbitCat k C hC} (n : ℤ)
      (v : @ShiftedHom D _ ℤ _ hD (E.functor.obj X.as) (E.functor.obj Y.as) n),
      invHom X Y (DirectSum.lof k ℤ _ n v) = DirectSum.lof k ℤ _ n (invDeg X Y n v) :=
    fun n v => DirectSum.toModule_lof k n v
  have hLeft : ∀ {X Y : OrbitCat k C hC} (f : OrbitHom k hC X Y), invHom X Y (F.map f) = f := by
    intro X Y f
    refine DirectSum.induction_on f
        (by rw [F.map_zero X Y]; exact LinearMap.map_zero (invHom X Y)) (fun n u => ?_)
      (fun f₁ f₂ ih₁ ih₂ => by
        have hadd : invHom X Y (F.map f₁ + F.map f₂) =
            invHom X Y (F.map f₁) + invHom X Y (F.map f₂) :=
          (invHom X Y).map_add (F.map f₁) (F.map f₂)
        rw [F.map_add, hadd, ih₁, ih₂])
    rw [← DirectSum.lof_eq_of (R := k), hFMapLof, hInvLof]
    congr 1
    dsimp [invDeg, ShiftedHom.map]
    rw [assoc, Iso.hom_inv_id_app]
    dsimp
    rw [comp_id, E.fullyFaithfulFunctor.preimage_map]
  have hRight : ∀ {X Y : OrbitCat k C hC}
      (g : OrbitHom k hD ⟨E.functor.obj X.as⟩ ⟨E.functor.obj Y.as⟩),
      F.map (invHom X Y g) = g := by
    intro X Y g
    refine DirectSum.induction_on g
        (by rw [LinearMap.map_zero (invHom X Y)]; exact F.map_zero X Y) (fun n v => ?_)
      (fun g₁ g₂ ih₁ ih₂ => by
        rw [map_add (invHom X Y) g₁ g₂, F.map_add, ih₁, ih₂]
        rfl)
    rw [← DirectSum.lof_eq_of (R := k), hInvLof, hFMapLof]
    congr 1
    dsimp [invDeg, ShiftedHom.map]
    rw [E.fullyFaithfulFunctor.map_preimage, assoc, Iso.inv_hom_id_app]
    dsimp
    rw [comp_id]
  haveI : F.Full := ⟨fun {X Y} g => ⟨invHom X Y g, hRight g⟩⟩
  haveI : F.Faithful := ⟨fun {X Y} {f₁ f₂} h => by
    have := congrArg (invHom X Y) h
    rwa [hLeft, hLeft] at this⟩
  haveI : F.EssSurj := ⟨fun ⟨Y⟩ =>
    ⟨⟨E.inverse.obj Y⟩, ⟨{
      hom := mk0D (E.counitIso.hom.app Y)
      inv := mk0D (E.counitIso.inv.app Y)
      hom_inv_id := by change mk0D _ ≫ mk0D _ = _; rw [hmk0D_comp, Iso.hom_inv_id_app]; rfl
      inv_hom_id := by change mk0D _ ≫ mk0D _ = _; rw [hmk0D_comp, Iso.inv_hom_id_app]; rfl }⟩⟩⟩
  haveI : F.IsEquivalence := {}
  exact F.asEquivalence

lemma orbitCatMapEquiv_additive_linear {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    (hC : HasShift C ℤ) (hD : HasShift D ℤ)
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ hC n).Additive]
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ hC n).Linear k]
    [∀ n : ℤ, (@shiftFunctor D ℤ _ _ hD n).Additive]
    [∀ n : ℤ, (@shiftFunctor D ℤ _ _ hD n).Linear k]
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear k]
    [@Functor.CommShift C D _ _ E.functor ℤ _ hC hD] :
    (orbitCatMapEquiv k hC hD E).functor.Additive ∧
    (orbitCatMapEquiv k hC hD E).functor.Linear k :=
  orbitCatMap_additive_linear k hC hD E.functor

/-- Forward `k`-linear functor for `OrbitCat k (∀ i, C i) ⥤ ∀ i, OrbitCat k (C i)`. -/
noncomputable def orbitCatPiFunctor {I : Type u} [Fintype I] [DecidableEq I]
    (C : I → Type*) [∀ i, Category* (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    (h : ∀ i, HasShift (C i) ℤ)
    [∀ i (n : ℤ), (@shiftFunctor (C i) ℤ _ _ (h i) n).Additive]
    [∀ i (n : ℤ), (@shiftFunctor (C i) ℤ _ _ (h i) n).Linear k] :
    OrbitCat k (∀ i, C i) (piHasShift C h) ⥤ ∀ i : I, OrbitCat k (C i) (h i) where
  obj X i := ⟨X.as i⟩
  map {X Y} :=
    DirectSum.toModule k ℤ _ fun n =>
      { toFun := fun f i => DirectSum.lof k ℤ _ n (f i)
        map_add' := fun f₁ f₂ => funext fun i => map_add _ (f₁ i) (f₂ i)
        map_smul' := fun r f => funext fun i => map_smul _ r (f i) }
  map_id X := funext fun i => by
    change (DirectSum.toModule k ℤ (∀ j : I, (⟨X.as j⟩ : OrbitCat k (C j) (h j)) ⟶ ⟨X.as j⟩) _
        (DirectSum.lof k ℤ _ (0 : ℤ) _)) i = _
    rw [DirectSum.toModule_lof]
    rfl
  map_comp {X Y Z} f g := by
    let fwd (A B : OrbitCat k (∀ i, C i) (piHasShift C h)) :
        (A ⟶ B) →ₗ[k] ((fun i => (⟨A.as i⟩ : OrbitCat k (C i) (h i))) ⟶ (fun i => ⟨B.as i⟩)) :=
      DirectSum.toModule k ℤ _ fun n =>
        { toFun := fun u i => DirectSum.lof k ℤ _ n (u i)
          map_add' := fun u₁ u₂ => funext fun i => map_add _ (u₁ i) (u₂ i)
          map_smul' := fun r u => funext fun i => map_smul _ r (u i) }
    change fwd X Z (f ≫ g) = fwd X Y f ≫ fwd Y Z g
    refine DirectSum.induction_on f (by
        rw [zero_comp, map_zero, map_zero, zero_comp]) (fun a u => ?_)
      (fun f₁ f₂ ih₁ ih₂ => by
        rw [Preadditive.add_comp, map_add, ih₁, ih₂, map_add, Preadditive.add_comp])
    refine DirectSum.induction_on g (by
        rw [comp_zero, map_zero, map_zero, comp_zero]) (fun b v => ?_)
      (fun g₁ g₂ ih₁ ih₂ => by
        rw [Preadditive.comp_add, map_add, ih₁, ih₂, map_add, Preadditive.comp_add])
    rw [← DirectSum.lof_eq_of (R := k), ← DirectSum.lof_eq_of (R := k)]
    funext i
    have hfwdLof : ∀ (A B : OrbitCat k (∀ j, C j) (piHasShift C h)) (m : ℤ)
        (w : @ShiftedHom (∀ j, C j) _ ℤ _ (piHasShift C h) A.as B.as m),
        fwd A B (DirectSum.lof k ℤ _ m w) i = DirectSum.lof k ℤ _ m (w i) := fun A B m w => by
      dsimp [fwd]; rw [DirectSum.toModule_lof]; rfl
    change (fwd X Z (orbitCompLin k (piHasShift C h) X Y Z
        (DirectSum.lof k ℤ _ a u) (DirectSum.lof k ℤ _ b v))) i =
      orbitCompLin k (h i) ⟨X.as i⟩ ⟨Y.as i⟩ ⟨Z.as i⟩
        ((fwd X Y (DirectSum.lof k ℤ _ a u)) i)
        ((fwd Y Z (DirectSum.lof k ℤ _ b v)) i)
    have hL : orbitCompLin k (piHasShift C h) X Y Z
        (DirectSum.lof k ℤ _ a u) (DirectSum.lof k ℤ _ b v) =
        DirectSum.lof k ℤ _ (b + a)
          (@ShiftedHom.comp (∀ j, C j) _ ℤ _ (piHasShift C h) _ _ _ _ _ _ u v rfl) :=
      (congrArg (fun (m : OrbitHom k (piHasShift C h) Y Z →ₗ[k]
            OrbitHom k (piHasShift C h) X Z) => m (DirectSum.lof k ℤ _ b v))
        (DirectSum.toModule_lof (φ := orbitCompStep k (piHasShift C h) X Y Z) k a u)).trans
        (DirectSum.toModule_lof (φ := orbitCompStep₂ k (piHasShift C h) X Y Z a u) k b v)
    have hR : orbitCompLin k (h i) ⟨X.as i⟩ ⟨Y.as i⟩ ⟨Z.as i⟩
        (DirectSum.lof k ℤ _ a (u i)) (DirectSum.lof k ℤ _ b (v i)) =
        DirectSum.lof k ℤ _ (b + a)
          (@ShiftedHom.comp (C i) _ ℤ _ (h i) _ _ _ _ _ _ (u i) (v i) rfl) :=
      (congrArg (fun (m : OrbitHom k (h i) ⟨Y.as i⟩ ⟨Z.as i⟩ →ₗ[k]
            OrbitHom k (h i) ⟨X.as i⟩ ⟨Z.as i⟩) => m (DirectSum.lof k ℤ _ b (v i)))
        (DirectSum.toModule_lof (φ := orbitCompStep k (h i) ⟨X.as i⟩ ⟨Y.as i⟩ ⟨Z.as i⟩)
          k a (u i))).trans
        (DirectSum.toModule_lof (φ := orbitCompStep₂ k (h i) ⟨X.as i⟩ ⟨Y.as i⟩ ⟨Z.as i⟩ a (u i))
          k b (v i))
    rw [hfwdLof X Y a u, hfwdLof Y Z b v, hL, hfwdLof X Z (b + a)]
    exact hR.symm

lemma orbitCatPiFunctor_additive_linear {I : Type u} [Fintype I] [DecidableEq I]
    (C : I → Type*) [∀ i, Category* (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    (h : ∀ i, HasShift (C i) ℤ)
    [∀ i (n : ℤ), (@shiftFunctor (C i) ℤ _ _ (h i) n).Additive]
    [∀ i (n : ℤ), (@shiftFunctor (C i) ℤ _ _ (h i) n).Linear k] :
    (orbitCatPiFunctor k C h).Additive ∧ (orbitCatPiFunctor k C h).Linear k :=
  ⟨⟨fun {_ _} {f g} => map_add _ f g⟩, ⟨fun f r => map_smul _ r f⟩⟩

/-- Key finite-product equivalence for Keller's orbit category:
`OrbitCat k (∀ i, C i) (piHasShift C h) ≌ ∀ i, OrbitCat k (C i) (h i)`. -/
noncomputable def orbitCatPiEquiv {I : Type u} [Fintype I] [DecidableEq I]
    (C : I → Type*) [∀ i, Category* (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    (h : ∀ i, HasShift (C i) ℤ)
    [∀ i (n : ℤ), (@shiftFunctor (C i) ℤ _ _ (h i) n).Additive]
    [∀ i (n : ℤ), (@shiftFunctor (C i) ℤ _ _ (h i) n).Linear k] :
    OrbitCat k (∀ i, C i) (piHasShift C h) ≌ ∀ i : I, OrbitCat k (C i) (h i) := by
  let F := orbitCatPiFunctor k C h
  haveI : F.Additive := (orbitCatPiFunctor_additive_linear k C h).1
  let singlePi (X Y : ∀ i, C i) (i : I) (n : ℤ)
      (u : @ShiftedHom (C i) _ ℤ _ (h i) (X i) (Y i) n) :
      @ShiftedHom (∀ l, C l) _ ℤ _ (piHasShift C h) X Y n :=
    @Pi.single I (fun l => @ShiftedHom (C l) _ ℤ _ (h l) (X l) (Y l) n) _ _ i u
  let singleHom (X Y : ∀ i, C i) (i : I) :
      OrbitHom k (h i) ⟨X i⟩ ⟨Y i⟩ →ₗ[k] OrbitHom k (piHasShift C h) ⟨X⟩ ⟨Y⟩ :=
    DirectSum.toModule k ℤ _ fun n =>
      { toFun := fun u => DirectSum.lof k ℤ _ n (singlePi X Y i n u)
        map_add' := fun u₁ u₂ => by
          have ha : singlePi X Y i n (u₁ + u₂) = singlePi X Y i n u₁ + singlePi X Y i n u₂ :=
            funext fun l => by
              change (@Pi.single I (fun m => @ShiftedHom (C m) _ ℤ _ (h m) (X m) (Y m) n)
                  _ _ i (u₁ + u₂) l) =
                (@Pi.single I (fun m => @ShiftedHom (C m) _ ℤ _ (h m) (X m) (Y m) n) _ _ i u₁ l) +
                (@Pi.single I (fun m => @ShiftedHom (C m) _ ℤ _ (h m) (X m) (Y m) n) _ _ i u₂ l)
              by_cases hli : l = i
              · subst hli; simp only [Pi.single_eq_same]
              · simp only [Pi.single_eq_of_ne hli, add_zero]
          rw [ha, map_add]
        map_smul' := fun r u => by
          have hs : singlePi X Y i n (r • u) = r • singlePi X Y i n u :=
            funext fun l => by
              change (@Pi.single I (fun m => @ShiftedHom (C m) _ ℤ _ (h m) (X m) (Y m) n)
                  _ _ i (r • u) l) =
                r • (@Pi.single I (fun m => @ShiftedHom (C m) _ ℤ _ (h m) (X m) (Y m) n)
                  _ _ i u l)
              by_cases hli : l = i
              · subst hli; simp only [Pi.single_eq_same]
              · simp only [Pi.single_eq_of_ne hli, smul_zero]
          rw [hs, map_smul]; rfl }
  let bwdHom (X Y : ∀ i, C i) :
      (∀ i : I, OrbitHom k (h i) ⟨X i⟩ ⟨Y i⟩) →ₗ[k] OrbitHom k (piHasShift C h) ⟨X⟩ ⟨Y⟩ :=
    { toFun := fun g => ∑ i : I, singleHom X Y i (g i)
      map_add' := fun g₁ g₂ => by
        change (∑ i : I, singleHom X Y i (g₁ i + g₂ i)) = _
        simp only [map_add, Finset.sum_add_distrib]
      map_smul' := fun r g => by
        change (∑ i : I, singleHom X Y i (r • g i)) = _
        simp only [map_smul, Finset.smul_sum]; rfl }
  have hsingleLof : ∀ (X Y : ∀ i, C i) (i : I) (n : ℤ)
      (u : @ShiftedHom (C i) _ ℤ _ (h i) (X i) (Y i) n),
      singleHom X Y i (DirectSum.lof k ℤ _ n u) = DirectSum.lof k ℤ _ n (singlePi X Y i n u) :=
    fun X Y i n u => DirectSum.toModule_lof k n u
  have hFMapLof : ∀ (X Y : ∀ l, C l) (n : ℤ)
      (u : @ShiftedHom (∀ l, C l) _ ℤ _ (piHasShift C h) X Y n) (i : I),
      F.map (X := ⟨X⟩) (Y := ⟨Y⟩) (DirectSum.lof k ℤ _ n u) i =
        DirectSum.lof k ℤ (fun m => @ShiftedHom (C i) _ ℤ _ (h i) (X i) (Y i) m) n (u i) :=
    fun X Y n u i => by
      change (DirectSum.toModule k ℤ (∀ j : I, OrbitHom k (h j) ⟨X j⟩ ⟨Y j⟩) _
          (DirectSum.lof k ℤ _ n u)) i = _
      rw [DirectSum.toModule_lof]; rfl
  have hGF : ∀ {X Y : OrbitCat k (∀ i, C i) (piHasShift C h)} (f : OrbitHom k (piHasShift C h) X Y),
      bwdHom X.as Y.as (F.map f) = f := by
    intro X Y f
    refine DirectSum.induction_on f
        (by rw [F.map_zero X Y]; exact LinearMap.map_zero (bwdHom X.as Y.as)) (fun n u => ?_)
      (fun f₁ f₂ ih₁ ih₂ => by
        have hadd : bwdHom X.as Y.as (F.map f₁ + F.map f₂) =
            bwdHom X.as Y.as (F.map f₁) + bwdHom X.as Y.as (F.map f₂) :=
          (bwdHom X.as Y.as).map_add (F.map f₁) (F.map f₂)
        rw [F.map_add, hadd, ih₁, ih₂])
    rw [← DirectSum.lof_eq_of (R := k)]
    change (∑ i : I, singleHom X.as Y.as i
        (F.map (X := ⟨X.as⟩) (Y := ⟨Y.as⟩) (DirectSum.lof k ℤ _ n u) i)) = _
    have hstep : ∀ i : I,
        singleHom X.as Y.as i (F.map (X := ⟨X.as⟩) (Y := ⟨Y.as⟩) (DirectSum.lof k ℤ _ n u) i) =
          DirectSum.lof k ℤ _ n (singlePi X.as Y.as i n (u i)) := fun i => by
      rw [hFMapLof X.as Y.as n u i]
      exact hsingleLof X.as Y.as i n (u i)
    simp_rw [hstep, ← map_sum]
    congr 1; funext i
    rw [piHom_sum_apply, Finset.sum_eq_single i]
    · exact @Pi.single_eq_same I (fun l => @ShiftedHom (C l) _ ℤ _ (h l) (X.as l) (Y.as l) n)
        _ _ i (u i)
    · intro j _ hji
      exact @Pi.single_eq_of_ne I (fun l => @ShiftedHom (C l) _ ℤ _ (h l) (X.as l) (Y.as l) n)
        _ _ j i (Ne.symm hji) (u j)
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hFG : ∀ {X Y : ∀ i : I, OrbitCat k (C i) (h i)}
      (g : ∀ i : I, OrbitHom k (h i) (X i) (Y i)),
      F.map (X := ⟨fun i => (X i).as⟩) (Y := ⟨fun i => (Y i).as⟩)
        (bwdHom (fun i => (X i).as) (fun i => (Y i).as) g) = g := by
    intro X Y g
    funext j
    change (F.map (X := ⟨fun i => (X i).as⟩) (Y := ⟨fun i => (Y i).as⟩)
        (∑ i : I, singleHom (fun l => (X l).as) (fun l => (Y l).as) i (g i))) j = g j
    rw [F.map_sum, piHom_sum_apply, Finset.sum_eq_single j]
    · refine DirectSum.induction_on (g j)
          (by rw [map_zero, F.map_zero _ _]; rfl) (fun n u => ?_)
        (fun a b iha ihb => by rw [map_add, F.map_add]; exact congrArg₂ (· + ·) iha ihb)
      rw [← DirectSum.lof_eq_of (R := k), hsingleLof, hFMapLof]
      have hs : singlePi (fun l => (X l).as) (fun l => (Y l).as) j n u j = u :=
        @Pi.single_eq_same I (fun l => @ShiftedHom (C l) _ ℤ _ (h l) (X l).as (Y l).as n) _ _ j u
      exact congrArg (DirectSum.lof k ℤ _ n) hs
    · intro i _ hij
      refine DirectSum.induction_on (g i)
          (by rw [map_zero, F.map_zero _ _]; rfl) (fun n u => ?_)
        (fun a b iha ihb => by
          rw [map_add, F.map_add]
          have : ((F.map (X := ⟨fun l => (X l).as⟩) (Y := ⟨fun l => (Y l).as⟩)
              (singleHom (fun l => (X l).as) (fun l => (Y l).as) i a) +
            F.map (X := ⟨fun l => (X l).as⟩) (Y := ⟨fun l => (Y l).as⟩)
              (singleHom (fun l => (X l).as) (fun l => (Y l).as) i b)) j) =
            (F.map (X := ⟨fun l => (X l).as⟩) (Y := ⟨fun l => (Y l).as⟩)
              (singleHom (fun l => (X l).as) (fun l => (Y l).as) i a) j) +
            (F.map (X := ⟨fun l => (X l).as⟩) (Y := ⟨fun l => (Y l).as⟩)
              (singleHom (fun l => (X l).as) (fun l => (Y l).as) i b) j) := rfl
          rw [this, iha, ihb, add_zero])
      rw [← DirectSum.lof_eq_of (R := k), hsingleLof, hFMapLof]
      have h0 : singlePi (fun l => (X l).as) (fun l => (Y l).as) i n u j = 0 :=
        @Pi.single_eq_of_ne I (fun l => @ShiftedHom (C l) _ ℤ _ (h l) (X l).as (Y l).as n)
          _ _ i j (Ne.symm hij) u
      rw [h0]
      exact LinearMap.map_zero
        (DirectSum.lof k ℤ (fun m => @ShiftedHom (C j) _ ℤ _ (h j) (X j).as (Y j).as m) n)
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  haveI : F.Full := ⟨fun {X Y} g => ⟨bwdHom X.as Y.as g, hFG (X := F.obj X) (Y := F.obj Y) g⟩⟩
  haveI : F.Faithful := ⟨fun {X Y} {f₁ f₂} h => by
    have := congrArg (bwdHom X.as Y.as) h
    rwa [hGF, hGF] at this⟩
  haveI : F.EssSurj := ⟨fun Y => ⟨⟨fun i => (Y i).as⟩, ⟨Iso.refl _⟩⟩⟩
  haveI : F.IsEquivalence := {}
  exact F.asEquivalence

lemma orbitCatPiEquiv_additive_linear {I : Type u} [Fintype I] [DecidableEq I]
    (C : I → Type*) [∀ i, Category* (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    (h : ∀ i, HasShift (C i) ℤ)
    [∀ i (n : ℤ), (@shiftFunctor (C i) ℤ _ _ (h i) n).Additive]
    [∀ i (n : ℤ), (@shiftFunctor (C i) ℤ _ _ (h i) n).Linear k] :
    (orbitCatPiEquiv k C h).functor.Additive ∧ (orbitCatPiEquiv k C h).functor.Linear k :=
  orbitCatPiFunctor_additive_linear k C h

end OrbitSection

end OMA.P_mo_232611

/-! ## Final Assembly: `OMA.solution` -/

open CategoryTheory
open OMA.S_mo_232611 OMA.P_mo_232611

theorem OMA.solution : type_of% @OMA.S_mo_232611.main := by
  intro k _ I _ _ Q _ _ _ _ S _ _ hτ _ _ hSerre hOrbit hKeller
  -- Step 1: Decompose `D^b(k(⨆ i, Q i)) ≌ ∀ i, D^b(kQ_i)` as `k`-linear with `CommShift ℤ`.
  let hShiftTot : HasShift (BoundedDerived k (PathAlgebra k (DisjointQuiver Q))) ℤ :=
    (boundedFinDimProp k (PathAlgebra k (DisjointQuiver Q))).hasShift
  let hShiftPi : HasShift (∀ i : I, BoundedDerived k (PathAlgebra k (Q i))) ℤ :=
    boundedDerivedPiShift k (fun i => PathAlgebra k (Q i))
  let E_alg := boundedDerivedAlgEquiv k (pathAlgebraDisjointEquiv k Q)
  let E_pi := boundedDerivedPiEquiv k (fun i => PathAlgebra k (Q i))
  let E_db := E_alg.trans E_pi
  have ⟨hEa, hEl, ⟨hEcs⟩⟩ := boundedDerivedAlgEquiv_props k (pathAlgebraDisjointEquiv k Q)
  have ⟨hPa, hPl, ⟨hPcs⟩⟩ := boundedDerivedPiEquiv_props k (fun i => PathAlgebra k (Q i))
  have := hEa; have := hEl
  have := hPa; have := hPl
  have : E_db.functor.Additive := by
    change (E_alg.functor ⋙ E_pi.functor).Additive; infer_instance
  have : E_db.functor.Linear k := by
    change (E_alg.functor ⋙ E_pi.functor).Linear k; infer_instance
  let hDbCs : @Functor.CommShift _ _ _ _ E_db.functor ℤ _ hShiftTot hShiftPi :=
    @Functor.CommShift.comp _ _ _ _ _ _ E_alg.functor E_pi.functor ℤ _ hShiftTot
      (boundedFinDimProp k (∀ i, PathAlgebra k (Q i))).hasShift hShiftPi hEcs hPcs
  have : E_db.inverse.Additive := equivInverseAdditive E_db
  have : E_db.inverse.Linear k := equivInverseLinear k E_db
  -- Step 2: Build the canonical Serre functor `S₀` and orbit action `hτ₀` on `D^b(k(⨆ i, Q i))`.
  let S_pi := piEquiv S
  have hSerre_pi : IsSerreFunctor k _ S_pi := serre_pi k _ S hSerre
  let S₀ := E_db.trans (S_pi.trans E_db.symm)
  have : S₀.functor.Additive := by
    change (E_db.functor ⋙ (S_pi.functor ⋙ E_db.inverse)).Additive; infer_instance
  have : S₀.functor.Linear k := by
    change (E_db.functor ⋙ (S_pi.functor ⋙ E_db.inverse)).Linear k; infer_instance
  have hSerre₀ : IsSerreFunctor k _ S₀ := serre_transport k E_db S_pi hSerre_pi
  let hτ_pi := piHasShift (fun i => BoundedDerived k (PathAlgebra k (Q i))) hτ
  let hτ₀ := transportHasShift E_db hτ_pi
  have : ∀ n : ℤ, (@shiftFunctor _ ℤ _ _ hτ₀ n).Additive := fun n => by
    change (E_db.functor ⋙ (@shiftFunctor _ ℤ _ _ hτ_pi n) ⋙ E_db.inverse).Additive
    infer_instance
  have : ∀ n : ℤ, (@shiftFunctor _ ℤ _ _ hτ₀ n).Linear k := fun n => by
    change (E_db.functor ⋙ (@shiftFunctor _ ℤ _ _ hτ_pi n) ⋙ E_db.inverse).Linear k
    infer_instance
  -- Show `(@shiftFunctor _ ℤ _ _ hτ₀ 1) ≅ (arTranslation S₀).functor`.
  have hτ₀_iso : Nonempty ((@shiftFunctor _ ℤ _ _ hτ₀ 1) ≅
      (arTranslation hShiftTot S₀).functor) := by
    let eτ i := Classical.choice (hOrbit i).1
    let eτ_pi : (@shiftFunctor _ ℤ _ _ hτ_pi 1) ≅
        (@shiftFunctor _ ℤ _ _ hShiftPi (-1 : ℤ)) ⋙ S_pi.functor :=
      NatIso.ofComponents
        (fun X =>
          { hom := fun i => (eτ i).hom.app (X i)
            inv := fun i => (eτ i).inv.app (X i)
            hom_inv_id := funext fun i => (eτ i).hom_inv_id_app (X i)
            inv_hom_id := funext fun i => (eτ i).inv_hom_id_app (X i) })
        (fun f => funext fun i => (eτ i).hom.naturality (f i))
    let csNeg1 := @Functor.commShiftIso _ _ _ _ E_db.functor ℤ _ hShiftTot hShiftPi hDbCs (-1 : ℤ)
    refine ⟨NatIso.ofComponents
      (fun X =>
        E_db.inverse.mapIso (eτ_pi.app (E_db.functor.obj X)) ≪≫
        E_db.inverse.mapIso (S_pi.functor.mapIso (csNeg1.symm.app X)))
      (fun {X Y} f => by
        change E_db.inverse.map ((@shiftFunctor _ ℤ _ _ hτ_pi 1).map (E_db.functor.map f)) ≫
            (E_db.inverse.map (eτ_pi.hom.app (E_db.functor.obj Y)) ≫
              E_db.inverse.map (S_pi.functor.map (csNeg1.inv.app Y))) =
          (E_db.inverse.map (eτ_pi.hom.app (E_db.functor.obj X)) ≫
              E_db.inverse.map (S_pi.functor.map (csNeg1.inv.app X))) ≫
            E_db.inverse.map (S_pi.functor.map (E_db.functor.map
              ((@shiftFunctor _ ℤ _ _ hShiftTot (-1 : ℤ)).map f)))
        simp only [← E_db.inverse.map_comp, Category.assoc]
        congr 1
        have h1 := eτ_pi.hom.naturality (E_db.functor.map f)
        have h2 := csNeg1.inv.naturality f
        dsimp at h1 h2
        rw [← Category.assoc, h1, Category.assoc, ← S_pi.functor.map_comp,
          ← S_pi.functor.map_comp]
        exact congrArg (eτ_pi.hom.app (E_db.functor.obj X) ≫ S_pi.functor.map ·) h2)⟩
  have hOrbit₀ : IsOrbitAction k (arTranslation hShiftTot S₀) hτ₀ :=
    ⟨hτ₀_iso, inferInstance, inferInstance⟩
  refine ⟨⟨S₀, inferInstance, inferInstance, hτ₀, hSerre₀, hOrbit₀⟩, ?_⟩
  -- Step 3: For ANY Serre functor `S_tot` and AR orbit action `hτ_tot`, build the equivalence.
  intro S_tot _ _ hτ_tot _ _ hSerre_tot hOrbit_tot
  obtain ⟨eS⟩ := serre_unique k hSerre₀ hSerre_tot
  obtain ⟨e1⟩ := hOrbit₀.1
  obtain ⟨e2⟩ := hOrbit_tot.1
  let eShift1 : (@shiftFunctor _ ℤ _ _ hτ₀ 1) ≅ (@shiftFunctor _ ℤ _ _ hτ_tot 1) :=
    e1 ≪≫ Functor.isoWhiskerLeft (@shiftFunctor _ ℤ _ _ hShiftTot (-1 : ℤ)) eS ≪≫ e2.symm
  let Eref : BoundedDerived k (PathAlgebra k (DisjointQuiver Q)) ≌
      BoundedDerived k (PathAlgebra k (DisjointQuiver Q)) := CategoryTheory.Equivalence.refl
  have : Eref.functor.Additive := inferInstanceAs (𝟭 _).Additive
  have : Eref.functor.Linear k := inferInstanceAs (Functor.Linear k (𝟭 _))
  let : @Functor.CommShift _ _ _ _ Eref.functor ℤ _ hτ₀ hτ_tot :=
    commShiftIdOfIsoOne hτ₀ hτ_tot eShift1
  let : @Functor.CommShift _ _ _ _ E_db.functor ℤ _ hτ₀ hτ_pi :=
    transportHasShift_commShift E_db hτ_pi
  -- Compose the full chain of `k`-linear equivalences step-by-step to avoid deep unfolding.
  let E1 := projModAlgEquiv (R := PreprojectiveAlgebra k (DisjointQuiver Q))
    (S := ∀ i : I, PreprojectiveAlgebra k (Q i)) k (preprojDisjointEquiv k Q)
  let E2 := projModPiEquiv k (fun i => PreprojectiveAlgebra k (Q i))
  choose EK hEKa hEKl using hKeller
  have := hEKa; have := hEKl
  let E3 := piEquiv EK
  let E4 := (orbitCatPiEquiv k _ hτ).symm
  let E5 := (orbitCatMapEquiv k hτ₀ hτ_pi E_db).symm
  let E6 := orbitCatMapEquiv k hτ₀ hτ_tot Eref
  have ⟨h1a, h1l⟩ := projModAlgEquiv_additive_linear
    (R := PreprojectiveAlgebra k (DisjointQuiver Q))
    (S := ∀ i : I, PreprojectiveAlgebra k (Q i)) k (preprojDisjointEquiv k Q)
  have ⟨h2a, h2l⟩ := projModPiEquiv_additive_linear k (fun i => PreprojectiveAlgebra k (Q i))
  have ⟨h4a, h4l⟩ := orbitCatPiEquiv_additive_linear k _ hτ
  have ⟨h5a, h5l⟩ := orbitCatMapEquiv_additive_linear k hτ₀ hτ_pi E_db
  have ⟨h6a, h6l⟩ := orbitCatMapEquiv_additive_linear k hτ₀ hτ_tot Eref
  have := h1a; have := h1l
  have := h2a; have := h2l
  have := h4a; have := h4l
  have := h5a; have := h5l
  have := h6a; have := h6l
  have : E3.functor.Additive := inferInstance
  have : E3.functor.Linear k := inferInstance
  have : E4.functor.Additive := equivInverseAdditive (orbitCatPiEquiv k _ hτ)
  have : E4.functor.Linear k := equivInverseLinear k (orbitCatPiEquiv k _ hτ)
  have : E5.functor.Additive := equivInverseAdditive (orbitCatMapEquiv k hτ₀ hτ_pi E_db)
  have : E5.functor.Linear k := equivInverseLinear k (orbitCatMapEquiv k hτ₀ hτ_pi E_db)
  let E56 := E5.trans E6
  have : E56.functor.Additive := by change (E5.functor ⋙ E6.functor).Additive; infer_instance
  have : E56.functor.Linear k := by change (E5.functor ⋙ E6.functor).Linear k; infer_instance
  let E456 := E4.trans E56
  have : E456.functor.Additive := by change (E4.functor ⋙ E56.functor).Additive; infer_instance
  have : E456.functor.Linear k := by change (E4.functor ⋙ E56.functor).Linear k; infer_instance
  let E3456 := E3.trans E456
  have : E3456.functor.Additive := by change (E3.functor ⋙ E456.functor).Additive; infer_instance
  have : E3456.functor.Linear k := by change (E3.functor ⋙ E456.functor).Linear k; infer_instance
  let E23456 := E2.trans E3456
  have : E23456.functor.Additive := by change (E2.functor ⋙ E3456.functor).Additive; infer_instance
  have : E23456.functor.Linear k := by change (E2.functor ⋙ E3456.functor).Linear k; infer_instance
  let E_tot := E1.trans E23456
  have : E_tot.functor.Additive := by change (E1.functor ⋙ E23456.functor).Additive; infer_instance
  have : E_tot.functor.Linear k := by change (E1.functor ⋙ E23456.functor).Linear k; infer_instance
  exact ⟨E_tot, inferInstance, inferInstance⟩
