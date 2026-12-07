import OMAStatements.S_mo_479600

/-!
# Exact categories without an exact faithful functor to finite-dimensional vector spaces

We disprove the statement using `A = Coh(ℙ¹_ℂ)`, realized concretely by gluing finitely
generated `ℂ[X]`-modules across the two standard affine charts along `X ↦ X⁻¹`, together
with the full additive subcategory `B = Vect(ℙ¹_ℂ)` of torsion-free (locally free)
objects. Then `A` is an essentially small `ℂ`-linear abelian category with
finite-dimensional morphism spaces, strict filtrations in `B` have length bounded by
generic rank over `ℂ(X)`, and the torsion subsheaf sequence `0 → X_tors → X → X_tf → 0`
provides the functorial torsion-pair filtration. For any exact `ℂ`-linear functor
`F : B ⥤ FGModuleCat ℂ`, the twisted Euler exact sequences
`0 → O(n - 1) → O(n) ⊕ O(n) → O(n + 1) → 0` force `d(n) = finrank_ℂ F(O(n))` to be
affine-linear and nonnegative on all of `ℤ`, hence constant `d(n) = d(0)`. Taking
`k = d(0)^2` yields `finrank_ℂ Hom(O(0), O(k)) ≥ k + 1 > d(0)^2 = finrank_ℂ Hom(F(O(0)), F(O(k)))`,
contradicting faithfulness of `F`.
-/

namespace Mo479600Disproof

open Polynomial TensorProduct CategoryTheory CategoryTheory.Limits OMA.S_mo_479600
open scoped BigOperators

private abbrev R : Type := Polynomial ℂ
private abbrev L : Type := Localization.Away (X : R)
private abbrev K : Type := FractionRing R

private noncomputable def xL : L := algebraMap R L (X : R)
private noncomputable def xInvL : L := IsLocalization.Away.invSelf (S := L) (X : R)

private lemma xL_mul_xInvL : xL * xInvL = 1 :=
  IsLocalization.Away.mul_invSelf (S := L) (X : R)

private lemma xInvL_mul_xL : xInvL * xL = 1 := by
  rw [mul_comm, xL_mul_xInvL]

private noncomputable def xUnit : Lˣ := ⟨xL, xInvL, xL_mul_xInvL, xInvL_mul_xL⟩

private lemma algR_injective : Function.Injective (algebraMap R L) :=
  IsLocalization.injective L
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (X_ne_zero : (X : R) ≠ 0)))

private lemma invL_isUnit : IsUnit ((aeval xInvL).toRingHom (X : R)) := by
  change IsUnit (aeval xInvL (X : R))
  rw [aeval_X]
  exact ⟨xUnit⁻¹, rfl⟩

private noncomputable def invL : L →ₐ[ℂ] L :=
  { IsLocalization.Away.lift (R := R) (S := L) (g := (aeval xInvL).toRingHom)
      (X : R) invL_isUnit with
    commutes' c := by
      change (IsLocalization.Away.lift (R := R) (S := L) (g := (aeval xInvL).toRingHom)
        (X : R) invL_isUnit) (algebraMap R L (C c)) = algebraMap R L (C c)
      rw [IsLocalization.Away.lift_eq]
      change aeval xInvL (C c) = algebraMap R L (C c)
      rw [aeval_C]
      rfl }

private lemma invL_alg (p : R) : invL (algebraMap R L p) = aeval xInvL p :=
  IsLocalization.Away.lift_eq (R := R) (S := L) (g := (aeval xInvL).toRingHom)
    (X : R) invL_isUnit p

private lemma invL_xL : invL xL = xInvL := by
  change invL (algebraMap R L (X : R)) = xInvL
  rw [invL_alg, aeval_X]

private lemma invL_xInvL : invL xInvL = xL := by
  have h : xInvL * invL xInvL = 1 := by
    have h1 := congr_arg invL xL_mul_xInvL
    rw [map_mul, map_one, invL_xL] at h1
    exact h1
  calc
    invL xInvL = (xL * xInvL) * invL xInvL := by rw [xL_mul_xInvL, one_mul]
    _ = xL * (xInvL * invL xInvL) := mul_assoc _ _ _
    _ = xL := by rw [h, mul_one]

private lemma invL_involutive (a : L) : invL (invL a) = a := by
  have hhom : invL.toRingHom.comp invL.toRingHom = RingHom.id L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : R))
    apply Polynomial.ringHom_ext'
    · ext c
      change invL (invL (algebraMap R L (C c))) = algebraMap R L (C c)
      rw [invL_alg, aeval_C]
      exact invL.commutes c
    · change invL (invL xL) = xL
      rw [invL_xL, invL_xInvL]
  exact RingHom.congr_fun hhom a

private noncomputable def revPoly (p : R) : R :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ (p.natDegree - i)

private lemma revPoly_natDegree_le (p : R) : (revPoly p).natDegree ≤ p.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hin : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine natDegree_C_mul_le _ _ |>.trans ?_
  rw [natDegree_X_pow]
  omega

private lemma revPoly_ne_zero {p : R} (hp : p ≠ 0) : revPoly p ≠ 0 := by
  intro h0
  have hc := congr_arg (fun q : R => q.coeff 0) h0
  simp only [revPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    coeff_zero] at hc
  rw [Finset.sum_eq_single p.natDegree] at hc
  · simp only [Nat.sub_self, ↓reduceIte] at hc
    exact leadingCoeff_ne_zero.mpr hp hc
  · intro i hi hne
    have hin : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact if_neg (by omega)
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private lemma invL_alg_mul_pow (p : R) :
    xL ^ p.natDegree * invL (algebraMap R L p) = algebraMap R L (revPoly p) := by
  set d := p.natDegree
  have hp : p = ∑ i ∈ Finset.range (d + 1), monomial i (p.coeff i) :=
    p.as_sum_range' (d + 1) (Nat.lt_succ_self d)
  rw [invL_alg, revPoly]
  change xL ^ d * aeval xInvL p =
    algebraMap R L (∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i))
  conv_lhs => rw [hp]
  rw [map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C, map_mul, map_pow]
  have hc : algebraMap ℂ L (p.coeff i) = algebraMap R L (C (p.coeff i)) := rfl
  have hx : algebraMap R L (X : R) = xL := rfl
  rw [hc, hx]
  have hpow : xL ^ d * xInvL ^ i = xL ^ (d - i) := by
    have hsplit : d = d - i + i := (Nat.sub_add_cancel hin).symm
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_assoc, ← mul_pow, xL_mul_xInvL, one_pow, mul_one]
  calc
    xL ^ d * (algebraMap R L (C (p.coeff i)) * xInvL ^ i)
        = algebraMap R L (C (p.coeff i)) * (xL ^ d * xInvL ^ i) := by ring
    _ = algebraMap R L (C (p.coeff i)) * xL ^ (d - i) := by rw [hpow]

private abbrev Loc (M : Type*) [AddCommGroup M] [Module R M] := L ⊗[R] M

private noncomputable def locMap {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) : Loc M →ₗ[L] Loc N :=
  f.baseChange L

private lemma locMap_tmul {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (a : L) (m : M) :
    locMap f (a ⊗ₜ[R] m) = a ⊗ₜ[R] f m := rfl

private lemma locMap_id (M : Type*) [AddCommGroup M] [Module R M] :
    locMap (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  LinearMap.baseChange_id

private lemma locMap_comp {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    locMap (g.comp f) = (locMap g).comp (locMap f) :=
  LinearMap.baseChange_comp f g

private lemma locMap_injective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Injective (locMap f) :=
  Module.Flat.lTensor_preserves_injective_linearMap f hf

private lemma locMap_surjective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (locMap f) :=
  LinearMap.lTensor_surjective L hf

private lemma locMap_exact {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Function.Exact f g) :
    Function.Exact (locMap f) (locMap g) :=
  Module.Flat.lTensor_exact (R := R) L h

private lemma rsmul_tmul {M : Type*} [AddCommGroup M] [Module R M] (r : R) (a : L) (m : M) :
    a ⊗ₜ[R] (r • m) = (algebraMap R L r * a) ⊗ₜ[R] m := by
  rw [← smul_tmul, Algebra.smul_def]

private lemma loc_exists_xInvL_pow {M : Type*} [AddCommGroup M] [Module R M] (z : Loc M) :
    ∃ (k : ℕ) (m : M), z = (xInvL ^ k) ⊗ₜ[R] m := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a m =>
    obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj (S := L) (X : R) a
    refine ⟨k, p • m, ?_⟩
    have ha : a = algebraMap R L p * xInvL ^ k := by
      have hp' : a * xL ^ k = algebraMap R L p := hp
      calc
        a = a * (xL ^ k * xInvL ^ k) := by rw [← mul_pow, xL_mul_xInvL, one_pow, mul_one]
        _ = (a * xL ^ k) * xInvL ^ k := by ring
        _ = algebraMap R L p * xInvL ^ k := by rw [hp']
    rw [rsmul_tmul, ← ha]
  | add z1 z2 ih1 ih2 =>
    obtain ⟨k1, m1, rfl⟩ := ih1
    obtain ⟨k2, m2, rfl⟩ := ih2
    refine ⟨k1 + k2, (X ^ k2 : R) • m1 + (X ^ k1 : R) • m2, ?_⟩
    rw [tmul_add, rsmul_tmul, rsmul_tmul]
    have h1 : algebraMap R L ((X : R) ^ k2) * xInvL ^ (k1 + k2) = xInvL ^ k1 := by
      have hx : algebraMap R L (X : R) = xL := rfl
      rw [map_pow, hx, pow_add]
      calc
        xL ^ k2 * (xInvL ^ k1 * xInvL ^ k2) = xInvL ^ k1 * (xL ^ k2 * xInvL ^ k2) := by ring
        _ = xInvL ^ k1 := by rw [← mul_pow, xL_mul_xInvL, one_pow, mul_one]
    have h2 : algebraMap R L ((X : R) ^ k1) * xInvL ^ (k1 + k2) = xInvL ^ k2 := by
      have hx : algebraMap R L (X : R) = xL := rfl
      rw [map_pow, hx, pow_add]
      calc
        xL ^ k1 * (xInvL ^ k1 * xInvL ^ k2) = (xL ^ k1 * xInvL ^ k1) * xInvL ^ k2 := by ring
        _ = xInvL ^ k2 := by rw [← mul_pow, xL_mul_xInvL, one_pow, one_mul]
    rw [h1, h2]

private lemma one_tmul_eq_zero_iff {M : Type*} [AddCommGroup M] [Module R M] (m : M) :
    (1 : L) ⊗ₜ[R] m = 0 ↔ ∃ k : ℕ, (X ^ k : R) • m = 0 := by
  let e := (LocalizedModule.equivTensorProduct (Submonoid.powers (X : R)) M).symm
  have hem : e ((1 : L) ⊗ₜ[R] m) = LocalizedModule.mk m (1 : Submonoid.powers (X : R)) := by
    simp [e, LocalizedModule.equivTensorProduct]
  have he : (1 : L) ⊗ₜ[R] m = 0 ↔
      LocalizedModule.mk m (1 : Submonoid.powers (X : R)) = 0 := by
    rw [← e.map_eq_zero_iff, hem]
  have hz : (0 : LocalizedModule (Submonoid.powers (X : R)) M) =
      LocalizedModule.mk (0 : M) (1 : Submonoid.powers (X : R)) := by
    simp
  rw [he, hz, LocalizedModule.mk_eq]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, hk⟩
    simp only [smul_zero, one_smul, Submonoid.smul_def] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨(X : R) ^ k, k, rfl⟩, ?_⟩
    simp only [smul_zero, one_smul, Submonoid.smul_def]
    exact hk

private lemma one_tmul_injective {M : Type*} [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] : Function.Injective (fun m : M => (1 : L) ⊗ₜ[R] m) := by
  intro m1 m2 h
  have hsub : (1 : L) ⊗ₜ[R] (m1 - m2) = 0 := by rw [tmul_sub, sub_eq_zero]; exact h
  obtain ⟨k, hk⟩ := (one_tmul_eq_zero_iff (m1 - m2)).mp hsub
  have hxk : (X ^ k : R) ≠ 0 := pow_ne_zero k X_ne_zero
  exact sub_eq_zero.mp ((smul_eq_zero.mp hk).resolve_left hxk)

private structure GlueEquiv (M0 M1 : Type*) [AddCommGroup M0] [Module R M0]
    [AddCommGroup M1] [Module R M1] where
  toFun : Loc M0 → Loc M1
  invFun : Loc M1 → Loc M0
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ (a : L) x, toFun (a • x) = invL a • toFun x

private lemma glue_map_zero {M0 M1 : Type*} [AddCommGroup M0] [Module R M0]
    [AddCommGroup M1] [Module R M1] (φ : GlueEquiv M0 M1) : φ.toFun 0 = 0 := by
  have := φ.map_smul 0 0
  simpa using this

private lemma glue_map_sub {M0 M1 : Type*} [AddCommGroup M0] [Module R M0]
    [AddCommGroup M1] [Module R M1] (φ : GlueEquiv M0 M1) (x y : Loc M0) :
    φ.toFun (x - y) = φ.toFun x - φ.toFun y := by
  have h := φ.map_add (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma glue_map_csmul {M0 M1 : Type*} [AddCommGroup M0] [Module R M0]
    [AddCommGroup M1] [Module R M1] (φ : GlueEquiv M0 M1) (c : ℂ) (x : Loc M0) :
    φ.toFun ((algebraMap ℂ L c) • x) = (algebraMap ℂ L c) • φ.toFun x := by
  rw [φ.map_smul, AlgHom.commutes]

private noncomputable def glueSymm {M0 M1 : Type*} [AddCommGroup M0] [Module R M0]
    [AddCommGroup M1] [Module R M1] (φ : GlueEquiv M0 M1) : GlueEquiv M1 M0 where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_add x y := φ.left_inv.injective (by
    rw [φ.right_inv, φ.map_add, φ.right_inv, φ.right_inv])
  map_smul a x := φ.left_inv.injective (by
    rw [φ.right_inv, φ.map_smul, invL_involutive, φ.right_inv])

private structure CohP1 : Type 1 where
  M0 : Type
  M1 : Type
  [grp0 : AddCommGroup M0]
  [grp1 : AddCommGroup M1]
  [mod0 : Module R M0]
  [mod1 : Module R M1]
  [fg0 : Module.Finite R M0]
  [fg1 : Module.Finite R M1]
  glue : GlueEquiv M0 M1

private instance (E : CohP1) : AddCommGroup E.M0 := E.grp0
private instance (E : CohP1) : AddCommGroup E.M1 := E.grp1
private instance (E : CohP1) : Module R E.M0 := E.mod0
private instance (E : CohP1) : Module R E.M1 := E.mod1
private instance (E : CohP1) : Module.Finite R E.M0 := E.fg0
private instance (E : CohP1) : Module.Finite R E.M1 := E.fg1
private instance (E : CohP1) : IsNoetherian R E.M0 := inferInstance
private instance (E : CohP1) : IsNoetherian R E.M1 := inferInstance
private noncomputable instance (E : CohP1) : Module ℂ E.M0 := Module.compHom E.M0 (algebraMap ℂ R)
private noncomputable instance (E : CohP1) : Module ℂ E.M1 := Module.compHom E.M1 (algebraMap ℂ R)
private instance (E : CohP1) : IsScalarTower ℂ R E.M0 :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl
private instance (E : CohP1) : IsScalarTower ℂ R E.M1 :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

private structure CohHom (E F : CohP1) : Type where
  f0 : E.M0 →ₗ[R] F.M0
  f1 : E.M1 →ₗ[R] F.M1
  comm : ∀ z : Loc E.M0, F.glue.toFun (locMap f0 z) = locMap f1 (E.glue.toFun z)

private lemma cohHom_ext {E F : CohP1} {f g : CohHom E F}
    (h0 : f.f0 = g.f0) (h1 : f.f1 = g.f1) : f = g := by
  cases f; cases g; cases h0; cases h1; rfl

private noncomputable instance : Category.{0} CohP1 where
  Hom := CohHom
  id E := ⟨LinearMap.id, LinearMap.id, fun z => by simp [locMap_id]⟩
  comp f g := ⟨g.f0.comp f.f0, g.f1.comp f.f1, fun z => by
    simp only [locMap_comp, LinearMap.comp_apply, g.comm, f.comm]⟩
  id_comp _ := cohHom_ext rfl rfl
  comp_id _ := cohHom_ext rfl rfl
  assoc _ _ _ := cohHom_ext rfl rfl

private lemma locMap_add {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f g : M →ₗ[R] N) (z : Loc M) :
    locMap (f + g) z = locMap f z + locMap g z := by
  change (LinearMap.baseChange L (f + g)) z = _
  rw [LinearMap.baseChange_add]; rfl

private lemma locMap_zero {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (z : Loc M) :
    locMap (0 : M →ₗ[R] N) z = 0 := by
  simp [locMap]

private lemma locMap_neg {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (z : Loc M) :
    locMap (-f) z = -locMap f z :=
  eq_neg_of_add_eq_zero_left (by rw [← locMap_add, neg_add_cancel, locMap_zero])

private lemma locMap_sub {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f g : M →ₗ[R] N) (z : Loc M) :
    locMap (f - g) z = locMap f z - locMap g z :=
  eq_sub_of_add_eq (by rw [← locMap_add, sub_add_cancel])

private lemma locMap_rsmul {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (r : R) (f : M →ₗ[R] N) (z : Loc M) :
    locMap (r • f) z = (algebraMap R L r) • locMap f z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [locMap_tmul, locMap_tmul, LinearMap.smul_apply, rsmul_tmul, smul_tmul', smul_eq_mul]
  | add x y ihx ihy => simp only [map_add, ihx, ihy, smul_add]

private noncomputable instance (E F : CohP1) : AddCommGroup (E ⟶ F) where
  zero := ⟨0, 0, fun _ => by simp [locMap_zero, glue_map_zero]⟩
  add f g := ⟨f.f0 + g.f0, f.f1 + g.f1, fun z => by
    rw [locMap_add, locMap_add, F.glue.map_add, f.comm, g.comm]⟩
  neg f := ⟨-f.f0, -f.f1, fun z => by
    rw [locMap_neg, locMap_neg]
    have h0 := glue_map_sub F.glue 0 (locMap f.f0 z)
    rw [zero_sub, glue_map_zero, zero_sub] at h0
    rw [h0, f.comm]⟩
  sub f g := ⟨f.f0 - g.f0, f.f1 - g.f1, fun z => by
    rw [locMap_sub, locMap_sub, glue_map_sub, f.comm, g.comm]⟩
  nsmul n f := ⟨n • f.f0, n • f.f1, fun z => by
    have hn : ∀ {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        (h : M →ₗ[R] N), n • h = (n : R) • h := by
      intro M N _ _ _ _ h; ext x; exact (Nat.cast_smul_eq_nsmul R n (h x)).symm
    rw [hn, hn, locMap_rsmul, locMap_rsmul, F.glue.map_smul, map_natCast, map_natCast, f.comm]⟩
  zsmul n f := ⟨n • f.f0, n • f.f1, fun z => by
    have hn : ∀ {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        (h : M →ₗ[R] N), n • h = (n : R) • h := by
      intro M N _ _ _ _ h; ext x; exact (Int.cast_smul_eq_zsmul R n (h x)).symm
    rw [hn, hn, locMap_rsmul, locMap_rsmul, F.glue.map_smul, map_intCast, map_intCast, f.comm]⟩
  add_assoc _ _ _ := cohHom_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := cohHom_ext (zero_add _) (zero_add _)
  add_zero _ := cohHom_ext (add_zero _) (add_zero _)
  add_comm _ _ := cohHom_ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := cohHom_ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := cohHom_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := cohHom_ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ _ _ := cohHom_ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := cohHom_ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' _ _ := cohHom_ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := cohHom_ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)

private noncomputable instance : Preadditive CohP1 where
  add_comp _ _ _ _ _ _ := cohHom_ext (LinearMap.comp_add _ _ _) (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := cohHom_ext (LinearMap.add_comp _ _ _) (LinearMap.add_comp _ _ _)

private noncomputable instance (E F : CohP1) : Module ℂ (E ⟶ F) where
  smul c f := ⟨(algebraMap ℂ R c) • f.f0, (algebraMap ℂ R c) • f.f1, fun z => by
    have hc : algebraMap R L (algebraMap ℂ R c) = algebraMap ℂ L c := rfl
    rw [locMap_rsmul, locMap_rsmul, hc, glue_map_csmul, f.comm]⟩
  one_smul f := cohHom_ext (by change (algebraMap ℂ R 1) • f.f0 = _; rw [map_one, one_smul])
    (by change (algebraMap ℂ R 1) • f.f1 = _; rw [map_one, one_smul])
  mul_smul a b f := cohHom_ext
    (by change (algebraMap ℂ R (a * b)) • f.f0 = _; rw [map_mul, mul_smul]; rfl)
    (by change (algebraMap ℂ R (a * b)) • f.f1 = _; rw [map_mul, mul_smul]; rfl)
  smul_zero a := cohHom_ext (smul_zero (algebraMap ℂ R a)) (smul_zero (algebraMap ℂ R a))
  smul_add a f g := cohHom_ext (smul_add (algebraMap ℂ R a) f.f0 g.f0)
    (smul_add (algebraMap ℂ R a) f.f1 g.f1)
  add_smul a b f := cohHom_ext
    (by change (algebraMap ℂ R (a + b)) • f.f0 = _; rw [map_add, add_smul]; rfl)
    (by change (algebraMap ℂ R (a + b)) • f.f1 = _; rw [map_add, add_smul]; rfl)
  zero_smul f := cohHom_ext
    (by change (algebraMap ℂ R 0) • f.f0 = _; rw [map_zero, zero_smul]; rfl)
    (by change (algebraMap ℂ R 0) • f.f1 = _; rw [map_zero, zero_smul]; rfl)

private noncomputable instance : Linear ℂ CohP1 where
  smul_comp _ _ _ _ _ _ := cohHom_ext (LinearMap.comp_smul _ _ _) (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := cohHom_ext (LinearMap.smul_comp _ _ _) (LinearMap.smul_comp _ _ _)

private noncomputable def cohIsoOfLinearEquiv {E F : CohP1}
    (e0 : E.M0 ≃ₗ[R] F.M0) (e1 : E.M1 ≃ₗ[R] F.M1)
    (hc : ∀ z : Loc E.M0,
      F.glue.toFun (locMap e0.toLinearMap z) = locMap e1.toLinearMap (E.glue.toFun z)) :
    E ≅ F where
  hom := ⟨e0.toLinearMap, e1.toLinearMap, hc⟩
  inv := ⟨e0.symm.toLinearMap, e1.symm.toLinearMap, fun w =>
    locMap_injective e1.injective (by
      rw [← hc, ← LinearMap.comp_apply, ← locMap_comp, ← LinearMap.comp_apply, ← locMap_comp]
      have h0 : e0.toLinearMap.comp e0.symm.toLinearMap = LinearMap.id := by ext x; simp
      have h1 : e1.toLinearMap.comp e1.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [h0, h1, locMap_id, locMap_id]; rfl)⟩
  hom_inv_id := cohHom_ext (LinearMap.ext e0.symm_apply_apply) (LinearMap.ext e1.symm_apply_apply)
  inv_hom_id := cohHom_ext (LinearMap.ext e0.apply_symm_apply) (LinearMap.ext e1.apply_symm_apply)

private structure SmallCoh : Type where
  n0 : ℕ
  n1 : ℕ
  K0 : Submodule R (Fin n0 → R)
  K1 : Submodule R (Fin n1 → R)
  glue : GlueEquiv ((Fin n0 → R) ⧸ K0) ((Fin n1 → R) ⧸ K1)

private noncomputable def smallToCoh (S : SmallCoh) : CohP1 where
  M0 := (Fin S.n0 → R) ⧸ S.K0
  M1 := (Fin S.n1 → R) ⧸ S.K1
  glue := S.glue

private lemma fg_quot_equiv (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (n : ℕ) (K : Submodule R (Fin n → R)), Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] M) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  exact ⟨n, LinearMap.ker f, ⟨f.quotKerEquivOfSurjective hf⟩⟩

private lemma smallToCoh_essSurj : (inducedFunctor smallToCoh).EssSurj where
  mem_essImage E := by
    obtain ⟨n0, K0, ⟨e0⟩⟩ := fg_quot_equiv E.M0
    obtain ⟨n1, K1, ⟨e1⟩⟩ := fg_quot_equiv E.M1
    have he0 : e0.symm.toLinearMap.comp e0.toLinearMap = LinearMap.id :=
      LinearMap.ext e0.symm_apply_apply
    have he0' : e0.toLinearMap.comp e0.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e0.apply_symm_apply
    have he1 : e1.symm.toLinearMap.comp e1.toLinearMap = LinearMap.id :=
      LinearMap.ext e1.symm_apply_apply
    have he1' : e1.toLinearMap.comp e1.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e1.apply_symm_apply
    let g : GlueEquiv ((Fin n0 → R) ⧸ K0) ((Fin n1 → R) ⧸ K1) :=
      { toFun := fun z => locMap e1.symm.toLinearMap (E.glue.toFun (locMap e0.toLinearMap z))
        invFun := fun w => locMap e0.symm.toLinearMap (E.glue.invFun (locMap e1.toLinearMap w))
        left_inv := fun z => by
          dsimp only
          rw [← LinearMap.comp_apply, ← locMap_comp, he1', locMap_id, LinearMap.id_apply,
            E.glue.left_inv, ← LinearMap.comp_apply, ← locMap_comp, he0, locMap_id,
            LinearMap.id_apply]
        right_inv := fun w => by
          dsimp only
          rw [← LinearMap.comp_apply, ← locMap_comp, he0', locMap_id, LinearMap.id_apply,
            E.glue.right_inv, ← LinearMap.comp_apply, ← locMap_comp, he1, locMap_id,
            LinearMap.id_apply]
        map_add := fun x y => by simp only [map_add, E.glue.map_add]
        map_smul := fun a x => by simp only [map_smul, E.glue.map_smul] }
    refine ⟨⟨n0, n1, K0, K1, g⟩, ⟨cohIsoOfLinearEquiv e0 e1 fun z => ?_⟩⟩
    change E.glue.toFun (locMap e0.toLinearMap z) =
      locMap e1.toLinearMap (locMap e1.symm.toLinearMap (E.glue.toFun (locMap e0.toLinearMap z)))
    rw [← LinearMap.comp_apply, ← locMap_comp, he1', locMap_id, LinearMap.id_apply]

private noncomputable instance : EssentiallySmall.{0} CohP1 := by
  have : (inducedFunctor smallToCoh).EssSurj := smallToCoh_essSurj
  have : (inducedFunctor smallToCoh).IsEquivalence := ⟨inferInstance, inferInstance, this⟩
  exact ⟨InducedCategory CohP1 smallToCoh, inferInstance,
    ⟨(inducedFunctor smallToCoh).asEquivalence.symm⟩⟩

private noncomputable def subGlue {E : CohP1} (S0 : Submodule R E.M0) (S1 : Submodule R E.M1)
    (h01 : ∀ z : Loc S0, E.glue.toFun (locMap S0.subtype z) ∈ LinearMap.range (locMap S1.subtype))
    (h10 : ∀ w : Loc S1, E.glue.invFun (locMap S1.subtype w) ∈ LinearMap.range (locMap S0.subtype)) :
    GlueEquiv S0 S1 := by
  have hinj0 : Function.Injective (locMap S0.subtype) := locMap_injective S0.injective_subtype
  have hinj1 : Function.Injective (locMap S1.subtype) := locMap_injective S1.injective_subtype
  refine
    { toFun := fun z => Classical.choose (h01 z)
      invFun := fun w => Classical.choose (h10 w)
      left_inv := fun z => hinj0 (by
        rw [Classical.choose_spec (h10 _), Classical.choose_spec (h01 z), E.glue.left_inv])
      right_inv := fun w => hinj1 (by
        rw [Classical.choose_spec (h01 _), Classical.choose_spec (h10 w), E.glue.right_inv])
      map_add := fun x y => hinj1
        ((Classical.choose_spec (h01 (x + y))).trans
          ((congr_arg E.glue.toFun (map_add _ x y)).trans
            ((E.glue.map_add _ _).trans
              ((congr_arg₂ (· + ·) (Classical.choose_spec (h01 x)).symm
                (Classical.choose_spec (h01 y)).symm).trans (map_add _ _ _).symm))))
      map_smul := fun a x => hinj1
        ((Classical.choose_spec (h01 (a • x))).trans
          ((congr_arg E.glue.toFun (map_smul _ a x)).trans
            ((E.glue.map_smul a _).trans
              ((congr_arg (invL a • ·) (Classical.choose_spec (h01 x)).symm).trans
                (map_smul _ _ _).symm)))) }

private lemma subGlue_spec {E : CohP1} (S0 : Submodule R E.M0) (S1 : Submodule R E.M1)
    (h01 : ∀ z : Loc S0, E.glue.toFun (locMap S0.subtype z) ∈ LinearMap.range (locMap S1.subtype))
    (h10 : ∀ w : Loc S1, E.glue.invFun (locMap S1.subtype w) ∈ LinearMap.range (locMap S0.subtype))
    (z : Loc S0) :
    locMap S1.subtype ((subGlue S0 S1 h01 h10).toFun z) = E.glue.toFun (locMap S0.subtype z) :=
  Classical.choose_spec (h01 z)

private noncomputable def quotGlue {E : CohP1} (S0 : Submodule R E.M0) (S1 : Submodule R E.M1)
    (h01 : ∀ z : Loc E.M0, locMap S0.mkQ z = 0 → locMap S1.mkQ (E.glue.toFun z) = 0)
    (h10 : ∀ w : Loc E.M1, locMap S1.mkQ w = 0 → locMap S0.mkQ (E.glue.invFun w) = 0) :
    GlueEquiv (E.M0 ⧸ S0) (E.M1 ⧸ S1) := by
  have hsurj0 : Function.Surjective (locMap S0.mkQ) := locMap_surjective S0.mkQ_surjective
  have hsurj1 : Function.Surjective (locMap S1.mkQ) := locMap_surjective S1.mkQ_surjective
  refine
    { toFun := fun q => locMap S1.mkQ (E.glue.toFun (Classical.choose (hsurj0 q)))
      invFun := fun r => locMap S0.mkQ (E.glue.invFun (Classical.choose (hsurj1 r)))
      left_inv := fun q => by
        set z := Classical.choose (hsurj0 q)
        have hz : locMap S0.mkQ z = q := Classical.choose_spec (hsurj0 q)
        set w := Classical.choose (hsurj1 (locMap S1.mkQ (E.glue.toFun z)))
        have hw : locMap S1.mkQ (w - E.glue.toFun z) = 0 := by
          rw [map_sub, sub_eq_zero]; exact Classical.choose_spec (hsurj1 _)
        have hdiff := h10 _ hw
        have hsub : E.glue.invFun (w - E.glue.toFun z) =
            E.glue.invFun w - E.glue.invFun (E.glue.toFun z) :=
          glue_map_sub (glueSymm E.glue) w (E.glue.toFun z)
        rw [hsub, E.glue.left_inv, map_sub, sub_eq_zero] at hdiff
        exact hdiff.trans hz
      right_inv := fun r => by
        set w := Classical.choose (hsurj1 r)
        have hw : locMap S1.mkQ w = r := Classical.choose_spec (hsurj1 r)
        set z := Classical.choose (hsurj0 (locMap S0.mkQ (E.glue.invFun w)))
        have hz : locMap S0.mkQ (z - E.glue.invFun w) = 0 := by
          rw [map_sub, sub_eq_zero]; exact Classical.choose_spec (hsurj0 _)
        have hdiff := h01 _ hz
        rw [glue_map_sub, E.glue.right_inv, map_sub, sub_eq_zero] at hdiff
        exact hdiff.trans hw
      map_add := fun q1 q2 => by
        have hz : locMap S0.mkQ (Classical.choose (hsurj0 (q1 + q2)) -
            (Classical.choose (hsurj0 q1) + Classical.choose (hsurj0 q2))) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (hsurj0 (q1 + q2)),
            Classical.choose_spec (hsurj0 q1), Classical.choose_spec (hsurj0 q2), sub_self]
        have hd := h01 _ hz
        rw [glue_map_sub, E.glue.map_add, map_sub, map_add, sub_eq_zero] at hd
        exact hd
      map_smul := fun a q => by
        have hz : locMap S0.mkQ (Classical.choose (hsurj0 (a • q)) -
            a • Classical.choose (hsurj0 q)) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec (hsurj0 (a • q)),
            Classical.choose_spec (hsurj0 q), sub_self]
        have hd := h01 _ hz
        rw [glue_map_sub, E.glue.map_smul, map_sub, map_smul, sub_eq_zero] at hd
        exact hd }

private lemma quotGlue_spec {E : CohP1} (S0 : Submodule R E.M0) (S1 : Submodule R E.M1)
    (h01 : ∀ z : Loc E.M0, locMap S0.mkQ z = 0 → locMap S1.mkQ (E.glue.toFun z) = 0)
    (h10 : ∀ w : Loc E.M1, locMap S1.mkQ w = 0 → locMap S0.mkQ (E.glue.invFun w) = 0)
    (z : Loc E.M0) :
    (quotGlue S0 S1 h01 h10).toFun (locMap S0.mkQ z) = locMap S1.mkQ (E.glue.toFun z) := by
  have hsurj0 : Function.Surjective (locMap S0.mkQ) := locMap_surjective S0.mkQ_surjective
  have hz : locMap S0.mkQ (Classical.choose (hsurj0 (locMap S0.mkQ z)) - z) = 0 := by
    rw [map_sub, Classical.choose_spec (hsurj0 _), sub_self]
  have hd := h01 _ hz
  rw [glue_map_sub, map_sub, sub_eq_zero] at hd
  exact hd

private lemma ker_h01 {E F : CohP1} (f : E ⟶ F) (z : Loc (LinearMap.ker f.f0)) :
    E.glue.toFun (locMap (LinearMap.ker f.f0).subtype z) ∈
      LinearMap.range (locMap (LinearMap.ker f.f1).subtype) :=
  (locMap_exact (LinearMap.exact_subtype_ker_map f.f0) |> fun hex0 =>
    (locMap_exact (LinearMap.exact_subtype_ker_map f.f1) _).mp (by
      rw [← f.comm, hex0.apply_apply_eq_zero, glue_map_zero]))

private lemma ker_h10 {E F : CohP1} (f : E ⟶ F) (w : Loc (LinearMap.ker f.f1)) :
    E.glue.invFun (locMap (LinearMap.ker f.f1).subtype w) ∈
      LinearMap.range (locMap (LinearMap.ker f.f0).subtype) :=
  (locMap_exact (LinearMap.exact_subtype_ker_map f.f0) _).mp
    (F.glue.left_inv.injective (by
      rw [f.comm, E.glue.right_inv,
        (locMap_exact (LinearMap.exact_subtype_ker_map f.f1)).apply_apply_eq_zero,
        glue_map_zero]))

private noncomputable def kerObj {E F : CohP1} (f : E ⟶ F) : CohP1 where
  M0 := LinearMap.ker f.f0
  M1 := LinearMap.ker f.f1
  glue := subGlue (LinearMap.ker f.f0) (LinearMap.ker f.f1) (ker_h01 f) (ker_h10 f)

private noncomputable def kerIota {E F : CohP1} (f : E ⟶ F) : kerObj f ⟶ E where
  f0 := (LinearMap.ker f.f0).subtype
  f1 := (LinearMap.ker f.f1).subtype
  comm z := (subGlue_spec _ _ (ker_h01 f) (ker_h10 f) z).symm

private lemma coker_h01 {E F : CohP1} (f : E ⟶ F) (z : Loc F.M0)
    (hz : locMap (LinearMap.range f.f0).mkQ z = 0) :
    locMap (LinearMap.range f.f1).mkQ (F.glue.toFun z) = 0 := by
  obtain ⟨u, rfl⟩ := (locMap_exact (LinearMap.exact_map_mkQ_range f.f0) _).mp hz
  rw [f.comm]
  exact (locMap_exact (LinearMap.exact_map_mkQ_range f.f1)).apply_apply_eq_zero _

private lemma coker_h10 {E F : CohP1} (f : E ⟶ F) (w : Loc F.M1)
    (hw : locMap (LinearMap.range f.f1).mkQ w = 0) :
    locMap (LinearMap.range f.f0).mkQ (F.glue.invFun w) = 0 := by
  obtain ⟨v, rfl⟩ := (locMap_exact (LinearMap.exact_map_mkQ_range f.f1) _).mp hw
  have hv : E.glue.toFun (E.glue.invFun v) = v := E.glue.right_inv v
  rw [← hv, ← f.comm, F.glue.left_inv]
  exact (locMap_exact (LinearMap.exact_map_mkQ_range f.f0)).apply_apply_eq_zero _

private noncomputable def cokerObj {E F : CohP1} (f : E ⟶ F) : CohP1 where
  M0 := F.M0 ⧸ LinearMap.range f.f0
  M1 := F.M1 ⧸ LinearMap.range f.f1
  glue := quotGlue (LinearMap.range f.f0) (LinearMap.range f.f1) (coker_h01 f) (coker_h10 f)

private noncomputable def cokerPi {E F : CohP1} (f : E ⟶ F) : F ⟶ cokerObj f where
  f0 := (LinearMap.range f.f0).mkQ
  f1 := (LinearMap.range f.f1).mkQ
  comm z := quotGlue_spec _ _ (coker_h01 f) (coker_h10 f) z

private noncomputable def kerFork {E F : CohP1} (f : E ⟶ F) : KernelFork f :=
  KernelFork.ofι (kerIota f) (cohHom_ext (by ext x; exact x.2) (by ext x; exact x.2))

private noncomputable def isLimitKerFork {E F : CohP1} (f : E ⟶ F) : IsLimit (kerFork f) :=
  KernelFork.IsLimit.ofι (kerIota f) (kerFork f).condition
    (fun {W} g hg =>
      { f0 := LinearMap.codRestrict (LinearMap.ker f.f0) g.f0 fun x =>
          LinearMap.congr_fun (congr_arg CohHom.f0 hg) x
        f1 := LinearMap.codRestrict (LinearMap.ker f.f1) g.f1 fun x =>
          LinearMap.congr_fun (congr_arg CohHom.f1 hg) x
        comm := fun z => locMap_injective (LinearMap.ker f.f1).injective_subtype (by
          change locMap (LinearMap.ker f.f1).subtype
              ((kerObj f).glue.toFun (locMap (LinearMap.codRestrict _ g.f0 _) z)) = _
          have hsg := subGlue_spec _ _ (ker_h01 f) (ker_h10 f)
            (locMap (LinearMap.codRestrict (LinearMap.ker f.f0) g.f0 fun x =>
              LinearMap.congr_fun (congr_arg CohHom.f0 hg) x) z)
          have h0 : locMap (LinearMap.ker f.f0).subtype
              (locMap (LinearMap.codRestrict (LinearMap.ker f.f0) g.f0 fun x =>
                LinearMap.congr_fun (congr_arg CohHom.f0 hg) x) z) = locMap g.f0 z := by
            rw [← LinearMap.comp_apply, ← locMap_comp]; rfl
          have h1 : locMap (LinearMap.ker f.f1).subtype
              (locMap (LinearMap.codRestrict (LinearMap.ker f.f1) g.f1 fun x =>
                LinearMap.congr_fun (congr_arg CohHom.f1 hg) x) (W.glue.toFun z)) =
              locMap g.f1 (W.glue.toFun z) := by
            rw [← LinearMap.comp_apply, ← locMap_comp]; rfl
          exact hsg.trans ((congr_arg E.glue.toFun h0).trans ((g.comm z).trans h1.symm))
) })
    (fun _ _ => cohHom_ext rfl rfl)
    (fun _ _ _ hm => cohHom_ext
      (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (congr_arg CohHom.f0 hm) x))
      (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (congr_arg CohHom.f1 hm) x)))

private noncomputable def cokerCofork {E F : CohP1} (f : E ⟶ F) : CokernelCofork f :=
  CokernelCofork.ofπ (cokerPi f) (cohHom_ext
    (by ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self f.f0 x))
    (by ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self f.f1 x)))

private noncomputable def isColimitCokerCofork {E F : CohP1} (f : E ⟶ F) :
    IsColimit (cokerCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokerPi f) (cokerCofork f).condition
    (fun {W} g hg =>
      { f0 := (LinearMap.range f.f0).liftQ g.f0 (LinearMap.range_le_ker_iff.mpr
          (congr_arg CohHom.f0 hg))
        f1 := (LinearMap.range f.f1).liftQ g.f1 (LinearMap.range_le_ker_iff.mpr
          (congr_arg CohHom.f1 hg))
        comm := fun q => by
          obtain ⟨z, rfl⟩ := locMap_surjective (LinearMap.range f.f0).mkQ_surjective q
          have h0 : locMap ((LinearMap.range f.f0).liftQ g.f0
              (LinearMap.range_le_ker_iff.mpr (congr_arg CohHom.f0 hg)))
              (locMap (LinearMap.range f.f0).mkQ z) = locMap g.f0 z := by
            rw [← LinearMap.comp_apply, ← locMap_comp]; rfl
          have h1 : locMap ((LinearMap.range f.f1).liftQ g.f1
              (LinearMap.range_le_ker_iff.mpr (congr_arg CohHom.f1 hg)))
              (locMap (LinearMap.range f.f1).mkQ (F.glue.toFun z)) =
              locMap g.f1 (F.glue.toFun z) := by
            rw [← LinearMap.comp_apply, ← locMap_comp]; rfl
          have hq : (cokerObj f).glue.toFun (locMap (LinearMap.range f.f0).mkQ z) =
              locMap (LinearMap.range f.f1).mkQ (F.glue.toFun z) :=
            quotGlue_spec _ _ (coker_h01 f) (coker_h10 f) z
          exact (congr_arg W.glue.toFun h0).trans
            ((g.comm z).trans (h1.symm.trans (congr_arg (locMap ((LinearMap.range f.f1).liftQ g.f1 (LinearMap.range_le_ker_iff.mpr (congr_arg CohHom.f1 hg)))) hq.symm))) })
    (fun _ _ => cohHom_ext (by ext x; rfl) (by ext x; rfl))
    (fun _ _ m hm => cohHom_ext
      (Submodule.linearMap_qext _ (congr_arg CohHom.f0 hm))
      (Submodule.linearMap_qext _ (congr_arg CohHom.f1 hm)))

private noncomputable instance : HasKernels CohP1 :=
  ⟨fun f => HasLimit.mk ⟨kerFork f, isLimitKerFork f⟩⟩

private noncomputable instance : HasCokernels CohP1 :=
  ⟨fun f => HasColimit.mk ⟨cokerCofork f, isColimitCokerCofork f⟩⟩

private lemma mono_iff_injective {E F : CohP1} (f : E ⟶ F) :
    Mono f ↔ Function.Injective f.f0 ∧ Function.Injective f.f1 := by
  constructor
  · intro _
    have hzero : kerIota f = 0 :=
      (cancel_mono f).mp (by rw [Limits.zero_comp]; exact (kerFork f).condition)
    refine ⟨(LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun x hx =>
        LinearMap.congr_fun (congr_arg CohHom.f0 hzero) ⟨x, hx⟩),
      (LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun x hx =>
        LinearMap.congr_fun (congr_arg CohHom.f1 hzero) ⟨x, hx⟩)⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun g1 g2 hg => cohHom_ext
      (LinearMap.ext fun x => h0 (LinearMap.congr_fun (congr_arg CohHom.f0 hg) x))
      (LinearMap.ext fun x => h1 (LinearMap.congr_fun (congr_arg CohHom.f1 hg) x))⟩

private lemma epi_iff_surjective {E F : CohP1} (f : E ⟶ F) :
    Epi f ↔ Function.Surjective f.f0 ∧ Function.Surjective f.f1 := by
  constructor
  · intro _
    have hzero : cokerPi f = 0 :=
      (cancel_epi f).mp (by rw [Limits.comp_zero]; exact (cokerCofork f).condition)
    refine ⟨fun y => Submodule.Quotient.mk_eq_zero _ |>.mp
        (LinearMap.congr_fun (congr_arg CohHom.f0 hzero) y),
      fun y => Submodule.Quotient.mk_eq_zero _ |>.mp
        (LinearMap.congr_fun (congr_arg CohHom.f1 hzero) y)⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun g1 g2 hg => cohHom_ext
      (LinearMap.ext fun y => by
        obtain ⟨x, rfl⟩ := h0 y
        exact LinearMap.congr_fun (congr_arg CohHom.f0 hg) x)
      (LinearMap.ext fun y => by
        obtain ⟨x, rfl⟩ := h1 y
        exact LinearMap.congr_fun (congr_arg CohHom.f1 hg) x)⟩

private noncomputable def zeroObj : CohP1 where
  M0 := PUnit
  M1 := PUnit
  glue :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun z => by
        obtain ⟨k, m, rfl⟩ := loc_exists_xInvL_pow z
        rw [show m = 0 from rfl, tmul_zero]
      right_inv := fun w => by
        obtain ⟨k, m, rfl⟩ := loc_exists_xInvL_pow w
        rw [show m = 0 from rfl, tmul_zero]
      map_add := fun _ _ => by simp
      map_smul := fun _ _ => by simp }

private noncomputable instance : HasZeroObject CohP1 :=
  ⟨⟨zeroObj,
    fun _ => ⟨⟨0⟩, fun f => cohHom_ext
      (LinearMap.ext fun x => by change f.f0 x = 0; rw [show x = 0 from rfl, map_zero])
      (LinearMap.ext fun x => by change f.f1 x = 0; rw [show x = 0 from rfl, map_zero])⟩,
    fun _ => ⟨⟨0⟩, fun _ => cohHom_ext
      (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)⟩⟩⟩

private noncomputable def biprodObj (E F : CohP1) : CohP1 := by
  let e0 : Loc (E.M0 × F.M0) ≃ₗ[L] Loc E.M0 × Loc F.M0 :=
    { toFun := fun z => (locMap (LinearMap.fst R E.M0 F.M0) z,
        locMap (LinearMap.snd R E.M0 F.M0) z)
      map_add' := fun x y => by simp
      map_smul' := fun a x => by simp
      invFun := fun p => locMap (LinearMap.inl R E.M0 F.M0) p.1 +
        locMap (LinearMap.inr R E.M0 F.M0) p.2
      left_inv := fun z => by
        dsimp only
        rw [← LinearMap.comp_apply, ← locMap_comp, ← LinearMap.comp_apply, ← locMap_comp,
          ← locMap_add]
        have hid : (LinearMap.inl R E.M0 F.M0).comp (LinearMap.fst R E.M0 F.M0) +
            (LinearMap.inr R E.M0 F.M0).comp (LinearMap.snd R E.M0 F.M0) = LinearMap.id := by
          ext x <;> simp
        rw [hid, locMap_id]; rfl
      right_inv := fun p => by
        ext1
        · simp only [map_add, ← LinearMap.comp_apply, ← locMap_comp]
          have h1 : (LinearMap.fst R E.M0 F.M0).comp (LinearMap.inl R E.M0 F.M0) =
              LinearMap.id := by ext x; rfl
          have h2 : (LinearMap.fst R E.M0 F.M0).comp (LinearMap.inr R E.M0 F.M0) = 0 := by
            ext x; rfl
          rw [h1, h2, locMap_id]; simp [locMap]
        · simp only [map_add, ← LinearMap.comp_apply, ← locMap_comp]
          have h1 : (LinearMap.snd R E.M0 F.M0).comp (LinearMap.inl R E.M0 F.M0) = 0 := by
            ext x; rfl
          have h2 : (LinearMap.snd R E.M0 F.M0).comp (LinearMap.inr R E.M0 F.M0) =
              LinearMap.id := by ext x; rfl
          rw [h1, h2, locMap_id]; simp [locMap] }
  let e1 : Loc (E.M1 × F.M1) ≃ₗ[L] Loc E.M1 × Loc F.M1 :=
    { toFun := fun z => (locMap (LinearMap.fst R E.M1 F.M1) z,
        locMap (LinearMap.snd R E.M1 F.M1) z)
      map_add' := fun x y => by simp
      map_smul' := fun a x => by simp
      invFun := fun p => locMap (LinearMap.inl R E.M1 F.M1) p.1 +
        locMap (LinearMap.inr R E.M1 F.M1) p.2
      left_inv := fun z => by
        dsimp only
        rw [← LinearMap.comp_apply, ← locMap_comp, ← LinearMap.comp_apply, ← locMap_comp,
          ← locMap_add]
        have hid : (LinearMap.inl R E.M1 F.M1).comp (LinearMap.fst R E.M1 F.M1) +
            (LinearMap.inr R E.M1 F.M1).comp (LinearMap.snd R E.M1 F.M1) = LinearMap.id := by
          ext x <;> simp
        rw [hid, locMap_id]; rfl
      right_inv := fun p => by
        ext1
        · simp only [map_add, ← LinearMap.comp_apply, ← locMap_comp]
          have h1 : (LinearMap.fst R E.M1 F.M1).comp (LinearMap.inl R E.M1 F.M1) =
              LinearMap.id := by ext x; rfl
          have h2 : (LinearMap.fst R E.M1 F.M1).comp (LinearMap.inr R E.M1 F.M1) = 0 := by
            ext x; rfl
          rw [h1, h2, locMap_id]; simp [locMap]
        · simp only [map_add, ← LinearMap.comp_apply, ← locMap_comp]
          have h1 : (LinearMap.snd R E.M1 F.M1).comp (LinearMap.inl R E.M1 F.M1) = 0 := by
            ext x; rfl
          have h2 : (LinearMap.snd R E.M1 F.M1).comp (LinearMap.inr R E.M1 F.M1) =
              LinearMap.id := by ext x; rfl
          rw [h1, h2, locMap_id]; simp [locMap] }
  exact
    { M0 := E.M0 × F.M0
      M1 := E.M1 × F.M1
      glue :=
        { toFun := fun z => e1.symm (E.glue.toFun (e0 z).1, F.glue.toFun (e0 z).2)
          invFun := fun w => e0.symm (E.glue.invFun (e1 w).1, F.glue.invFun (e1 w).2)
          left_inv := fun z => by
            dsimp only
            rw [e1.apply_symm_apply, E.glue.left_inv, F.glue.left_inv, Prod.mk.eta,
              e0.symm_apply_apply]
          right_inv := fun w => by
            dsimp only
            rw [e0.apply_symm_apply, E.glue.right_inv, F.glue.right_inv, Prod.mk.eta,
              e1.symm_apply_apply]
          map_add := fun x y => by
            rw [map_add, Prod.fst_add, Prod.snd_add, E.glue.map_add, F.glue.map_add,
              ← Prod.mk_add_mk, map_add]
          map_smul := fun a x => by
            rw [map_smul, Prod.smul_fst, Prod.smul_snd, E.glue.map_smul, F.glue.map_smul,
              ← Prod.smul_mk, map_smul] } }

private noncomputable def biprodData (E F : CohP1) : BinaryBiproductData E F := by
  let B := biprodObj E F
  have hf1 : ∀ z, locMap (LinearMap.fst R E.M1 F.M1) (B.glue.toFun z) =
      E.glue.toFun (locMap (LinearMap.fst R E.M0 F.M0) z) := by
    intro z
    change locMap (LinearMap.fst R E.M1 F.M1)
      (locMap (LinearMap.inl R E.M1 F.M1) (E.glue.toFun (locMap (LinearMap.fst R E.M0 F.M0) z)) +
       locMap (LinearMap.inr R E.M1 F.M1) (F.glue.toFun (locMap (LinearMap.snd R E.M0 F.M0) z))) = _
    simp only [map_add, ← LinearMap.comp_apply, ← locMap_comp]
    have h1 : (LinearMap.fst R E.M1 F.M1).comp (LinearMap.inl R E.M1 F.M1) = LinearMap.id := by
      ext x; rfl
    have h2 : (LinearMap.fst R E.M1 F.M1).comp (LinearMap.inr R E.M1 F.M1) = 0 := by ext x; rfl
    rw [h1, h2, locMap_id]; simp [locMap]
  have hf2 : ∀ z, locMap (LinearMap.snd R E.M1 F.M1) (B.glue.toFun z) =
      F.glue.toFun (locMap (LinearMap.snd R E.M0 F.M0) z) := by
    intro z
    change locMap (LinearMap.snd R E.M1 F.M1)
      (locMap (LinearMap.inl R E.M1 F.M1) (E.glue.toFun (locMap (LinearMap.fst R E.M0 F.M0) z)) +
       locMap (LinearMap.inr R E.M1 F.M1) (F.glue.toFun (locMap (LinearMap.snd R E.M0 F.M0) z))) = _
    simp only [map_add, ← LinearMap.comp_apply, ← locMap_comp]
    have h1 : (LinearMap.snd R E.M1 F.M1).comp (LinearMap.inl R E.M1 F.M1) = 0 := by ext x; rfl
    have h2 : (LinearMap.snd R E.M1 F.M1).comp (LinearMap.inr R E.M1 F.M1) = LinearMap.id := by
      ext x; rfl
    rw [h1, h2, locMap_id]; simp [locMap]
  let fstH : B ⟶ E := ⟨LinearMap.fst R E.M0 F.M0, LinearMap.fst R E.M1 F.M1, fun z => (hf1 z).symm⟩
  let sndH : B ⟶ F := ⟨LinearMap.snd R E.M0 F.M0, LinearMap.snd R E.M1 F.M1, fun z => (hf2 z).symm⟩
  let inlH : E ⟶ B := ⟨LinearMap.inl R E.M0 F.M0, LinearMap.inl R E.M1 F.M1, fun z => by
    change locMap (LinearMap.inl R E.M1 F.M1)
        (E.glue.toFun (locMap (LinearMap.fst R E.M0 F.M0) (locMap (LinearMap.inl R E.M0 F.M0) z))) +
      locMap (LinearMap.inr R E.M1 F.M1)
        (F.glue.toFun (locMap (LinearMap.snd R E.M0 F.M0) (locMap (LinearMap.inl R E.M0 F.M0) z))) =
      locMap (LinearMap.inl R E.M1 F.M1) (E.glue.toFun z)
    simp only [← LinearMap.comp_apply, ← locMap_comp]
    have h1 : (LinearMap.fst R E.M0 F.M0).comp (LinearMap.inl R E.M0 F.M0) = LinearMap.id := by
      ext x; rfl
    have h2 : (LinearMap.snd R E.M0 F.M0).comp (LinearMap.inl R E.M0 F.M0) = 0 := by ext x; rfl
    rw [h1, h2, locMap_id]; simp [locMap, glue_map_zero]⟩
  let inrH : F ⟶ B := ⟨LinearMap.inr R E.M0 F.M0, LinearMap.inr R E.M1 F.M1, fun z => by
    change locMap (LinearMap.inl R E.M1 F.M1)
        (E.glue.toFun (locMap (LinearMap.fst R E.M0 F.M0) (locMap (LinearMap.inr R E.M0 F.M0) z))) +
      locMap (LinearMap.inr R E.M1 F.M1)
        (F.glue.toFun (locMap (LinearMap.snd R E.M0 F.M0) (locMap (LinearMap.inr R E.M0 F.M0) z))) =
      locMap (LinearMap.inr R E.M1 F.M1) (F.glue.toFun z)
    simp only [← LinearMap.comp_apply, ← locMap_comp]
    have h1 : (LinearMap.fst R E.M0 F.M0).comp (LinearMap.inr R E.M0 F.M0) = 0 := by ext x; rfl
    have h2 : (LinearMap.snd R E.M0 F.M0).comp (LinearMap.inr R E.M0 F.M0) = LinearMap.id := by
      ext x; rfl
    rw [h1, h2, locMap_id]; simp [locMap, glue_map_zero]⟩
  let bc : BinaryBicone E F :=
    { pt := B
      fst := fstH
      snd := sndH
      inl := inlH
      inr := inrH
      inl_fst := cohHom_ext (by ext x; rfl) (by ext x; rfl)
      inl_snd := cohHom_ext (by ext x; rfl) (by ext x; rfl)
      inr_fst := cohHom_ext (by ext x; rfl) (by ext x; rfl)
      inr_snd := cohHom_ext (by ext x; rfl) (by ext x; rfl) }
  exact
    { bicone := bc
      isBilimit := isBinaryBilimitOfTotal bc
        (cohHom_ext (LinearMap.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2))
          (LinearMap.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2))) }

private noncomputable instance : HasBinaryBiproducts CohP1 :=
  ⟨fun E F => ⟨⟨biprodData E F⟩⟩⟩

private noncomputable instance : HasFiniteProducts CohP1 :=
  hasFiniteProducts_of_has_binary_and_terminal

private noncomputable def liftOfMonoExact {E F G W : CohP1} (f : E ⟶ F) (g : F ⟶ G)
    (hi0 : Function.Injective f.f0) (hi1 : Function.Injective f.f1)
    (k : W ⟶ F) (hk0 : ∀ x, k.f0 x ∈ LinearMap.range f.f0)
    (hk1 : ∀ x, k.f1 x ∈ LinearMap.range f.f1) : W ⟶ E := by
  let u0 : W.M0 →ₗ[R] E.M0 :=
    (LinearEquiv.ofInjective f.f0 hi0).symm.toLinearMap.comp
      (LinearMap.codRestrict (LinearMap.range f.f0) k.f0 hk0)
  let u1 : W.M1 →ₗ[R] E.M1 :=
    (LinearEquiv.ofInjective f.f1 hi1).symm.toLinearMap.comp
      (LinearMap.codRestrict (LinearMap.range f.f1) k.f1 hk1)
  have hs0 : f.f0.comp u0 = k.f0 := LinearMap.ext fun x =>
    congr_arg Subtype.val (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective f.f0 hi0) ⟨k.f0 x, hk0 x⟩)
  have hs1 : f.f1.comp u1 = k.f1 := LinearMap.ext fun x =>
    congr_arg Subtype.val (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective f.f1 hi1) ⟨k.f1 x, hk1 x⟩)
  let _ := g
  exact
    { f0 := u0
      f1 := u1
      comm := fun z => locMap_injective hi1 (by
        have a0 : locMap f.f0 (locMap u0 z) = locMap k.f0 z := by
          rw [← LinearMap.comp_apply, ← locMap_comp, hs0]
        have a1 : locMap f.f1 (locMap u1 (W.glue.toFun z)) = locMap k.f1 (W.glue.toFun z) := by
          rw [← LinearMap.comp_apply, ← locMap_comp, hs1]
        rw [← f.comm, a0, a1, k.comm]) }

private lemma liftOfMonoExact_comp {E F G W : CohP1} (f : E ⟶ F) (g : F ⟶ G)
    (hi0 : Function.Injective f.f0) (hi1 : Function.Injective f.f1)
    (k : W ⟶ F) (hk0 : ∀ x, k.f0 x ∈ LinearMap.range f.f0)
    (hk1 : ∀ x, k.f1 x ∈ LinearMap.range f.f1) :
    liftOfMonoExact f g hi0 hi1 k hk0 hk1 ≫ f = k :=
  cohHom_ext
    (LinearMap.ext fun x =>
      congr_arg Subtype.val (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective f.f0 hi0) ⟨k.f0 x, hk0 x⟩))
    (LinearMap.ext fun x =>
      congr_arg Subtype.val (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective f.f1 hi1) ⟨k.f1 x, hk1 x⟩))

private noncomputable instance : Abelian CohP1 where
  normalMonoOfMono {E F} f hf := by
    obtain ⟨h0, h1⟩ := (mono_iff_injective f).mp hf
    exact ⟨{
      Z := cokerObj f
      g := cokerPi f
      w := (cokerCofork f).condition
      isLimit := KernelFork.IsLimit.ofι _ _
        (fun k hk => liftOfMonoExact f (cokerPi f) h0 h1 k
          (fun x => (Submodule.Quotient.mk_eq_zero _).mp
            (LinearMap.congr_fun (congr_arg CohHom.f0 hk) x))
          (fun x => (Submodule.Quotient.mk_eq_zero _).mp
            (LinearMap.congr_fun (congr_arg CohHom.f1 hk) x)))
        (fun k hk => liftOfMonoExact_comp f (cokerPi f) h0 h1 k _ _)
        (fun k hk _ hm => (cancel_mono f).mp
          (hm.trans (liftOfMonoExact_comp f (cokerPi f) h0 h1 k _ _).symm)) }⟩
  normalEpiOfEpi {E F} f hf := by
    obtain ⟨h0, h1⟩ := (epi_iff_surjective f).mp hf
    have descFn : ∀ {Z : CohP1} (k : E ⟶ Z), kerIota f ≫ k = 0 →
        ∃ d : F ⟶ Z, f ≫ d = k := by
      intro Z k hk
      let d0 : F.M0 →ₗ[R] Z.M0 :=
        ((LinearMap.ker f.f0).liftQ k.f0 fun x hx =>
          LinearMap.congr_fun (congr_arg CohHom.f0 hk) ⟨x, hx⟩).comp
          (f.f0.quotKerEquivOfSurjective h0).symm.toLinearMap
      let d1 : F.M1 →ₗ[R] Z.M1 :=
        ((LinearMap.ker f.f1).liftQ k.f1 fun x hx =>
          LinearMap.congr_fun (congr_arg CohHom.f1 hk) ⟨x, hx⟩).comp
          (f.f1.quotKerEquivOfSurjective h1).symm.toLinearMap
      let e0 := f.f0.quotKerEquivOfSurjective h0
      let e1 := f.f1.quotKerEquivOfSurjective h1
      have hs0 : d0.comp f.f0 = k.f0 := LinearMap.ext fun x => by
        have hq : e0.symm (f.f0 x) = Submodule.Quotient.mk x :=
          e0.injective (e0.apply_symm_apply (f.f0 x))
        change ((LinearMap.ker f.f0).liftQ k.f0 fun u hu =>
          LinearMap.congr_fun (congr_arg CohHom.f0 hk) ⟨u, hu⟩) (e0.symm (f.f0 x)) = k.f0 x
        rw [hq]; rfl
      have hs1 : d1.comp f.f1 = k.f1 := LinearMap.ext fun x => by
        have hq : e1.symm (f.f1 x) = Submodule.Quotient.mk x :=
          e1.injective (e1.apply_symm_apply (f.f1 x))
        change ((LinearMap.ker f.f1).liftQ k.f1 fun u hu =>
          LinearMap.congr_fun (congr_arg CohHom.f1 hk) ⟨u, hu⟩) (e1.symm (f.f1 x)) = k.f1 x
        rw [hq]; rfl
      refine ⟨⟨d0, d1, fun w => ?_⟩, cohHom_ext hs0 hs1⟩
      obtain ⟨z, rfl⟩ := locMap_surjective h0 w
      have a0 : locMap d0 (locMap f.f0 z) = locMap k.f0 z := by
        rw [← LinearMap.comp_apply, ← locMap_comp, hs0]
      have a1 : locMap d1 (locMap f.f1 (E.glue.toFun z)) = locMap k.f1 (E.glue.toFun z) := by
        rw [← LinearMap.comp_apply, ← locMap_comp, hs1]
      rw [f.comm, a0, a1, k.comm]
    exact ⟨{
      W := kerObj f
      g := kerIota f
      w := (kerFork f).condition
      isColimit := CokernelCofork.IsColimit.ofπ _ _
        (fun k hk => Classical.choose (descFn k hk))
        (fun k hk => Classical.choose_spec (descFn k hk))
        (fun k hk _ hm => (cancel_epi f).mp
          (hm.trans (Classical.choose_spec (descFn k hk)).symm)) }⟩

private lemma shortExact_of_exact {E F G : CohP1} {f : E ⟶ F} {g : F ⟶ G}
    (w : f ≫ g = 0)
    (hi0 : Function.Injective f.f0) (hi1 : Function.Injective f.f1)
    (hs0 : Function.Surjective g.f0) (hs1 : Function.Surjective g.f1)
    (he0 : Function.Exact f.f0 g.f0) (he1 : Function.Exact f.f1 g.f1) :
    (ShortComplex.mk f g w).ShortExact := by
  have : Mono f := (mono_iff_injective f).mpr ⟨hi0, hi1⟩
  have : Epi g := (epi_iff_surjective g).mpr ⟨hs0, hs1⟩
  exact { exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun k hk => liftOfMonoExact f g hi0 hi1 k
      (fun x => (he0 (k.f0 x)).mp (LinearMap.congr_fun (congr_arg CohHom.f0 hk) x))
      (fun x => (he1 (k.f1 x)).mp (LinearMap.congr_fun (congr_arg CohHom.f1 hk) x)))
    (fun k hk => liftOfMonoExact_comp f g hi0 hi1 k _ _)
    (fun k hk _ hm => (cancel_mono f).mp
      (hm.trans (liftOfMonoExact_comp f g hi0 hi1 k _ _).symm))) }

private lemma exact_of_shortExact {E F G : CohP1} {f : E ⟶ F} {g : F ⟶ G}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact) :
    Function.Injective f.f0 ∧ Function.Surjective g.f0 ∧ Function.Exact f.f0 g.f0 := by
  have hmono := h.mono_f
  have hepi := h.epi_g
  refine ⟨((mono_iff_injective f).mp hmono).1, ((epi_iff_surjective g).mp hepi).1, ?_⟩
  intro y
  constructor
  · intro hy
    have hlim := h.fIsKernel
    have hcond : kerIota g ≫ g = 0 := (kerFork g).condition
    let lift : kerObj g ⟶ E := hlim.lift (KernelFork.ofι (kerIota g) hcond)
    have hfac : lift ≫ f = kerIota g :=
      hlim.fac (KernelFork.ofι (kerIota g) hcond) WalkingParallelPair.zero
    exact ⟨lift.f0 ⟨y, hy⟩, LinearMap.congr_fun (congr_arg CohHom.f0 hfac) ⟨y, hy⟩⟩
  · rintro ⟨x, rfl⟩
    exact LinearMap.congr_fun (congr_arg CohHom.f0 w) x

private lemma finDim_quot_poly {p : R} (hp : p ≠ 0) :
    FiniteDimensional ℂ (R ⧸ Ideal.span ({p} : Set R)) := by
  classical
  let s : Finset R := (Finset.range p.natDegree).image fun i => (X : R) ^ i
  have : Module.Finite ℂ (⊤ : Submodule ℂ (R ⧸ Ideal.span ({p} : Set R))) :=
    Module.Finite.iff_fg.mpr ⟨s.image (Ideal.Quotient.mk (Ideal.span ({p} : Set R))), by
  rw [eq_top_iff]
  intro q _
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q

  let p0 : R := C p.leadingCoeff⁻¹ * p
  have hmon : p0.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)]
  have hdeg0 : p0.natDegree = p.natDegree := by
    rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hp))]
  let rem : R := r %ₘ p0
  have heq : Ideal.Quotient.mk (Ideal.span ({p} : Set R)) r =
      Ideal.Quotient.mk (Ideal.span ({p} : Set R)) rem := by
    symm
    rw [Ideal.Quotient.eq]
    have hdiv : rem - r = -(p0 * (r /ₘ p0)) := by
      have := modByMonic_add_div r p0
      linear_combination this
    rw [hdiv, Ideal.mem_span_singleton]
    exact ⟨-(C p.leadingCoeff⁻¹ * (r /ₘ p0)), by simp only [p0]; ring⟩
  rw [heq]
  by_cases hrem : rem = 0
  · simp [hrem]
  · have hlt : rem.natDegree < p.natDegree := by
      rw [← hdeg0]
      exact natDegree_lt_natDegree hrem (degree_modByMonic_lt r hmon)
    rw [rem.as_sum_range' p.natDegree hlt, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [← C_mul_X_pow_eq_monomial]
    have hsm : Ideal.Quotient.mk (Ideal.span ({p} : Set R)) (C (rem.coeff i) * (X : R) ^ i) =
        rem.coeff i • Ideal.Quotient.mk (Ideal.span ({p} : Set R)) ((X : R) ^ i) := by
      rw [map_mul]; exact (Algebra.smul_def (rem.coeff i) (Ideal.Quotient.mk (Ideal.span ({p} : Set R)) ((X : R) ^ i))).symm
    rw [hsm]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(X : R) ^ i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, rfl⟩)⟩
  exact Module.Finite.equiv Submodule.topEquiv

private lemma finDim_torsion (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module ℂ M] [IsScalarTower ℂ R M] :
    FiniteDimensional ℂ (Submodule.torsion R M) := by
  have hfg : (Submodule.torsion R M).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs⟩ := hfg
  have hann : ∀ x : s, ∃ p : R, p ≠ 0 ∧ p • (x.1 : M) = 0 := by
    intro x
    obtain ⟨a, ha⟩ := hs.le (Submodule.subset_span x.2)
    exact ⟨a.1, nonZeroDivisors.ne_zero a.2, ha⟩
  choose p hp0 hpx using hann
  let P : R := ∏ x : s, p x
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hp0 x
  have hPann : ∀ m ∈ Submodule.torsion R M, P • m = 0 := by
    intro m hm
    rw [← hs] at hm
    refine Submodule.span_induction (fun u hu => ?_) (smul_zero P)
      (fun _ _ _ _ h1 h2 => by rw [smul_add, h1, h2, add_zero])
      (fun a u _ hu => by rw [smul_comm, hu, smul_zero]) hm
    have hu' : u ∈ s := Finset.mem_coe.mp hu
    let us : s := ⟨u, hu'⟩
    have hdvd : p us ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ us)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, mul_comm, mul_smul, hpx us, smul_zero]
  have : FiniteDimensional ℂ (R ⧸ Ideal.span ({P} : Set R)) := finDim_quot_poly hP0
  let φ : (s → (R ⧸ Ideal.span ({P} : Set R))) →ₗ[ℂ] Submodule.torsion R M :=
    { toFun := fun f => ∑ x : s,
        Submodule.liftQ (Ideal.span ({P} : Set R))
          ({ toFun := fun r : R => (⟨r • x.1, (Submodule.torsion R M).smul_mem r
               (hs.le (Submodule.subset_span x.2))⟩ : Submodule.torsion R M)
             map_add' := fun r1 r2 => Subtype.ext (add_smul r1 r2 x.1)
             map_smul' := fun r1 r2 => Subtype.ext (mul_smul r1 r2 x.1) } :
            R →ₗ[R] Submodule.torsion R M)
          (fun r hr => by
            obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hr
            rw [hq]
            ext
            change (P * q) • x.1 = 0
            rw [mul_comm, mul_smul, hPann x.1 (hs.le (Submodule.subset_span x.2)), smul_zero])
          (f x)
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f x)
        rw [← hr]
        ext
        change (c • r) • x.1 = c • (r • x.1)
        rw [IsScalarTower.smul_assoc] }
  have hsurj : Function.Surjective φ := by
    rintro ⟨m, hm⟩
    have hm' := hm
    rw [← hs, Submodule.mem_span_finset] at hm'
    obtain ⟨c, _, hcm⟩ := hm'
    refine ⟨fun x => Ideal.Quotient.mk _ (c x.1), ?_⟩
    apply Subtype.ext
    have hsum : (φ (fun x => Ideal.Quotient.mk _ (c x.1))).1 = ∑ x : s, c x.1 • x.1 := by
      rw [show φ (fun x => Ideal.Quotient.mk _ (c x.1)) =
        ∑ x : s, (⟨c x.1 • x.1, (Submodule.torsion R M).smul_mem (c x.1)
          (hs.le (Submodule.subset_span x.2))⟩ : Submodule.torsion R M) from rfl,
        AddSubmonoidClass.coe_finsetSum]
    rw [hsum, Finset.sum_coe_sort s (fun u => c u • u), hcm]
  exact Module.Finite.of_surjective φ hsurj

private lemma torsionFree_quot_torsion (M : Type) [AddCommGroup M] [Module R M] :
    Module.IsTorsionFree R (M ⧸ Submodule.torsion R M) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun r m hrm => ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrm
    obtain ⟨a, ha⟩ := hrm
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨a.1 * r, mul_mem a.2 (mem_nonZeroDivisors_of_ne_zero hr)⟩, ?_⟩
    rw [Submonoid.smul_def, mul_smul]
    exact ha

private lemma poly_deg_bound_of_loc {P : R} {N D : ℕ} {ι : Type} (s : Finset ι)
    (Q q : ι → R) (k : ι → ℕ) (hq : ∀ j ∈ s, (q j).natDegree ≤ D)
    (heq : algebraMap R L P =
      xL ^ N * ∑ j ∈ s, invL (algebraMap R L (Q j)) * (algebraMap R L (q j) * xInvL ^ k j)) :
    P.natDegree ≤ N + D := by
  by_cases hP : P = 0
  · simp [hP]
  · let M : ℕ := s.sup fun j => (Q j).natDegree + k j
    have hmul : algebraMap R L (X ^ M * P) =
        algebraMap R L (X ^ N * ∑ j ∈ s,
          X ^ (M - ((Q j).natDegree + k j)) * revPoly (Q j) * q j) := by
      rw [map_mul, map_pow, heq]
      change xL ^ M * (xL ^ N * ∑ j ∈ s, _) = _
      rw [mul_left_comm, Finset.mul_sum, map_mul, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjM : (Q j).natDegree + k j ≤ M := Finset.le_sup (f := fun j => (Q j).natDegree + k j) hj
      have hsplit : M = (M - ((Q j).natDegree + k j)) + (Q j).natDegree + k j := by omega
      have hrev := invL_alg_mul_pow (Q j)
      have hpow : xL ^ k j * xInvL ^ k j = 1 := by rw [← mul_pow, xL_mul_xInvL, one_pow]
      simp only [map_mul, map_pow]
      change xL ^ M * (invL (algebraMap R L (Q j)) * (algebraMap R L (q j) * xInvL ^ k j)) =
        xL ^ (M - ((Q j).natDegree + k j)) * algebraMap R L (revPoly (Q j)) * algebraMap R L (q j)
      conv_lhs => rw [hsplit, pow_add, pow_add]
      calc
        xL ^ (M - ((Q j).natDegree + k j)) * xL ^ (Q j).natDegree * xL ^ k j *
            (invL (algebraMap R L (Q j)) * (algebraMap R L (q j) * xInvL ^ k j))
            = xL ^ (M - ((Q j).natDegree + k j)) *
                (xL ^ (Q j).natDegree * invL (algebraMap R L (Q j))) *
                algebraMap R L (q j) * (xL ^ k j * xInvL ^ k j) := by
              simp only [xL]; ring
        _ = xL ^ (M - ((Q j).natDegree + k j)) * algebraMap R L (revPoly (Q j)) *
              algebraMap R L (q j) := by rw [hrev, hpow, mul_one]
    have hpoly := algR_injective hmul
    have hlhs : (X ^ M * P).natDegree = M + P.natDegree := by
      rw [natDegree_mul (pow_ne_zero M X_ne_zero) hP, natDegree_X_pow]
    have hrhs : (X ^ N * ∑ j ∈ s,
        X ^ (M - ((Q j).natDegree + k j)) * revPoly (Q j) * q j).natDegree ≤ N + (M + D) := by
      refine (natDegree_mul_le).trans ?_
      rw [natDegree_X_pow]
      refine Nat.add_le_add_left ?_ N
      refine natDegree_sum_le_of_forall_le s _ fun j hj => ?_
      have hjM : (Q j).natDegree + k j ≤ M := Finset.le_sup (f := fun j => (Q j).natDegree + k j) hj
      refine natDegree_mul_le.trans ?_
      refine (Nat.add_le_add (natDegree_mul_le) (hq j hj)).trans ?_
      rw [natDegree_X_pow]
      have hrev := revPoly_natDegree_le (Q j)
      omega
    rw [hpoly] at hlhs
    omega

private lemma loc_coord_extract {M : Type} [AddCommGroup M] [Module R M] {r : ℕ}
    (b : Module.Basis (Fin r) R M) (c : Fin r → L) (l : Fin r)
    (h : ∑ i : Fin r, c i • ((1 : L) ⊗ₜ[R] b i) = 0) : c l = 0 := by
  let proj : Loc M →ₗ[L] L :=
    (AlgebraTensorModule.rid R L L).toLinearMap.comp (locMap (b.coord l))
  have hp := congr_arg proj h
  simp only [map_sum, map_smul, map_zero, proj, LinearMap.comp_apply, locMap_tmul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at hp
  rw [Finset.sum_eq_single l] at hp
  · simpa using hp
  · intro i _ hil
    simp [hil]
  · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma loc_torsion_eq_zero {M : Type} [AddCommGroup M] [Module R M]
    (z : Loc M) (hz : locMap (Submodule.torsion R M).mkQ z = 0) :
    ∃ (p : R), p ≠ 0 ∧ (algebraMap R L p) • z = 0 := by
  have hex : Function.Exact (locMap (Submodule.torsion R M).subtype)
      (locMap (Submodule.torsion R M).mkQ) :=
    locMap_exact (LinearMap.exact_subtype_mkQ (Submodule.torsion R M))
  obtain ⟨u, rfl⟩ := (hex _).mp hz
  obtain ⟨k, um, rfl⟩ := loc_exists_xInvL_pow u
  obtain ⟨a, ha⟩ := um.2
  refine ⟨a.1, nonZeroDivisors.ne_zero a.2, ?_⟩
  have ha' : a.1 • um.1 = 0 := by rwa [Submonoid.smul_def] at ha
  change (algebraMap R L a.1) • ((xInvL ^ k) ⊗ₜ[R] um.1) = 0
  have h1 : (algebraMap R L a.1) • ((xInvL ^ k) ⊗ₜ[R] um.1) =
      ((a.1 : R) • xInvL ^ k) ⊗ₜ[R] um.1 := by
    rw [smul_tmul', smul_eq_mul, Algebra.smul_def]
  rw [h1, smul_tmul, ha', tmul_zero]

private lemma coh_hom_torsion_compat (E : CohP1) (z : Loc E.M0)
    (hz : locMap (Submodule.torsion R E.M0).mkQ z = 0) :
    locMap (Submodule.torsion R E.M1).mkQ (E.glue.toFun z) = 0 := by
  obtain ⟨p, hp0, hpz⟩ := loc_torsion_eq_zero z hz
  let q : R := revPoly p
  have hq : xL ^ p.natDegree * invL (algebraMap R L p) = algebraMap R L q := invL_alg_mul_pow p
  have hq0 : q ≠ 0 := revPoly_ne_zero hp0
  have hann : (algebraMap R L q) • locMap (Submodule.torsion R E.M1).mkQ (E.glue.toFun z) = 0 := by
    rw [← map_smul, ← hq, mul_smul, ← E.glue.map_smul, hpz, glue_map_zero, smul_zero, map_zero]
  set w := locMap (Submodule.torsion R E.M1).mkQ (E.glue.toFun z)
  obtain ⟨m, y, hw⟩ := loc_exists_xInvL_pow w
  have hy0 : (1 : L) ⊗ₜ[R] (q • y) = 0 := by
    have : xL ^ m • ((algebraMap R L q) • w) = 0 := by rw [hann, smul_zero]
    rw [hw, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul] at this
    have hmul : xL ^ m * (algebraMap R L q * xInvL ^ m) = algebraMap R L q := by
      calc
        xL ^ m * (algebraMap R L q * xInvL ^ m) = algebraMap R L q * (xL ^ m * xInvL ^ m) := by ring
        _ = algebraMap R L q := by rw [← mul_pow, xL_mul_xInvL, one_pow, mul_one]
    have hq1 : (algebraMap R L q) ⊗ₜ[R] y = (1 : L) ⊗ₜ[R] (q • y) := by
      rw [rsmul_tmul, mul_one]
    rw [hmul, hq1] at this
    exact this
  have : Module.IsTorsionFree R (E.M1 ⧸ Submodule.torsion R E.M1) :=
    torsionFree_quot_torsion E.M1
  have hqy : q • y = 0 := one_tmul_injective (by change (1 : L) ⊗ₜ[R] (q • y) = (1 : L) ⊗ₜ[R] 0; rw [hy0, tmul_zero])
  have hy : y = 0 := (smul_eq_zero.mp hqy).resolve_left hq0
  rw [hw, hy, tmul_zero]

private lemma coh_hom_torsion_compat_symm (E : CohP1) (w : Loc E.M1)
    (hw : locMap (Submodule.torsion R E.M1).mkQ w = 0) :
    locMap (Submodule.torsion R E.M0).mkQ (E.glue.invFun w) = 0 := by
  let E' : CohP1 :=
    { M0 := E.M1
      M1 := E.M0
      glue := glueSymm E.glue }
  exact coh_hom_torsion_compat E' w hw

private noncomputable def tfGlue (E : CohP1) :
    GlueEquiv (E.M0 ⧸ Submodule.torsion R E.M0) (E.M1 ⧸ Submodule.torsion R E.M1) :=
  quotGlue (Submodule.torsion R E.M0) (Submodule.torsion R E.M1)
    (coh_hom_torsion_compat E) (coh_hom_torsion_compat_symm E)

private lemma finDim_hom_cohP1 (E F : CohP1) : FiniteDimensional ℂ (E ⟶ F) := by
  obtain ⟨m0, g0, hg0⟩ := Module.Finite.exists_fin' R E.M0
  obtain ⟨m1, g1, hg1⟩ := Module.Finite.exists_fin' R E.M1
  let e0 : Fin m0 → E.M0 := fun i => g0 (Pi.single i 1)
  let e1 : Fin m1 → E.M1 := fun i => g1 (Pi.single i 1)
  have hgen0 : ∀ x : E.M0, ∃ c : Fin m0 → R, x = ∑ i, c i • e0 i := by
    intro x; obtain ⟨c, rfl⟩ := hg0 x
    refine ⟨c, ?_⟩
    conv_lhs => rw [show c = ∑ i : Fin m0, c i • Pi.single i (1 : R) by ext j; simp [Pi.single_apply]]
    simp [map_sum, map_smul, e0]
  have hgen1 : ∀ x : E.M1, ∃ c : Fin m1 → R, x = ∑ i, c i • e1 i := by
    intro x; obtain ⟨c, rfl⟩ := hg1 x
    refine ⟨c, ?_⟩
    conv_lhs => rw [show c = ∑ i : Fin m1, c i • Pi.single i (1 : R) by ext j; simp [Pi.single_apply]]
    simp [map_sum, map_smul, e1]
  have hN : ∀ i : Fin m0, ∃ (N : ℕ) (u : E.M1),
      E.glue.toFun ((1 : L) ⊗ₜ[R] e0 i) = (xInvL ^ N) ⊗ₜ[R] u :=
    fun i => loc_exists_xInvL_pow _
  choose N u hu using hN
  let TF0 := F.M0 ⧸ Submodule.torsion R F.M0
  let TF1 := F.M1 ⧸ Submodule.torsion R F.M1
  have : Module.IsTorsionFree R TF0 := torsionFree_quot_torsion F.M0
  have : Module.IsTorsionFree R TF1 := torsionFree_quot_torsion F.M1
  have : Module.Free R TF0 := Module.free_of_finite_type_torsion_free'
  have : Module.Free R TF1 := Module.free_of_finite_type_torsion_free'
  let r0 := Module.finrank R TF0
  let r1 := Module.finrank R TF1
  let b0 : Module.Basis (Fin r0) R TF0 := Module.finBasis R TF0
  let b1 : Module.Basis (Fin r1) R TF1 := Module.finBasis R TF1
  let ψ := tfGlue F
  have hc : ∀ j : Fin r1, ∃ (k : Fin r0 → ℕ) (q : Fin r0 → R),
      ψ.invFun ((1 : L) ⊗ₜ[R] b1 j) =
        ∑ l : Fin r0, (algebraMap R L (q l) * xInvL ^ k l) • ((1 : L) ⊗ₜ[R] b0 l) := by
    intro j
    obtain ⟨kj, yj, hyj⟩ := loc_exists_xInvL_pow (ψ.invFun ((1 : L) ⊗ₜ[R] b1 j))
    refine ⟨fun _ => kj, fun l => b0.repr yj l, ?_⟩
    rw [hyj]
    conv_lhs => rw [← b0.sum_repr yj]
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [rsmul_tmul, smul_tmul', smul_eq_mul, mul_one]
  choose k q hcq using hc
  let D : ℕ := (Finset.univ : Finset (Fin r1 × Fin r0)).sup fun p => (q p.1 p.2).natDegree
  let Bnd : ℕ := (Finset.univ.sup N) + D
  let DegSub : Submodule ℂ R := Polynomial.degreeLE ℂ Bnd
  have : FiniteDimensional ℂ DegSub := by
    classical
    let gset : Finset DegSub := (Finset.range (Bnd + 1)).attach.image fun i =>
      ⟨(X : R) ^ i.1, Polynomial.mem_degreeLE.mpr
        (degree_le_of_natDegree_le (by
          rw [natDegree_X_pow]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)))⟩
    have : Module.Finite ℂ (⊤ : Submodule ℂ DegSub) := Module.Finite.iff_fg.mpr ⟨gset, by
    rw [eq_top_iff]
    rintro ⟨f, hf⟩ _
    have hfd : f.natDegree ≤ Bnd := natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hf)
    have hsum : (⟨f, hf⟩ : DegSub) = ∑ i ∈ (Finset.range (Bnd + 1)).attach,
        f.coeff i.1 • (⟨(X : R) ^ i.1, Polynomial.mem_degreeLE.mpr
          (degree_le_of_natDegree_le (by
            rw [natDegree_X_pow]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)))⟩ :
          DegSub) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      change f = ∑ i ∈ (Finset.range (Bnd + 1)).attach, f.coeff i.1 • (X : R) ^ i.1
      rw [Finset.sum_attach (Finset.range (Bnd + 1)) (fun k => f.coeff k • (X : R) ^ k)]
      conv_lhs => rw [f.as_sum_range' (Bnd + 1) (Nat.lt_succ_of_le hfd)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← C_mul_X_pow_eq_monomial, Algebra.smul_def, algebraMap_eq]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))⟩
    exact Module.Finite.equiv Submodule.topEquiv
  have hdeg : ∀ (f : E ⟶ F) (i : Fin m0) (l : Fin r0),
      b0.repr ((Submodule.torsion R F.M0).mkQ (f.f0 (e0 i))) l ∈ DegSub := by
    intro f i l
    set P : Fin r0 → R := fun l' => b0.repr ((Submodule.torsion R F.M0).mkQ (f.f0 (e0 i))) l'
    set Q : Fin r1 → R := fun j => b1.repr ((Submodule.torsion R F.M1).mkQ (f.f1 (u i))) j
    have hcomm : ψ.toFun ((1 : L) ⊗ₜ[R] (Submodule.torsion R F.M0).mkQ (f.f0 (e0 i))) =
        xInvL ^ N i • ((1 : L) ⊗ₜ[R] (Submodule.torsion R F.M1).mkQ (f.f1 (u i))) := by
      change ψ.toFun (locMap (Submodule.torsion R F.M0).mkQ (locMap f.f0 ((1 : L) ⊗ₜ[R] e0 i))) = _
      have hqs := quotGlue_spec (Submodule.torsion R F.M0) (Submodule.torsion R F.M1)
        (coh_hom_torsion_compat F) (coh_hom_torsion_compat_symm F)
        (locMap f.f0 ((1 : L) ⊗ₜ[R] e0 i))
      change ψ.toFun _ = _ at hqs
      rw [hqs, f.comm, hu i, locMap_tmul]
      symm
      rw [smul_tmul', smul_eq_mul, mul_one]
      rfl
    have hinv : (1 : L) ⊗ₜ[R] (Submodule.torsion R F.M0).mkQ (f.f0 (e0 i)) =
        xL ^ N i • ψ.invFun ((1 : L) ⊗ₜ[R] (Submodule.torsion R F.M1).mkQ (f.f1 (u i))) := by
      have := congr_arg ψ.invFun hcomm
      rw [ψ.left_inv] at this
      have hsm := (glueSymm ψ).map_smul (xInvL ^ N i)
        ((1 : L) ⊗ₜ[R] (Submodule.torsion R F.M1).mkQ (f.f1 (u i)))
      change ψ.invFun _ = _ at hsm
      rw [this, hsm, map_pow invL, invL_xInvL]; rfl
    have hlhs : (1 : L) ⊗ₜ[R] (Submodule.torsion R F.M0).mkQ (f.f0 (e0 i)) =
        ∑ l' : Fin r0, algebraMap R L (P l') • ((1 : L) ⊗ₜ[R] b0 l') := by
      conv_lhs => rw [← b0.sum_repr ((Submodule.torsion R F.M0).mkQ (f.f0 (e0 i)))]
      rw [tmul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [rsmul_tmul, smul_tmul', smul_eq_mul, mul_one]
    have hrhs : xL ^ N i • ψ.invFun ((1 : L) ⊗ₜ[R] (Submodule.torsion R F.M1).mkQ (f.f1 (u i))) =
        ∑ l' : Fin r0, (xL ^ N i * ∑ j : Fin r1,
          invL (algebraMap R L (Q j)) * (algebraMap R L (q j l') * xInvL ^ k j l')) •
          ((1 : L) ⊗ₜ[R] b0 l') := by
      conv_lhs => rw [← b1.sum_repr ((Submodule.torsion R F.M1).mkQ (f.f1 (u i)))]
      rw [tmul_sum]
      have hmap_sum : ∀ s : Finset (Fin r1),
          ψ.invFun (∑ j ∈ s, (1 : L) ⊗ₜ[R] (Q j • b1 j)) =
          ∑ j ∈ s, invL (algebraMap R L (Q j)) • ψ.invFun ((1 : L) ⊗ₜ[R] b1 j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact glue_map_zero (glueSymm ψ)
        | insert j s hjs ih =>
          rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
          have hadd := (glueSymm ψ).map_add ((1 : L) ⊗ₜ[R] (Q j • b1 j))
            (∑ j' ∈ s, (1 : L) ⊗ₜ[R] (Q j' • b1 j'))
          change ψ.invFun _ = ψ.invFun _ + ψ.invFun _ at hadd
          rw [hadd, ih]
          congr 1
          have ht : (1 : L) ⊗ₜ[R] (Q j • b1 j) = algebraMap R L (Q j) • ((1 : L) ⊗ₜ[R] b1 j) := by
            rw [rsmul_tmul, smul_tmul', smul_eq_mul, mul_one]
          rw [ht]
          exact (glueSymm ψ).map_smul (algebraMap R L (Q j)) ((1 : L) ⊗ₜ[R] b1 j)
      rw [hmap_sum, Finset.smul_sum]
      simp_rw [hcq, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
    rw [hlhs, hrhs] at hinv
    have hdiff : ∑ l' : Fin r0, (algebraMap R L (P l') - (xL ^ N i * ∑ j : Fin r1,
        invL (algebraMap R L (Q j)) * (algebraMap R L (q j l') * xInvL ^ k j l'))) •
        ((1 : L) ⊗ₜ[R] b0 l') = 0 := by
      have h1 : ∀ l' : Fin r0,
          (algebraMap R L (P l') - (xL ^ N i * ∑ j : Fin r1,
            invL (algebraMap R L (Q j)) * (algebraMap R L (q j l') * xInvL ^ k j l'))) •
            ((1 : L) ⊗ₜ[R] b0 l') =
          algebraMap R L (P l') • ((1 : L) ⊗ₜ[R] b0 l') -
          (xL ^ N i * ∑ j : Fin r1,
            invL (algebraMap R L (Q j)) * (algebraMap R L (q j l') * xInvL ^ k j l')) •
            ((1 : L) ⊗ₜ[R] b0 l') := fun _ => by simp only [smul_tmul', smul_eq_mul, sub_mul, sub_tmul]
      rw [Finset.sum_congr rfl fun l' _ => h1 l', Finset.sum_sub_distrib, hinv, sub_self]
    have hPl := sub_eq_zero.mp (loc_coord_extract b0 _ l hdiff)
    have hle : (P l).natDegree ≤ N i + D :=
      poly_deg_bound_of_loc Finset.univ Q (fun j => q j l) (fun j => k j l)
        (fun j _ => Finset.le_sup (f := fun p : Fin r1 × Fin r0 => (q p.1 p.2).natDegree)
          (Finset.mem_univ (j, l))) hPl
    have hle' : (P l).natDegree ≤ Bnd :=
      hle.trans (Nat.add_le_add_right (Finset.le_sup (f := N) (Finset.mem_univ i)) D)
    rw [Polynomial.mem_degreeLE]
    exact degree_le_of_natDegree_le hle'
  let Φ : (E ⟶ F) →ₗ[ℂ] (Fin m0 → Fin r0 → DegSub) :=
    { toFun := fun f i l => ⟨b0.repr ((Submodule.torsion R F.M0).mkQ (f.f0 (e0 i))) l, hdeg f i l⟩
      map_add' := fun f1 f2 => by
        funext i l; apply Subtype.ext
        change b0.repr ((Submodule.torsion R F.M0).mkQ (f1.f0 (e0 i) + f2.f0 (e0 i))) l = _
        rw [map_add, map_add, Finsupp.add_apply]; rfl
      map_smul' := fun c f => by
        funext i l; apply Subtype.ext
        change b0.repr ((Submodule.torsion R F.M0).mkQ ((algebraMap ℂ R c) • f.f0 (e0 i))) l =
          c • b0.repr ((Submodule.torsion R F.M0).mkQ (f.f0 (e0 i))) l
        rw [map_smul, map_smul, Finsupp.smul_apply, Algebra.smul_def, algebraMap_eq]
        exact (Algebra.smul_def c _).symm }
  have hker_mem : ∀ f ∈ LinearMap.ker Φ,
      (∀ i : Fin m0, f.f0 (e0 i) ∈ Submodule.torsion R F.M0) ∧
      (∀ j : Fin m1, f.f1 (e1 j) ∈ Submodule.torsion R F.M1) := by
    intro f hf
    have h0i : ∀ i : Fin m0, (Submodule.torsion R F.M0).mkQ (f.f0 (e0 i)) = 0 := by
      intro i
      apply b0.repr.injective
      refine Finsupp.ext fun l => ?_
      have h0f : Φ f = 0 := LinearMap.mem_ker.mp hf
      have hl : b0.repr ((Submodule.torsion R F.M0).mkQ (f.f0 (e0 i))) l = 0 :=
        congr_arg Subtype.val (congr_fun (congr_fun h0f i) l)
      rw [hl, map_zero, Finsupp.zero_apply]
    have h0all : (Submodule.torsion R F.M0).mkQ.comp f.f0 = 0 := by
      ext x
      obtain ⟨c, rfl⟩ := hgen0 x
      change (Submodule.torsion R F.M0).mkQ (f.f0 (∑ i, c i • e0 i)) = 0
      simp only [map_sum, map_smul, h0i, smul_zero, Finset.sum_const_zero]
    have h1all : ∀ y : E.M1, (Submodule.torsion R F.M1).mkQ (f.f1 y) = 0 := by
      intro y
      apply one_tmul_injective
      change (1 : L) ⊗ₜ[R] _ = (1 : L) ⊗ₜ[R] 0
      rw [tmul_zero]
      change locMap (Submodule.torsion R F.M1).mkQ (locMap f.f1 ((1 : L) ⊗ₜ[R] y)) = 0
      set z := E.glue.invFun ((1 : L) ⊗ₜ[R] y)
      have hz : E.glue.toFun z = (1 : L) ⊗ₜ[R] y := E.glue.right_inv _
      rw [← hz, ← f.comm, ← quotGlue_spec (Submodule.torsion R F.M0) (Submodule.torsion R F.M1)
        (coh_hom_torsion_compat F) (coh_hom_torsion_compat_symm F)]
      have h0z : locMap (Submodule.torsion R F.M0).mkQ (locMap f.f0 z) = 0 := by
        rw [← LinearMap.comp_apply, ← locMap_comp, h0all]; simp [locMap]
      rw [h0z]; exact glue_map_zero (tfGlue F)
    exact ⟨fun i => (Submodule.Quotient.mk_eq_zero _).mp (h0i i), fun j => (Submodule.Quotient.mk_eq_zero _).mp (h1all (e1 j))⟩
  have : FiniteDimensional ℂ (Submodule.torsion R F.M0) := finDim_torsion F.M0
  have : FiniteDimensional ℂ (Submodule.torsion R F.M1) := finDim_torsion F.M1
  let Ψ : LinearMap.ker Φ →ₗ[ℂ]
      (Fin m0 → Submodule.torsion R F.M0) × (Fin m1 → Submodule.torsion R F.M1) :=
    { toFun := fun f => (fun i => ⟨f.1.f0 (e0 i), (hker_mem f.1 f.2).1 i⟩,
        fun j => ⟨f.1.f1 (e1 j), (hker_mem f.1 f.2).2 j⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΨinj : Function.Injective Ψ := by
    intro f1 f2 h
    apply Subtype.ext
    apply cohHom_ext
    · ext x; obtain ⟨c, rfl⟩ := hgen0 x
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congr_arg (c i • ·) (congr_arg Subtype.val (congr_fun (congr_arg Prod.fst h) i))
    · ext y; obtain ⟨c, rfl⟩ := hgen1 y
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congr_arg (c j • ·) (congr_arg Subtype.val (congr_fun (congr_arg Prod.snd h) j))
  have : FiniteDimensional ℂ (LinearMap.ker Φ) := FiniteDimensional.of_injective Ψ hΨinj
  have : FiniteDimensional ℂ (LinearMap.range Φ) := inferInstance
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker Φ)
  let eC : C ≃ₗ[ℂ] LinearMap.range Φ :=
    ((LinearMap.ker Φ).quotientEquivOfIsCompl C hC).symm.trans Φ.quotKerEquivRange
  have : FiniteDimensional ℂ C := Module.Finite.equiv eC.symm
  exact Module.Finite.equiv (Submodule.prodEquivOfIsCompl (LinearMap.ker Φ) C hC)

private def VecB : ObjectProperty CohP1 :=
  fun E => Module.IsTorsionFree R E.M0 ∧ Module.IsTorsionFree R E.M1

private lemma vecB_isFullAdditive : IsFullAdditiveSubcategory VecB := by
  refine ⟨⟨fun {E F} iso ⟨h0, h1⟩ => ?_⟩, fun Z hZ => ?_, fun E F ⟨he0, he1⟩ ⟨hf0, hf1⟩ => ?_⟩
  · have hi0 : Function.Injective iso.inv.f0 := ((mono_iff_injective iso.inv).mp inferInstance).1
    have hi1 : Function.Injective iso.inv.f1 := ((mono_iff_injective iso.inv).mp inferInstance).2
    refine ⟨Module.IsTorsionFree.of_smul_eq_zero fun r x h => ?_,
      Module.IsTorsionFree.of_smul_eq_zero fun r x h => ?_⟩
    · have : r • iso.inv.f0 x = 0 := by rw [← map_smul, h, map_zero]
      exact (smul_eq_zero.mp this).imp_right fun hx => hi0 (hx.trans (map_zero _).symm)
    · have : r • iso.inv.f1 x = 0 := by rw [← map_smul, h, map_zero]
      exact (smul_eq_zero.mp this).imp_right fun hx => hi1 (hx.trans (map_zero _).symm)
  · have hid : (𝟙 Z : Z ⟶ Z) = 0 := hZ.eq_of_src _ _
    refine ⟨Module.IsTorsionFree.of_smul_eq_zero fun _ x _ =>
        Or.inr (LinearMap.congr_fun (congr_arg CohHom.f0 hid) x),
      Module.IsTorsionFree.of_smul_eq_zero fun _ x _ =>
        Or.inr (LinearMap.congr_fun (congr_arg CohHom.f1 hid) x)⟩
  · let iso : (E ⊞ F) ≅ biprodObj E F :=
      (biprod.uniqueUpToIso E F (biprodData E F).isBilimit).symm
    have hi0 : Function.Injective iso.hom.f0 := ((mono_iff_injective iso.hom).mp inferInstance).1
    have hi1 : Function.Injective iso.hom.f1 := ((mono_iff_injective iso.hom).mp inferInstance).2
    refine ⟨Module.IsTorsionFree.of_smul_eq_zero fun r x h => ?_,
      Module.IsTorsionFree.of_smul_eq_zero fun r x h => ?_⟩
    · by_cases hr : r = 0
      · exact Or.inl hr
      · right
        have hp : r • iso.hom.f0 x = 0 := by rw [← map_smul, h, map_zero]
        have h1 : r • (iso.hom.f0 x).1 = 0 := congr_arg Prod.fst hp
        have h2 : r • (iso.hom.f0 x).2 = 0 := congr_arg Prod.snd hp
        exact hi0 ((Prod.ext ((smul_eq_zero.mp h1).resolve_left hr)
          ((smul_eq_zero.mp h2).resolve_left hr)).trans (map_zero _).symm)
    · by_cases hr : r = 0
      · exact Or.inl hr
      · right
        have hp : r • iso.hom.f1 x = 0 := by rw [← map_smul, h, map_zero]
        have h1 : r • (iso.hom.f1 x).1 = 0 := congr_arg Prod.fst hp
        have h2 : r • (iso.hom.f1 x).2 = 0 := congr_arg Prod.snd hp
        exact hi1 ((Prod.ext ((smul_eq_zero.mp h1).resolve_left hr)
          ((smul_eq_zero.mp h2).resolve_left hr)).trans (map_zero _).symm)

private noncomputable def genRank (E : CohP1) : ℕ :=
  Module.finrank K (K ⊗[R] E.M0)

private lemma genRank_add_of_shortExact {E F G : CohP1} {f : E ⟶ F} {g : F ⟶ G}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact) :
    genRank F = genRank E + genRank G := by
  obtain ⟨hi, hs, hex⟩ := exact_of_shortExact h
  have : Module.Finite K (K ⊗[R] E.M0) := inferInstance
  have : Module.Finite K (K ⊗[R] F.M0) := inferInstance
  have : Module.Finite K (K ⊗[R] G.M0) := inferInstance
  let fK : (K ⊗[R] E.M0) →ₗ[K] (K ⊗[R] F.M0) := f.f0.baseChange K
  let gK : (K ⊗[R] F.M0) →ₗ[K] (K ⊗[R] G.M0) := g.f0.baseChange K
  have hfi : Function.Injective fK := Module.Flat.lTensor_preserves_injective_linearMap f.f0 hi
  have hgs : Function.Surjective gK := LinearMap.lTensor_surjective K hs
  have hfg : Function.Exact fK gK := Module.Flat.lTensor_exact (R := R) K hex
  have hkr : Module.finrank K (LinearMap.ker gK) = genRank E := by
    rw [LinearMap.exact_iff.mp hfg]
    exact LinearMap.finrank_range_of_inj hfi
  have hrng : Module.finrank K (LinearMap.range gK) = genRank G :=
    (LinearEquiv.ofTop (LinearMap.range gK) (LinearMap.range_eq_top.mpr hgs)).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker gK
  change Module.finrank K (LinearMap.range gK) + Module.finrank K (LinearMap.ker gK) = genRank F at hrn
  omega

private lemma genRank_pos_of_vecB {E : CohP1} (hB : VecB E) (hZ : ¬ IsZero E) :
    1 ≤ genRank E := by
  have : Module.IsTorsionFree R E.M0 := hB.1
  have : Module.IsTorsionFree R E.M1 := hB.2
  have hne0 : ∃ x : E.M0, x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ y : E.M1, y = 0 := by
      intro y
      apply one_tmul_injective
      change (1 : L) ⊗ₜ[R] _ = (1 : L) ⊗ₜ[R] 0
      rw [tmul_zero]
      obtain ⟨k, x, hx⟩ := loc_exists_xInvL_pow (E.glue.invFun ((1 : L) ⊗ₜ[R] y))
      have hz0 : E.glue.invFun ((1 : L) ⊗ₜ[R] y) = 0 := by rw [hx, hall x, tmul_zero]
      have := congr_arg E.glue.toFun hz0
      rw [E.glue.right_inv, glue_map_zero] at this
      exact this
    apply hZ
    rw [IsZero.iff_id_eq_zero]
    exact cohHom_ext (by ext x; exact hall x) (by ext y; exact hall1 y)
  obtain ⟨x, hx⟩ := hne0
  have : Module.Free R E.M0 := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis R E.M0
  have hpos : 0 < Module.finrank R E.M0 := by
    by_contra h0
    have hz : Module.finrank R E.M0 = 0 := by omega
    apply hx
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun i _ => Fin.elim0 (hz ▸ i)
  have hneK : (1 : K) ⊗ₜ[R] (b ⟨0, hpos⟩) ≠ 0 := by
    intro h
    let proj : (K ⊗[R] E.M0) →ₗ[K] K :=
      (AlgebraTensorModule.rid R K K).toLinearMap.comp ((b.coord ⟨0, hpos⟩).baseChange K)
    have hp : proj ((1 : K) ⊗ₜ[R] b ⟨0, hpos⟩) = 0 := by rw [h, map_zero]
    have hp1 : proj ((1 : K) ⊗ₜ[R] b ⟨0, hpos⟩) = 1 := by simp [proj]
    exact one_ne_zero (hp1.symm.trans hp)
  have : Module.Finite K (K ⊗[R] E.M0) := inferInstance
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hneK⟩

private lemma vecB_hasFiniteBLength : HasFiniteBLength VecB := by
  intro Y _
  refine ⟨genRank Y, fun n E step _ hiso hstep => ?_⟩
  obtain ⟨iso⟩ := hiso
  have hadd : ∀ i : Fin n, genRank (E i.castSucc) + 1 ≤ genRank (E i.succ) := by
    intro i
    obtain ⟨hmono, hniso, hB⟩ := hstep i
    have hse : (ShortComplex.mk (step i) (cokernel.π (step i))
        (cokernel.condition (step i))).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (step i)) }
    have hrk := genRank_add_of_shortExact hse
    have hnz : ¬ IsZero (cokernel (step i)) := by
      intro hz
      have hπ : cokernel.π (step i) = 0 := hz.eq_of_tgt _ _
      have hepi : Epi (step i) := ⟨fun u v huv => by
        have hd : step i ≫ (u - v) = 0 := by rw [Preadditive.comp_sub, sub_eq_zero]; exact huv
        have hfac : u - v = cokernel.π (step i) ≫ cokernel.desc (step i) (u - v) hd :=
          (cokernel.π_desc _ _ _).symm
        rw [hπ, Limits.zero_comp] at hfac
        exact sub_eq_zero.mp hfac⟩
      exact hniso (isIso_of_mono_of_epi (step i))
    have hpos := genRank_pos_of_vecB hB hnz
    omega
  have hind : ∀ k : ℕ, (hk : k ≤ n) → k ≤ genRank (E ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hadd ⟨k, hk⟩
      change genRank (E ⟨k, _⟩) + 1 ≤ genRank (E ⟨k + 1, _⟩) at h2
      omega
  have hn := hind n le_rfl
  have heq : genRank (E (Fin.last n)) = genRank Y :=
    LinearEquiv.finrank_eq
      (LinearEquiv.baseChange R K _ _
        { iso.hom.f0 with
          invFun := iso.inv.f0
          left_inv := fun x => LinearMap.congr_fun (congr_arg CohHom.f0 iso.hom_inv_id) x
          right_inv := fun y => LinearMap.congr_fun (congr_arg CohHom.f0 iso.inv_hom_id) y })
  exact hn.trans (le_of_eq heq)

private lemma tors_h01 (E : CohP1) (z : Loc (Submodule.torsion R E.M0)) :
    E.glue.toFun (locMap (Submodule.torsion R E.M0).subtype z) ∈
      LinearMap.range (locMap (Submodule.torsion R E.M1).subtype) :=
  (locMap_exact (LinearMap.exact_subtype_mkQ (Submodule.torsion R E.M1)) _).mp
    (coh_hom_torsion_compat E _
      ((locMap_exact (LinearMap.exact_subtype_mkQ (Submodule.torsion R E.M0))).apply_apply_eq_zero z))

private lemma tors_h10 (E : CohP1) (w : Loc (Submodule.torsion R E.M1)) :
    E.glue.invFun (locMap (Submodule.torsion R E.M1).subtype w) ∈
      LinearMap.range (locMap (Submodule.torsion R E.M0).subtype) :=
  (locMap_exact (LinearMap.exact_subtype_mkQ (Submodule.torsion R E.M0)) _).mp
    (coh_hom_torsion_compat_symm E _
      ((locMap_exact (LinearMap.exact_subtype_mkQ (Submodule.torsion R E.M1))).apply_apply_eq_zero w))

private noncomputable def torsObj (E : CohP1) : CohP1 where
  M0 := Submodule.torsion R E.M0
  M1 := Submodule.torsion R E.M1
  glue := subGlue (Submodule.torsion R E.M0) (Submodule.torsion R E.M1) (tors_h01 E) (tors_h10 E)

private noncomputable def tfObj (E : CohP1) : CohP1 where
  M0 := E.M0 ⧸ Submodule.torsion R E.M0
  M1 := E.M1 ⧸ Submodule.torsion R E.M1
  glue := tfGlue E

private noncomputable def torsIota (E : CohP1) : torsObj E ⟶ E where
  f0 := (Submodule.torsion R E.M0).subtype
  f1 := (Submodule.torsion R E.M1).subtype
  comm z := (subGlue_spec _ _ (tors_h01 E) (tors_h10 E) z).symm

private noncomputable def tfPi (E : CohP1) : E ⟶ tfObj E where
  f0 := (Submodule.torsion R E.M0).mkQ
  f1 := (Submodule.torsion R E.M1).mkQ
  comm z := quotGlue_spec _ _ (coh_hom_torsion_compat E) (coh_hom_torsion_compat_symm E) z

private lemma map_mem_torsion {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {x : M} (hx : x ∈ Submodule.torsion R M) :
    f x ∈ Submodule.torsion R N := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  rw [Submonoid.smul_def] at ha ⊢
  rw [← map_smul, ha, map_zero]

private noncomputable def torsFunctor : CohP1 ⥤ CohP1 where
  obj := torsObj
  map {E F} f :=
    { f0 := LinearMap.restrict f.f0 fun _ hx => map_mem_torsion f.f0 hx
      f1 := LinearMap.restrict f.f1 fun _ hx => map_mem_torsion f.f1 hx
      comm := fun z => locMap_injective (Submodule.torsion R F.M1).injective_subtype (by
        have hsub : ∀ {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
            (h : M →ₗ[R] N) (w : Loc (Submodule.torsion R M)),
            locMap (Submodule.torsion R N).subtype
              (locMap (LinearMap.restrict h fun _ hx => map_mem_torsion h hx) w) =
            locMap h (locMap (Submodule.torsion R M).subtype w) := by
          intro M N _ _ _ _ h w
          rw [← LinearMap.comp_apply, ← locMap_comp, ← LinearMap.comp_apply, ← locMap_comp]
          rfl
        have hsg := subGlue_spec (Submodule.torsion R F.M0) (Submodule.torsion R F.M1)
          (tors_h01 F) (tors_h10 F)
          (locMap (LinearMap.restrict f.f0 fun _ hx => map_mem_torsion f.f0 hx) z)
        have ha := hsub f.f0 z
        have hb := hsub f.f1 ((torsObj E).glue.toFun z)
        have hc := (torsIota E).comm z
        exact hsg.trans ((congr_arg F.glue.toFun ha).trans
          ((f.comm _).trans ((congr_arg (locMap f.f1) hc).trans hb.symm)))) }
  map_id _ := cohHom_ext (by ext x; rfl) (by ext x; rfl)
  map_comp _ _ := cohHom_ext (by ext x; rfl) (by ext x; rfl)

private noncomputable def tfFunctor : CohP1 ⥤ CohP1 where
  obj := tfObj
  map {E F} f :=
    { f0 := Submodule.mapQ (Submodule.torsion R E.M0) (Submodule.torsion R F.M0) f.f0 (fun _ hx => map_mem_torsion f.f0 hx)
      f1 := Submodule.mapQ (Submodule.torsion R E.M1) (Submodule.torsion R F.M1) f.f1 (fun _ hx => map_mem_torsion f.f1 hx)
      comm := fun q => by
        obtain ⟨z, rfl⟩ := locMap_surjective (Submodule.torsion R E.M0).mkQ_surjective q
        have hmk : ∀ {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
            (h : M →ₗ[R] N) (w : Loc M),
            locMap (Submodule.mapQ (Submodule.torsion R M) (Submodule.torsion R N) h (fun _ hx => map_mem_torsion h hx))
              (locMap (Submodule.torsion R M).mkQ w) =
            locMap (Submodule.torsion R N).mkQ (locMap h w) := by
          intro M N _ _ _ _ h w
          rw [← LinearMap.comp_apply, ← locMap_comp, ← LinearMap.comp_apply, ← locMap_comp]
          rfl
        have hqs := quotGlue_spec (Submodule.torsion R F.M0) (Submodule.torsion R F.M1)
          (coh_hom_torsion_compat F) (coh_hom_torsion_compat_symm F) (locMap f.f0 z)
        have ha := hmk f.f0 z
        have hb := hmk f.f1 (E.glue.toFun z)
        have hc := (tfPi E).comm z
        exact (congr_arg (tfObj F).glue.toFun ha).trans
          (hqs.trans ((congr_arg _ (f.comm z)).trans (hb.symm.trans (congr_arg _ hc.symm)))) }
  map_id _ := cohHom_ext (Submodule.linearMap_qext _ rfl) (Submodule.linearMap_qext _ rfl)
  map_comp _ _ := cohHom_ext (Submodule.linearMap_qext _ rfl) (Submodule.linearMap_qext _ rfl)

private lemma vecB_hasFunctorialFiltration : HasFunctorialFiltration VecB := by
  have had0 : torsFunctor.Additive :=
    ⟨fun {_ _ _ _} => cohHom_ext (by ext x; rfl) (by ext x; rfl)⟩
  have had1 : tfFunctor.Additive :=
    ⟨fun {_ _ _ _} => cohHom_ext (Submodule.linearMap_qext _ rfl) (Submodule.linearMap_qext _ rfl)⟩
  have hlin0 : torsFunctor.Linear ℂ :=
    ⟨fun {_ _ _ _} => cohHom_ext (by ext x; rfl) (by ext x; rfl)⟩
  have hlin1 : tfFunctor.Linear ℂ :=
    ⟨fun {_ _ _ _} => cohHom_ext (Submodule.linearMap_qext _ rfl) (Submodule.linearMap_qext _ rfl)⟩
  let ιNat : torsFunctor ⟶ 𝟭 CohP1 :=
    { app := torsIota
      naturality := fun _ _ _ => cohHom_ext (by ext x; rfl) (by ext x; rfl) }
  let πNat : 𝟭 CohP1 ⟶ tfFunctor :=
    { app := tfPi
      naturality := fun _ _ _ => cohHom_ext (by ext x; rfl) (by ext x; rfl) }
  have hw : ∀ E : CohP1, ιNat.app E ≫ πNat.app E = 0 := fun E =>
    cohHom_ext (by ext x; exact Submodule.Quotient.mk_eq_zero _ |>.mpr x.2)
      (by ext x; exact Submodule.Quotient.mk_eq_zero _ |>.mpr x.2)
  refine ⟨torsFunctor, tfFunctor, had0, had1, hlin0, hlin1, ιNat, πNat, hw,
    fun E => shortExact_of_exact (hw E)
      (Submodule.torsion R E.M0).injective_subtype
      (Submodule.torsion R E.M1).injective_subtype
      (Submodule.torsion R E.M0).mkQ_surjective
      (Submodule.torsion R E.M1).mkQ_surjective
      (LinearMap.exact_subtype_mkQ _)
      (LinearMap.exact_subtype_mkQ _),
    fun E => ⟨torsionFree_quot_torsion E.M0, torsionFree_quot_torsion E.M1⟩,
    fun E Y ⟨hY0, hY1⟩ => ⟨fun f g => cohHom_ext
      (by
        ext x
        obtain ⟨a, ha⟩ := x.2
        have h1 : a.1 • f.f0 x = 0 := by
          rw [← map_smul]; convert map_zero f.f0; exact Subtype.ext ha
        have h2 : a.1 • g.f0 x = 0 := by
          rw [← map_smul]; convert map_zero g.f0; exact Subtype.ext ha
        have ha0 := nonZeroDivisors.ne_zero a.2
        rw [(smul_eq_zero.mp h1).resolve_left ha0, (smul_eq_zero.mp h2).resolve_left ha0])
      (by
        ext x
        obtain ⟨a, ha⟩ := x.2
        have h1 : a.1 • f.f1 x = 0 := by
          rw [← map_smul]; convert map_zero f.f1; exact Subtype.ext ha
        have h2 : a.1 • g.f1 x = 0 := by
          rw [← map_smul]; convert map_zero g.f1; exact Subtype.ext ha
        have ha0 := nonZeroDivisors.ne_zero a.2
        rw [(smul_eq_zero.mp h1).resolve_left ha0, (smul_eq_zero.mp h2).resolve_left ha0])⟩⟩

private noncomputable def zpowX (n : ℤ) : L := (xUnit ^ n : Lˣ)

private lemma zpowX_add (m n : ℤ) : zpowX (m + n) = zpowX m * zpowX n := by
  simp [zpowX, zpow_add]

private lemma zpowX_one : zpowX 1 = xL := by simp [zpowX, xUnit]

private lemma zpowX_neg_one : zpowX (-1) = xInvL := by simp [zpowX, xUnit]

private lemma zpowX_nat (k : ℕ) : zpowX k = xL ^ k := by simp [zpowX, xUnit]

private lemma invL_zpowX (n : ℤ) : invL (zpowX n) = zpowX (-n) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpowX_nat, map_pow, invL_xL]
    change xInvL ^ k = (((xUnit ^ (-(k : ℤ)) : Lˣ) : L))
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl
  | negSucc k =>
    change invL (((xUnit⁻¹ : Lˣ) ^ (k + 1) : Lˣ) : L) = _
    have hinv : ((xUnit⁻¹ : Lˣ) : L) = xInvL := rfl
    rw [Units.val_pow_eq_pow_val, hinv, map_pow, invL_xInvL, Int.neg_negSucc, zpowX_nat]

private noncomputable def lineBundle (n : ℤ) : CohP1 where
  M0 := R
  M1 := R
  glue :=
    { toFun := fun z => (TensorProduct.rid R L).symm (zpowX n * invL (TensorProduct.rid R L z))
      invFun := fun w => (TensorProduct.rid R L).symm (zpowX n * invL (TensorProduct.rid R L w))
      left_inv := fun z => by
        dsimp only
        rw [(TensorProduct.rid R L).apply_symm_apply, map_mul invL, invL_involutive, invL_zpowX,
          ← mul_assoc, ← zpowX_add, add_neg_cancel]
        have hz0 : zpowX 0 = 1 := rfl
        rw [hz0, one_mul, (TensorProduct.rid R L).symm_apply_apply]
      right_inv := fun w => by
        dsimp only
        rw [(TensorProduct.rid R L).apply_symm_apply, map_mul invL, invL_involutive, invL_zpowX,
          ← mul_assoc, ← zpowX_add, add_neg_cancel]
        have hz0 : zpowX 0 = 1 := rfl
        rw [hz0, one_mul, (TensorProduct.rid R L).symm_apply_apply]
      map_add := fun x y => by
        rw [map_add, map_add, mul_add, map_add]
      map_smul := fun a x => by
        have hr : TensorProduct.rid R L (a • x) = a * TensorProduct.rid R L x := by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul b p =>
            simp only [smul_tmul', smul_eq_mul, TensorProduct.rid_tmul, Algebra.smul_def]
            ring
          | add u v ihu ihv => simp only [smul_add, map_add, ihu, ihv, mul_add]
        have hs : ∀ b c : L, (TensorProduct.rid R L).symm (b * c) =
            b • (TensorProduct.rid R L).symm c := fun b c => by
          apply (TensorProduct.rid R L).injective
          rw [LinearEquiv.apply_symm_apply]
          set y := (TensorProduct.rid R L).symm c
          have hy : TensorProduct.rid R L y = c := LinearEquiv.apply_symm_apply _ c
          rw [← hy]
          induction y using TensorProduct.induction_on with
          | zero => simp
          | tmul d p =>
            simp only [smul_tmul', smul_eq_mul, TensorProduct.rid_tmul, Algebra.smul_def]
            ring
          | add u v ihu ihv => simp only [smul_add, map_add, ihu, ihv, mul_add]
        rw [hr, map_mul invL, show zpowX n * (invL a * invL (TensorProduct.rid R L x)) =
          invL a * (zpowX n * invL (TensorProduct.rid R L x)) by ring, hs] }

private lemma lineBundle_mem (n : ℤ) : VecB (lineBundle n) :=
  ⟨(inferInstance : Module.IsTorsionFree R R), (inferInstance : Module.IsTorsionFree R R)⟩

private noncomputable def lineBundleB (n : ℤ) : VecB.FullSubcategory :=
  ⟨lineBundle n, lineBundle_mem n⟩

private noncomputable def rMul (c : R) : R →ₗ[R] R where
  toFun p := c * p
  map_add' := mul_add c
  map_smul' r p := by change c * (r * p) = r * (c * p); ring

private lemma rid_locMap_mul (c : R) (z : Loc R) :
    TensorProduct.rid R L (locMap (rMul c) z) =
      algebraMap R L c * TensorProduct.rid R L z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a p =>
    simp only [locMap_tmul, show ∀ p, rMul c p = c * p from fun _ => rfl, TensorProduct.rid_tmul, Algebra.smul_def,
      map_mul]
    ring
  | add x y ihx ihy => simp only [map_add, ihx, ihy, mul_add]

private lemma prod_isTorsionFree : Module.IsTorsionFree R (R × R) :=
  Module.IsTorsionFree.of_smul_eq_zero fun r x h => by
    by_cases hr : r = 0
    · exact Or.inl hr
    · exact Or.inr (Prod.ext ((mul_eq_zero.mp (congr_arg Prod.fst h)).resolve_left hr)
        ((mul_eq_zero.mp (congr_arg Prod.snd h)).resolve_left hr))

private noncomputable def eulerObj (n : ℤ) : VecB.FullSubcategory :=
  ⟨biprodObj (lineBundle n) (lineBundle n), ⟨prod_isTorsionFree, prod_isTorsionFree⟩⟩

private noncomputable def eulerInHom (n : ℤ) :
    lineBundle (n - 1) ⟶ biprodObj (lineBundle n) (lineBundle n) where
  f0 := LinearMap.prod (LinearMap.id : R →ₗ[R] R) (rMul (-(X : R)))
  f1 := LinearMap.prod (rMul (X : R)) (-(LinearMap.id : R →ₗ[R] R))
  comm := fun (z : Loc R) => by
    let rid := TensorProduct.rid R L
    have hprod : ∀ w : Loc R,
        locMap (LinearMap.prod (rMul (X : R)) (-(LinearMap.id : R →ₗ[R] R))) w =
          locMap (LinearMap.inl R R R) (locMap (rMul (X : R)) w) +
          locMap (LinearMap.inr R R R) (locMap (-(LinearMap.id : R →ₗ[R] R)) w) := by
      intro w
      rw [← LinearMap.comp_apply, ← locMap_comp, ← LinearMap.comp_apply, ← locMap_comp,
        ← locMap_add]
      congr 2
      exact LinearMap.ext fun _ => Prod.ext (add_zero _).symm (zero_add _).symm
    let p0 : R →ₗ[R] R × R := LinearMap.prod (LinearMap.id : R →ₗ[R] R) (rMul (-(X : R)))
    have ha1 : locMap (LinearMap.fst R R R) (locMap p0 z) = z := by
      rw [← LinearMap.comp_apply, ← locMap_comp]
      change locMap (LinearMap.id : R →ₗ[R] R) z = z
      rw [locMap_id]; rfl
    have ha2 : locMap (LinearMap.snd R R R) (locMap p0 z) = locMap (rMul (-(X : R))) z := by
      rw [← LinearMap.comp_apply, ← locMap_comp]; rfl
    change locMap (LinearMap.inl R R R)
        (rid.symm (zpowX n * invL (rid (locMap (LinearMap.fst R R R) (locMap p0 z))))) +
      locMap (LinearMap.inr R R R)
        (rid.symm (zpowX n * invL (rid (locMap (LinearMap.snd R R R) (locMap p0 z))))) =
      locMap (LinearMap.prod (rMul (X : R)) (-(LinearMap.id : R →ₗ[R] R)))
        (rid.symm (zpowX (n - 1) * invL (rid z)))
    rw [ha1, ha2, hprod]
    congr 1
    · congr 1
      apply rid.injective
      have hx : algebraMap R L (X : R) = xL := rfl
      rw [rid_locMap_mul, rid.apply_symm_apply,
        rid.apply_symm_apply, hx, show n - 1 = -1 + n by ring, zpowX_add, zpowX_neg_one]
      calc
        zpowX n * invL (rid z) = (xL * xInvL) * zpowX n * invL (rid z) := by
          rw [xL_mul_xInvL, one_mul]
        _ = xL * (xInvL * zpowX n * invL (rid z)) := by ring
    · congr 1
      apply rid.injective
      have hneg : (-(LinearMap.id : R →ₗ[R] R)) = rMul (-1 : R) :=
        LinearMap.ext fun p => by change -p = (-1 : R) * p; ring
      have hx : algebraMap R L (X : R) = xL := rfl
      rw [hneg, rid.apply_symm_apply, rid_locMap_mul, rid_locMap_mul, rid.apply_symm_apply,
        map_neg, map_neg, map_one, map_mul invL, map_neg, hx, invL_xL,
        show n = (n - 1) + 1 by ring, zpowX_add, zpowX_one]
      calc
        zpowX (n - 1) * xL * (-xInvL * invL (rid z))
            = -(zpowX (n - 1) * (xL * xInvL) * invL (rid z)) := by ring
        _ = -1 * (zpowX (n - 1) * invL (rid z)) := by rw [xL_mul_xInvL, mul_one]; ring
        _ = -1 * (zpowX (n - 1 + 1 - 1) * invL (rid z)) := by
            rw [show n - 1 + 1 - 1 = n - 1 by ring]

private noncomputable def eulerOutHom (n : ℤ) :
    biprodObj (lineBundle n) (lineBundle n) ⟶ lineBundle (n + 1) where
  f0 := LinearMap.coprod (rMul (X : R)) (LinearMap.id : R →ₗ[R] R)
  f1 := LinearMap.coprod (LinearMap.id : R →ₗ[R] R) (rMul (X : R))
  comm := fun (z : Loc (R × R)) => by
    let rid := TensorProduct.rid R L
    have hcop : ∀ w : Loc (R × R),
        locMap (LinearMap.coprod (rMul (X : R)) (LinearMap.id : R →ₗ[R] R)) w =
          locMap (rMul (X : R)) (locMap (LinearMap.fst R R R) w) +
          locMap (LinearMap.id : R →ₗ[R] R) (locMap (LinearMap.snd R R R) w) := by
      intro w
      rw [← LinearMap.comp_apply, ← locMap_comp, ← LinearMap.comp_apply, ← locMap_comp,
        ← locMap_add]
      rfl
    change rid.symm (zpowX (n + 1) * invL (rid
        (locMap (LinearMap.coprod (rMul (X : R)) (LinearMap.id : R →ₗ[R] R)) z))) =
      locMap (LinearMap.coprod (LinearMap.id : R →ₗ[R] R) (rMul (X : R)))
        (locMap (LinearMap.inl R R R)
           (rid.symm (zpowX n * invL (rid (locMap (LinearMap.fst R R R) z)))) +
         locMap (LinearMap.inr R R R)
           (rid.symm (zpowX n * invL (rid (locMap (LinearMap.snd R R R) z)))))
    let c1 : R × R →ₗ[R] R := LinearMap.coprod (LinearMap.id : R →ₗ[R] R) (rMul (X : R))
    have hc1 : ∀ u : Loc R, locMap c1 (locMap (LinearMap.inl R R R) u) = u := fun u => by
      rw [← LinearMap.comp_apply, ← locMap_comp]
      have : c1.comp (LinearMap.inl R R R) = LinearMap.id :=
        LinearMap.ext fun p => by change p + (X : R) * 0 = p; rw [mul_zero, add_zero]
      rw [this, locMap_id]; rfl
    have hc2 : ∀ u : Loc R, locMap c1 (locMap (LinearMap.inr R R R) u) =
        locMap (rMul (X : R)) u := fun u => by
      rw [← LinearMap.comp_apply, ← locMap_comp]
      have : c1.comp (LinearMap.inr R R R) = rMul (X : R) :=
        LinearMap.ext fun p => by change (0 : R) + rMul (X : R) p = rMul (X : R) p; exact zero_add _
      rw [this]
    have hx : algebraMap R L (X : R) = xL := rfl
    rw [hcop, map_add (locMap c1), hc1, hc2]
    apply rid.injective
    rw [rid.apply_symm_apply, map_add rid, map_add rid, rid_locMap_mul, rid_locMap_mul,
      locMap_id, LinearMap.id_apply, rid.apply_symm_apply, rid.apply_symm_apply,
      map_add invL, mul_add, map_mul invL, hx, invL_xL, zpowX_add, zpowX_one]
    congr 1
    · calc
        zpowX n * xL * (xInvL * invL (rid (locMap (LinearMap.fst R R R) z)))
            = zpowX n * (xL * xInvL) * invL (rid (locMap (LinearMap.fst R R R) z)) := by ring
        _ = zpowX n * invL (rid (locMap (LinearMap.fst R R R) z)) := by
            rw [xL_mul_xInvL, mul_one]
    · ring

private noncomputable def eulerIn (n : ℤ) : lineBundleB (n - 1) ⟶ eulerObj n :=
  ObjectProperty.homMk (eulerInHom n)

private noncomputable def eulerOut (n : ℤ) : eulerObj n ⟶ lineBundleB (n + 1) :=
  ObjectProperty.homMk (eulerOutHom n)

private lemma euler_comp (n : ℤ) :
    VecB.ι.map (eulerIn n) ≫ VecB.ι.map (eulerOut n) = 0 :=
  cohHom_ext
    (LinearMap.ext fun p : R => by change (X : R) * p + -(X : R) * p = 0; ring)
    (LinearMap.ext fun p : R => by change (X : R) * p + (X : R) * (-p) = 0; ring)

private lemma euler_shortExact (n : ℤ) :
    (ShortComplex.mk (VecB.ι.map (eulerIn n)) (VecB.ι.map (eulerOut n))
      (euler_comp n)).ShortExact :=
  shortExact_of_exact (euler_comp n)
    (fun (_ _ : R) h => congr_arg Prod.fst h)
    (fun (_ _ : R) h => neg_injective (congr_arg Prod.snd h))
    (fun r : R => ⟨((0 : R), r), by change (X : R) * 0 + r = r; ring⟩)
    (fun r : R => ⟨(r, (0 : R)), by change r + (X : R) * 0 = r; ring⟩)
    (fun (p : R × R) =>
      ⟨fun h => ⟨p.1, Prod.ext rfl (by
        have hq : (X : R) * p.1 + p.2 = 0 := h
        change -(X : R) * p.1 = p.2; linear_combination -hq)⟩,
       fun ⟨(q : R), hq⟩ => by
        have h1 : q = p.1 := congr_arg Prod.fst hq
        have h2 : -(X : R) * q = p.2 := congr_arg Prod.snd hq
        change (X : R) * p.1 + p.2 = 0; rw [← h1, ← h2]; ring⟩)
    (fun (p : R × R) =>
      ⟨fun h => ⟨-p.2, Prod.ext
        (by have hq : p.1 + (X : R) * p.2 = 0 := h
            change (X : R) * (-p.2) = p.1; linear_combination -hq)
        (by change -(-p.2) = p.2; ring)⟩,
       fun ⟨(q : R), hq⟩ => by
        have h1 : (X : R) * q = p.1 := congr_arg Prod.fst hq
        have h2 : -q = p.2 := congr_arg Prod.snd hq
        change p.1 + (X : R) * p.2 = 0; rw [← h1, ← h2]; ring⟩)

private noncomputable def globalSectionHom (k : ℕ) (j : Fin (k + 1)) :
    lineBundle 0 ⟶ lineBundle k where
  f0 := rMul ((X : R) ^ j.1)
  f1 := rMul ((X : R) ^ (k - j.1))
  comm := fun (z : Loc R) => by
    let rid := TensorProduct.rid R L
    have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    apply rid.injective
    change rid (rid.symm (zpowX k * invL (rid (locMap (rMul ((X : R) ^ j.1)) z)))) =
      rid (locMap (rMul ((X : R) ^ (k - j.1)))
        (rid.symm (zpowX 0 * invL (rid z))))
    have hz0 : zpowX 0 = 1 := rfl
    have hx : algebraMap R L (X : R) = xL := rfl
    rw [rid.apply_symm_apply, rid_locMap_mul, rid_locMap_mul, rid.apply_symm_apply,
      map_mul invL, map_pow, map_pow, map_pow, hx, invL_xL, zpowX_nat, hz0, one_mul]
    have hpow : ∀ m : ℕ, m ≤ k → xL ^ k * xInvL ^ m = xL ^ (k - m) := fun m hm => by
      have hsp : k = k - m + m := (Nat.sub_add_cancel hm).symm
      calc
        xL ^ k * xInvL ^ m = xL ^ (k - m + m) * xInvL ^ m := by rw [← hsp]
        _ = xL ^ (k - m) := by rw [pow_add, mul_assoc, ← mul_pow, xL_mul_xInvL, one_pow, mul_one]
    rw [← mul_assoc, hpow j.1 hj]

private noncomputable def globalSection (k : ℕ) (j : Fin (k + 1)) :
    lineBundleB 0 ⟶ lineBundleB k :=
  ObjectProperty.homMk (globalSectionHom k j)

private lemma globalSection_linearIndependent (k : ℕ) :
    LinearIndependent ℂ (globalSection k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : (∑ j : Fin (k + 1), c j • globalSection k j).hom.f0 (1 : R) = 0 := by
    rw [hc]; rfl
  have hpoly : ∑ j : Fin (k + 1), C (c j) * (X : R) ^ j.1 = 0 := by
    have hpush : ∀ s : Finset (Fin (k + 1)),
        (∑ j ∈ s, c j • globalSection k j).hom.f0 (1 : R) =
        ∑ j ∈ s, C (c j) * (X : R) ^ j.1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert j s hjs ih =>
        rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
        let rest : R := (∑ i ∈ s, c i • globalSection k i).hom.f0 (1 : R)
        have hstep : (c j • globalSection k j + ∑ i ∈ s, c i • globalSection k i).hom.f0 (1 : R) =
            C (c j) * ((X : R) ^ j.1 * (1 : R)) + rest := rfl
        rw [hstep, mul_one]; exact congr_arg (C (c j) * (X : R) ^ j.1 + ·) ih
    exact (hpush Finset.univ).symm.trans h0
  intro j
  have hcj := congr_arg (fun p : R => p.coeff j.1) hpoly
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    coeff_zero] at hcj
  rw [Finset.sum_eq_single j] at hcj
  · simpa using hcj
  · intro i _ hij; exact if_neg (Fin.val_ne_of_ne hij.symm)
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma fgMod_shortExact_finrank {U V W : FGModuleCat.{0} ℂ} {f : U ⟶ V} {g : V ⟶ W}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact) :
    Module.finrank ℂ U.obj + Module.finrank ℂ W.obj = Module.finrank ℂ V.obj := by
  have : Mono f := h.mono_f
  have : Epi g := h.epi_g
  let G : FGModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℂ := forget₂ (FGModuleCat.{0} ℂ) (ModuleCat.{0} ℂ)
  have hse : ((ShortComplex.mk f g w).map G).ShortExact := h.map G
  have hfi : Function.Injective f.hom.hom :=
    (ModuleCat.mono_iff_injective (G.map f)).mp hse.mono_f
  have hgs : Function.Surjective g.hom.hom :=
    (ModuleCat.epi_iff_surjective (G.map g)).mp hse.epi_g
  have hex : Function.Exact f.hom.hom g.hom.hom :=
    LinearMap.exact_iff.mpr hse.exact.moduleCat_range_eq_ker.symm
  have hkr : Module.finrank ℂ (LinearMap.ker g.hom.hom) = Module.finrank ℂ U.obj := by
    rw [LinearMap.exact_iff.mp hex]
    exact LinearMap.finrank_range_of_inj hfi
  have hrng : Module.finrank ℂ (LinearMap.range g.hom.hom) = Module.finrank ℂ W.obj :=
    (LinearEquiv.ofTop (LinearMap.range g.hom.hom) (LinearMap.range_eq_top.mpr hgs)).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker g.hom.hom
  omega

private lemma fgMod_eulerObj_finrank (F : VecB.FullSubcategory ⥤ FGModuleCat.{0} ℂ)
    [F.Additive] (n : ℤ) :
    Module.finrank ℂ (F.obj (eulerObj n)).obj =
      2 * Module.finrank ℂ (F.obj (lineBundleB n)).obj := by
  let inlB : lineBundleB n ⟶ eulerObj n :=
    ObjectProperty.homMk (biprodData (lineBundle n) (lineBundle n)).bicone.inl
  let inrB : lineBundleB n ⟶ eulerObj n :=
    ObjectProperty.homMk (biprodData (lineBundle n) (lineBundle n)).bicone.inr
  let fstB : eulerObj n ⟶ lineBundleB n :=
    ObjectProperty.homMk (biprodData (lineBundle n) (lineBundle n)).bicone.fst
  let sndB : eulerObj n ⟶ lineBundleB n :=
    ObjectProperty.homMk (biprodData (lineBundle n) (lineBundle n)).bicone.snd
  have h11 : F.map inlB ≫ F.map fstB = 𝟙 _ := by
    rw [← F.map_comp]; exact F.map_id _
  have h12 : F.map inlB ≫ F.map sndB = 0 := by
    rw [← F.map_comp]; exact F.map_zero _ _
  have h21 : F.map inrB ≫ F.map fstB = 0 := by
    rw [← F.map_comp]; exact F.map_zero _ _
  have h22 : F.map inrB ≫ F.map sndB = 𝟙 _ := by
    rw [← F.map_comp]; exact F.map_id _
  have htot : F.map fstB ≫ F.map inlB + F.map sndB ≫ F.map inrB = 𝟙 (F.obj (eulerObj n)) := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, ← F.map_id]
    congr 1
    exact ObjectProperty.hom_ext _
      (cohHom_ext (LinearMap.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2))
        (LinearMap.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2)))
  let f1 := (F.map fstB).hom.hom
  let f2 := (F.map sndB).hom.hom
  let i1 := (F.map inlB).hom.hom
  let i2 := (F.map inrB).hom.hom
  let e : (F.obj (eulerObj n)).obj ≃ₗ[ℂ]
      ((F.obj (lineBundleB n)).obj × (F.obj (lineBundleB n)).obj) :=
    { toFun := fun v => (f1 v, f2 v)
      map_add' := fun x y => by simp only [map_add]; rfl
      map_smul' := fun c x => by simp only [map_smul]; rfl
      invFun := fun p => i1 p.1 + i2 p.2
      left_inv := fun v => LinearMap.congr_fun (congr_arg (fun h : F.obj (eulerObj n) ⟶ F.obj (eulerObj n) => h.hom.hom) htot) v
      right_inv := fun p => Prod.ext
        (by
          dsimp only
          rw [map_add]
          have a1 : f1 (i1 p.1) = p.1 :=
            LinearMap.congr_fun (congr_arg (fun h : F.obj (lineBundleB n) ⟶ F.obj (lineBundleB n) => h.hom.hom) h11) p.1
          have a2 : f1 (i2 p.2) = 0 :=
            LinearMap.congr_fun (congr_arg (fun h : F.obj (lineBundleB n) ⟶ F.obj (lineBundleB n) => h.hom.hom) h21) p.2
          rw [a1, a2, add_zero])
        (by
          dsimp only
          rw [map_add]
          have a1 : f2 (i1 p.1) = 0 :=
            LinearMap.congr_fun (congr_arg (fun h : F.obj (lineBundleB n) ⟶ F.obj (lineBundleB n) => h.hom.hom) h12) p.1
          have a2 : f2 (i2 p.2) = p.2 :=
            LinearMap.congr_fun (congr_arg (fun h : F.obj (lineBundleB n) ⟶ F.obj (lineBundleB n) => h.hom.hom) h22) p.2
          rw [a1, a2, zero_add]) }
  rw [e.finrank_eq, Module.finrank_prod]
  omega

private lemma not_admitsExactFaithful : ¬ AdmitsExactFaithfulFunctor VecB := by
  rintro ⟨F, hAdd, hLin, hFaith, hEx⟩
  let d : ℤ → ℕ := fun n => Module.finrank ℂ (F.obj (lineBundleB n)).obj
  have hrec : ∀ n : ℤ, d (n - 1) + d (n + 1) = 2 * d n := by
    intro n
    obtain ⟨_, hse⟩ := hEx _ _ _ (eulerIn n) (eulerOut n) (euler_comp n) (euler_shortExact n)
    have h1 := fgMod_shortExact_finrank hse
    have h2 := fgMod_eulerObj_finrank F n
    exact h1.trans h2
  have hstep : ∀ n : ℤ, (d (n + 1) : ℤ) - (d n : ℤ) = (d n : ℤ) - (d (n - 1) : ℤ) := by
    intro n; have := hrec n; omega
  have hdiff : ∀ m : ℕ, (d ((m : ℤ) + 1) : ℤ) - (d (m : ℤ) : ℤ) = (d 1 : ℤ) - (d 0 : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hs := hstep ((m : ℤ) + 1)
      rw [show ((m : ℤ) + 1) - 1 = (m : ℤ) by ring] at hs
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
      exact hs.trans ih
  have hdiff_neg : ∀ m : ℕ,
      (d (-(m : ℤ)) : ℤ) - (d (-(m : ℤ) - 1) : ℤ) = (d 1 : ℤ) - (d 0 : ℤ) := by
    intro m
    induction m with
    | zero =>
      have hs := hstep 0
      simpa using hs.symm
    | succ m ih =>
      have hs := hstep (-(m : ℤ) - 1)
      rw [show (-(m : ℤ) - 1) + 1 = -(m : ℤ) by ring] at hs
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring,
          show -((m : ℤ) + 1) = -(m : ℤ) - 1 by ring]
      exact hs.symm.trans ih
  have hnat_pos : ∀ m : ℕ, (d (m : ℤ) : ℤ) = (d 0 : ℤ) + (m : ℤ) * ((d 1 : ℤ) - (d 0 : ℤ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hd := hdiff m
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
      linarith only [ih, hd]
  have hnat_neg : ∀ m : ℕ, (d (-(m : ℤ)) : ℤ) = (d 0 : ℤ) - (m : ℤ) * ((d 1 : ℤ) - (d 0 : ℤ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hd := hdiff_neg m
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring,
          show -((m : ℤ) + 1) = -(m : ℤ) - 1 by ring]
      linarith only [ih, hd]
  have hconst : ∀ m : ℕ, d (m : ℤ) = d 0 := by
    set s : ℤ := (d 1 : ℤ) - (d 0 : ℤ)
    have hpos : (0 : ℤ) ≤ (d 0 : ℤ) + ((d 0 + 1 : ℕ) : ℤ) * s := by
      rw [← hnat_pos (d 0 + 1)]; exact Nat.cast_nonneg _
    have hneg : (0 : ℤ) ≤ (d 0 : ℤ) - ((d 0 + 1 : ℕ) : ℤ) * s := by
      rw [← hnat_neg (d 0 + 1)]; exact Nat.cast_nonneg _
    have hc : (1 : ℤ) ≤ (d 0 : ℤ) + 1 := by omega
    have hcast : ((d 0 + 1 : ℕ) : ℤ) = (d 0 : ℤ) + 1 := by push_cast; ring
    rw [hcast] at hpos hneg
    have hs0 : s = 0 := by
      by_cases h1 : 1 ≤ s
      · nlinarith
      · by_cases h2 : s ≤ -1
        · nlinarith
        · omega
    intro m
    have hm := hnat_pos m
    change (d (m : ℤ) : ℤ) = (d 0 : ℤ) + (m : ℤ) * s at hm
    rw [hs0, mul_zero, add_zero] at hm
    exact Int.ofNat.inj hm
  let k : ℕ := d 0 * d 0
  let homEquiv : (lineBundleB 0 ⟶ lineBundleB k) ≃ₗ[ℂ] (lineBundle 0 ⟶ lineBundle k) :=
    { toFun := fun f => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ObjectProperty.homMk f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℂ (lineBundle 0 ⟶ lineBundle k) :=
    finDim_hom_cohP1 (lineBundle 0) (lineBundle k)
  have : FiniteDimensional ℂ (lineBundleB 0 ⟶ lineBundleB k) :=
    Module.Finite.equiv homEquiv.symm
  have hlow : k + 1 ≤ Module.finrank ℂ (lineBundleB 0 ⟶ lineBundleB k) := by
    have := (globalSection_linearIndependent k).fintype_card_le_finrank
    simpa [Fintype.card_fin] using this
  let mapLin : (lineBundleB 0 ⟶ lineBundleB k) →ₗ[ℂ]
      ((F.obj (lineBundleB 0)).obj →ₗ[ℂ] (F.obj (lineBundleB k)).obj) :=
    { toFun := fun f => (F.map f).hom.hom
      map_add' := fun f g => by rw [F.map_add]; rfl
      map_smul' := fun c f => by rw [Functor.map_smul]; rfl }
  have hinj : Function.Injective mapLin := fun _ _ h =>
    F.map_injective (FGModuleCat.hom_ext h)
  have hup : Module.finrank ℂ (lineBundleB 0 ⟶ lineBundleB k) ≤ k := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_linearMap] at h1
    change _ ≤ d 0 * d (k : ℤ) at h1
    rw [hconst k] at h1
    exact h1
  omega

end Mo479600Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479600.main) := by
  intro hmain
  exact Mo479600Disproof.not_admitsExactFaithful
    (hmain Mo479600Disproof.CohP1 Mo479600Disproof.finDim_hom_cohP1 Mo479600Disproof.VecB
      Mo479600Disproof.vecB_isFullAdditive Mo479600Disproof.vecB_hasFiniteBLength
      Mo479600Disproof.vecB_hasFunctorialFiltration)
