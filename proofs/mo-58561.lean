import OMAStatements.S_mo_58561
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct

open scoped TensorProduct BigOperators
open Coalgebra WithConv
open OMA.S_mo_58561

namespace OMA.Mo58561

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem coord_ext {S : Type*} [CommRing S] [Algebra R S]
    {f g : CoordRingGL R n →ₐ[R] S}
    (h : ∀ i j, f (coord R n i j) = g (coord R n i j)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (detPoly R n))
  apply MvPolynomial.ringHom_ext
  · intro r
    change f (algebraMap R (CoordRingGL R n) r) = g (algebraMap R (CoordRingGL R n) r)
    rw [f.commutes, g.commutes]
  · intro p
    exact h p.1 p.2

private theorem counit_coord (i j : Fin n) :
    counit (R := R) (coord R n i j) = if i = j then 1 else 0 := by
  change glCounitAlgHom R n (coord R n i j) = _
  simp [glCounitAlgHom, coord, IsLocalization.Away.lift_eq]

private theorem comul_coord (i j : Fin n) :
    comul (R := R) (coord R n i j) =
      ∑ k : Fin n, coord R n i k ⊗ₜ[R] coord R n k j := by
  change glComulAlgHom R n (coord R n i j) = _
  simp [glComulAlgHom, coord, IsLocalization.Away.lift_eq]

private theorem counit_gen (A : Matrix (Fin n) (Fin n) R) :
    counit (R := R) (UniversalEnvelopingAlgebra.ι R A) = 0 := by
  change uglCounitAlgHom R n (UniversalEnvelopingAlgebra.ι R A) = _
  simp [uglCounitAlgHom]

private theorem comul_gen (A : Matrix (Fin n) (Fin n) R) :
    comul (R := R) (UniversalEnvelopingAlgebra.ι R A) =
      UniversalEnvelopingAlgebra.ι R A ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R A := by
  change uglComulAlgHom R n (UniversalEnvelopingAlgebra.ι R A) = _
  simp [uglComulAlgHom]

private def jetOf (d : CoordRingGL R n →ₗ[R] R) (h1 : d 1 = 0)
    (hm : ∀ x y, d (x * y) = counit (R := R) x * d y + d x * counit (R := R) y) :
    CoordRingGL R n →ₐ[R] TrivSqZeroExt R R where
  toFun x := ⟨counit (R := R) x, d x⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [h1]
  map_add' x y := by
    rw [map_add, map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact Bialgebra.counit_mul x y
    · exact hm x y
  commutes' r := by
    have h : d (algebraMap R (CoordRingGL R n) r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    ext
    · change counit (R := R) (algebraMap R (CoordRingGL R n) r) = r
      exact (glCounitAlgHom R n).commutes r
    · exact h

private theorem deriv_ext {f g : CoordRingGL R n →ₗ[R] R} (f1 : f 1 = 0) (g1 : g 1 = 0)
    (fm : ∀ x y, f (x * y) = counit (R := R) x * f y + f x * counit (R := R) y)
    (gm : ∀ x y, g (x * y) = counit (R := R) x * g y + g x * counit (R := R) y)
    (h : ∀ i j, f (coord R n i j) = g (coord R n i j)) : f = g := by
  have he : jetOf f f1 fm = jetOf g g1 gm := coord_ext (fun i j => by
    change (⟨_, _⟩ : TrivSqZeroExt R R) = ⟨_, _⟩
    rw [h i j])
  ext x
  exact congrArg (fun F : CoordRingGL R n →ₐ[R] TrivSqZeroExt R R => (F x).snd) he

private def jet (A : Matrix (Fin n) (Fin n) R) : CoordRingGL R n →ₐ[R] TrivSqZeroExt R R :=
  let φ : MvPolynomial (Fin n × Fin n) R →ₐ[R] TrivSqZeroExt R R :=
    MvPolynomial.aeval (fun p => ⟨if p.1 = p.2 then 1 else 0, A p.1 p.2⟩)
  have hu : IsUnit (φ (detPoly R n)) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    let fst : TrivSqZeroExt R R →+* R :=
      { toFun := TrivSqZeroExt.fst
        map_one' := rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    have h := RingHom.map_det (fst.comp φ.toRingHom)
      (Matrix.of fun i j : Fin n => MvPolynomial.X (R := R) (i, j))
    change IsUnit ((fst.comp φ.toRingHom) (Matrix.of fun i j => MvPolynomial.X (i, j)).det)
    rw [h]
    have hm : (Matrix.of (fun i j : Fin n => MvPolynomial.X (R := R) (i, j))).map
        (fst.comp φ.toRingHom) = (1 : Matrix (Fin n) (Fin n) R) := by
      ext i j
      change (fst (φ (MvPolynomial.X (i, j)))) = _
      rw [show φ (MvPolynomial.X (i, j)) = ⟨if i = j then 1 else 0, A i j⟩ from
        MvPolynomial.aeval_X _ _, Matrix.one_apply]
      rfl
    change IsUnit ((Matrix.of (fun i j : Fin n => MvPolynomial.X (R := R) (i, j))).map
      (fst.comp φ.toRingHom)).det
    rw [hm, Matrix.det_one]
    exact isUnit_one
  { toRingHom := IsLocalization.Away.lift (detPoly R n) hu
    commutes' := fun r => by
      change IsLocalization.Away.lift (detPoly R n) hu
        (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (MvPolynomial.C r)) = _
      rw [IsLocalization.Away.lift_eq]
      exact φ.commutes r }

private theorem jet_coord (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    jet A (coord R n i j) = ⟨if i = j then 1 else 0, A i j⟩ := by
  simp only [jet, coord, AlgHom.coe_mk, IsLocalization.Away.lift_eq]
  exact MvPolynomial.aeval_X _ _

private theorem jet_fst (A : Matrix (Fin n) (Fin n) R) (x : CoordRingGL R n) :
    (jet A x).fst = counit (R := R) x := by
  let fst : TrivSqZeroExt R R →ₐ[R] R :=
    { toFun := TrivSqZeroExt.fst
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have h : fst.comp (jet A) = glCounitAlgHom R n := coord_ext (fun i j => by
    change (jet A (coord R n i j)).fst = counit (R := R) (coord R n i j)
    rw [jet_coord, counit_coord]
    rfl)
  exact DFunLike.congr_fun h x

private def deriv (A : Matrix (Fin n) (Fin n) R) : CoordRingGL R n →ₗ[R] R where
  toFun x := (jet A x).snd
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' r x := by simp [TrivSqZeroExt.snd_smul]

private theorem deriv_coord (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    deriv A (coord R n i j) = A i j := by
  change (jet A (coord R n i j)).snd = _
  rw [jet_coord]
  rfl

private theorem deriv_one (A : Matrix (Fin n) (Fin n) R) : deriv A 1 = 0 := by
  change (jet A 1).snd = 0
  rw [map_one]
  rfl

private theorem deriv_mul (A : Matrix (Fin n) (Fin n) R) (x y : CoordRingGL R n) :
    deriv A (x * y) = counit (R := R) x * deriv A y + deriv A x * counit (R := R) y := by
  change (jet A (x * y)).snd =
    counit (R := R) x * (jet A y).snd + (jet A x).snd * counit (R := R) y
  rw [map_mul, TrivSqZeroExt.snd_mul, jet_fst, jet_fst]
  rfl

private theorem conv_one_eval {C : Type*} [AddCommGroup C] [Module R C] [Coalgebra R C]
    (x : C) : (1 : WithConv (C →ₗ[R] R)).ofConv x = counit (R := R) x := by
  simp

private theorem conv_mul_one_eval {C : Type*} [Ring C] [Bialgebra R C]
    (f g : WithConv (C →ₗ[R] R)) :
    (f * g).ofConv 1 = f.ofConv 1 * g.ofConv 1 := by
  rw [LinearMap.convMul_apply, Bialgebra.comul_one]
  rfl

private theorem conv_deriv (f g : CoordRingGL R n →ₗ[R] R)
    (hf : ∀ x y, f (x * y) = counit (R := R) x * f y + f x * counit (R := R) y)
    (hg : ∀ x y, g (x * y) = counit (R := R) x * g y + g x * counit (R := R) y)
    (x y : CoordRingGL R n) :
    (toConv f * toConv g).ofConv (x * y) =
      counit (R := R) x * (toConv f * toConv g).ofConv y +
        (toConv f * toConv g).ofConv x * counit (R := R) y +
        f x * g y + g x * f y := by
  let a := Coalgebra.Repr.arbitrary R x
  let b := Coalgebra.Repr.arbitrary R y
  let e : WithConv (CoordRingGL R n →ₗ[R] R) := 1
  have he (z : CoordRingGL R n) : e.ofConv z = counit (R := R) z := conv_one_eval z
  have h (u v w z : CoordRingGL R n) :
      f (u * v) * g (w * z) =
        (e.ofConv u * e.ofConv w) * (f v * g z) +
        (f u * g w) * (e.ofConv v * e.ofConv z) +
        (f u * e.ofConv w) * (e.ofConv v * g z) +
        (e.ofConv u * g w) * (f v * e.ofConv z) := by
    simp only [hf, hg, he]
    ring
  calc
    _ = ∑ i ∈ a.index, ∑ j ∈ b.index, f (a.left i * b.left j) * g (a.right i * b.right j) := by
      rw [(a.mul b).convMul_apply]
      exact Finset.sum_product _ _ _
    _ = ((e * e).ofConv x) * ((toConv f * toConv g).ofConv y) +
          ((toConv f * toConv g).ofConv x) * ((e * e).ofConv y) +
          ((toConv f * e).ofConv x) * ((e * toConv g).ofConv y) +
          ((e * toConv g).ofConv x) * ((toConv f * e).ofConv y) := by
      simp only [h, a.convMul_apply, b.convMul_apply, Finset.sum_add_distrib, Finset.sum_mul_sum]
    _ = _ := by simp [e]

local instance : LieRing (WithConv (CoordRingGL R n →ₗ[R] R)) := LieRing.ofAssociativeRing

private def lieDeriv : Matrix (Fin n) (Fin n) R →ₗ⁅R⁆
    WithConv (CoordRingGL R n →ₗ[R] R) where
  toFun A := toConv (deriv A)
  map_add' A B := by
    change toConv (deriv (A + B)) = toConv (deriv A + deriv B)
    congr 1
    apply deriv_ext (deriv_one _) (by simp [deriv_one]) (deriv_mul _)
    · intro x y
      simp only [LinearMap.add_apply, deriv_mul]
      ring
    · intro i j
      simp [deriv_coord]
  map_smul' r A := by
    change toConv (deriv (r • A)) = toConv (r • deriv A)
    congr 1
    apply deriv_ext (deriv_one _) (by simp [deriv_one]) (deriv_mul _)
    · intro x y
      simp only [LinearMap.smul_apply, deriv_mul, smul_eq_mul]
      ring
    · intro i j
      simp [deriv_coord, Matrix.smul_apply]
  map_lie' {A B} := by
    let f := toConv (deriv A)
    let g := toConv (deriv B)
    change toConv (deriv (A * B - B * A)) = toConv ((f * g).ofConv - (g * f).ofConv)
    congr 1
    apply deriv_ext (deriv_one _) ?_ (deriv_mul _)
    · intro x y
      simp only [LinearMap.sub_apply, f, g, conv_deriv (deriv A) (deriv B) (deriv_mul A) (deriv_mul B),
        conv_deriv (deriv B) (deriv A) (deriv_mul B) (deriv_mul A)]
      ring
    · intro i j
      simp only [deriv_coord, LinearMap.sub_apply, f, g, LinearMap.convMul_apply, comul_coord,
        map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, Matrix.sub_apply, Matrix.mul_apply]
    · rw [LinearMap.sub_apply, conv_mul_one_eval, conv_mul_one_eval]
      simp [f, g, deriv_one]

private def pairingHom : Ugl R n →ₐ[R] WithConv (CoordRingGL R n →ₗ[R] R) :=
  UniversalEnvelopingAlgebra.lift R lieDeriv

private def pairing : Ugl R n →ₗ[R] CoordRingGL R n →ₗ[R] R :=
  (WithConv.linearEquiv R _).toLinearMap ∘ₗ pairingHom.toLinearMap

private theorem pairing_gen (A : Matrix (Fin n) (Fin n) R) :
    pairing (UniversalEnvelopingAlgebra.ι R A) = deriv A := by
  change (pairingHom (R := R) (n := n) (UniversalEnvelopingAlgebra.ι R A)).ofConv = _
  rw [pairingHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem pair_tmul {H L : Type*} [AddCommGroup H] [Module R H]
    [AddCommGroup L] [Module R L] (B : H →ₗ[R] L →ₗ[R] R) (u v : H) (x y : L) :
    pairTensor B (u ⊗ₜ[R] v) (x ⊗ₜ[R] y) = B u x * B v y := rfl

private theorem pair_left {H L : Type*} [AddCommGroup H] [Module R H]
    [AddCommGroup L] [Module R L] [CoalgebraStruct R L]
    (B : H →ₗ[R] L →ₗ[R] R) (u v : H) (x : L) :
    pairTensor B (u ⊗ₜ[R] v) (comul (R := R) x) =
      (toConv (B u) * toConv (B v)).ofConv x := by
  rw [LinearMap.convMul_apply]
  generalize comul (R := R) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp [ha, hb]

private theorem pairing_one_left (x : CoordRingGL R n) :
    pairing (R := R) (n := n) 1 x = counit (R := R) x := by
  change (pairingHom (R := R) (n := n) 1).ofConv x = _
  rw [map_one, conv_one_eval]

private theorem pairing_mul_left (u v : Ugl R n) (x : CoordRingGL R n) :
    pairing (u * v) x = pairTensor pairing (u ⊗ₜ[R] v) (comul (R := R) x) := by
  rw [pair_left]
  change (pairingHom (R := R) (n := n) (u * v)).ofConv x = _
  rw [map_mul]
  rfl

private theorem ext_ugl {S : Type*} [Ring S] [Algebra R S]
    {f g : Ugl R n →ₐ[R] S} (h : ∀ A : Matrix (Fin n) (Fin n) R,
      f (UniversalEnvelopingAlgebra.ι R A) = g (UniversalEnvelopingAlgebra.ι R A)) : f = g := by
  let _ : LieRing S := LieRing.ofAssociativeRing
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  exact h

private theorem pairing_one_right (u : Ugl R n) :
    pairing u 1 = counit (R := R) u := by
  let ev : WithConv (CoordRingGL R n →ₗ[R] R) →ₐ[R] R :=
    { toFun := fun f => f.ofConv 1
      map_one' := by simp
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := conv_mul_one_eval
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        change r * (1 : WithConv (CoordRingGL R n →ₗ[R] R)).ofConv 1 = r
        simp }
  have h : ev.comp pairingHom = uglCounitAlgHom R n := ext_ugl (fun A => by
    change pairing (UniversalEnvelopingAlgebra.ι R A) 1 =
      counit (R := R) (UniversalEnvelopingAlgebra.ι R A)
    rw [pairing_gen, deriv_one, counit_gen])
  exact DFunLike.congr_fun h u

private theorem ugl_ind {P : Ugl R n → Prop}
    (hs : ∀ r : R, P (algebraMap R (Ugl R n) r))
    (hg : ∀ A : Matrix (Fin n) (Fin n) R, P (UniversalEnvelopingAlgebra.ι R A))
    (ha : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ a b, P a → P b → P (a * b))
    (u : Ugl R n) : P u := by
  obtain ⟨t, rfl⟩ := RingCon.mk'_surjective (UniversalEnvelopingAlgebra.ringCon R
    (Matrix (Fin n) (Fin n) R)) u
  change P (UniversalEnvelopingAlgebra.mkAlgHom R _ t)
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact hs r
  | ι A => exact hg A
  | add a b ia ib => rw [map_add]; exact ha _ _ ia ib
  | mul a b ia ib => rw [map_mul]; exact hm _ _ ia ib

private theorem left_sum (u v : Ugl R n) {x : CoordRingGL R n} {ι : Type*}
    (a : Coalgebra.Repr R x ι) :
    pairing (u * v) x = ∑ i ∈ a.index, pairing u (a.left i) * pairing v (a.right i) := by
  rw [pairing_mul_left, pair_left, a.convMul_apply]

private theorem right_sum {u : Ugl R n} {ι : Type*} (a : Coalgebra.Repr R u ι)
    (x y : CoordRingGL R n) :
    pairTensor pairing (comul (R := R) u) (x ⊗ₜ[R] y) =
      ∑ i ∈ a.index, pairing (a.left i) x * pairing (a.right i) y := by
  rw [← a.eq, map_sum]
  simp only [LinearMap.sum_apply, pair_tmul]

private theorem pairing_mul_right (u : Ugl R n) (x y : CoordRingGL R n) :
    pairing u (x * y) = pairTensor pairing (comul (R := R) u) (x ⊗ₜ[R] y) := by
  revert x y
  induction u using ugl_ind with
  | hs r =>
    intro x y
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul]
    simp only [LinearMap.smul_apply, pairing_one_left, Bialgebra.counit_mul, Bialgebra.comul_one]
    rw [Algebra.TensorProduct.one_def, pair_tmul, pairing_one_left, pairing_one_left]
  | hg A =>
    intro x y
    simp only [comul_gen, map_add, LinearMap.add_apply, pair_tmul, pairing_one_left,
      pairing_gen, deriv_mul]
    ring
  | ha a b ia ib =>
    intro x y
    simp only [map_add, LinearMap.add_apply, ia, ib]
  | hm u v hu hv =>
    intro x y
    let a := Coalgebra.Repr.arbitrary R x
    let b := Coalgebra.Repr.arbitrary R y
    let c := Coalgebra.Repr.arbitrary R u
    let d := Coalgebra.Repr.arbitrary R v
    rw [left_sum u v (a.mul b), right_sum (c.mul d)]
    change (∑ p ∈ a.index ×ˢ b.index,
      pairing u (a.left p.1 * b.left p.2) * pairing v (a.right p.1 * b.right p.2)) =
        ∑ p ∈ c.index ×ˢ d.index,
          pairing (c.left p.1 * d.left p.2) x * pairing (c.right p.1 * d.right p.2) y
    simp only [Finset.sum_product]
    simp only [hu, hv, right_sum c, right_sum d, left_sum _ _ a, left_sum _ _ b,
      Finset.sum_mul_sum]
    simp_rw [Finset.sum_comm (s := b.index) (t := c.index)]
    rw [Finset.sum_comm (s := a.index) (t := c.index)]
    apply Finset.sum_congr rfl
    intro k hk
    simp_rw [Finset.sum_comm (s := b.index) (t := d.index)]
    rw [Finset.sum_comm (s := a.index) (t := d.index)]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring

private theorem pairing_antipode (u : Ugl R n) (x : CoordRingGL R n) :
    pairing (HopfAlgebra.antipode R u) x = pairing u (HopfAlgebra.antipode R x) := by
  let F : (Ugl R n ⊗[R] CoordRingGL R n) →ₗ[R] R := TensorProduct.lift pairing
  let f := toConv F
  let l := toConv (F.comp (TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id))
  let r := toConv (F.comp (TensorProduct.map LinearMap.id (HopfAlgebra.antipode R)))
  have hl : l * f = 1 := by
    apply WithConv.ofConv_injective
    ext v y
    change (l * f).ofConv (v ⊗ₜ[R] y) =
      (1 : WithConv ((Ugl R n ⊗[R] CoordRingGL R n) →ₗ[R] R)).ofConv (v ⊗ₜ[R] y)
    let a := Coalgebra.Repr.arbitrary R v
    let b := Coalgebra.Repr.arbitrary R y
    rw [(a.tmul b).convMul_apply, conv_one_eval, TensorProduct.counit_tmul]
    change (∑ p ∈ a.index ×ˢ b.index,
      pairing (HopfAlgebra.antipode R (a.left p.1)) (b.left p.2) *
        pairing (a.right p.1) (b.right p.2)) = counit (R := R) y * counit (R := R) v
    simp_rw [Finset.sum_product, ← left_sum _ _ b, ← LinearMap.sum_apply, ← map_sum,
      HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit, Algebra.algebraMap_eq_smul_one,
      map_smul, LinearMap.smul_apply, smul_eq_mul, pairing_one_left]
    exact mul_comm _ _
  have hr : f * r = 1 := by
    apply WithConv.ofConv_injective
    ext v y
    change (f * r).ofConv (v ⊗ₜ[R] y) =
      (1 : WithConv ((Ugl R n ⊗[R] CoordRingGL R n) →ₗ[R] R)).ofConv (v ⊗ₜ[R] y)
    let a := Coalgebra.Repr.arbitrary R v
    let b := Coalgebra.Repr.arbitrary R y
    rw [(a.tmul b).convMul_apply, conv_one_eval, TensorProduct.counit_tmul]
    change (∑ p ∈ a.index ×ˢ b.index,
      pairing (a.left p.1) (b.left p.2) *
        pairing (a.right p.1) (HopfAlgebra.antipode R (b.right p.2))) =
          counit (R := R) y * counit (R := R) v
    rw [Finset.sum_product, Finset.sum_comm]
    simp_rw [← right_sum a, ← pairing_mul_right, ← map_sum,
      HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit, Algebra.algebraMap_eq_smul_one,
      map_smul, smul_eq_mul, pairing_one_right]
  have h : l = r := left_inv_eq_right_inv hl hr
  exact congrArg (fun z => z.ofConv (u ⊗ₜ[R] x)) h

private theorem pairing_unique (B : Ugl R n →ₗ[R] CoordRingGL R n →ₗ[R] R)
    (hB : IsHopfPairing B)
    (hg : ∀ (A : Matrix (Fin n) (Fin n) R) (i j : Fin n),
      B (UniversalEnvelopingAlgebra.ι R A) (coord R n i j) = A i j) :
    B = pairing := by
  let G : Ugl R n →ₐ[R] WithConv (CoordRingGL R n →ₗ[R] R) :=
    { toFun := fun u => toConv (B u)
      map_one' := by
        apply WithConv.ofConv_injective
        ext x
        rw [conv_one_eval]
        exact hB.map_one_left x
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun u v => by rw [map_add]; rfl
      map_mul' := fun u v => by
        apply WithConv.ofConv_injective
        ext x
        rw [← pair_left]
        exact hB.map_mul_left u v x
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]
        change r • toConv (B 1) = _
        congr 1
        apply WithConv.ofConv_injective
        ext x
        rw [conv_one_eval]
        exact hB.map_one_left x }
  have h : G = pairingHom := ext_ugl (fun A => by
    apply WithConv.ofConv_injective
    change B (UniversalEnvelopingAlgebra.ι R A) = pairing (UniversalEnvelopingAlgebra.ι R A)
    rw [pairing_gen]
    apply deriv_ext _ (deriv_one _) _ (deriv_mul _) (fun i j => (hg A i j).trans (deriv_coord A i j).symm)
    · rw [hB.map_one_right, counit_gen]
    · intro x y
      rw [hB.map_mul_right, comul_gen, map_add, LinearMap.add_apply, pair_tmul, pair_tmul,
        hB.map_one_left, hB.map_one_left, add_comm])
  ext u x
  exact congrArg (fun F : Ugl R n →ₐ[R] WithConv (CoordRingGL R n →ₗ[R] R) =>
    (F u).ofConv x) h

end
end OMA.Mo58561

open OMA.Mo58561

theorem OMA.solution : type_of% @OMA.S_mo_58561.main := by
  intro R _ n
  refine ⟨pairing, ⟨⟨pairing_one_left, pairing_one_right, pairing_mul_left,
    pairing_mul_right, pairing_antipode⟩, ?_⟩, ?_⟩
  · intro A i j
    rw [pairing_gen, deriv_coord]
  · intro B hB
    exact pairing_unique B hB.1 hB.2
