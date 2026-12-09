/-
Statement for mo-326918: Augmentation ideal and rho-isotypic spaces.
Source: https://mathoverflow.net/questions/326918
-/

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Hom.End
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace OMA.S_mo_326918

noncomputable section

/-- The augmentation homomorphism `R[H] →+* R` sending each group element to `1`. -/
def augHom (R : Type*) [CommRing R] (H : Type*) [Group H] :
    MonoidAlgebra R H →+* R :=
  MonoidAlgebra.liftNCRingHom (RingHom.id R) (1 : H →* R) (fun _ _ => Commute.all _ _)

/-- The trivial idempotent `e₁ = |Δ|⁻¹ ∑_{δ ∈ Δ} δ` in `ℤ_[p][Δ]` when `p ∤ |Δ|`. -/
def trivialIdem (p : ℕ) [Fact p.Prime] (Δ : Type*) [Group Δ] [Fintype Δ]
    (hcop : p.Coprime (Fintype.card Δ)) : MonoidAlgebra ℤ_[p] Δ :=
  let u : ℤ_[p]ˣ := (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)).unit
  ∑ δ : Δ, MonoidAlgebra.single δ ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])

/-- An element `e` of a ring is a primitive idempotent if `e² = e`, `e ≠ 0`, and `e` cannot
be decomposed as a sum of two nonzero orthogonal idempotents. -/
def IsPrimitiveIdem {A : Type*} [Ring A] (e : A) : Prop :=
  e * e = e ∧ e ≠ 0 ∧
    ∀ a b : A, a * a = a → b * b = b → a * b = 0 → a + b = e → a = 0 ∨ b = 0

/-- The canonical ring homomorphism `ℤ_[p][Gal(F/E)] →+* (ℤ/p^nℤ)[Gal(F/K)]` obtained by
reducing coefficients modulo `p^n` and embedding `Gal(F/E) ↪ Gal(F/K)`. -/
def padicToZModGroupHom (K E F : Type*) [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F) →+* MonoidAlgebra (ZMod (p ^ n)) (F ≃ₐ[K] F) :=
  MonoidAlgebra.liftNCRingHom
    ((MonoidAlgebra.singleOneRingHom (R := ZMod (p ^ n)) (M := F ≃ₐ[K] F)).comp
      (PadicInt.toZModPow n))
    ((MonoidAlgebra.of (ZMod (p ^ n)) (F ≃ₐ[K] F)).comp
      (AlgEquiv.restrictScalarsHom (R := K) (S := E) (A := F)))
    (fun c δ => by
      change Commute (MonoidAlgebra.single (1 : F ≃ₐ[K] F) (PadicInt.toZModPow n c))
        (MonoidAlgebra.single (δ.restrictScalars K) (1 : ZMod (p ^ n)))
      rw [Commute, SemiconjBy, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, mul_one, mul_one, one_mul])

/-- Global units of a number field `K`, written additively. -/
abbrev UnitAdd (K : Type*) [Field K] [NumberField K] : Type _ :=
  Additive (NumberField.RingOfIntegers K)ˣ

/-- The subgroup `k • M` of an additive abelian group `M`. -/
def nsmulSubgroup (M : Type*) [AddCommGroup M] (k : ℕ) : AddSubgroup M :=
  AddMonoidHom.range
    { toFun := fun x : M => k • x
      map_zero' := nsmul_zero k
      map_add' := fun x y => nsmul_add x y k }

/-- The quotient `𝓞_F^* / (𝓞_F^*)^{p^m}` (written additively). -/
abbrev UnitModPow (F : Type*) [Field F] [NumberField F] (p m : ℕ) : Type _ :=
  UnitAdd F ⧸ nsmulSubgroup (UnitAdd F) (p ^ m)

/-- Inclusion of global units `𝓞_K^* → 𝓞_F^*` induced by `algebraMap K F`. -/
def inclUnits (K F : Type*) [Field K] [Field F]
    [NumberField K] [NumberField F] [Algebra K F] :
    UnitAdd K →+ UnitAdd F where
  toFun u := Additive.ofMul
    (Units.map (NumberField.RingOfIntegers.mapRingHom (algebraMap K F)).toMonoidHom
      (Additive.toMul u))
  map_zero' := by
    rw [toMul_zero, map_one, ofMul_one]
  map_add' x y := by
    rw [toMul_add, map_mul, ofMul_mul]

/-- The Galois action of `δ ∈ Gal(F/E)` on `𝓞_F^*` (written additively). -/
def galActUnit (E F : Type*) [Field E] [Field F] [NumberField F] [Algebra E F]
    (δ : F ≃ₐ[E] F) : AddMonoid.End (UnitAdd F) where
  toFun u := Additive.ofMul
    (Units.map (NumberField.RingOfIntegers.mapRingHom (δ : F →+* F)).toMonoidHom
      (Additive.toMul u))
  map_zero' := by
    rw [toMul_zero, map_one, ofMul_one]
  map_add' x y := by
    rw [toMul_add, map_mul, ofMul_mul]

/-- Transition projection `𝓞_F^* / (𝓞_F^*)^{p^{m+1}} →+ 𝓞_F^* / (𝓞_F^*)^{p^m}`. -/
def projModPow (F : Type*) [Field F] [NumberField F] (p m : ℕ) :
    UnitModPow F p (m + 1) →+ UnitModPow F p m :=
  QuotientAddGroup.map
    (nsmulSubgroup (UnitAdd F) (p ^ (m + 1)))
    (nsmulSubgroup (UnitAdd F) (p ^ m))
    (AddMonoidHom.id (UnitAdd F))
    (by
      have hmul : ∀ (a b : ℕ) (x : UnitAdd F), (a * b) • x = a • (b • x) := fun a b x => by
        induction a with
        | zero => simp
        | succ a ih => rw [Nat.succ_mul, add_nsmul, add_nsmul, ih, one_nsmul]
      rintro y ⟨x, rfl⟩
      refine ⟨p • x, ?_⟩
      change (p ^ m) • (p • x) = (p ^ (m + 1)) • x
      rw [pow_succ, hmul])

/-- Action of `ZMod k` on an additive abelian group killed by `k`. -/
def zmodEnd (M : Type*) [AddCommGroup M] (k : ℕ) [NeZero k]
    (hk : ∀ x : M, k • x = 0) : ZMod k →+* AddMonoid.End M :=
  have hmul : ∀ (a b : ℕ) (x : M), (a * b) • x = a • (b • x) := fun a b x => by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul, add_nsmul, add_nsmul, ih, one_nsmul]
  have hmod : ∀ (r : ℕ) (x : M), (r % k) • x = r • x := fun r x => by
    have hdiv : k * (r / k) + r % k = r := Nat.div_add_mod r k
    calc
      (r % k) • x = 0 + (r % k) • x := (zero_add _).symm
      _ = (r / k) • (k • x) + (r % k) • x := by rw [hk x, nsmul_zero]
      _ = ((r / k) * k) • x + (r % k) • x := by rw [hmul]
      _ = (k * (r / k) + r % k) • x := by rw [Nat.mul_comm, ← add_nsmul]
      _ = r • x := by rw [hdiv]
  { toFun := fun a =>
      { toFun := fun x => a.val • x
        map_zero' := nsmul_zero _
        map_add' := fun x y => nsmul_add x y _ }
    map_zero' := by
      ext x
      change (0 : ZMod k).val • x = 0
      simp
    map_one' := by
      ext x
      change (1 : ZMod k).val • x = x
      have h1 : (1 : ZMod k).val = 1 % k := by
        simpa using ZMod.val_natCast k 1
      rw [h1, hmod, one_nsmul]
    map_add' := fun a b => by
      ext x
      change (a + b).val • x = a.val • x + b.val • x
      rw [ZMod.val_add, hmod, add_nsmul]
    map_mul' := fun a b => by
      ext x
      change (a * b).val • x = a.val • (b.val • x)
      rw [ZMod.val_mul, hmod, hmul] }

/-- Induced Galois action of `δ ∈ Gal(F/E)` on `𝓞_F^* / (𝓞_F^*)^{p^m}`. -/
def galActModPow (E F : Type*) [Field E] [Field F] [NumberField F] [Algebra E F]
    (p m : ℕ) : (F ≃ₐ[E] F) →* AddMonoid.End (UnitModPow F p m) where
  toFun δ :=
    QuotientAddGroup.map
      (nsmulSubgroup (UnitAdd F) (p ^ m))
      (nsmulSubgroup (UnitAdd F) (p ^ m))
      (galActUnit E F δ)
      (by
        rintro y ⟨x, rfl⟩
        exact ⟨galActUnit E F δ x, (map_nsmul (galActUnit E F δ) (p ^ m) x).symm⟩)
  map_one' := by
    ext x
    refine QuotientAddGroup.induction_on x (fun u => ?_)
    rfl
  map_mul' δ₁ δ₂ := by
    ext x
    refine QuotientAddGroup.induction_on x (fun u => ?_)
    rfl

/-- The action of `ℤ_[p][Gal(F/E)]` on `𝓞_F^* / (𝓞_F^*)^{p^m}`. -/
def actModPow (E F : Type*) [Field E] [Field F] [NumberField F] [Algebra E F]
    (p : ℕ) [Fact p.Prime] (m : ℕ) :
    MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F) →+* AddMonoid.End (UnitModPow F p m) :=
  letI : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  have hkill : ∀ x : UnitModPow F p m, (p ^ m) • x = 0 := fun x => by
    refine QuotientAddGroup.induction_on x (fun u => ?_)
    change (QuotientAddGroup.mk ((p ^ m) • u) : UnitModPow F p m) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨u, rfl⟩
  MonoidAlgebra.liftNCRingHom
    ((zmodEnd (UnitModPow F p m) (p ^ m) hkill).comp (PadicInt.toZModPow m))
    (galActModPow E F p m)
    (fun c δ => by
      rw [Commute, SemiconjBy]
      ext x
      change (PadicInt.toZModPow m c).val • (galActModPow E F p m δ x) =
        galActModPow E F p m δ ((PadicInt.toZModPow m c).val • x)
      exact (map_nsmul (galActModPow E F p m δ) (PadicInt.toZModPow m c).val x).symm)

/-- The `p`-adic completion `widehat(𝓞_F^*) = lim_m 𝓞_F^* / (𝓞_F^*)^{p^m}`. -/
structure PadicUnits (F : Type*) [Field F] [NumberField F] (p : ℕ) where
  val : ∀ m : ℕ, UnitModPow F p m
  compat : ∀ m : ℕ, projModPow F p m (val (m + 1)) = val m

instance (F : Type*) [Field F] [NumberField F] (p : ℕ) : AddCommGroup (PadicUnits F p) :=
  have hext : ∀ {a b : PadicUnits F p}, (∀ m, a.val m = b.val m) → a = b := fun {a b} h => by
    cases a; cases b; congr 1; exact funext h
  { add := fun x y => ⟨fun m => x.val m + y.val m, fun m => by rw [map_add, x.compat m, y.compat m]⟩
    zero := ⟨fun _ => 0, fun m => map_zero (projModPow F p m)⟩
    neg := fun x => ⟨fun m => -x.val m, fun m => by rw [map_neg, x.compat m]⟩
    sub := fun x y => ⟨fun m => x.val m - y.val m, fun m => by rw [map_sub, x.compat m, y.compat m]⟩
    nsmul := fun n x => ⟨fun m => n • x.val m, fun m => by rw [map_nsmul, x.compat m]⟩
    zsmul := fun z x => ⟨fun m => z • x.val m, fun m => by rw [map_zsmul, x.compat m]⟩
    nsmul_zero := fun x => hext fun m => AddMonoid.nsmul_zero (x.val m)
    nsmul_succ := fun n x => hext fun m => AddMonoid.nsmul_succ n (x.val m)
    zsmul_zero' := fun x => hext fun m => SubNegMonoid.zsmul_zero' (x.val m)
    zsmul_succ' := fun n x => hext fun m => SubNegMonoid.zsmul_succ' n (x.val m)
    zsmul_neg' := fun n x => hext fun m => SubNegMonoid.zsmul_neg' n (x.val m)
    sub_eq_add_neg := fun x y => hext fun m => SubNegMonoid.sub_eq_add_neg (x.val m) (y.val m)
    add_assoc := fun x y z => hext fun m => add_assoc (x.val m) (y.val m) (z.val m)
    zero_add := fun x => hext fun m => zero_add (x.val m)
    add_zero := fun x => hext fun m => add_zero (x.val m)
    neg_add_cancel := fun x => hext fun m => neg_add_cancel (x.val m)
    add_comm := fun x y => hext fun m => add_comm (x.val m) (y.val m) }

/-- The componentwise action of `ℤ_[p][Gal(F/E)]` on `widehat(𝓞_F^*)`. -/
def actPadic (E F : Type*) [Field E] [Field F] [NumberField F] [Algebra E F]
    (p : ℕ) [Fact p.Prime] (α : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F)) :
    AddMonoid.End (PadicUnits F p) :=
  have hmul_nsmul : ∀ (k a b : ℕ) (x : UnitModPow F p k),
      (a * b) • x = a • (b • x) := fun k a b x => by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul, add_nsmul, add_nsmul, ih, one_nsmul]
  have hkill : ∀ (k : ℕ) (x : UnitModPow F p k), (p ^ k) • x = 0 := fun k x => by
    refine QuotientAddGroup.induction_on x (fun u => ?_)
    change (QuotientAddGroup.mk ((p ^ k) • u) : UnitModPow F p k) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨u, rfl⟩
  have hmod : ∀ (k r : ℕ) (x : UnitModPow F p k), (r % p ^ k) • x = r • x := fun k r x => by
    have hdiv : p ^ k * (r / p ^ k) + r % p ^ k = r := Nat.div_add_mod r (p ^ k)
    calc
      (r % p ^ k) • x = 0 + (r % p ^ k) • x := (zero_add _).symm
      _ = (r / p ^ k) • ((p ^ k) • x) + (r % p ^ k) • x := by rw [hkill k x, nsmul_zero]
      _ = ((r / p ^ k) * p ^ k) • x + (r % p ^ k) • x := by rw [← hmul_nsmul]
      _ = (p ^ k * (r / p ^ k) + r % p ^ k) • x := by rw [Nat.mul_comm, ← add_nsmul]
      _ = r • x := by rw [hdiv]
  have hval_mod : ∀ (m : ℕ) (c : ℤ_[p]),
      (PadicInt.toZModPow m c).val = (PadicInt.toZModPow (m + 1) c).val % p ^ m := fun m c => by
    letI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (Fact.out : p.Prime).ne_zero⟩
    have hcomp := PadicInt.zmod_cast_comp_toZModPow (p := p) m (m + 1) (Nat.le_succ m)
    have happly := DFunLike.congr_fun hcomp c
    simp only [RingHom.comp_apply] at happly
    have hcast :
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) (PadicInt.toZModPow (m + 1) c) =
          ((PadicInt.toZModPow (m + 1) c).val : ZMod (p ^ m)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (m + 1) c)]
      exact map_natCast _ _
    rw [← happly, hcast, ZMod.val_natCast]
  have hsmul_mul : ∀ (c : ℤ_[p]) (β : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F)),
      c • β = MonoidAlgebra.single (1 : F ≃ₐ[E] F) c * β := fun c β => by
    induction β using MonoidAlgebra.induction_on with
    | of δ =>
      change c • MonoidAlgebra.single δ (1 : ℤ_[p]) =
        MonoidAlgebra.single (1 : F ≃ₐ[E] F) c * MonoidAlgebra.single δ 1
      rw [MonoidAlgebra.smul_single', MonoidAlgebra.single_mul_single, one_mul]
    | add u v ihu ihv => rw [smul_add, mul_add, ihu, ihv]
    | smul r u ihu => rw [smul_smul, mul_comm c r, ← smul_smul, ihu, mul_smul_comm]
  have hsingle : ∀ (k : ℕ) (δ : F ≃ₐ[E] F) (c : ℤ_[p]) (y : UnitModPow F p k),
      actModPow E F p k (MonoidAlgebra.single δ c) y =
        (PadicInt.toZModPow k c).val • (galActModPow E F p k δ y) := fun k δ c y => by
    unfold actModPow
    rw [MonoidAlgebra.liftNCRingHom_single]
    rfl
  have hcompat : ∀ (m : ℕ) (x : UnitModPow F p (m + 1)),
      projModPow F p m (actModPow E F p (m + 1) α x) =
        actModPow E F p m α (projModPow F p m x) := fun m x => by
    induction α using MonoidAlgebra.induction_on with
    | of δ =>
      have h1 : actModPow E F p (m + 1) (MonoidAlgebra.of ℤ_[p] (F ≃ₐ[E] F) δ) x =
          galActModPow E F p (m + 1) δ x := by
        change actModPow E F p (m + 1) (MonoidAlgebra.single δ (1 : ℤ_[p])) x = _
        rw [hsingle, map_one]
        have h1' : (1 : ZMod (p ^ (m + 1))).val = 1 % (p ^ (m + 1)) := by
          simpa using ZMod.val_natCast (p ^ (m + 1)) 1
        rw [h1', hmod, one_nsmul]
      have h2 : actModPow E F p m (MonoidAlgebra.of ℤ_[p] (F ≃ₐ[E] F) δ) (projModPow F p m x) =
          galActModPow E F p m δ (projModPow F p m x) := by
        change actModPow E F p m (MonoidAlgebra.single δ (1 : ℤ_[p])) _ = _
        rw [hsingle, map_one]
        have h2' : (1 : ZMod (p ^ m)).val = 1 % (p ^ m) := by
          simpa using ZMod.val_natCast (p ^ m) 1
        rw [h2', hmod, one_nsmul]
      rw [h1, h2]
      refine QuotientAddGroup.induction_on x (fun _ => rfl)
    | add β γ ihβ ihγ =>
      rw [map_add, map_add]
      change projModPow F p m (actModPow E F p (m + 1) β x + actModPow E F p (m + 1) γ x) =
        actModPow E F p m β (projModPow F p m x) + actModPow E F p m γ (projModPow F p m x)
      rw [map_add, ihβ, ihγ]
    | smul c β ih =>
      have hsmul : ∀ (k : ℕ) (y : UnitModPow F p k),
          actModPow E F p k (c • β) y =
            (PadicInt.toZModPow k c).val • (actModPow E F p k β y) := fun k y => by
        rw [hsmul_mul, map_mul]
        change actModPow E F p k (MonoidAlgebra.single (1 : F ≃ₐ[E] F) c)
          (actModPow E F p k β y) = _
        rw [hsingle, map_one]
        rfl
      rw [hsmul (m + 1) x, map_nsmul, ih, hsmul m (projModPow F p m x),
        hval_mod m c, hmod]
  { toFun := fun x =>
      { val := fun m => actModPow E F p m α (x.val m)
        compat := fun m => by rw [hcompat m (x.val (m + 1)), x.compat m] }
    map_zero' := by
      congr 1
      exact funext fun m => map_zero (actModPow E F p m α)
    map_add' := fun x y => by
      congr 1
      exact funext fun m => map_add (actModPow E F p m α) (x.val m) (y.val m) }

/-- The `ρ`-eigenspace `(𝓞_F^*)^ρ = { x ∈ widehat(𝓞_F^*) | e_ρ · x = x }`. -/
def rhoEigenspace (E F : Type*) [Field E] [Field F] [NumberField F] [Algebra E F]
    (p : ℕ) [Fact p.Prime] (e_ρ : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F)) :
    AddSubgroup (PadicUnits F p) where
  carrier := { x | actPadic E F p e_ρ x = x }
  zero_mem' := map_zero (actPadic E F p e_ρ)
  add_mem' {x y} hx hy := by
    change actPadic E F p e_ρ (x + y) = x + y
    rw [map_add, hx, hy]
  neg_mem' {x} hx := by
    change actPadic E F p e_ρ (-x) = -x
    rw [map_neg, hx]

/-- The canonical projection `widehat(𝓞_F^*) →+ 𝓞_F^* / (𝓞_F^*)^{p^n}`. -/
def projToModN (F : Type*) [Field F] [NumberField F] (p n : ℕ) :
    PadicUnits F p →+ UnitModPow F p n where
  toFun x := x.val n
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The induced map from `V = W / W^{p^n}` into `𝓞_F^* / (𝓞_F^*)^{p^n}`. -/
def mapV (F : Type*) [Field F] [NumberField F] (p n : ℕ)
    (W : AddSubgroup (PadicUnits F p)) :
    (W ⧸ nsmulSubgroup W (p ^ n)) →+ UnitModPow F p n :=
  QuotientAddGroup.lift (nsmulSubgroup W (p ^ n))
    ((projToModN F p n).comp W.subtype)
    (by
      rintro y ⟨w, rfl⟩
      change (p ^ n) • (w.1.val n) = 0
      refine QuotientAddGroup.induction_on (w.1.val n) (fun u => ?_)
      change (QuotientAddGroup.mk ((p ^ n) • u) : UnitModPow F p n) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨u, rfl⟩)

/-- The canonical map `𝓞_K^* →+ 𝓞_F^* / (𝓞_F^*)^{p^n}`. -/
def mapOKModPow (K F : Type*) [Field K] [Field F]
    [NumberField K] [NumberField F] [Algebra K F] (p n : ℕ) :
    UnitAdd K →+ UnitModPow F p n :=
  (QuotientAddGroup.mk' (nsmulSubgroup (UnitAdd F) (p ^ n))).comp (inclUnits K F)

/-- The canonical map `𝓞_K^* →+ widehat(𝓞_F^*)`. -/
def mapOKPadic (K F : Type*) [Field K] [Field F]
    [NumberField K] [NumberField F] [Algebra K F] (p : ℕ) :
    UnitAdd K →+ PadicUnits F p where
  toFun u :=
    { val := fun m => mapOKModPow K F p m u
      compat := fun _ => rfl }
  map_zero' := by
    congr 1
    exact funext fun m => map_zero (mapOKModPow K F p m)
  map_add' x y := by
    congr 1
    exact funext fun m => map_add (mapOKModPow K F p m) x y

/--
Main theorem for mo-326918 (Rubin 1987, Section 3).
Source: https://mathoverflow.net/questions/326918

Let `p` be a rational prime and `K ⊆ E ⊆ F` a tower of number fields with
`G = Gal(F/K)` and `Δ = Gal(F/E)` finite, `p` coprime to `|Δ|`, and `N = p^n`.
Let `e_ρ ∈ ℤ_[p][Δ]` be a primitive idempotent distinct from the trivial idempotent
`e₁ = |Δ|⁻¹ ∑_{δ ∈ Δ} δ` (i.e., `ρ ≠ 1`). Then:
1. Every element of `(ℤ/Nℤ)[G]^ρ = e_ρ · (ℤ/Nℤ)[G]` lies in the augmentation ideal
   of `(ℤ/Nℤ)[G]`.
2. For any subgroup `W ⊆ (𝓞_F^*)^ρ` of the `ρ`-eigenspace of `widehat(𝓞_F^*)`,
   setting `V = W / W^N`:
   (a) the image of `𝓞_K^*` and the image of `V` in `𝓞_F^* / (𝓞_F^*)^N` intersect trivially;
   (b) the image of `𝓞_K^*` and `W` in `widehat(𝓞_F^*)` intersect trivially.
-/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K E F : Type) [Field K] [Field E] [Field F]
      [NumberField K] [NumberField E] [NumberField F]
      [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
      [Fintype (F ≃ₐ[K] F)] [Fintype (F ≃ₐ[E] F)]
      (hcop : p.Coprime (Fintype.card (F ≃ₐ[E] F)))
      (e_ρ : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F)),
      IsPrimitiveIdem e_ρ →
      e_ρ ≠ trivialIdem p (F ≃ₐ[E] F) hcop →
      ∀ (n : ℕ),
        (∀ y : MonoidAlgebra (ZMod (p ^ n)) (F ≃ₐ[K] F),
          padicToZModGroupHom K E F p n e_ρ * y ∈
            RingHom.ker (augHom (ZMod (p ^ n)) (F ≃ₐ[K] F))) ∧
        (∀ (W : AddSubgroup (PadicUnits F p)),
          W ≤ rhoEigenspace E F p e_ρ →
          (∀ (u : UnitAdd K) (v : W ⧸ nsmulSubgroup W (p ^ n)),
            mapOKModPow K F p n u = mapV F p n W v → mapOKModPow K F p n u = 0) ∧
          (∀ (u : UnitAdd K) (w : PadicUnits F p),
            w ∈ W → mapOKPadic K F p u = w → w = 0)) := by
  sorry

end

end OMA.S_mo_326918
