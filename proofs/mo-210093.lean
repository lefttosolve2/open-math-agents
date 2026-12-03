import OMAStatements.S_mo_210093
import Mathlib

namespace OMA.S_mo_210093.Proof

noncomputable section

open scoped TensorProduct
open CategoryTheory Limits

/-- The commutative `ℚ[x]`-algebra `ℚ[x][y] / (y^2 - x y)`, represented as `ℚ[x] × ℚ[x]`
with `(a, b)` standing for `a + b y`. -/
private structure DefAlg where
  c : Polynomial ℚ
  d : Polynomial ℚ
  deriving DecidableEq

private lemma DefAlg.ext' {x y : DefAlg} (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

private instance : Zero DefAlg := ⟨⟨0, 0⟩⟩
private instance : One DefAlg := ⟨⟨1, 0⟩⟩
private instance : Add DefAlg := ⟨fun x y => ⟨x.c + y.c, x.d + y.d⟩⟩
private instance : Neg DefAlg := ⟨fun x => ⟨-x.c, -x.d⟩⟩
private instance : Mul DefAlg :=
  ⟨fun x y => ⟨x.c * y.c, x.c * y.d + x.d * y.c + Polynomial.X * x.d * y.d⟩⟩

private instance : CommRing DefAlg where
  add_assoc x y z := DefAlg.ext' (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := DefAlg.ext' (zero_add _) (zero_add _)
  add_zero x := DefAlg.ext' (add_zero _) (add_zero _)
  add_comm x y := DefAlg.ext' (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := DefAlg.ext' (neg_add_cancel _) (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := DefAlg.ext' (by change (x.c * y.c) * z.c = x.c * (y.c * z.c); ring)
    (by
      change (x.c * y.c) * z.d + (x.c * y.d + x.d * y.c + Polynomial.X * x.d * y.d) * z.c +
          Polynomial.X * (x.c * y.d + x.d * y.c + Polynomial.X * x.d * y.d) * z.d =
        x.c * (y.c * z.d + y.d * z.c + Polynomial.X * y.d * z.d) + x.d * (y.c * z.c) +
          Polynomial.X * x.d * (y.c * z.d + y.d * z.c + Polynomial.X * y.d * z.d)
      ring)
  one_mul x := DefAlg.ext' (by change 1 * x.c = x.c; ring)
    (by change 1 * x.d + 0 * x.c + Polynomial.X * 0 * x.d = x.d; ring)
  mul_one x := DefAlg.ext' (by change x.c * 1 = x.c; ring)
    (by change x.c * 0 + x.d * 1 + Polynomial.X * x.d * 0 = x.d; ring)
  mul_comm x y := DefAlg.ext' (by change x.c * y.c = y.c * x.c; ring)
    (by
      change x.c * y.d + x.d * y.c + Polynomial.X * x.d * y.d =
        y.c * x.d + y.d * x.c + Polynomial.X * y.d * x.d
      ring)
  left_distrib x y z := DefAlg.ext' (by change x.c * (y.c + z.c) = x.c * y.c + x.c * z.c; ring)
    (by
      change x.c * (y.d + z.d) + x.d * (y.c + z.c) + Polynomial.X * x.d * (y.d + z.d) =
        (x.c * y.d + x.d * y.c + Polynomial.X * x.d * y.d) +
          (x.c * z.d + x.d * z.c + Polynomial.X * x.d * z.d)
      ring)
  right_distrib x y z := DefAlg.ext' (by change (x.c + y.c) * z.c = x.c * z.c + y.c * z.c; ring)
    (by
      change (x.c + y.c) * z.d + (x.d + y.d) * z.c + Polynomial.X * (x.d + y.d) * z.d =
        (x.c * z.d + x.d * z.c + Polynomial.X * x.d * z.d) +
          (y.c * z.d + y.d * z.c + Polynomial.X * y.d * z.d)
      ring)
  zero_mul x := DefAlg.ext' (by change 0 * x.c = 0; ring)
    (by change 0 * x.d + 0 * x.c + Polynomial.X * 0 * x.d = 0; ring)
  mul_zero x := DefAlg.ext' (by change x.c * 0 = 0; ring)
    (by change x.c * 0 + x.d * 0 + Polynomial.X * x.d * 0 = 0; ring)

private def defAlgMap : Polynomial ℚ →+* DefAlg where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' r s := DefAlg.ext' rfl (by change 0 = r * 0 + 0 * s + Polynomial.X * 0 * 0; ring)
  map_zero' := rfl
  map_add' r s := DefAlg.ext' rfl (by change 0 = 0 + 0; ring)

private instance : Algebra (Polynomial ℚ) DefAlg :=
  defAlgMap.toAlgebra

private instance : Module DefAlg (Polynomial ℚ) where
  smul a m := a.c * m
  one_smul m := one_mul m
  mul_smul a b m := mul_assoc a.c b.c m
  smul_zero a := mul_zero a.c
  smul_add a m₁ m₂ := mul_add a.c m₁ m₂
  add_smul a b m := add_mul a.c b.c m
  zero_smul m := zero_mul m

private instance : IsScalarTower (Polynomial ℚ) DefAlg (Polynomial ℚ) where
  smul_assoc r a m := by
    change (r * a.c) * m = r * (a.c * m)
    exact mul_assoc r a.c m

/-- The specialized ring `ℚ[y] / (y^2 - q y)` represented as `ℚ × ℚ`. -/
private structure SpecRing (q : ℚ) where
  c : ℚ
  d : ℚ
  deriving DecidableEq

private lemma SpecRing.ext' {q : ℚ} {x y : SpecRing q} (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; simp_all

private instance (q : ℚ) : Zero (SpecRing q) := ⟨⟨0, 0⟩⟩
private instance (q : ℚ) : One (SpecRing q) := ⟨⟨1, 0⟩⟩
private instance (q : ℚ) : Add (SpecRing q) := ⟨fun x y => ⟨x.c + y.c, x.d + y.d⟩⟩
private instance (q : ℚ) : Neg (SpecRing q) := ⟨fun x => ⟨-x.c, -x.d⟩⟩
private instance (q : ℚ) : Mul (SpecRing q) :=
  ⟨fun x y => ⟨x.c * y.c, x.c * y.d + x.d * y.c + q * x.d * y.d⟩⟩

private instance (q : ℚ) : CommRing (SpecRing q) where
  add_assoc x y z := SpecRing.ext' (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := SpecRing.ext' (zero_add _) (zero_add _)
  add_zero x := SpecRing.ext' (add_zero _) (add_zero _)
  add_comm x y := SpecRing.ext' (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := SpecRing.ext' (neg_add_cancel _) (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := SpecRing.ext' (by change (x.c * y.c) * z.c = x.c * (y.c * z.c); ring)
    (by
      change (x.c * y.c) * z.d + (x.c * y.d + x.d * y.c + q * x.d * y.d) * z.c +
          q * (x.c * y.d + x.d * y.c + q * x.d * y.d) * z.d =
        x.c * (y.c * z.d + y.d * z.c + q * y.d * z.d) + x.d * (y.c * z.c) +
          q * x.d * (y.c * z.d + y.d * z.c + q * y.d * z.d)
      ring)
  one_mul x := SpecRing.ext' (by change 1 * x.c = x.c; ring)
    (by change 1 * x.d + 0 * x.c + q * 0 * x.d = x.d; ring)
  mul_one x := SpecRing.ext' (by change x.c * 1 = x.c; ring)
    (by change x.c * 0 + x.d * 1 + q * x.d * 0 = x.d; ring)
  mul_comm x y := SpecRing.ext' (by change x.c * y.c = y.c * x.c; ring)
    (by
      change x.c * y.d + x.d * y.c + q * x.d * y.d =
        y.c * x.d + y.d * x.c + q * y.d * x.d
      ring)
  left_distrib x y z := SpecRing.ext' (by change x.c * (y.c + z.c) = x.c * y.c + x.c * z.c; ring)
    (by
      change x.c * (y.d + z.d) + x.d * (y.c + z.c) + q * x.d * (y.d + z.d) =
        (x.c * y.d + x.d * y.c + q * x.d * y.d) + (x.c * z.d + x.d * z.c + q * x.d * z.d)
      ring)
  right_distrib x y z := SpecRing.ext' (by change (x.c + y.c) * z.c = x.c * z.c + y.c * z.c; ring)
    (by
      change (x.c + y.c) * z.d + (x.d + y.d) * z.c + q * (x.d + y.d) * z.d =
        (x.c * z.d + x.d * z.c + q * x.d * z.d) + (y.c * z.d + y.d * z.c + q * y.d * z.d)
      ring)
  zero_mul x := SpecRing.ext' (by change 0 * x.c = 0; ring)
    (by change 0 * x.d + 0 * x.c + q * 0 * x.d = 0; ring)
  mul_zero x := SpecRing.ext' (by change x.c * 0 = 0; ring)
    (by change x.c * 0 + x.d * 0 + q * x.d * 0 = 0; ring)

private def ofEP {q : ℚ} (c : EvalPoint ℚ q) : ℚ := c
private def toEP (q : ℚ) (c : ℚ) : EvalPoint ℚ q := c

private instance (q : ℚ) : Algebra (Polynomial ℚ) (SpecRing q) :=
  ({ toFun := fun r => ⟨Polynomial.eval q r, 0⟩
     map_one' := SpecRing.ext' (by change Polynomial.eval q 1 = 1; simp) rfl
     map_mul' := fun r s => SpecRing.ext'
       (by change Polynomial.eval q (r * s) = Polynomial.eval q r * Polynomial.eval q s; simp)
       (by change 0 = Polynomial.eval q r * 0 + 0 * Polynomial.eval q s + q * 0 * 0; ring)
     map_zero' := SpecRing.ext' (by change Polynomial.eval q 0 = 0; simp) rfl
     map_add' := fun r s => SpecRing.ext'
       (by change Polynomial.eval q (r + s) = Polynomial.eval q r + Polynomial.eval q s; simp)
       (by change 0 = 0 + 0; ring) } :
    Polynomial ℚ →+* SpecRing q).toAlgebra

private def evalDefAlg (q : ℚ) : DefAlg →ₐ[Polynomial ℚ] SpecRing q where
  toFun x := ⟨Polynomial.eval q x.c, Polynomial.eval q x.d⟩
  map_one' := SpecRing.ext' (by change Polynomial.eval q 1 = 1; simp)
    (by change Polynomial.eval q 0 = 0; simp)
  map_mul' x y := SpecRing.ext'
    (by change Polynomial.eval q (x.c * y.c) = Polynomial.eval q x.c * Polynomial.eval q y.c; simp)
    (by
      change Polynomial.eval q (x.c * y.d + x.d * y.c + Polynomial.X * x.d * y.d) =
        Polynomial.eval q x.c * Polynomial.eval q y.d +
          Polynomial.eval q x.d * Polynomial.eval q y.c +
          q * Polynomial.eval q x.d * Polynomial.eval q y.d
      simp)
  map_zero' := SpecRing.ext' (by change Polynomial.eval q 0 = 0; simp)
    (by change Polynomial.eval q 0 = 0; simp)
  map_add' x y := SpecRing.ext'
    (by change Polynomial.eval q (x.c + y.c) = Polynomial.eval q x.c + Polynomial.eval q y.c; simp)
    (by change Polynomial.eval q (x.d + y.d) = Polynomial.eval q x.d + Polynomial.eval q y.d; simp)
  commutes' r := SpecRing.ext' rfl (by change Polynomial.eval q 0 = 0; simp)

private def evalPointToSpec (q : ℚ) :
    EvalPoint ℚ q →ₐ[Polynomial ℚ] SpecRing q where
  toFun c := ⟨ofEP c, 0⟩
  map_one' := rfl
  map_mul' c₁ c₂ := SpecRing.ext' rfl
    (by change 0 = ofEP c₁ * 0 + 0 * ofEP c₂ + q * 0 * 0; ring)
  map_zero' := rfl
  map_add' c₁ c₂ := SpecRing.ext' rfl (by change 0 = 0 + 0; ring)
  commutes' _ := rfl

private def evalA (q : ℚ) : SpecAlg ℚ DefAlg q →+* SpecRing q :=
  (Algebra.TensorProduct.lift (evalDefAlg q) (evalPointToSpec q)
    (fun _ _ => mul_comm _ _)).toRingHom

private lemma evalA_tmul (q : ℚ) (a : DefAlg) (c : EvalPoint ℚ q) :
    evalA q (a ⊗ₜ[Polynomial ℚ] c) =
      ⟨Polynomial.eval q a.c * ofEP c, Polynomial.eval q a.d * ofEP c⟩ := by
  change evalDefAlg q a * evalPointToSpec q c = _
  apply SpecRing.ext'
  · rfl
  · change Polynomial.eval q a.c * 0 + Polynomial.eval q a.d * ofEP c +
        q * Polynomial.eval q a.d * 0 = _
    ring

private def invA (q : ℚ) (x : SpecRing q) : SpecAlg ℚ DefAlg q :=
  (⟨1, 0⟩ : DefAlg) ⊗ₜ[Polynomial ℚ] (toEP q x.c) +
    (⟨0, 1⟩ : DefAlg) ⊗ₜ[Polynomial ℚ] (toEP q x.d)

private lemma evalA_invA (q : ℚ) (x : SpecRing q) : evalA q (invA q x) = x := by
  simp only [invA, map_add, evalA_tmul, Polynomial.eval_one, Polynomial.eval_zero, one_mul,
    zero_mul]
  exact SpecRing.ext' (add_zero x.c) (zero_add x.d)

private lemma invA_evalA (q : ℚ) (x : SpecAlg ℚ DefAlg q) : invA q (evalA q x) = x := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    change (⟨1, 0⟩ : DefAlg) ⊗ₜ[Polynomial ℚ] (0 : EvalPoint ℚ q) +
      (⟨0, 1⟩ : DefAlg) ⊗ₜ[Polynomial ℚ] (0 : EvalPoint ℚ q) = 0
    simp
  | tmul a c =>
    rw [evalA_tmul]
    simp only [invA]
    have ha : a = a.c • (⟨1, 0⟩ : DefAlg) + a.d • (⟨0, 1⟩ : DefAlg) := by
      apply DefAlg.ext'
      · change a.c = a.c * 1 + a.d * 0; ring
      · change a.d = (a.c * 0 + 0 * 1 + Polynomial.X * 0 * 0) +
          (a.d * 1 + 0 * 0 + Polynomial.X * 0 * 1); ring
    conv_rhs => rw [ha]
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    rfl
  | add x y hx hy =>
    rw [map_add]
    have hadd : ∀ u v : SpecRing q, invA q (u + v) = invA q u + invA q v := fun u v => by
      simp only [invA]
      change (⟨1, 0⟩ : DefAlg) ⊗ₜ[Polynomial ℚ] (toEP q u.c + toEP q v.c) +
          (⟨0, 1⟩ : DefAlg) ⊗ₜ[Polynomial ℚ] (toEP q u.d + toEP q v.d) = _
      rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
      abel
    rw [hadd, hx, hy]

private lemma evalA_injective (q : ℚ) : Function.Injective (evalA q) := by
  intro x y h
  rw [← invA_evalA q x, ← invA_evalA q y, h]

private lemma invA_add (q : ℚ) (u v : SpecRing q) :
    invA q (u + v) = invA q u + invA q v := by
  apply evalA_injective q
  rw [map_add, evalA_invA, evalA_invA, evalA_invA]

private lemma invA_mul (q : ℚ) (u v : SpecRing q) :
    invA q (u * v) = invA q u * invA q v := by
  apply evalA_injective q
  rw [map_mul, evalA_invA, evalA_invA, evalA_invA]

private def evalM (q : ℚ) : SpecMod ℚ (Polynomial ℚ) q →+ ℚ :=
  ({ toFun := fun c => ofEP c
     map_zero' := rfl
     map_add' := fun _ _ => rfl } : EvalPoint ℚ q →+ ℚ).comp
    (TensorProduct.lid (Polynomial ℚ) (EvalPoint ℚ q)).toAddEquiv.toAddMonoidHom

private def invM (q : ℚ) (c : ℚ) : SpecMod ℚ (Polynomial ℚ) q :=
  (1 : Polynomial ℚ) ⊗ₜ[Polynomial ℚ] (toEP q c)

private lemma evalM_tmul (q : ℚ) (p : Polynomial ℚ) (c : EvalPoint ℚ q) :
    evalM q (p ⊗ₜ[Polynomial ℚ] c) = Polynomial.eval q p * ofEP c :=
  rfl

private lemma evalM_invM (q : ℚ) (c : ℚ) : evalM q (invM q c) = c := by
  change Polynomial.eval q 1 * c = c
  simp

private lemma evalM_injective (q : ℚ) : Function.Injective (evalM q) :=
  (TensorProduct.lid (Polynomial ℚ) (EvalPoint ℚ q)).injective

private lemma evalM_smul (q : ℚ) (x : SpecAlg ℚ DefAlg q)
    (m : SpecMod ℚ (Polynomial ℚ) q) :
    evalM q (x • m) = (evalA q x).c * evalM q m := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [zero_smul, map_zero, map_zero]
    change 0 = (0 : ℚ) * evalM q m
    ring
  | tmul a c =>
    induction m using TensorProduct.induction_on with
    | zero =>
      simp
    | tmul p d =>
      have hact :
          (a ⊗ₜ[Polynomial ℚ] c : SpecAlg ℚ DefAlg q) •
              (p ⊗ₜ[Polynomial ℚ] d : SpecMod ℚ (Polynomial ℚ) q) =
            (a.c * p) ⊗ₜ[Polynomial ℚ] (c * d) :=
        rfl
      rw [hact, evalM_tmul, evalA_tmul, evalM_tmul, Polynomial.eval_mul]
      change Polynomial.eval q a.c * Polynomial.eval q p * (ofEP c * ofEP d) =
        Polynomial.eval q a.c * ofEP c * (Polynomial.eval q p * ofEP d)
      ring
    | add m₁ m₂ hm₁ hm₂ =>
      rw [smul_add, map_add, map_add, hm₁, hm₂, mul_add]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_smul, map_add, map_add, hx₁, hx₂]
    change _ = ((evalA q x₁).c + (evalA q x₂).c) * evalM q m
    ring

private lemma projective_of_ne_zero (q : ℚ) (hq : q ≠ 0) :
    Projective (ModuleCat.of (SpecAlg ℚ DefAlg q) (SpecMod ℚ (Polynomial ℚ) q)) := by
  constructor
  intro E Y f e _
  have hsurj : Function.Surjective e := (ModuleCat.epi_iff_surjective e).1 inferInstance
  obtain ⟨v, hv⟩ := hsurj (f (invM q 1))
  let eqIdem : SpecAlg ℚ DefAlg q := invA q ⟨1, -q⁻¹⟩
  let gLin : SpecMod ℚ (Polynomial ℚ) q →ₗ[SpecAlg ℚ DefAlg q] E :=
    { toFun := fun m => (invA q ⟨evalM q m, 0⟩ * eqIdem) • v
      map_add' := fun m₁ m₂ => by
        have h1 : (⟨evalM q (m₁ + m₂), 0⟩ : SpecRing q) =
            ⟨evalM q m₁, 0⟩ + ⟨evalM q m₂, 0⟩ :=
          SpecRing.ext' (map_add (evalM q) m₁ m₂) (by change (0 : ℚ) = 0 + 0; ring)
        rw [h1, invA_add, add_mul, add_smul]
      map_smul' := fun x m => by
        dsimp only [RingHom.id_apply]
        rw [← mul_smul]
        congr 1
        rw [evalM_smul]
        have hmul : (⟨(evalA q x).c * evalM q m, 0⟩ : SpecRing q) =
            ⟨(evalA q x).c, 0⟩ * ⟨evalM q m, 0⟩ :=
          SpecRing.ext' rfl
            (by change (0 : ℚ) = (evalA q x).c * 0 + 0 * evalM q m + q * 0 * 0; ring)
        rw [hmul, invA_mul]
        apply evalA_injective q
        rw [map_mul, map_mul, map_mul, map_mul, evalA_invA, evalA_invA, evalA_invA]
        apply SpecRing.ext'
        · change (evalA q x).c * evalM q m * 1 = (evalA q x).c * (evalM q m * 1); ring
        · change ((evalA q x).c * evalM q m) * (-q⁻¹) +
              ((evalA q x).c * 0 + 0 * evalM q m + q * 0 * 0) * 1 +
              q * ((evalA q x).c * 0 + 0 * evalM q m + q * 0 * 0) * (-q⁻¹) =
            (evalA q x).c * (evalM q m * (-q⁻¹) + 0 * 1 + q * 0 * (-q⁻¹)) +
              (evalA q x).d * (evalM q m * 1) +
              q * (evalA q x).d * (evalM q m * (-q⁻¹) + 0 * 1 + q * 0 * (-q⁻¹))
          field_simp [hq]
          ring }
  refine ⟨ModuleCat.ofHom gLin, ?_⟩
  apply ModuleCat.hom_ext
  ext m
  change e ((invA q ⟨evalM q m, 0⟩ * eqIdem) • v) = f m
  rw [map_smul, hv, ← map_smul]
  congr 1
  apply evalM_injective q
  rw [evalM_smul, map_mul, evalA_invA, evalA_invA, evalM_invM]
  change (evalM q m * 1) * 1 = evalM q m
  ring

private lemma isZero_ext_of_ne_zero (q : ℚ) (hq : q ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    IsZero
      (((Ext ℤ (ModuleCat (SpecAlg ℚ DefAlg q)) n).obj
        (Opposite.op (ModuleCat.of (SpecAlg ℚ DefAlg q) (SpecMod ℚ (Polynomial ℚ) q)))).obj
        (ModuleCat.of (SpecAlg ℚ DefAlg q) (SpecMod ℚ (Polynomial ℚ) q))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : Projective (ModuleCat.of (SpecAlg ℚ DefAlg q) (SpecMod ℚ (Polynomial ℚ) q)) :=
    projective_of_ne_zero q hq
  exact isZero_Ext_succ_of_projective _ _ k

private abbrev A₀ : Type := SpecAlg ℚ DefAlg 0
private abbrev M₀ : Type := SpecMod ℚ (Polynomial ℚ) 0

private def eps : A₀ := invA 0 ⟨0, 1⟩

private lemma eps_mul_eps : eps * eps = 0 := by
  apply evalA_injective 0
  rw [map_mul, map_zero]
  simp only [eps, evalA_invA]
  exact SpecRing.ext' (by change (0 : ℚ) * 0 = 0; ring)
    (by change (0 : ℚ) * 1 + 1 * 0 + 0 * 1 * 1 = 0; ring)

private lemma A₀_mul_comm (x y : A₀) : x * y = y * x := by
  apply evalA_injective 0
  rw [map_mul, map_mul, mul_comm]

private def mulEpsHom : ModuleCat.of A₀ A₀ ⟶ ModuleCat.of A₀ A₀ :=
  ModuleCat.ofHom
    { toFun := fun x => x * eps
      map_add' := fun x y => add_mul x y eps
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply]
        change (r * x) * eps = r * (x * eps)
        exact mul_assoc r x eps }

private def augHom : ModuleCat.of A₀ A₀ ⟶ ModuleCat.of A₀ M₀ :=
  ModuleCat.ofHom
    { toFun := fun x => x • invM 0 1
      map_add' := fun x y => add_smul x y (invM 0 1)
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply]
        exact mul_smul r x (invM 0 1) }

private lemma mulEps_comp_mulEps : mulEpsHom ≫ mulEpsHom = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * eps) * eps = 0
  rw [mul_assoc, eps_mul_eps, mul_zero]

private lemma mulEps_comp_aug : mulEpsHom ≫ augHom = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * eps) • invM 0 1 = 0
  apply evalM_injective 0
  rw [evalM_smul, map_mul, map_zero]
  simp only [eps, evalA_invA]
  change ((evalA 0 x).c * 0) * evalM 0 (invM 0 1) = 0
  ring

private lemma projective_A₀ : Projective (ModuleCat.of A₀ A₀) := by
  constructor
  intro E Y f e _
  have hsurj : Function.Surjective e := (ModuleCat.epi_iff_surjective e).1 inferInstance
  obtain ⟨v, hv⟩ := hsurj (f 1)
  refine ⟨ModuleCat.ofHom
    { toFun := fun x => x • v
      map_add' := fun x y => add_smul x y v
      map_smul' := fun r x => mul_smul r x v }, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change e (x • v) = f x
  rw [map_smul, hv, ← map_smul]
  congr 1
  exact mul_one x

private def resComplex : ChainComplex (ModuleCat A₀) ℕ where
  X _ := ModuleCat.of A₀ A₀
  d i j := if j + 1 = i then mulEpsHom else 0
  shape i j h := by
    simp only [ComplexShape.down_Rel] at h
    rw [if_neg h]
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.down_Rel] at hij hjk
    rw [if_pos hij, if_pos hjk]
    exact mulEps_comp_mulEps

private def resZero : ProjectiveResolution (ModuleCat.of A₀ M₀) where
  complex := resComplex
  projective _ := projective_A₀
  π := (ChainComplex.toSingle₀Equiv resComplex (ModuleCat.of A₀ M₀)).symm
    ⟨augHom, by
      change (if (0 : ℕ) + 1 = 1 then mulEpsHom else 0) ≫ augHom = 0
      rw [if_pos rfl]
      exact mulEps_comp_aug⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso
            (S₂ := ShortComplex.mk mulEpsHom augHom mulEps_comp_aug) ?_).2 ⟨?_, ?_⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by
              change 𝟙 _ ≫ mulEpsHom = (if (0 : ℕ) + 1 = 1 then mulEpsHom else 0) ≫ 𝟙 _
              simp)
            (by
              change 𝟙 _ ≫ augHom =
                ((resComplex.toSingle₀Equiv (ModuleCat.of A₀ M₀)).symm _).f 0 ≫ 𝟙 _
              rw [Category.id_comp, Category.comp_id]
              exact (ChainComplex.toSingle₀Equiv_symm_apply_f_zero
                (C := resComplex) (X := ModuleCat.of A₀ M₀) augHom _).symm)
        · rw [ShortComplex.moduleCat_exact_iff]
          intro x hx
          have hc : (evalA 0 x).c = 0 := by
            have := congrArg (evalM 0) hx
            simpa [augHom, evalM_smul, evalM_invM] using this
          refine ⟨invA 0 ⟨(evalA 0 x).d, 0⟩, ?_⟩
          change invA 0 ⟨(evalA 0 x).d, 0⟩ * eps = x
          apply evalA_injective 0
          rw [map_mul]
          simp only [eps, evalA_invA]
          apply SpecRing.ext'
          · change (evalA 0 x).d * 0 = (evalA 0 x).c; rw [hc]; ring
          · change (evalA 0 x).d * 1 + 0 * 0 + 0 * 0 * 1 = (evalA 0 x).d; ring
        · rw [ModuleCat.epi_iff_surjective]
          intro m
          refine ⟨invA 0 ⟨evalM 0 m, 0⟩, ?_⟩
          apply evalM_injective 0
          change evalM 0 (invA 0 ⟨evalM 0 m, 0⟩ • invM 0 1) = evalM 0 m
          rw [evalM_smul, evalA_invA, evalM_invM]
          exact mul_one (evalM 0 m)
      all_goals rfl
    | succ k =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp)]
        rw [ShortComplex.moduleCat_exact_iff]
        intro (x : A₀) hx
        have hmul : x * eps = 0 := by
          change (if k + 1 = k + 1 then mulEpsHom else 0) x = 0 at hx
          rw [if_pos rfl] at hx
          exact hx
        have hc : (evalA 0 x).c = 0 := by
          have := congrArg (fun z => (evalA 0 z).d) hmul
          rw [map_mul, map_zero] at this
          simp only [eps, evalA_invA] at this
          change (evalA 0 x).c * 1 + (evalA 0 x).d * 0 + 0 * (evalA 0 x).d * 1 = 0 at this
          linarith
        refine ⟨(invA 0 ⟨(evalA 0 x).d, 0⟩ : A₀), ?_⟩
        change (if (k + 1) + 1 = k + 2 then mulEpsHom else 0) (invA 0 ⟨(evalA 0 x).d, 0⟩) = x
        rw [if_pos rfl]
        change invA 0 ⟨(evalA 0 x).d, 0⟩ * eps = x
        apply evalA_injective 0
        rw [map_mul]
        simp only [eps, evalA_invA]
        apply SpecRing.ext'
        · change (evalA 0 x).d * 0 = (evalA 0 x).c; rw [hc]; ring
        · change (evalA 0 x).d * 1 + 0 * 0 + 0 * 0 * 1 = (evalA 0 x).d; ring
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

private lemma mulEps_comp_any_eq_zero (φ : ModuleCat.of A₀ A₀ ⟶ ModuleCat.of A₀ M₀) :
    mulEpsHom ≫ φ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change φ (x * eps) = 0
  rw [A₀_mul_comm x eps]
  change φ (eps • x) = 0
  rw [map_smul]
  apply evalM_injective 0
  rw [evalM_smul, map_zero]
  simp only [eps, evalA_invA]
  change 0 * evalM 0 (φ x) = 0
  ring

private lemma not_isZero_ext_zero (n : ℕ) :
    ¬ IsZero
      (((Ext ℤ (ModuleCat A₀) n).obj
        (Opposite.op (ModuleCat.of A₀ M₀))).obj
        (ModuleCat.of A₀ M₀)) := by
  intro hz
  have hhom : IsZero ((resZero.complex.linearYonedaObj ℤ (ModuleCat.of A₀ M₀)).homology n) :=
    hz.of_iso (resZero.isoExt n (ModuleCat.of A₀ M₀)).symm
  have hex : (resZero.complex.linearYonedaObj ℤ (ModuleCat.of A₀ M₀)).ExactAt n :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hhom
  have hsc : ((resZero.complex.linearYonedaObj ℤ (ModuleCat.of A₀ M₀)).sc n).Exact := hex
  rw [ShortComplex.moduleCat_exact_iff] at hsc
  have hzero_g :
      ((resZero.complex.linearYonedaObj ℤ (ModuleCat.of A₀ M₀)).sc n).g augHom = 0 := by
    simp only [HomologicalComplex.shortComplexFunctor_obj_g, ChainComplex.linearYonedaObj_d]
    change resComplex.d ((ComplexShape.up ℕ).next n) n ≫ augHom = 0
    have hnext : (ComplexShape.up ℕ).next n = n + 1 := by simp
    rw [hnext]
    change (if n + 1 = n + 1 then mulEpsHom else 0) ≫ augHom = 0
    rw [if_pos rfl]
    exact mulEps_comp_aug
  obtain ⟨ψ, hψ⟩ := hsc augHom hzero_g
  have hzero_f :
      ((resZero.complex.linearYonedaObj ℤ (ModuleCat.of A₀ M₀)).sc n).f ψ = 0 := by
    simp only [HomologicalComplex.shortComplexFunctor_obj_f, ChainComplex.linearYonedaObj_d]
    cases n with
    | zero =>
      let ψ' : ModuleCat.of A₀ A₀ ⟶ ModuleCat.of A₀ M₀ := ψ
      change (if (0 : ℕ) + 1 = 0 then mulEpsHom else 0) ≫ ψ' = 0
      rw [if_neg (by omega), Limits.zero_comp]
    | succ k =>
      change resComplex.d (k + 1) ((ComplexShape.up ℕ).prev (k + 1)) ≫ ψ = 0
      have hprev : (ComplexShape.up ℕ).prev (k + 1) = k := by simp
      rw [hprev]
      change (if k + 1 = k + 1 then mulEpsHom else 0) ≫ ψ = 0
      rw [if_pos rfl]
      exact mulEps_comp_any_eq_zero ψ
  have haug_zero : augHom = 0 := hψ.symm.trans hzero_f
  have h1 : augHom (1 : A₀) = (0 : M₀) := by
    rw [haug_zero]; rfl
  have h2 : evalM 0 (augHom (1 : A₀)) = 0 := by
    rw [h1, map_zero]
  change evalM 0 ((1 : A₀) • invM 0 1) = 0 at h2
  rw [one_smul, evalM_invM] at h2
  exact one_ne_zero h2

end

end OMA.S_mo_210093.Proof

theorem OMA.solution : type_of% @OMA.S_mo_210093.main := by
  intro h
  have hfin : ({(0 : ℚ)}ᶜ : Set ℚ)ᶜ.Finite := by
    rw [compl_compl]
    exact Set.finite_singleton 0
  have hall := h ℚ OMA.S_mo_210093.Proof.DefAlg (Polynomial ℚ) (Polynomial ℚ)
    ({(0 : ℚ)}ᶜ) hfin (fun q hq => ⟨1, fun n hn =>
      OMA.S_mo_210093.Proof.isZero_ext_of_ne_zero q hq n hn⟩)
  obtain ⟨d, hd⟩ := hall 0
  exact OMA.S_mo_210093.Proof.not_isZero_ext_zero d (hd d le_rfl)
