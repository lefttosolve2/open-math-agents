import OMAStatements.S_mo_511454
import Mathlib

open Bialgebra Algebra.TensorProduct
open scoped TensorProduct

namespace OMA.S_mo_511454

noncomputable section

private structure H4 where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  c3 : ℂ

private lemma h4_ext {a b : H4} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; congr

private def h4Add (a b : H4) : H4 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
private def h4Zero : H4 := ⟨0, 0, 0, 0⟩
private def h4Neg (a : H4) : H4 := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
private def h4Mul (a b : H4) : H4 :=
  ⟨a.c0 * b.c0 + a.c1 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c1 * b.c3 + a.c2 * b.c0 - a.c3 * b.c1,
   a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0⟩
private def h4One : H4 := ⟨1, 0, 0, 0⟩
private def h4Smul (z : ℂ) (a : H4) : H4 := ⟨z * a.c0, z * a.c1, z * a.c2, z * a.c3⟩

private instance : AddCommGroup H4 where
  add := h4Add
  zero := h4Zero
  neg := h4Neg
  add_assoc a b c := by apply h4_ext <;> exact add_assoc _ _ _
  zero_add a := by apply h4_ext <;> exact zero_add _
  add_zero a := by apply h4_ext <;> exact add_zero _
  neg_add_cancel a := by apply h4_ext <;> exact neg_add_cancel _
  add_comm a b := by apply h4_ext <;> exact add_comm _ _
  nsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2, n • a.c3⟩
  nsmul_zero a := by apply h4_ext <;> exact zero_nsmul _
  nsmul_succ n a := by apply h4_ext <;> exact succ_nsmul _ _
  zsmul z a := ⟨z • a.c0, z • a.c1, z • a.c2, z • a.c3⟩
  zsmul_zero' a := by apply h4_ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    apply h4_ext <;>
      (change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _;
       rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := by
    apply h4_ext <;>
      (change (Int.negSucc n) • _ = -(((n + 1 : ℕ) : ℤ) • _);
       rw [negSucc_zsmul, natCast_zsmul])

private instance : Ring H4 where
  mul := h4Mul
  one := h4One
  mul_assoc a b c := by
    change h4Mul (h4Mul a b) c = h4Mul a (h4Mul b c)
    apply h4_ext <;> (dsimp only [h4Mul]; ring)
  one_mul a := by
    change h4Mul h4One a = a
    apply h4_ext <;> (dsimp only [h4Mul, h4One]; ring)
  mul_one a := by
    change h4Mul a h4One = a
    apply h4_ext <;> (dsimp only [h4Mul, h4One]; ring)
  left_distrib a b c := by
    change h4Mul a (h4Add b c) = h4Add (h4Mul a b) (h4Mul a c)
    apply h4_ext <;> (dsimp only [h4Mul, h4Add]; ring)
  right_distrib a b c := by
    change h4Mul (h4Add a b) c = h4Add (h4Mul a c) (h4Mul b c)
    apply h4_ext <;> (dsimp only [h4Mul, h4Add]; ring)
  zero_mul a := by
    change h4Mul h4Zero a = h4Zero
    apply h4_ext <;> (dsimp only [h4Mul, h4Zero]; ring)
  mul_zero a := by
    change h4Mul a h4Zero = h4Zero
    apply h4_ext <;> (dsimp only [h4Mul, h4Zero]; ring)

private instance : Algebra ℂ H4 where
  smul := h4Smul
  algebraMap :=
    { toFun := fun z => ⟨z, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun z w => by
        change ⟨z * w, 0, 0, 0⟩ = h4Mul ⟨z, 0, 0, 0⟩ ⟨w, 0, 0, 0⟩
        apply h4_ext <;> (dsimp only [h4Mul]; ring)
      map_zero' := rfl
      map_add' := fun z w => by
        change ⟨z + w, 0, 0, 0⟩ = h4Add ⟨z, 0, 0, 0⟩ ⟨w, 0, 0, 0⟩
        apply h4_ext <;> (dsimp only [h4Add]; try ring) }
  commutes' z a := by
    change h4Mul ⟨z, 0, 0, 0⟩ a = h4Mul a ⟨z, 0, 0, 0⟩
    apply h4_ext <;> (dsimp only [h4Mul]; ring)
  smul_def' z a := by
    change h4Smul z a = h4Mul ⟨z, 0, 0, 0⟩ a
    apply h4_ext <;> (dsimp only [h4Mul, h4Smul]; ring)

private lemma h4_mul_def (a b : H4) :
    a * b = ⟨a.c0 * b.c0 + a.c1 * b.c1,
      a.c0 * b.c1 + a.c1 * b.c0,
      a.c0 * b.c2 + a.c1 * b.c3 + a.c2 * b.c0 - a.c3 * b.c1,
      a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0⟩ := rfl

private instance : StarRing H4 where
  star a := ⟨star a.c0, star a.c1, star a.c2, -star a.c3⟩
  star_involutive a := by
    apply h4_ext
    · change star (star a.c0) = a.c0; exact star_star _
    · change star (star a.c1) = a.c1; exact star_star _
    · change star (star a.c2) = a.c2; exact star_star _
    · change -(star (-star a.c3)) = a.c3; rw [star_neg, star_star, neg_neg]
  star_mul a b := by
    apply h4_ext
    · change star (a.c0 * b.c0 + a.c1 * b.c1) = star b.c0 * star a.c0 + star b.c1 * star a.c1
      simp only [star_add, star_mul]
    · change star (a.c0 * b.c1 + a.c1 * b.c0) = star b.c0 * star a.c1 + star b.c1 * star a.c0
      simp only [star_add, star_mul]; ring
    · change star (a.c0 * b.c2 + a.c1 * b.c3 + a.c2 * b.c0 - a.c3 * b.c1) =
        star b.c0 * star a.c2 + star b.c1 * (-star a.c3) + star b.c2 * star a.c0 - (-star b.c3) * star a.c1
      simp only [star_add, star_sub, star_mul]; ring
    · change -(star (a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0)) =
        star b.c0 * (-star a.c3) + star b.c1 * star a.c2 - star b.c2 * star a.c1 + (-star b.c3) * star a.c0
      simp only [star_add, star_sub, star_mul]; ring
  star_add a b := by
    apply h4_ext
    · change star (a.c0 + b.c0) = star a.c0 + star b.c0; exact star_add _ _
    · change star (a.c1 + b.c1) = star a.c1 + star b.c1; exact star_add _ _
    · change star (a.c2 + b.c2) = star a.c2 + star b.c2; exact star_add _ _
    · change -(star (a.c3 + b.c3)) = -star a.c3 + -star b.c3; rw [star_add]; ring

private instance : StarModule ℂ H4 where
  star_smul z a := by
    apply h4_ext
    · change star (z * a.c0) = star z * star a.c0; rw [star_mul, mul_comm]
    · change star (z * a.c1) = star z * star a.c1; rw [star_mul, mul_comm]
    · change star (z * a.c2) = star z * star a.c2; rw [star_mul, mul_comm]
    · change -(star (z * a.c3)) = star z * -star a.c3; rw [star_mul]; ring

private lemma h4_finite : Module.Finite ℂ H4 := by
  let e : H4 ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun a i => match i with
        | ⟨0, _⟩ => a.c0
        | ⟨1, _⟩ => a.c1
        | ⟨2, _⟩ => a.c2
        | ⟨3, _⟩ => a.c3
      invFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
      left_inv := fun a => by apply h4_ext <;> rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun z a => by ext i; fin_cases i <;> rfl }
  exact Module.Finite.equiv e.symm

private def b1 : H4 := ⟨1, 0, 0, 0⟩
private def bg : H4 := ⟨0, 1, 0, 0⟩
private def bx : H4 := ⟨0, 0, 1, 0⟩
private def bgx : H4 := ⟨0, 0, 0, 1⟩

private lemma h4_decomp (a : H4) :
    a = a.c0 • b1 + a.c1 • bg + a.c2 • bx + a.c3 • bgx := by
  apply h4_ext
  · change a.c0 = a.c0 * 1 + a.c1 * 0 + a.c2 * 0 + a.c3 * 0; ring
  · change a.c1 = a.c0 * 0 + a.c1 * 1 + a.c2 * 0 + a.c3 * 0; ring
  · change a.c2 = a.c0 * 0 + a.c1 * 0 + a.c2 * 1 + a.c3 * 0; ring
  · change a.c3 = a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c3 * 1; ring

private noncomputable def h4Comul : H4 →ₗ[ℂ] H4 ⊗[ℂ] H4 where
  toFun a :=
    a.c0 • (b1 ⊗ₜ[ℂ] b1) +
    a.c1 • (bg ⊗ₜ[ℂ] bg) +
    a.c2 • (bx ⊗ₜ[ℂ] b1 + bg ⊗ₜ[ℂ] bx) +
    a.c3 • (bgx ⊗ₜ[ℂ] bg + b1 ⊗ₜ[ℂ] bgx)
  map_add' a b := by
    change (a.c0 + b.c0) • (b1 ⊗ₜ[ℂ] b1) + (a.c1 + b.c1) • (bg ⊗ₜ[ℂ] bg) +
      (a.c2 + b.c2) • (bx ⊗ₜ[ℂ] b1 + bg ⊗ₜ[ℂ] bx) + (a.c3 + b.c3) • (bgx ⊗ₜ[ℂ] bg + b1 ⊗ₜ[ℂ] bgx) = _
    simp only [add_smul]
    abel
  map_smul' z a := by
    change (z * a.c0) • (b1 ⊗ₜ[ℂ] b1) + (z * a.c1) • (bg ⊗ₜ[ℂ] bg) +
      (z * a.c2) • (bx ⊗ₜ[ℂ] b1 + bg ⊗ₜ[ℂ] bx) + (z * a.c3) • (bgx ⊗ₜ[ℂ] bg + b1 ⊗ₜ[ℂ] bgx) = _
    simp only [RingHom.id_apply, smul_add, mul_smul]

private def h4Counit : H4 →ₗ[ℂ] ℂ where
  toFun a := a.c0 + a.c1
  map_add' a b := by change (a.c0 + b.c0) + (a.c1 + b.c1) = (a.c0 + a.c1) + (b.c0 + b.c1); ring
  map_smul' z a := by change z * a.c0 + z * a.c1 = z * (a.c0 + a.c1); ring

private lemma h4Comul_b1 : h4Comul b1 = b1 ⊗ₜ[ℂ] b1 := by simp [h4Comul, b1]
private lemma h4Comul_bg : h4Comul bg = bg ⊗ₜ[ℂ] bg := by simp [h4Comul, bg]
private lemma h4Comul_bx : h4Comul bx = bx ⊗ₜ[ℂ] b1 + bg ⊗ₜ[ℂ] bx := by simp [h4Comul, bx]
private lemma h4Comul_bgx : h4Comul bgx = bgx ⊗ₜ[ℂ] bg + b1 ⊗ₜ[ℂ] bgx := by simp [h4Comul, bgx]

private lemma h4Counit_b1 : h4Counit b1 = 1 := by simp [h4Counit, b1]
private lemma h4Counit_bg : h4Counit bg = 1 := by simp [h4Counit, bg]
private lemma h4Counit_bx : h4Counit bx = 0 := by simp [h4Counit, bx]
private lemma h4Counit_bgx : h4Counit bgx = 0 := by simp [h4Counit, bgx]

private lemma h4_linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : H4 →ₗ[ℂ] M}
    (h0 : f b1 = g b1) (h1 : f bg = g bg) (h2 : f bx = g bx) (h3 : f bgx = g bgx) :
    f = g := by
  ext a
  conv_lhs => rw [h4_decomp a]
  conv_rhs => rw [h4_decomp a]
  simp only [map_add, map_smul, h0, h1, h2, h3]

private noncomputable instance : Coalgebra ℂ H4 where
  comul := h4Comul
  counit := h4Counit
  coassoc := by
    apply h4_linearMap_ext <;>
      simp [h4Comul_b1, h4Comul_bg, h4Comul_bx, h4Comul_bgx,
        TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
  rTensor_counit_comp_comul := by
    apply h4_linearMap_ext <;>
      simp [h4Comul_b1, h4Comul_bg, h4Comul_bx, h4Comul_bgx,
        h4Counit_b1, h4Counit_bg, h4Counit_bx, h4Counit_bgx]
  lTensor_counit_comp_comul := by
    apply h4_linearMap_ext <;>
      simp [h4Comul_b1, h4Comul_bg, h4Comul_bx, h4Comul_bgx,
        h4Counit_b1, h4Counit_bg, h4Counit_bx, h4Counit_bgx]

private lemma bg_mul_bg : bg * bg = b1 := by rw [h4_mul_def]; apply h4_ext <;> (dsimp [b1, bg]; ring)
private lemma bg_mul_bx : bg * bx = bgx := by rw [h4_mul_def]; apply h4_ext <;> (dsimp [bg, bx, bgx]; ring)
private lemma bg_mul_bgx : bg * bgx = bx := by rw [h4_mul_def]; apply h4_ext <;> (dsimp [bg, bx, bgx]; ring)
private lemma bx_mul_bg : bx * bg = -bgx := by
  rw [h4_mul_def]; apply h4_ext
  · change 0 * 0 + 0 * 1 = -(0 : ℂ); ring
  · change 0 * 1 + 0 * 0 = -(0 : ℂ); ring
  · change 0 * 0 + 0 * 0 + 1 * 0 - 0 * 1 = -(0 : ℂ); ring
  · change 0 * 0 + 0 * 0 - 1 * 1 + 0 * 0 = -(1 : ℂ); ring
private lemma bx_mul_bx : bx * bx = 0 := by rw [h4_mul_def]; apply h4_ext <;> (dsimp [bx]; change _ = (0 : ℂ); ring)
private lemma bx_mul_bgx : bx * bgx = 0 := by rw [h4_mul_def]; apply h4_ext <;> (dsimp [bx, bgx]; change _ = (0 : ℂ); ring)
private lemma bgx_mul_bg : bgx * bg = -bx := by
  rw [h4_mul_def]; apply h4_ext
  · change 0 * 0 + 0 * 1 = -(0 : ℂ); ring
  · change 0 * 1 + 0 * 0 = -(0 : ℂ); ring
  · change 0 * 0 + 0 * 0 + 0 * 0 - 1 * 1 = -(1 : ℂ); ring
  · change 0 * 0 + 0 * 0 - 0 * 1 + 1 * 0 = -(0 : ℂ); ring
private lemma bgx_mul_bx : bgx * bx = 0 := by rw [h4_mul_def]; apply h4_ext <;> (dsimp [bx, bgx]; change _ = (0 : ℂ); ring)
private lemma bgx_mul_bgx : bgx * bgx = 0 := by rw [h4_mul_def]; apply h4_ext <;> (dsimp [bgx]; change _ = (0 : ℂ); ring)

private lemma h4Comul_mul (a b : H4) : h4Comul (a * b) = h4Comul a * h4Comul b := by
  let L : H4 →ₗ[ℂ] H4 →ₗ[ℂ] H4 ⊗[ℂ] H4 :=
    (LinearMap.mul ℂ H4).compr₂ h4Comul
  let R : H4 →ₗ[ℂ] H4 →ₗ[ℂ] H4 ⊗[ℂ] H4 :=
    (LinearMap.mul ℂ (H4 ⊗[ℂ] H4)).compl₁₂ h4Comul h4Comul
  suffices h : L = R from LinearMap.congr_fun (LinearMap.congr_fun h a) b
  have h4Comul_one : h4Comul (1 : H4) = (1 : H4) ⊗ₜ[ℂ] (1 : H4) := h4Comul_b1
  have hneg_l : ∀ x y : H4, (-x) ⊗ₜ[ℂ] y = -(x ⊗ₜ[ℂ] y) := fun x y => by
    rw [← neg_one_smul ℂ x, ← TensorProduct.smul_tmul', neg_one_smul]
  have hneg_r : ∀ x y : H4, x ⊗ₜ[ℂ] (-y) = -(x ⊗ₜ[ℂ] y) := fun x y => by
    rw [← neg_one_smul ℂ y, TensorProduct.tmul_smul, neg_one_smul]
  apply h4_linearMap_ext <;> apply h4_linearMap_ext <;>
    simp [L, R, h4Comul_one, h4Comul_bg, h4Comul_bx, h4Comul_bgx,
      mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      show b1 = (1 : H4) from rfl,
      bg_mul_bg, bg_mul_bx, bg_mul_bgx, bx_mul_bg, bx_mul_bx, bx_mul_bgx,
      bgx_mul_bg, bgx_mul_bx, bgx_mul_bgx, hneg_l, hneg_r, neg_add] <;>
    try abel

private noncomputable instance : Bialgebra ℂ H4 :=
  Bialgebra.mk' ℂ H4
    (counit_one := by change (1 : ℂ) + 0 = 1; ring)
    (counit_mul := fun {a b} => by
      change (a.c0 * b.c0 + a.c1 * b.c1) + (a.c0 * b.c1 + a.c1 * b.c0) = (a.c0 + a.c1) * (b.c0 + b.c1)
      ring)
    (comul_one := by
      change h4Comul b1 = b1 ⊗ₜ[ℂ] b1
      exact h4Comul_b1)
    (comul_mul := fun {a b} => h4Comul_mul a b)

private def h4Antipode : H4 →ₗ[ℂ] H4 where
  toFun a := ⟨a.c0, a.c1, a.c3, -a.c2⟩
  map_add' a b := by
    apply h4_ext
    · change a.c0 + b.c0 = a.c0 + b.c0; rfl
    · change a.c1 + b.c1 = a.c1 + b.c1; rfl
    · change a.c3 + b.c3 = a.c3 + b.c3; rfl
    · change -(a.c2 + b.c2) = -a.c2 + -b.c2; ring
  map_smul' z a := by
    apply h4_ext
    · change z * a.c0 = z * a.c0; rfl
    · change z * a.c1 = z * a.c1; rfl
    · change z * a.c3 = z * a.c3; rfl
    · change -(z * a.c2) = z * -a.c2; ring

private lemma h4Antipode_b1 : h4Antipode b1 = b1 := by apply h4_ext <;> simp [h4Antipode, b1]
private lemma h4Antipode_bg : h4Antipode bg = bg := by apply h4_ext <;> simp [h4Antipode, bg]
private lemma h4Antipode_bx : h4Antipode bx = -bgx := by
  apply h4_ext
  · change (0 : ℂ) = -(0 : ℂ); ring
  · change (0 : ℂ) = -(0 : ℂ); ring
  · change (0 : ℂ) = -(0 : ℂ); ring
  · change -(1 : ℂ) = -(1 : ℂ); rfl
private lemma h4Antipode_bgx : h4Antipode bgx = bx := by apply h4_ext <;> simp [h4Antipode, bx, bgx]

private noncomputable instance : HopfAlgebra ℂ H4 where
  antipode := h4Antipode
  mul_antipode_rTensor_comul := by
    apply h4_linearMap_ext <;>
      simp only [LinearMap.comp_apply, Coalgebra.comul, Coalgebra.counit,
        h4Comul_b1, h4Comul_bg, h4Comul_bx, h4Comul_bgx,
        h4Counit_b1, h4Counit_bg, h4Counit_bx, h4Counit_bgx,
        map_add, LinearMap.rTensor_tmul,
        h4Antipode_b1, h4Antipode_bg, h4Antipode_bx, h4Antipode_bgx,
        LinearMap.mul'_apply, Algebra.linearMap_apply, map_zero, map_one,
        neg_mul, mul_neg, bg_mul_bg, bg_mul_bx, bg_mul_bgx, bx_mul_bg, bgx_mul_bg] <;>
      simp [show b1 = (1 : H4) from rfl]
  mul_antipode_lTensor_comul := by
    apply h4_linearMap_ext <;>
      simp only [LinearMap.comp_apply, Coalgebra.comul, Coalgebra.counit,
        h4Comul_b1, h4Comul_bg, h4Comul_bx, h4Comul_bgx,
        h4Counit_b1, h4Counit_bg, h4Counit_bx, h4Counit_bgx,
        map_add, LinearMap.lTensor_tmul,
        h4Antipode_b1, h4Antipode_bg, h4Antipode_bx, h4Antipode_bgx,
        LinearMap.mul'_apply, Algebra.linearMap_apply, map_zero, map_one,
        neg_mul, mul_neg, bg_mul_bg, bg_mul_bx, bg_mul_bgx, bx_mul_bg, bgx_mul_bg] <;>
      simp [show b1 = (1 : H4) from rfl]

private lemma star_b1 : star b1 = b1 := by
  apply h4_ext <;> first | (change star (1 : ℂ) = 1; simp) | (change star (0 : ℂ) = 0; simp) | (change -(star (0 : ℂ)) = 0; simp)
private lemma star_bg : star bg = bg := by
  apply h4_ext <;> first | (change star (1 : ℂ) = 1; simp) | (change star (0 : ℂ) = 0; simp) | (change -(star (0 : ℂ)) = 0; simp)
private lemma star_bx : star bx = bx := by
  apply h4_ext <;> first | (change star (1 : ℂ) = 1; simp) | (change star (0 : ℂ) = 0; simp) | (change -(star (0 : ℂ)) = 0; simp)
private lemma star_bgx : star bgx = -bgx := by
  apply h4_ext
  · change (star (0 : ℂ)) = -(0 : ℂ); simp
  · change (star (0 : ℂ)) = -(0 : ℂ); simp
  · change (star (0 : ℂ)) = -(0 : ℂ); simp
  · change -(star (1 : ℂ)) = -(1 : ℂ); simp

private lemma h4_isKac : IsKacAlgebra H4 := by
  refine ⟨h4_finite, fun a => ?_⟩
  change (star a.c0) • (b1 ⊗ₜ[ℂ] b1) + (star a.c1) • (bg ⊗ₜ[ℂ] bg) +
      (star a.c2) • (bx ⊗ₜ[ℂ] b1 + bg ⊗ₜ[ℂ] bx) + (-star a.c3) • (bgx ⊗ₜ[ℂ] bg + b1 ⊗ₜ[ℂ] bgx) =
    star (a.c0 • (b1 ⊗ₜ[ℂ] b1) + a.c1 • (bg ⊗ₜ[ℂ] bg) +
      a.c2 • (bx ⊗ₜ[ℂ] b1 + bg ⊗ₜ[ℂ] bx) + a.c3 • (bgx ⊗ₜ[ℂ] bg + b1 ⊗ₜ[ℂ] bgx))
  simp only [star_add, star_smul, TensorProduct.star_tmul, star_b1, star_bg, star_bx, star_bgx,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, smul_add, neg_smul, smul_neg]

private def uElt : H4 := ⟨Complex.I, -Complex.I, 1, 0⟩

private def KSub : Subalgebra ℂ H4 where
  carrier := {a : H4 | a.c3 = 0 ∧ a.c1 = -Complex.I * a.c2}
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha3, ha1⟩
    rcases hb with ⟨hb3, hb1⟩
    constructor
    · change a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0 = 0
      rw [ha3, hb3, ha1, hb1]; ring
    · change a.c0 * b.c1 + a.c1 * b.c0 =
        -Complex.I * (a.c0 * b.c2 + a.c1 * b.c3 + a.c2 * b.c0 - a.c3 * b.c1)
      rw [ha3, hb3, ha1, hb1]; ring
  one_mem' := by
    constructor
    · change (0 : ℂ) = 0; rfl
    · change (0 : ℂ) = -Complex.I * 0; ring
  add_mem' {a b} ha hb := by
    rcases ha with ⟨ha3, ha1⟩
    rcases hb with ⟨hb3, hb1⟩
    constructor
    · change a.c3 + b.c3 = 0; rw [ha3, hb3, add_zero]
    · change a.c1 + b.c1 = -Complex.I * (a.c2 + b.c2); rw [ha1, hb1]; ring
  zero_mem' := by
    constructor
    · change (0 : ℂ) = 0; rfl
    · change (0 : ℂ) = -Complex.I * 0; ring
  algebraMap_mem' z := by
    constructor
    · change (0 : ℂ) = 0; rfl
    · change (0 : ℂ) = -Complex.I * 0; ring

private lemma b1_mem_KSub : b1 ∈ KSub := KSub.one_mem

private lemma uElt_mem_KSub : uElt ∈ KSub := by
  constructor <;> simp [uElt]

private lemma star_uElt_not_mem_KSub : star uElt ∉ KSub := by
  intro h
  have h1 : (star uElt).c1 = -Complex.I * (star uElt).c2 := h.2
  change (starRingEnd ℂ) (-Complex.I) = -Complex.I * (starRingEnd ℂ) 1 at h1
  rw [map_neg, Complex.conj_I, neg_neg, map_one, mul_one] at h1
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h1
  have h3 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact h3 h2

private lemma h4Comul_uElt : h4Comul uElt = uElt ⊗ₜ[ℂ] b1 + bg ⊗ₜ[ℂ] uElt := by
  have hu : uElt = Complex.I • b1 + (-Complex.I) • bg + bx := by
    simpa [uElt] using h4_decomp uElt
  rw [hu]
  simp only [map_add, map_smul, h4Comul_b1, h4Comul_bg, h4Comul_bx,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  simp only [← TensorProduct.smul_tmul']
  module

private lemma KSub_isLeftCoideal : IsLeftCoidealSubalgebra KSub := by
  intro k hk
  rcases hk with ⟨hk3, hk1⟩
  have hkd : k = (k.c0 - Complex.I * k.c2) • b1 + k.c2 • uElt := by
    have hu : uElt = Complex.I • b1 + (-Complex.I) • bg + bx := by
      simpa [uElt] using h4_decomp uElt
    conv_lhs => rw [h4_decomp k]
    rw [hu, hk1, hk3, zero_smul, add_zero, smul_add, smul_add, smul_smul, smul_smul]
    rw [← add_assoc, ← add_assoc, ← add_smul]
    congr 2
    · congr 1; ring
    · congr 1; ring
  let b1K : KSub := ⟨b1, b1_mem_KSub⟩
  let uK : KSub := ⟨uElt, uElt_mem_KSub⟩
  refine ⟨(k.c0 - Complex.I * k.c2) • (b1 ⊗ₜ[ℂ] b1K) +
    k.c2 • (uElt ⊗ₜ[ℂ] b1K + bg ⊗ₜ[ℂ] uK), ?_⟩
  simp only [map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Subalgebra.val_apply, b1K, uK]
  change (k.c0 - Complex.I * k.c2) • (b1 ⊗ₜ[ℂ] b1) +
    k.c2 • (uElt ⊗ₜ[ℂ] b1 + bg ⊗ₜ[ℂ] uElt) = h4Comul k
  conv_rhs => rw [hkd]
  rw [map_add, map_smul, map_smul, h4Comul_b1, h4Comul_uElt]

end

end OMA.S_mo_511454

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511454.main) := by
  intro hmain
  exact OMA.S_mo_511454.star_uElt_not_mem_KSub
    (hmain OMA.S_mo_511454.H4 OMA.S_mo_511454.h4_isKac OMA.S_mo_511454.KSub
      OMA.S_mo_511454.KSub_isLeftCoideal OMA.S_mo_511454.uElt OMA.S_mo_511454.uElt_mem_KSub)
