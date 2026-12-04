import OMAStatements.S_mo_295630
import Mathlib

-- Credit: @Oceanswave
/-! We prove the three properties of the split nonflat algebra `ℤ × ZMod 2` and its associated
boolean-torsion functor: the first projection retracts the diagonal map, `ℤ × ZMod 2` fails to
be flat over `ℤ` because scalar multiplication by the nonzerodivisor `2` annihilates `(0, 1)`,
and in any commutative ring the elements satisfying `2x = 0` and `x² = x` are closed under
addition and negation. -/

namespace OMA.RefutB43_mo_295630

private lemma not_flat_prod_zmod2 : ¬ Module.Flat ℤ (ℤ × ZMod 2) := by
  intro hflat
  have : Module.Flat ℤ (ℤ × ZMod 2) := hflat
  have hreg : IsSMulRegular (ℤ × ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (by decide : (2 : ℤ) ≠ 0))
  have heq : (2 : ℤ) • ((0, 1) : ℤ × ZMod 2) = (2 : ℤ) • ((0, 0) : ℤ × ZMod 2) := by
    rw [two_zsmul, two_zsmul]
    apply Prod.ext
    · rfl
    · change (1 : ZMod 2) + 1 = 0 + 0
      decide
  have h10 : ((0, 1) : ℤ × ZMod 2) = (0, 0) := hreg heq
  exact absurd (congrArg Prod.snd h10) (by decide)

private lemma functor_closed (R : Type) [CommRing R] (x y : R)
    (hx2 : 2 * x = 0) (hxs : x ^ 2 = x) (hy2 : 2 * y = 0) (hys : y ^ 2 = y) :
    2 * (x + y) = 0 ∧ (x + y) ^ 2 = x + y ∧ 2 * (-x) = 0 ∧ (-x) ^ 2 = -x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      2 * (x + y) = 2 * x + 2 * y := mul_add 2 x y
      _ = 0 + 0 := by rw [hx2, hy2]
      _ = 0 := add_zero 0
  · calc
      (x + y) ^ 2 = x ^ 2 + (2 * x) * y + y ^ 2 := by ring
      _ = x + 0 * y + y := by rw [hxs, hx2, hys]
      _ = x + y := by ring
  · calc
      2 * (-x) = -(2 * x) := mul_neg 2 x
      _ = -0 := by rw [hx2]
      _ = 0 := neg_zero
  · calc
      (-x) ^ 2 = x ^ 2 := neg_sq x
      _ = x := hxs
      _ = 2 * x - x := by ring
      _ = 0 - x := by rw [hx2]
      _ = -x := zero_sub x

end OMA.RefutB43_mo_295630

theorem OMA.solution : type_of% @OMA.S_mo_295630.main :=
  ⟨fun _ => rfl,
   OMA.RefutB43_mo_295630.not_flat_prod_zmod2,
   OMA.RefutB43_mo_295630.functor_closed⟩
