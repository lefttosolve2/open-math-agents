import OMAStatements.S_mo_359733
import Mathlib

-- Write `c = a·1 + b·x + g·y`. From `x c = c x` (at `y`) we get `g = 0`, from `y c = c y` (at `x`)
-- `b = 0`. For the second part, `(x − y) m (x − y) = 0` for each basis element `m`.

namespace OMA.P359733

open OMA.S_mo_359733 MonoidAlgebra

@[simp] theorem m1 (a : T) : T.one * a = a := rfl
@[simp] theorem m2 (a : T) : a * T.one = a := by cases a <;> rfl
@[simp] theorem mxx : T.x * T.x = T.x := rfl
@[simp] theorem mxy : T.x * T.y = T.x := rfl
@[simp] theorem myx : T.y * T.x = T.y := rfl
@[simp] theorem myy : T.y * T.y = T.y := rfl
@[simp] theorem one_eq : (1 : T) = T.one := rfl

theorem decomp {K : Type} [Field K] (c : MonoidAlgebra K T) :
    c = single T.one (c.coeff T.one) + single T.x (c.coeff T.x) + single T.y (c.coeff T.y) := by
  ext t
  cases t <;> simp [MonoidAlgebra.coeff_single]

theorem sandwich {K : Type} [Field K] (a : MonoidAlgebra K T) :
    (of K T T.x - of K T T.y) * a * (of K T T.x - of K T T.y) = 0 := by
  rw [decomp a]
  simp only [of_apply, sub_mul, mul_sub, add_mul, mul_add, single_mul_single, mxx, mxy, myx,
    myy, m1, m2, one_mul, mul_one]
  abel

end OMA.P359733

open OMA.P359733 OMA.S_mo_359733 MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  have hne : of K T T.x - of K T T.y ≠ 0 := by
    intro h
    have := congrArg (fun f : MonoidAlgebra K T => f.coeff T.x) h
    simp [MonoidAlgebra.coeff_single] at this
  refine ⟨?_, sandwich, hne, fun h => ?_⟩
  · refine le_antisymm (fun c hc => ?_) bot_le
    rw [Subalgebra.mem_center_iff] at hc
    have hx := hc (of K T T.x)
    have hy := hc (of K T T.y)
    rw [decomp c] at hx hy
    simp only [of_apply, mul_add, add_mul, single_mul_single, mxx, mxy, myx, myy, m1, m2,
      one_mul, mul_one] at hx hy
    have e1 := congrArg (fun f : MonoidAlgebra K T => f.coeff T.y) hx
    have e2 := congrArg (fun f : MonoidAlgebra K T => f.coeff T.x) hy
    simp [MonoidAlgebra.coeff_single] at e1 e2
    rw [Algebra.mem_bot]
    refine ⟨c.coeff T.one, ?_⟩
    rw [decomp c, MonoidAlgebra.coe_algebraMap]
    simp [← e1, ← e2]
  · obtain ⟨b, hb⟩ := h (of K T T.x - of K T T.y)
    exact hne (hb.trans (sandwich b))
